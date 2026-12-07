/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeIII.LocallyFreeLifting
import SGA.SGA1.ExposeIII.GradedExtension
import SGA.SGA1.ExposeIII.ObstructionGroupReduction

/-!
# SGA 1, III.7.1: lifting locally free sheaves on a flat scheme

`LocallyFreeLifting.lean` proves III.7.1 with the group `𝒢 = ℋom(ℰ₀, gr(𝒪_X) ⊗ ℰ₀)`. Here `X` is
flat over the base.

* `idealOnSubIsoOfFlat`: `gr(𝒪_X) ≅ f₀^* gr(𝒪_S)`.
* `locallyFreeLiftingSheafIsoOfFlat`: SGA's second form of `𝒢`, that is, `ℋom(ℰ₀, f₀^* gr(𝒪_S) ⊗
  ℰ₀)`.
* `nonempty_locallyFreeLift_of_flat`: let the base be `Spec A` and `Iⁿ⁺¹/Iⁿ⁺²` a finitely generated
  projective `A/I`-module. If `H²(X₀, ℋom(ℰ₀, ℰ₀)) = 0`, every locally free sheaf of finite type on
  `Xₙ` extends to `Xₙ₊₁`.
-/

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open Stacks.Thickenings

namespace SGA.SGA1.ExposeIII

section Flat

variable {X X' X₀ S S' S₀ : Scheme.{u}} {t : S ⟶ S'} [IsClosedImmersion t] {w : S₀ ⟶ S}
  [IsClosedImmersion w] {f : X ⟶ S} {f' : X' ⟶ S'} [Flat f'] {i : X ⟶ X'} [IsClosedImmersion i]
  (hi : IsPullback i f f' t) {f₀ : X₀ ⟶ S₀} {j : X₀ ⟶ X} [IsClosedImmersion j]
  (hj : IsPullback j f₀ f w) (hst : t.ker ^ 2 = ⊥) (hmul : (w ≫ t).ker * t.ker = ⊥)
  (hisq : i.ker ^ 2 = ⊥) (himul : (j ≫ i).ker * i.ker = ⊥)

/-- III.7.1: let `X'` be flat over `S'`. If the conormal sheaf of `S` in `S'` is the direct image of
a quasi-coherent module `G` on `S₀`, then `gr(𝒪_X) ≅ f₀^* G`. Here `gr(𝒪_X)` is the ideal of `X` in
`X'`, as a module on `X₀`. -/
noncomputable def idealOnSubIso (G : S₀.Modules) [G.IsQuasicoherent]
    (e : Stacks.Conormal.conormalSheaf t ≅ (Scheme.Modules.pushforward w).obj G) :
    idealOnSub i j ≅ (Scheme.Modules.pullback f₀).obj G :=
  let D : FlatDeformation t f := { X' := X', f' := f', i := i, isPullback := hi }
  let e₁ : Stacks.Conormal.conormalSheaf i ≅ (Scheme.Modules.pushforward j).obj (idealOnSub i j) :=
    conormalSheafIsoOnReduction i j hisq himul
  let e₂ : Stacks.Conormal.conormalSheaf i ≅ (Scheme.Modules.pushforward j).obj
      ((Scheme.Modules.pullback f₀).obj G) :=
    D.conormalIso.symm ≪≫ pullbackConormalModuleIsoGraded t G hj e
  (asIso ((Scheme.Modules.pullbackPushforwardAdjunction j).counit.app (idealOnSub i j))).symm ≪≫
    (Scheme.Modules.pullback j).mapIso (e₁.symm ≪≫ e₂) ≪≫
    asIso ((Scheme.Modules.pullbackPushforwardAdjunction j).counit.app
      ((Scheme.Modules.pullback f₀).obj G))

/-- III.7.1: if `X'` is flat over `S'`, then `gr(𝒪_X) ≅ f₀^* gr(𝒪_S)`. Here `gr(𝒪_X)` is the ideal
of `X` in `X'` and `gr(𝒪_S)` the ideal of `S` in `S'`, as modules on `X₀` and `S₀`. -/
noncomputable def idealOnSubIsoOfFlat :
    idealOnSub i j ≅ (Scheme.Modules.pullback f₀).obj (conormalOnReduction t w) :=
  haveI : (conormalOnReduction t w).IsQuasicoherent :=
    haveI := Stacks.AlgebraicGeometry.ClosedImmersionTFAE.isQuasicoherent_idealSheaf t
    SheafOfModules.modulePullback_isQuasicoherent _ _
  idealOnSubIso hi hj hisq himul (conormalOnReduction t w)
    (conormalSheafIsoOnReduction t w hst hmul)

/-- III.7.1: for `X'` flat over `S'`, the group is `𝒢 = ℋom(ℰ₀, f₀^* gr(𝒪_S) ⊗ ℰ₀)`. -/
noncomputable def locallyFreeLiftingSheafIsoOfFlat (E : X.Modules) :
    locallyFreeLiftingSheaf i j E ≅
      (Scheme.sheafHomFunctor (X := X₀) ((Scheme.Modules.pullback j).obj E)).obj
        ((Scheme.tensorRightFunctor (X := X₀) ((Scheme.Modules.pullback j).obj E)).obj
          ((Scheme.Modules.pullback f₀).obj (conormalOnReduction t w))) :=
  (Scheme.sheafHomFunctor (X := X₀) ((Scheme.Modules.pullback j).obj E)).mapIso
    ((Scheme.tensorRightFunctor (X := X₀) ((Scheme.Modules.pullback j).obj E)).mapIso
      (idealOnSubIsoOfFlat hi hj hst hmul hisq himul))

end Flat

section Projective

variable {R : CommRingCat.{u}} {X₀ : Scheme.{u}} (q : X₀ ⟶ Spec R) (M : X₀.Modules) (n : ℕ)

/-- The functor `P ↦ ℋom(M, q^* P^~ ⊗ M)` from `R`-modules to modules on `X₀`. -/
noncomputable def homTensorTildeFunctor :
    ModuleCat.{u} R ⥤ Stacks.Duality.LocallyFreeTwist.Mod X₀ :=
  (tilde.functor R ⋙ Scheme.Modules.pullback q) ⋙
    Scheme.tensorRightFunctor (X := X₀) M ⋙ Scheme.sheafHomFunctor (X := X₀) M

attribute [local instance] preservesBinaryBiproducts_of_preservesBinaryCoproducts
  preservesBinaryBiproducts_of_preservesBinaryProducts in
instance additive_homTensorTildeFunctor : (homTensorTildeFunctor q M).Additive := by
  have adj := Stacks.SheafOfModules.InternalHom.sheafTensorRightHomAdjunction
    (Stacks.Duality.LocallyFreeTwist.R X₀) M
  have hl : (Scheme.tensorRightFunctor (X := X₀) M).IsLeftAdjoint := ⟨_, ⟨adj⟩⟩
  have hr : (Scheme.sheafHomFunctor (X := X₀) M).IsRightAdjoint := ⟨_, ⟨adj⟩⟩
  have h₁ : (Scheme.tensorRightFunctor (X := X₀) M).Additive :=
    Functor.additive_of_preservesBinaryBiproducts _
  have h₂ : (Scheme.sheafHomFunctor (X := X₀) M).Additive :=
    Functor.additive_of_preservesBinaryBiproducts _
  refine ⟨fun {P Q f g} ↦ ?_⟩
  have h := additive_modules_pullback q
  have e : (Scheme.Modules.pullback q).map (tilde.map (f + g)) =
      (Scheme.Modules.pullback q).map (tilde.map f) +
        (Scheme.Modules.pullback q).map (tilde.map g) := by
    rw [tilde.map_add, Functor.map_add]
  refine (congrArg (fun k ↦ (Scheme.sheafHomFunctor (X := X₀) M).map
    ((Scheme.tensorRightFunctor (X := X₀) M).map k)) e).trans ?_
  refine (congrArg (Scheme.sheafHomFunctor (X := X₀) M).map
    ((Scheme.tensorRightFunctor (X := X₀) M).map_add)).trans ?_
  exact (Scheme.sheafHomFunctor (X := X₀) M).map_add

/-- The functor `P ↦ Hⁿ(X₀, ℋom(M, q^* P^~ ⊗ M))`. -/
noncomputable def cohomologyHomTensorTilde : ModuleCat.{u} R ⥤ AddCommGrpCat.{u} :=
  homTensorTildeFunctor q M ⋙ _root_.Hfunctor (structureSheafRing X₀.toRingedSpace) ⊤ n

instance additive_cohomologyHomTensorTilde : (cohomologyHomTensorTilde q M n).Additive :=
  ⟨fun {P Q f g} ↦ by
    refine (congrArg (_root_.Hfunctor (structureSheafRing X₀.toRingedSpace) ⊤ n).map
      ((homTensorTildeFunctor q M).map_add (f := f) (g := g))).trans ?_
    exact (_root_.Hfunctor (structureSheafRing X₀.toRingedSpace) ⊤ n).map_add⟩

/-- `ℋom(M, q^* R^~ ⊗ M) = ℋom(M, M)`. -/
noncomputable def homTensorTildeSelfIso :
    (homTensorTildeFunctor q M).obj (ModuleCat.of R R) ≅
      (Scheme.sheafHomFunctor (X := X₀) M).obj M :=
  (Scheme.sheafHomFunctor (X := X₀) M).mapIso
    ((Scheme.tensorRightFunctor (X := X₀) M).mapIso
      ((Scheme.Modules.pullback q).mapIso tildeSelf ≪≫
        Stacks.AlgebraicGeometry.AffineBaseChange.pullbackUnitIso q) ≪≫ Scheme.unitTensorIso M)

/-- III.7.1: if `Hⁿ(X₀, ℋom(M, M)) = 0`, then `Hⁿ(X₀, ℋom(M, q^* P^~ ⊗ M)) = 0` for every finitely
generated projective module `P`. -/
theorem subsingleton_cohomologyHomTensorTilde (P : ModuleCat.{u} R) [Module.Finite R P]
    [Module.Projective R P]
    (h : Subsingleton (_root_.Hgroup (structureSheafRing X₀.toRingedSpace) ⊤ n
      ((Scheme.sheafHomFunctor (X := X₀) M).obj M))) :
    Subsingleton ((cohomologyHomTensorTilde q M n).obj P) := by
  have h₀ : Subsingleton ((cohomologyHomTensorTilde q M n).obj (ModuleCat.of R R)) :=
    ((_root_.Hfunctor (structureSheafRing X₀.toRingedSpace) ⊤ n).mapIso
      (homTensorTildeSelfIso q M)).addCommGroupIsoToAddEquiv.toEquiv.subsingleton
  exact AddCommGrpCat.subsingleton_of_isZero
    (ModuleCat.isZero_obj_of_projective (cohomologyHomTensorTilde q M n)
      (AddCommGrpCat.isZero_of_subsingleton _) P)

end Projective

section Adic

variable (A : Type u) [CommRing A] (I : Ideal A) (n : ℕ)
  [Module.Finite (A ⧸ I ^ (0 + 1)) (AdicGraded A I n)]
  [Module.Projective (A ⧸ I ^ (0 + 1)) (AdicGraded A I n)]
  {Xn Xn' X₀ : Scheme.{u}} {fn : Xn ⟶ adicThickening A I n}
  {fn' : Xn' ⟶ adicThickening A I (n + 1)} [Flat fn'] {i : Xn ⟶ Xn'} [IsClosedImmersion i]
  (hi : IsPullback i fn fn' (adicThickeningSucc A I n))
  {f₀ : X₀ ⟶ adicThickening A I 0} {j : X₀ ⟶ Xn}
  (hj : IsPullback j f₀ fn (adicThickeningZeroTo A I n))
  (E : Stacks.Duality.LocallyFreeTwist.Mod Xn)
  [hE : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} E]

omit [Module.Finite (A ⧸ I ^ (0 + 1)) (AdicGraded A I n)] hE in
omit [Module.Projective (A ⧸ I ^ (0 + 1)) (AdicGraded A I n)] [IsClosedImmersion i] [Flat fn'] in
include hi hj in
/-- The ideal of `X₀` in `Xₙ₊₁` kills the ideal of `Xₙ`: the first is generated by `I`, the second
by `Iⁿ⁺¹`, and `Iⁿ⁺² = 0` on `Xₙ₊₁`. -/
lemma ker_mul_ker_eq_bot_of_adic : (j ≫ i).ker * i.ker = ⊥ := by
  have hj' : IsPullback (j ≫ i) f₀ fn' (adicThickeningZeroTo A I (n + 1)) := by
    rw [← adicThickeningZeroTo_comp_succ]
    exact hj.paste_horiz hi
  have h₁ := ker_eq_idealSheafOfBase_of_isPullback (R := A ⧸ I ^ (n + 1 + 1))
    (ψ := Ideal.Quotient.factorPow I (Nat.le_succ (n + 1))) fn'
    (Ideal.Quotient.factor_surjective _) hi
  have h₂ := ker_eq_idealSheafOfBase_of_isPullback (R := A ⧸ I ^ (n + 1 + 1))
    (ψ := Ideal.Quotient.factorPow I (show 0 + 1 ≤ n + 1 + 1 by omega)) fn'
    (Ideal.Quotient.factor_surjective _) hj'
  rw [h₁, h₂]
  refine Scheme.IdealSheafData.ext (funext fun U ↦ ?_)
  change (idealSheafOfBase fn' _).ideal U * (idealSheafOfBase fn' _).ideal U = ⊥
  rw [idealSheafOfBase_ideal, idealSheafOfBase_ideal, ← Ideal.map_mul]
  have h0 : RingHom.ker (Ideal.Quotient.factorPow I (show 0 + 1 ≤ n + 1 + 1 by omega)) *
      RingHom.ker (Ideal.Quotient.factorPow I (Nat.le_succ (n + 1))) = ⊥ := by
    rw [eq_bot_iff, Ideal.mul_le]
    intro x hx y hy
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    have ha : a ∈ I ^ (0 + 1) := Ideal.Quotient.eq_zero_iff_mem.mp hx
    have hb : b ∈ I ^ (n + 1) := Ideal.Quotient.eq_zero_iff_mem.mp hy
    rw [← map_mul, Ideal.mem_bot, Ideal.Quotient.eq_zero_iff_mem]
    have h := Ideal.mul_mem_mul ha hb
    rw [← pow_add] at h
    rwa [show n + 1 + 1 = 0 + 1 + (n + 1) by omega]
  rw [h0, Ideal.map_bot]

include hi hj hE in
/-- III.7.1: let `I` be an ideal of a ring `A` such that `Iⁿ⁺¹/Iⁿ⁺²` is a finitely generated
projective `A/I`-module, and `Xₙ₊₁` a flat scheme over `Sₙ₊₁ = Spec (A/Iⁿ⁺²)`, with reductions `Xₙ`
and `X₀`. Let `ℰ` be a locally free sheaf of finite type on `Xₙ` and `ℰ₀` its restriction to `X₀`.
If `H²(X₀, ℋom(ℰ₀, ℰ₀)) = 0`, then `ℰ` extends to a locally free sheaf of finite type on `Xₙ₊₁`.

Differences from SGA: SGA takes all the `Iⁿ/Iⁿ⁺¹` locally free; only the one that is used is assumed
here. -/
theorem nonempty_locallyFreeLift_of_flat
    (h : Subsingleton (_root_.Hgroup (structureSheafRing X₀.toRingedSpace) ⊤ 2
      ((Scheme.sheafHomFunctor (X := X₀) ((Scheme.Modules.pullback j).obj E)).obj
        ((Scheme.Modules.pullback j).obj E)))) : Nonempty (LocallyFreeLift i E) := by
  have hth := isFirstOrderThickening_adicThickeningSucc A I n
  have hcl := hth.1
  have hjc : IsClosedImmersion j := MorphismProperty.of_isPullback hj.flip inferInstance
  have hisq : i.ker ^ 2 = ⊥ := ker_pow_eq_bot_of_isPullback hi inferInstance hth.2
  have himul : (j ≫ i).ker * i.ker = ⊥ := ker_mul_ker_eq_bot_of_adic A I n hi hj
  obtain ⟨e⟩ := nonempty_conormalSheafIso_adicGraded A I n
  have hP := subsingleton_cohomologyHomTensorTilde (R := CommRingCat.of (A ⧸ I ^ (0 + 1))) f₀
    ((Scheme.Modules.pullback j).obj E) 2 (ModuleCat.of _ (AdicGraded A I n)) h
  let e' := (Scheme.sheafHomFunctor (X := X₀) ((Scheme.Modules.pullback j).obj E)).mapIso
    ((Scheme.tensorRightFunctor (X := X₀) ((Scheme.Modules.pullback j).obj E)).mapIso
      (idealOnSubIso hi hj hisq himul (adicGradedSheaf A I n) e))
  let e'' := ((_root_.Hfunctor (structureSheafRing X₀.toRingedSpace) ⊤ 2).mapIso
    e').addCommGroupIsoToAddEquiv.toEquiv
  have hsub : Subsingleton (LocallyFreeLiftingCohomology i j E 2) :=
    @Equiv.subsingleton _ _ e'' hP
  exact nonempty_locallyFreeLift_of_subsingleton (i := i) (j := j) (hi := hisq) (h := himul)
    (E := E)

end Adic

end SGA.SGA1.ExposeIII
