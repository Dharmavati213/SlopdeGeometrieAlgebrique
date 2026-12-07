/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeIII.FlatThickeningExtension
import SGA.SGA1.ExposeIII.FormalUniqueness
import SGA.SGA1.ExposeIII.Thickening
import StacksFrontier.AlgebraicGeometry.Morphisms.Differentials.BaseChange
import StacksFrontier.AlgebraicGeometry.FundamentalGroup.FiniteEtaleProperComplete

/-!
# Morphisms and isomorphisms of formal schemes over a local ring (III.5.6, III.5.8)

SGA 1 III.5.8: let `A` be a complete local ring with residue field `k`, and `𝔛`, `𝔜` two
`𝔪`-adic formal schemes flat over `A`, with `X₀` smooth over `k` and `H¹(X₀, 𝔤_{X₀/k}) = 0`.
Every `k`-isomorphism `Y₀ ≅ X₀` extends to an `A`-isomorphism `𝔜 ≅ 𝔛`; the extension is unique if
`H⁰(X₀, 𝔤_{X₀/k}) = 0`.

`FormalIsomorphism.lean` and `FormalUniqueness.lean` prove this when the `Yₙ` are affine. Here
the `Yₙ` are arbitrary:

* `exists_isoSeq_of_flat`: existence, under `H¹(X₀, 𝔤_{X₀/k}) = 0`;
* `isoSeq_eq_of_flat` (and `homSeq_eq_of_flat` for morphisms): uniqueness, under
  `H⁰(X₀, 𝔤_{X₀/k}) = 0`;
* `exists_homSeq_of_flat`: III.5.6 for such formal schemes, the extension of `g₀ : Y₀ ⟶ X₀` to a
  morphism `𝔜 ⟶ 𝔛` when `H¹(Y₀, g₀^* 𝔤_{X₀/k}) = 0`.

As in the affine files, a formal scheme is a tower `(Xₙ)` over `Sₙ = Spec (A ⧸ 𝔪ⁿ⁺¹)`
(`AlgebraicGeometry.adicThickening`) with cartesian transition squares, and `𝔤_{X₀/k}` is the
internal hom `ℋom(Ω_{X₀/S₀}, 𝒪_{X₀})` (`tangentSheafHom`). Completeness of `A` is not used.

## Proof

Each step `Yₙ ⊆ Yₙ₊₁` is `V(J 𝒪)` in `Yₙ₊₁` for `J = 𝔪ⁿ⁺¹/𝔪ⁿ⁺²`, an ideal of `A/𝔪ⁿ⁺²` killed by
its maximal ideal, so `exists_extension_of_flat` (III.5.6, `FlatThickeningExtension.lean`) extends
`Yₙ ≅ Xₙ ⟶ Xₙ₊₁` to `Yₙ₊₁ ⟶ Xₙ₊₁`, an isomorphism by III.4.2 (`isIso_of_isPullback`), with the
closed fibre `X₀` in the role of `Y₀` (through the given isomorphism). The group
`ℋom(c^* Ω_{Xₙ₊₁/Sₙ₊₁}, 𝒪_{X₀})` that comes out, for `c : X₀ ⟶ Xₙ₊₁`, is `𝔤_{X₀/k}` by base
change of differentials (Stacks, Tag 01V0).
-/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace
open RingedSpaceModuleAdjunction IsLocalRing

namespace SGA.SGA1.ExposeIII

attribute [local implicit_reducible]
  TopCat.Sheaf
  structureSheafRing
  SheafOfModules.toSheaf

attribute [local instance] Stacks.Thickenings.hasExtAbelianSheaf

/-- The tangent sheaf `𝔤_{X/S} = ℋom_{𝒪_X}(Ω_{X/S}, 𝒪_X)` of a morphism `π : X ⟶ S`, with its
sections (an internal hom in the sense of the Stacks Project, Tag 01CO). -/
noncomputable def tangentSheafHom {S X : Scheme.{u}} (π : X ⟶ S) :
    SheafHom X.sheaf (Scheme.Hom.relativeDifferentials π) (SheafOfModules.unit X.ringCatSheaf) :=
  Stacks.SheafOfModules.internalHomSheafHom X.sheaf _ _

section Adic

variable (A : Type u) [CommRing A] (I : Ideal A)

/-- The composite `Spec (A ⧸ I) ⟶ Spec (A ⧸ Iⁿ⁺¹)` of the adic thickenings is the closed
immersion of the quotient map. -/
lemma seqComp_adicThickeningSucc : ∀ n, seqComp (adicThickeningSucc A I) n =
    Spec.map (CommRingCat.ofHom (Ideal.Quotient.factorPow I (by omega : 0 + 1 ≤ n + 1)))
  | 0 => by
    rw [seqComp_zero, ← Spec.map_id]
    congr 1
    ext x
    rfl
  | n + 1 => by
    rw [seqComp_succ, seqComp_adicThickeningSucc n, adicThickeningSucc, ← Spec.map_comp]
    congr 1
    ext x
    rfl

end Adic

section Tower

variable {A : Type u} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
  {X Y : ℕ → Scheme.{u}} {p : ∀ n, X n ⟶ adicThickening A (maximalIdeal A) n}
  {q : ∀ n, Y n ⟶ adicThickening A (maximalIdeal A) n}
  {iX : ∀ n, X n ⟶ X (n + 1)} {iY : ∀ n, Y n ⟶ Y (n + 1)}

/-- The ideals of the step `Yₙ ⊆ Yₙ₊₁` and of `Y₀ ⊆ Yₙ₊₁`, read in `A ⧸ 𝔪ⁿ⁺²`: the kernel `𝔪'` of
`A ⧸ 𝔪ⁿ⁺² ⟶ A ⧸ 𝔪` is maximal, and the kernel `J` of `A ⧸ 𝔪ⁿ⁺² ⟶ A ⧸ 𝔪ⁿ⁺¹` is finitely
generated, contained in `𝔪'` and killed by it. -/
lemma adicKernels (n : ℕ) :
    (RingHom.ker
      (Ideal.Quotient.factorPow (maximalIdeal A) (by omega : 0 + 1 ≤ n + 1 + 1))).IsMaximal ∧
      (RingHom.ker (Ideal.Quotient.factorPow (maximalIdeal A) (Nat.le_succ (n + 1)))).FG ∧
      RingHom.ker (Ideal.Quotient.factorPow (maximalIdeal A) (Nat.le_succ (n + 1))) ≤
        RingHom.ker (Ideal.Quotient.factorPow (maximalIdeal A) (by omega : 0 + 1 ≤ n + 1 + 1)) ∧
      RingHom.ker (Ideal.Quotient.factorPow (maximalIdeal A) (by omega : 0 + 1 ≤ n + 1 + 1)) *
        RingHom.ker (Ideal.Quotient.factorPow (maximalIdeal A) (Nat.le_succ (n + 1))) = ⊥ := by
  rw [Ideal.Quotient.factor_ker, Ideal.Quotient.factor_ker]
  refine ⟨?_, IsNoetherian.noetherian _, Ideal.map_mono (Ideal.pow_le_pow_right (by omega)), ?_⟩
  · have : (maximalIdeal A ^ (0 + 1)).IsMaximal := by rw [zero_add, pow_one]; infer_instance
    exact Ideal.IsMaximal.map_of_surjective_of_ker_le Ideal.Quotient.mk_surjective
      (by rw [Ideal.mk_ker]; exact Ideal.pow_le_pow_right (by omega))
  · rw [← Ideal.map_mul, ← pow_add, Ideal.map_eq_bot_iff_le_ker, Ideal.mk_ker]
    exact Ideal.pow_le_pow_right (by omega)

variable (hX : ∀ n, IsPullback (iX n) (p n) (p (n + 1)) (adicThickeningSucc A (maximalIdeal A) n))
  (hY : ∀ n, IsPullback (iY n) (q n) (q (n + 1)) (adicThickeningSucc A (maximalIdeal A) n))

include hX hY

/-- III.5.8, one step: with the notation of `exists_isoSeq_of_flat`, an isomorphism `Yₙ ≅ Xₙ`
over `Sₙ` which restricts to `e₀` on `Y₀` extends to an isomorphism `Yₙ₊₁ ≅ Xₙ₊₁` over
`Sₙ₊₁`. -/
lemma exists_iso_succ_of_flat (n : ℕ) [Smooth (p (n + 1))] [Flat (q (n + 1))]
    (h1 : ∀ y : CategoryTheory.Sheaf.H.{u}
      ((SheafOfModules.toSheaf (X 0).ringCatSheaf).obj (tangentSheafHom (p 0)).obj) 1, y = 0)
    (e₀ : Y 0 ≅ X 0) (e : Y n ≅ X n) (he : e.hom ≫ p n = q n)
    (hec : seqComp iY n ≫ e.hom = e₀.hom ≫ seqComp iX n) :
    ∃ e' : Y (n + 1) ≅ X (n + 1), e'.hom ≫ p (n + 1) = q (n + 1) ∧
      iY n ≫ e'.hom = e.hom ≫ iX n := by
  obtain ⟨hmax, hJfg, hJ𝔪, hJ0⟩ := adicKernels (A := A) n
  have hYc := isPullback_seqComp hY (n + 1)
  have hXc := isPullback_seqComp hX (n + 1)
  rw [seqComp_adicThickeningSucc] at hYc hXc
  have hspec : IsClosedImmersion (Spec.map (CommRingCat.ofHom
      (Ideal.Quotient.factorPow (maximalIdeal A) (by omega : 0 + 1 ≤ n + 1 + 1)))) :=
    IsClosedImmersion.spec_of_surjective _
      (Ideal.Quotient.factor_surjective (Ideal.pow_le_pow_right (by omega)))
  have : IsClosedImmersion (seqComp iY (n + 1)) := MorphismProperty.of_isPullback hYc.flip hspec
  have hthick := isFirstOrderThickening_adicThickeningSucc A (maximalIdeal A) n
  have := hthick.1
  have : IsClosedImmersion (iY n) := MorphismProperty.of_isPullback (hY n).flip inferInstance
  -- the closed fibre of `Yₙ₊₁`, through `e₀`
  have hv₀ : (e₀.inv ≫ seqComp iY (n + 1)).ker = idealSheafOfBase (q (n + 1))
      (RingHom.ker (Ideal.Quotient.factorPow (maximalIdeal A) (by omega : 0 + 1 ≤ n + 1 + 1))) := by
    rw [Scheme.Hom.ker_comp_of_isIso]
    exact ker_eq_idealSheafOfBase_of_isPullback (q (n + 1))
      (Ideal.Quotient.factor_surjective (Ideal.pow_le_pow_right (by omega))) hYc
  have hi : (iY n).ker = idealSheafOfBase (q (n + 1))
      (RingHom.ker (Ideal.Quotient.factorPow (maximalIdeal A) (Nat.le_succ (n + 1)))) :=
    ker_eq_idealSheafOfBase_of_isPullback (q (n + 1))
      (Ideal.Quotient.factor_surjective (Ideal.pow_le_pow_right (by omega))) (hY n)
  -- `𝔤_{X₀/S₀}` is `ℋom(c^* Ω_{Xₙ₊₁/Sₙ₊₁}, 𝒪_{X₀})`
  have hΩ := Scheme.Hom.isIso_relativeDifferentialsMap_of_isPullback _ _ _ _ hXc
  have h1' : ∀ y : CategoryTheory.Sheaf.H.{u} ((SheafOfModules.toSheaf (X 0).ringCatSheaf).obj
      (pullbackTangentSheafHom (p (n + 1)) (seqComp iX (n + 1))).obj) 1, y = 0 := by
    let E := Stacks.Thickenings.cohomologyEquivOfIso
      ((SheafOfModules.toSheaf (X 0).ringCatSheaf).mapIso
        (AlgebraicGeometry.SheafHom.objIsoOfIsoLeft (asIso (Scheme.Hom.relativeDifferentialsMap
          _ _ _ _ hXc.w)).symm (tangentSheafHom (p 0))
          (pullbackTangentSheafHom (p (n + 1)) (seqComp iX (n + 1))))) 1
    intro y
    rw [← E.apply_symm_apply y, h1 (E.symm y), map_zero]
  obtain ⟨g, hg₁, hg₂⟩ := exists_extension_of_flat (q (n + 1)) (e₀.inv ≫ seqComp iY (n + 1)) hv₀
    (p (n + 1)) (q (n + 1)) (seqComp iX (n + 1)) hmax h1' hJfg hJ𝔪 hJ0 (iY n) hi
    (e₀.inv ≫ seqComp iY n) (by rw [Category.assoc]; rfl) (e.hom ≫ iX n)
    (by rw [Category.assoc, (hX n).w, ← Category.assoc, he, (hY n).w])
    (by rw [Category.assoc, ← Category.assoc (seqComp iY n), hec, Category.assoc,
      Iso.inv_hom_id_assoc]; rfl)
  have : IsIso g := isIso_of_isPullback (q (n + 1)) (p (n + 1)) (adicThickeningSucc A _ n)
    (Stacks.Thickenings.IsFirstOrderThickening.isThickening hthick).2 (hY n) (hX n) g hg₁ e.hom
    hg₂.symm
  exact ⟨asIso g, hg₁, hg₂⟩

/-- III.5.6, one step, for formal schemes over a local ring: with the notation of
`exists_homSeq_of_flat`, a morphism `gₙ : Yₙ ⟶ Xₙ` over `Sₙ` restricting to `g₀` on `Y₀` extends to
`gₙ₊₁ : Yₙ₊₁ ⟶ Xₙ₊₁` over `Sₙ₊₁`. -/
lemma exists_hom_succ_of_flat (n : ℕ) [Smooth (p (n + 1))] [Flat (q (n + 1))] (g₀ : Y 0 ⟶ X 0)
    (h1 : ∀ y : CategoryTheory.Sheaf.H.{u}
      ((SheafOfModules.toSheaf (Y 0).ringCatSheaf).obj (pullbackTangentSheafHom (p 0) g₀).obj) 1,
        y = 0)
    (g : Y n ⟶ X n) (hg : g ≫ p n = q n) (hgc : seqComp iY n ≫ g = g₀ ≫ seqComp iX n) :
    ∃ g' : Y (n + 1) ⟶ X (n + 1), g' ≫ p (n + 1) = q (n + 1) ∧ iY n ≫ g' = g ≫ iX n := by
  obtain ⟨hmax, hJfg, hJ𝔪, hJ0⟩ := adicKernels (A := A) n
  have hYc := isPullback_seqComp hY (n + 1)
  have hXc := isPullback_seqComp hX (n + 1)
  rw [seqComp_adicThickeningSucc] at hYc hXc
  have hspec : IsClosedImmersion (Spec.map (CommRingCat.ofHom
      (Ideal.Quotient.factorPow (maximalIdeal A) (by omega : 0 + 1 ≤ n + 1 + 1)))) :=
    IsClosedImmersion.spec_of_surjective _
      (Ideal.Quotient.factor_surjective (Ideal.pow_le_pow_right (by omega)))
  have : IsClosedImmersion (seqComp iY (n + 1)) := MorphismProperty.of_isPullback hYc.flip hspec
  have := (isFirstOrderThickening_adicThickeningSucc A (maximalIdeal A) n).1
  have : IsClosedImmersion (iY n) := MorphismProperty.of_isPullback (hY n).flip inferInstance
  have hv₀ : (seqComp iY (n + 1)).ker = idealSheafOfBase (q (n + 1))
      (RingHom.ker (Ideal.Quotient.factorPow (maximalIdeal A) (by omega : 0 + 1 ≤ n + 1 + 1))) :=
    ker_eq_idealSheafOfBase_of_isPullback (q (n + 1))
      (Ideal.Quotient.factor_surjective (Ideal.pow_le_pow_right (by omega))) hYc
  have hi : (iY n).ker = idealSheafOfBase (q (n + 1))
      (RingHom.ker (Ideal.Quotient.factorPow (maximalIdeal A) (Nat.le_succ (n + 1)))) :=
    ker_eq_idealSheafOfBase_of_isPullback (q (n + 1))
      (Ideal.Quotient.factor_surjective (Ideal.pow_le_pow_right (by omega))) (hY n)
  -- `ℋom(g₀^* Ω_{X₀/S₀}, 𝒪_{Y₀}) ≅ ℋom((g₀ ≫ c)^* Ω_{Xₙ₊₁/Sₙ₊₁}, 𝒪_{Y₀})`
  have hΩ := Scheme.Hom.isIso_relativeDifferentialsMap_of_isPullback _ _ _ _ hXc
  have h1' : ∀ y : CategoryTheory.Sheaf.H.{u} ((SheafOfModules.toSheaf (Y 0).ringCatSheaf).obj
      (pullbackTangentSheafHom (p (n + 1)) (g₀ ≫ seqComp iX (n + 1))).obj) 1, y = 0 := by
    let E := Stacks.Thickenings.cohomologyEquivOfIso
      ((SheafOfModules.toSheaf (Y 0).ringCatSheaf).mapIso
        (AlgebraicGeometry.SheafHom.objIsoOfIsoLeft
          (((Scheme.Modules.pullback g₀).mapIso (asIso (Scheme.Hom.relativeDifferentialsMap
            _ _ _ _ hXc.w))).symm ≪≫ (Scheme.Modules.pullbackComp g₀ (seqComp iX (n + 1))).app _)
          (pullbackTangentSheafHom (p 0) g₀)
          (pullbackTangentSheafHom (p (n + 1)) (g₀ ≫ seqComp iX (n + 1))))) 1
    intro y
    rw [← E.apply_symm_apply y, h1 (E.symm y), map_zero]
  exact exists_extension_of_flat (q (n + 1)) (seqComp iY (n + 1)) hv₀ (p (n + 1)) (q (n + 1))
    (g₀ ≫ seqComp iX (n + 1)) hmax h1' hJfg hJ𝔪 hJ0 (iY n) hi (seqComp iY n) rfl (g ≫ iX n)
    (by rw [Category.assoc, (hX n).w, ← Category.assoc, hg, (hY n).w])
    (by rw [← Category.assoc, hgc, Category.assoc]; rfl)

/-- III.5.6 for formal schemes over a local ring, for arbitrary (non-affine) `𝔜`: let `A` be a
noetherian local ring with maximal ideal `𝔪`, `Sₙ = Spec (A ⧸ 𝔪ⁿ⁺¹)`, `(Xₙ)` a tower of smooth
`Sₙ`-schemes and `(Yₙ)` a tower of flat `Sₙ`-schemes, with cartesian transition squares. If
`g₀ : Y₀ ⟶ X₀` is an `S₀`-morphism with `H¹(Y₀, 𝒢₀) = 0`, `𝒢₀ = ℋom(g₀^* Ω_{X₀/S₀}, 𝒪_{Y₀})`
(`= g₀^* 𝔤_{X₀/S₀}`), then `g₀` extends to a compatible system `gₙ : Yₙ ⟶ Xₙ` over `Sₙ`, i.e. to a
morphism of formal schemes `𝔜 ⟶ 𝔛`.

Differences from SGA: the base is the formal spectrum of a local ring with `𝓘 = 𝔪` (SGA: any
affine `S` with `𝓘ⁿ/𝓘ⁿ⁺¹` locally free; for `𝓘 = 𝔪` they are vector spaces over `A/𝔪`); the
formal schemes are towers, and the `Xₙ` are all assumed smooth. The obstruction group is computed in
`ObstructionGroupFree.lean` (`H¹(Y₀, 𝒢₀) ⊗ gr^{n+1}`); here only its vanishing is used. -/
theorem exists_homSeq_of_flat [∀ n, Smooth (p n)] [∀ n, Flat (q n)] (g₀ : Y 0 ⟶ X 0)
    (hg₀ : g₀ ≫ p 0 = q 0)
    (h1 : ∀ y : CategoryTheory.Sheaf.H.{u}
      ((SheafOfModules.toSheaf (Y 0).ringCatSheaf).obj (pullbackTangentSheafHom (p 0) g₀).obj) 1,
        y = 0) :
    ∃ g : ∀ n, Y n ⟶ X n, g 0 = g₀ ∧ (∀ n, g n ≫ p n = q n) ∧
      ∀ n, iY n ≫ g (n + 1) = g n ≫ iX n := by
  have step (n : ℕ) (g : {g : Y n ⟶ X n //
      g ≫ p n = q n ∧ seqComp iY n ≫ g = g₀ ≫ seqComp iX n}) :
      ∃ g' : {g' : Y (n + 1) ⟶ X (n + 1) // g' ≫ p (n + 1) = q (n + 1) ∧
        seqComp iY (n + 1) ≫ g' = g₀ ≫ seqComp iX (n + 1)}, iY n ≫ g'.1 = g.1 ≫ iX n := by
    obtain ⟨g', hg'₁, hg'₂⟩ := exists_hom_succ_of_flat hX hY n g₀ h1 g.1 g.2.1 g.2.2
    refine ⟨⟨g', hg'₁, ?_⟩, hg'₂⟩
    rw [seqComp_succ, seqComp_succ, Category.assoc, hg'₂, ← Category.assoc, g.2.2,
      Category.assoc]
  choose G hG using step
  let seq : ∀ n, {g : Y n ⟶ X n //
      g ≫ p n = q n ∧ seqComp iY n ≫ g = g₀ ≫ seqComp iX n} := fun n ↦
    Nat.rec ⟨g₀, hg₀, by rw [seqComp_zero, seqComp_zero, Category.id_comp, Category.comp_id]⟩
      (fun n g ↦ G n g) n
  exact ⟨fun n ↦ (seq n).1, rfl, fun n ↦ (seq n).2.1, fun n ↦ hG n (seq n)⟩

/-- III.5.8, existence, for arbitrary (non-affine) formal schemes: let `A` be a noetherian local
ring with maximal ideal `𝔪`, `Sₙ = Spec (A ⧸ 𝔪ⁿ⁺¹)`, and `(Xₙ)`, `(Yₙ)` towers over `(Sₙ)` with
cartesian transition squares (formal schemes over `A`), the `Xₙ` smooth and the `Yₙ` flat over
`Sₙ`. If `H¹(X₀, 𝔤_{X₀/k}) = 0`, every isomorphism `e₀ : Y₀ ≅ X₀` over `S₀ = Spec k` extends to a
compatible system of isomorphisms `Yₙ ≅ Xₙ` over `Sₙ`, i.e. to an isomorphism `𝔜 ≅ 𝔛`.

Differences from SGA: SGA assumes `A` complete (not used here) and `𝔛` flat with smooth closed
fibre `X₀`; here all `Xₙ` are assumed smooth over `Sₙ` (which follows from flatness when the
`Xₙ` are locally of finite type, by the fibre criterion; see `exists_iso_of_proper_of_flat` for
the case of completions of proper schemes). `𝔤_{X₀/k}` is `ℋom(Ω_{X₀/S₀}, 𝒪_{X₀})` and `H¹` is
`CategoryTheory.Sheaf.H` of its underlying abelian sheaf. -/
theorem exists_isoSeq_of_flat [∀ n, Smooth (p n)] [∀ n, Flat (q n)]
    (h1 : ∀ y : CategoryTheory.Sheaf.H.{u}
      ((SheafOfModules.toSheaf (X 0).ringCatSheaf).obj (tangentSheafHom (p 0)).obj) 1, y = 0)
    (e₀ : Y 0 ≅ X 0) (he₀ : e₀.hom ≫ p 0 = q 0) :
    ∃ e : ∀ n, Y n ≅ X n, e 0 = e₀ ∧ (∀ n, (e n).hom ≫ p n = q n) ∧
      ∀ n, iY n ≫ (e (n + 1)).hom = (e n).hom ≫ iX n := by
  have step (n : ℕ) (e : {e : Y n ≅ X n //
      e.hom ≫ p n = q n ∧ seqComp iY n ≫ e.hom = e₀.hom ≫ seqComp iX n}) :
      ∃ e' : {e' : Y (n + 1) ≅ X (n + 1) // e'.hom ≫ p (n + 1) = q (n + 1) ∧
        seqComp iY (n + 1) ≫ e'.hom = e₀.hom ≫ seqComp iX (n + 1)},
        iY n ≫ e'.1.hom = e.1.hom ≫ iX n := by
    obtain ⟨e', he'₁, he'₂⟩ :=
      exists_iso_succ_of_flat hX hY n h1 e₀ e.1 e.2.1 e.2.2
    refine ⟨⟨e', he'₁, ?_⟩, he'₂⟩
    rw [seqComp_succ, seqComp_succ, Category.assoc, he'₂, ← Category.assoc, e.2.2,
      Category.assoc]
  choose E hE using step
  let seq : ∀ n, {e : Y n ≅ X n //
      e.hom ≫ p n = q n ∧ seqComp iY n ≫ e.hom = e₀.hom ≫ seqComp iX n} := fun n ↦
    Nat.rec ⟨e₀, he₀, by rw [seqComp_zero, seqComp_zero, Category.id_comp, Category.comp_id]⟩
      (fun n e ↦ E n e) n
  exact ⟨fun n ↦ (seq n).1, rfl, fun n ↦ (seq n).2.1, fun n ↦ hE n (seq n)⟩

/-- III.5.8, uniqueness, for morphisms: with the notation of `exists_isoSeq_of_flat` (the `Xₙ` need
not be smooth), if `H⁰(X₀, 𝔤_{X₀/k}) = 0`, two compatible systems of morphisms `Yₙ ⟶ Xₙ` over
`Sₙ` which restrict to the same isomorphism `e₀ : Y₀ ≅ X₀` are equal. -/
theorem homSeq_eq_of_flat [∀ n, Flat (q n)]
    (h0 : Subsingleton ((tangentSheafHom (p 0)).obj.val.obj (op ⊤))) (e₀ : Y 0 ≅ X 0)
    (e e' : ∀ n, Y n ⟶ X n) (he : ∀ n, e n ≫ p n = q n) (he' : ∀ n, e' n ≫ p n = q n)
    (hec : ∀ n, iY n ≫ e (n + 1) = e n ≫ iX n) (hec' : ∀ n, iY n ≫ e' (n + 1) = e' n ≫ iX n)
    (h₀ : e 0 = e₀.hom) (h₀' : e' 0 = e₀.hom) : e = e' := by
  funext n
  induction n with
  | zero => rw [h₀, h₀']
  | succ n ih =>
  obtain ⟨hmax, hJfg, hJ𝔪, hJ0⟩ := adicKernels (A := A) n
  have hYc := isPullback_seqComp hY (n + 1)
  have hXc := isPullback_seqComp hX (n + 1)
  rw [seqComp_adicThickeningSucc] at hYc hXc
  have hspec : IsClosedImmersion (Spec.map (CommRingCat.ofHom
      (Ideal.Quotient.factorPow (maximalIdeal A) (by omega : 0 + 1 ≤ n + 1 + 1)))) :=
    IsClosedImmersion.spec_of_surjective _
      (Ideal.Quotient.factor_surjective (Ideal.pow_le_pow_right (by omega)))
  have : IsClosedImmersion (seqComp iY (n + 1)) := MorphismProperty.of_isPullback hYc.flip hspec
  have := (isFirstOrderThickening_adicThickeningSucc A (maximalIdeal A) n).1
  have : IsClosedImmersion (iY n) := MorphismProperty.of_isPullback (hY n).flip inferInstance
  have hv₀ : (e₀.inv ≫ seqComp iY (n + 1)).ker = idealSheafOfBase (q (n + 1))
      (RingHom.ker (Ideal.Quotient.factorPow (maximalIdeal A) (by omega : 0 + 1 ≤ n + 1 + 1))) := by
    rw [Scheme.Hom.ker_comp_of_isIso]
    exact ker_eq_idealSheafOfBase_of_isPullback (q (n + 1))
      (Ideal.Quotient.factor_surjective (Ideal.pow_le_pow_right (by omega))) hYc
  have hi : (iY n).ker = idealSheafOfBase (q (n + 1))
      (RingHom.ker (Ideal.Quotient.factorPow (maximalIdeal A) (Nat.le_succ (n + 1)))) :=
    ker_eq_idealSheafOfBase_of_isPullback (q (n + 1))
      (Ideal.Quotient.factor_surjective (Ideal.pow_le_pow_right (by omega))) (hY n)
  have hΩ := Scheme.Hom.isIso_relativeDifferentialsMap_of_isPullback _ _ _ _ hXc
  have h0' : Subsingleton
      ((pullbackTangentSheafHom (p (n + 1)) (seqComp iX (n + 1))).obj.val.obj (op ⊤)) :=
    @Equiv.subsingleton _ _ ((SheafOfModules.evaluation _ (op ⊤)).mapIso
      (AlgebraicGeometry.SheafHom.objIsoOfIsoLeft (asIso (Scheme.Hom.relativeDifferentialsMap
        _ _ _ _ hXc.w)).symm (tangentSheafHom (p 0))
        (pullbackTangentSheafHom (p (n + 1)) (seqComp iX (n + 1))))).toLinearEquiv.toEquiv.symm
      h0
  have hcomp := seqComp_comp_eq e hec n
  refine eq_of_extension_of_flat (q (n + 1)) (e₀.inv ≫ seqComp iY (n + 1)) hv₀
    (p (n + 1)) (q (n + 1)) (seqComp iX (n + 1)) hmax h0' hJfg hJ𝔪 hJ0 (iY n) hi
    (e₀.inv ≫ seqComp iY n) (by rw [Category.assoc]; rfl) (he (n + 1)) (he' (n + 1)) ?_ ?_
  · rw [hec, Category.assoc, ← Category.assoc (seqComp iY n), hcomp, h₀, Category.assoc,
      Iso.inv_hom_id_assoc]
    rfl
  · rw [hec, hec', ih]

/-- III.5.8, uniqueness, for arbitrary (non-affine) formal schemes: with the notation of
`exists_isoSeq_of_flat` (the `Xₙ` need not be smooth), if `H⁰(X₀, 𝔤_{X₀/k}) = 0`, two compatible
systems of isomorphisms `Yₙ ≅ Xₙ` over `Sₙ` which agree on `Y₀` are equal.

`H⁰(X₀, 𝔤_{X₀/k})` is the group of global sections of `ℋom(Ω_{X₀/S₀}, 𝒪_{X₀})`. -/
theorem isoSeq_eq_of_flat [∀ n, Flat (q n)]
    (h0 : Subsingleton ((tangentSheafHom (p 0)).obj.val.obj (op ⊤)))
    (e e' : ∀ n, Y n ≅ X n) (he : ∀ n, (e n).hom ≫ p n = q n)
    (he' : ∀ n, (e' n).hom ≫ p n = q n)
    (hec : ∀ n, iY n ≫ (e (n + 1)).hom = (e n).hom ≫ iX n)
    (hec' : ∀ n, iY n ≫ (e' (n + 1)).hom = (e' n).hom ≫ iX n) (h₀ : e 0 = e' 0) :
    e = e' := by
  have := homSeq_eq_of_flat hX hY h0 (e 0) (fun n ↦ (e n).hom) (fun n ↦ (e' n).hom) he he' hec
    hec' rfl (by rw [h₀])
  funext n
  exact Iso.ext (congrFun this n)

end Tower

end SGA.SGA1.ExposeIII
