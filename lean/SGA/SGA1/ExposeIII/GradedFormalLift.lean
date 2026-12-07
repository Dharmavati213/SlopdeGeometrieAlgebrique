/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeIII.GradedConormal
import SGA.SGA1.ExposeIII.LiftTorsor

/-!
# Formal smooth lifts for an ideal with locally free graded pieces (III.6.9, III.6.10)

Let `A` be a ring, `I` an ideal, `Sₙ = Spec (A/Iⁿ⁺¹)`, and let `Xₙ` be a scheme over `Sₙ` with
`X₀ = Xₙ ×_{Sₙ} S₀`. The group `𝒢ₙ = ℋom(Ω_{Xₙ/Sₙ}, fₙ^*𝒞_{Sₙ/Sₙ₊₁})` is SGA's group of III.6.3.

* `liftBandModuleIsoGraded`: `𝒢ₙ` is the direct image of `ℋom(Ω_{X₀/S₀}, f₀^*(grⁿ⁺¹)^~)` from `X₀`,
  for every ideal `I` (SGA's `ℋom(Ω, gr)` of III.5.3).
* `subsingleton_H_liftBandModule_of_projective`: if `grⁿ⁺¹ = Iⁿ⁺¹/Iⁿ⁺²` is a finitely generated
  projective module over `A/I` (that is, locally free of finite rank) and `Hⁱ(X₀, 𝔤) = 0`, then
  `Hⁱ(Xₙ, 𝒢ₙ) = 0`.
* `exists_smooth_tower_of_projective`, `exists_isoTower_of_projective`: III.6.10, existence and
  uniqueness, for such an ideal.
-/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Stacks.Thickenings

namespace SGA.SGA1.ExposeIII

section BaseChange

variable {X₀ Xn S₀ S S' : Scheme.{u}} {f₀ : X₀ ⟶ S₀} {fn : Xn ⟶ S} {j : X₀ ⟶ Xn} {w : S₀ ⟶ S}
  (t : S ⟶ S') [IsClosedImmersion t] (G : S₀.Modules) [G.IsQuasicoherent]

/-- `fₙ^* w_* G ≅ j_* f₀^* G` for a cartesian square with `w` affine and `G` quasi-coherent
(Stacks, Tag 02KG). -/
noncomputable def pullbackPushforwardIsoOfIsPullback (hj : IsPullback j f₀ fn w) [IsAffineHom w] :
    (Scheme.Modules.pullback fn).obj ((Scheme.Modules.pushforward w).obj G) ≅
      (Scheme.Modules.pushforward j).obj ((Scheme.Modules.pullback f₀).obj G) :=
  haveI : IsIso ((Stacks.AlgebraicGeometry.AffinePushforward.baseChangeNatTrans hj.flip.w).app G) :=
    Stacks.AlgebraicGeometry.AffineBaseChangeIso.isIso_baseChangeNatTrans_of_isAffineHom hj.flip G
  asIso ((Stacks.AlgebraicGeometry.AffinePushforward.baseChangeNatTrans hj.flip.w).app G)

/-- `fₙ^*𝒞_{S/S'} ≅ j_* f₀^* G` when `𝒞_{S/S'} ≅ w_* G`. -/
noncomputable def pullbackConormalModuleIsoGraded (hj : IsPullback j f₀ fn w) [IsAffineHom w]
    (e : Stacks.Conormal.conormalSheaf t ≅ (Scheme.Modules.pushforward w).obj G) :
    pullbackConormalModule fn t ≅
      (Scheme.Modules.pushforward j).obj ((Scheme.Modules.pullback f₀).obj G) :=
  (Scheme.Modules.modulePullbackIso fn).app _ ≪≫ (Scheme.Modules.pullback fn).mapIso e ≪≫
    pullbackPushforwardIsoOfIsPullback G hj

/-- III.6.9, the group `𝒢` as a direct image: for a cartesian square `X₀ ⟶ Xₙ`, `X₀ ⟶ S₀`,
`Xₙ ⟶ S`, `w : S₀ ⟶ S` with `w` affine, and `𝒞_{S/S'} ≅ w_* G`, the module
`𝒢 = ℋom(Ω_{Xₙ/S}, fₙ^*𝒞_{S/S'})` is `j_* ℋom(Ω_{X₀/S₀}, f₀^* G)`. -/
noncomputable def liftBandModuleIsoGraded (hj : IsPullback j f₀ fn w) [IsAffineHom w]
    (e : Stacks.Conormal.conormalSheaf t ≅ (Scheme.Modules.pushforward w).obj G) :
    liftBandModule fn t ≅ (Scheme.Modules.pushforward j).obj
      (Stacks.AlgebraicGeometry.InternalHomModules.sheafHomModules
        (Scheme.Hom.relativeDifferentials f₀) ((Scheme.Modules.pullback f₀).obj G)) :=
  AlgebraicGeometry.SheafHom.objIsoOfIsoRight (pullbackConormalModuleIsoGraded t G hj e)
      (Stacks.SheafOfModules.canonicalSheafHom _ _)
      (Stacks.SheafOfModules.canonicalSheafHom _ _) ≪≫
    AlgebraicGeometry.SheafHom.objIsoPushforward j (Scheme.Hom.relativeDifferentials fn)
      ((Scheme.Modules.pullback f₀).obj G) (Stacks.SheafOfModules.canonicalSheafHom _ _)
      (Stacks.SheafOfModules.canonicalSheafHom _ _) ≪≫
    (Scheme.Modules.pushforward j).mapIso
      (AlgebraicGeometry.SheafHom.objIsoOfIsoLeft
        (pullbackRelativeDifferentialsIsoOfIsPullback hj)
        (Stacks.SheafOfModules.canonicalSheafHom _ _)
        (Stacks.SheafOfModules.canonicalSheafHom _ _))

/-- III.6.9: `Hⁱ(Xₙ, 𝒢) ≅ Hⁱ(X₀, ℋom(Ω_{X₀/S₀}, f₀^* G))`, for `j` a closed immersion. -/
noncomputable def sheafHAddEquivGraded (hj : IsPullback j f₀ fn w) [IsAffineHom w]
    [IsClosedImmersion j]
    (e : Stacks.Conormal.conormalSheaf t ≅ (Scheme.Modules.pushforward w).obj G) (n : ℕ) :
    (liftBandModule fn t).H n ≃+
      (Stacks.AlgebraicGeometry.InternalHomModules.sheafHomModules
        (Scheme.Hom.relativeDifferentials f₀) ((Scheme.Modules.pullback f₀).obj G)).H n :=
  (Scheme.Modules.H.addEquivSheafH _ n).trans <|
  (Stacks.Thickenings.cohomologyEquivOfIso
    ((SheafOfModules.toSheaf Xn.ringCatSheaf).mapIso (liftBandModuleIsoGraded t G hj e)) n).trans <|
  (Stacks.Cohomology.ClosedImmersion.sheafHAddEquivPushforward j _ n).symm.trans <|
  (Scheme.Modules.H.addEquivSheafH _ n).symm

end BaseChange

section Vanishing

variable {R : CommRingCat.{u}} {X₀ : Scheme.{u}} (q : X₀ ⟶ Spec R) (M : X₀.Modules) (n : ℕ)

/-- The functor `P ↦ ℋom(M, q^* P^~)` from `R`-modules to modules on `X₀`. -/
noncomputable def homPullbackTildeFunctor :
    ModuleCat.{u} R ⥤ SheafOfModules.{u} (structureSheafRing X₀.toSheafedSpace) :=
  tilde.functor R ⋙ Scheme.Modules.pullback q ⋙ Stacks.SheafOfModules.ihomFunctor X₀.sheaf M

attribute [local instance] preservesBinaryBiproducts_of_preservesBinaryCoproducts in
/-- The inverse image of modules is additive (a left adjoint). -/
lemma additive_modules_pullback {X Y : Scheme.{u}} (f : X ⟶ Y) :
    (Scheme.Modules.pullback f).Additive :=
  haveI : (Scheme.Modules.pullback f).IsLeftAdjoint :=
    ⟨_, ⟨Scheme.Modules.pullbackPushforwardAdjunction f⟩⟩
  Functor.additive_of_preservesBinaryBiproducts _

instance additive_homPullbackTildeFunctor : (homPullbackTildeFunctor q M).Additive where
  map_add {P Q f g} := by
    have h₁ := additive_modules_pullback q
    have h₂ : (Stacks.SheafOfModules.ihomFunctor X₀.sheaf M).Additive :=
      AlgebraicGeometry.SheafHom.additive_ihomFunctor M
    have e : (Scheme.Modules.pullback q).map (tilde.map (f + g)) =
        (Scheme.Modules.pullback q).map (tilde.map f) +
          (Scheme.Modules.pullback q).map (tilde.map g) := by
      rw [tilde.map_add, Functor.map_add]
    exact (congrArg (Stacks.SheafOfModules.ihomFunctor X₀.sheaf M).map e).trans
      ((Stacks.SheafOfModules.ihomFunctor X₀.sheaf M).map_add)

/-- The functor `P ↦ Hⁿ(X₀, ℋom(M, q^* P^~))`. -/
noncomputable def sheafHHomPullbackTilde : ModuleCat.{u} R ⥤ AddCommGrpCat.{u} :=
  homPullbackTildeFunctor q M ⋙
    SheafOfModules.toSheaf (structureSheafRing X₀.toSheafedSpace) ⋙
    CategoryTheory.Sheaf.functorH.{u} (Opens.grothendieckTopology X₀) n

instance : (sheafHHomPullbackTilde q M n).Additive := by
  unfold sheafHHomPullbackTilde
  infer_instance

/-- `ℋom(M, q^* R^~) = ℋom(M, 𝒪)`. -/
noncomputable def homPullbackTildeSelfIso :
    (homPullbackTildeFunctor q M).obj (ModuleCat.of R R) ≅
      Stacks.AlgebraicGeometry.InternalHomModules.sheafHomModules M
        (SheafOfModules.unit X₀.ringCatSheaf) :=
  (Stacks.SheafOfModules.ihomFunctor X₀.sheaf M).mapIso
    ((Scheme.Modules.pullback q).mapIso tildeSelf ≪≫
      Stacks.AlgebraicGeometry.AffineBaseChange.pullbackUnitIso q)

/-- III.6.9, vanishing form: if `Hⁿ(X₀, ℋom(M, 𝒪)) = 0`, then `Hⁿ(X₀, ℋom(M, q^* P^~)) = 0` for
every finitely generated projective module `P`. -/
theorem subsingleton_H_hom_pullback_tilde (P : ModuleCat.{u} R) [Module.Finite R P]
    [Module.Projective R P]
    (h : Subsingleton ((Stacks.AlgebraicGeometry.InternalHomModules.sheafHomModules M
      (SheafOfModules.unit X₀.ringCatSheaf)).H n)) :
    Subsingleton ((Stacks.AlgebraicGeometry.InternalHomModules.sheafHomModules M
      ((Scheme.Modules.pullback q).obj (tilde P))).H n) := by
  have h₀ : Subsingleton ((sheafHHomPullbackTilde q M n).obj (ModuleCat.of R R)) :=
    ((Stacks.Thickenings.cohomologyEquivOfIso
      ((SheafOfModules.toSheaf (structureSheafRing X₀.toSheafedSpace)).mapIso
        (homPullbackTildeSelfIso q M)) n).trans
      (Scheme.Modules.H.addEquivSheafH _ n).symm).toEquiv.subsingleton
  have hP := ModuleCat.isZero_obj_of_projective (sheafHHomPullbackTilde q M n)
    (AddCommGrpCat.isZero_of_subsingleton _) P
  have h₁ : Subsingleton ((sheafHHomPullbackTilde q M n).obj P) :=
    AddCommGrpCat.subsingleton_of_isZero hP
  exact @Equiv.subsingleton _ _ (Scheme.Modules.H.addEquivSheafH _ n).toEquiv h₁

end Vanishing

section Adic

variable (A : Type u) [CommRing A] (I : Ideal A)

/-- The closed immersion `S₀ ⟶ Sₙ` is a closed immersion. -/
instance isClosedImmersion_adicThickeningZeroTo (n : ℕ) :
    IsClosedImmersion (adicThickeningZeroTo A I n) :=
  IsClosedImmersion.spec_of_surjective _
    (Ideal.Quotient.factor_surjective (Ideal.pow_le_pow_right (by omega)))

/-- III.6.9, III.6.10: let `I` be an ideal of a ring `A`, `fₙ : Xₙ ⟶ Sₙ = Spec (A/Iⁿ⁺¹)` and
`X₀ = Xₙ ×_{Sₙ} S₀`. If `grⁿ⁺¹ = Iⁿ⁺¹/Iⁿ⁺²` is a finitely generated projective `A/I`-module and
`Hⁱ(X₀, 𝔤) = 0` for `𝔤 = ℋom(Ω_{X₀/S₀}, 𝒪)`, then `Hⁱ(Xₙ, 𝒢ₙ) = 0`.

Differences from SGA: only the vanishing is stated, not the isomorphism
`Hⁱ(X₀, 𝒢ₙ) = Hⁱ(X₀, 𝔤) ⊗ grⁿ⁺¹`. -/
theorem subsingleton_H_liftBandModule_of_projective (n : ℕ)
    [Module.Finite (A ⧸ I ^ (0 + 1)) (AdicGraded A I n)]
    [Module.Projective (A ⧸ I ^ (0 + 1)) (AdicGraded A I n)]
    {X₀ Xn : Scheme.{u}} (f₀ : X₀ ⟶ adicThickening A I 0) (fn : Xn ⟶ adicThickening A I n)
    (j : X₀ ⟶ Xn) (hj : IsPullback j f₀ fn (adicThickeningZeroTo A I n)) (i : ℕ)
    (h : Subsingleton ((Stacks.AlgebraicGeometry.InternalHomModules.sheafHomModules
      (Scheme.Hom.relativeDifferentials f₀) (SheafOfModules.unit X₀.ringCatSheaf)).H i)) :
    Subsingleton ((liftBandModule fn (adicThickeningSucc A I n)).H i) := by
  obtain ⟨e⟩ := nonempty_conormalSheafIso_adicGraded A I n
  have : IsClosedImmersion j := MorphismProperty.of_isPullback hj.flip inferInstance
  have := subsingleton_H_hom_pullback_tilde (R := CommRingCat.of (A ⧸ I ^ (0 + 1))) f₀
    (Scheme.Hom.relativeDifferentials f₀) i (ModuleCat.of _ (AdicGraded A I n)) h
  exact (sheafHAddEquivGraded (adicThickeningSucc A I n) (adicGradedSheaf A I n) hj e
    i).toEquiv.subsingleton

variable [∀ n, Module.Finite (A ⧸ I ^ (0 + 1)) (AdicGraded A I n)]
  [∀ n, Module.Projective (A ⧸ I ^ (0 + 1)) (AdicGraded A I n)]
  {X₀ : Scheme.{u}} (f₀ : X₀ ⟶ adicThickening A I 0)

/-- One step of III.6.10: a smooth `Sₙ`-scheme `Xₙ` reducing to `X₀`, with affine diagonal, lifts to
a smooth `Sₙ₊₁`-scheme with affine diagonal, when `H²(X₀, 𝔤) = 0`. -/
lemma exists_smooth_lift_of_projective
    (h : Subsingleton ((Stacks.AlgebraicGeometry.InternalHomModules.sheafHomModules
      (Scheme.Hom.relativeDifferentials f₀) (SheafOfModules.unit X₀.ringCatSheaf)).H 2))
    (n : ℕ) {X : Scheme.{u}} (q : X ⟶ adicThickening A I n) [Smooth q]
    [IsAffineHom (pullback.diagonal (terminal.from X))] (j : X₀ ⟶ X)
    (hj : IsPullback j f₀ q (adicThickeningZeroTo A I n)) :
    ∃ (Y : Scheme.{u}) (g : Y ⟶ adicThickening A I (n + 1)) (k : X ⟶ Y), Smooth g ∧
      IsPullback k q g (adicThickeningSucc A I n) ∧
      IsAffineHom (pullback.diagonal (terminal.from Y)) ∧
      IsPullback (j ≫ k) f₀ g (adicThickeningZeroTo A I (n + 1)) := by
  have hth := isFirstOrderThickening_adicThickeningSucc A I n
  have := hth.1
  have := subsingleton_H_liftBandModule_of_projective A I n f₀ q j hj 2 h
  obtain ⟨Y, g, hg, k, hk⟩ :=
    (liftObstruction_eq_zero_iff hth.2 q).mp (Subsingleton.elim _ _)
  have hsurj : Surjective (adicThickeningSucc A I n) :=
    ⟨(IsFirstOrderThickening.isThickening hth).2⟩
  have : IsClosedImmersion k := MorphismProperty.of_isPullback hk.flip inferInstance
  have hks : Surjective k := MorphismProperty.of_isPullback hk.flip hsurj
  refine ⟨Y, g, k, hg, hk, isAffineHom_diagonal_of_isThickening k hks.surj, ?_⟩
  rw [← adicThickeningZeroTo_comp_succ]
  exact hj.paste_horiz hk

/-- III.6.10, existence: let `A` be a ring, `I` an ideal, `Sₙ = Spec (A/Iⁿ⁺¹)`, and assume that the
`Iⁿ⁺¹/Iⁿ⁺²` are finitely generated projective (= locally free of finite rank) over `A/I`. Let `Xₘ`
be a smooth `Sₘ`-scheme with affine diagonal (e.g. separated) and `X₀ = Xₘ ×_{Sₘ} S₀`. If
`H²(X₀, 𝔤) = 0`, `𝔤 = ℋom(Ω_{X₀/S₀}, 𝒪)`, then `Xₘ` extends to a system of smooth schemes `Xₘ₊ₖ`
over the `Sₘ₊ₖ` with cartesian transition squares: a smooth formal scheme reducing to `Xₘ`.

Differences from SGA: the formal scheme is given as the system of its truncations from `Xₘ` on;
`S = Spec A` with `A` any ring (SGA: noetherian); `S₀` is written `Spec (A ⧸ I ^ (0 + 1))`. -/
theorem exists_smooth_tower_of_projective
    (h : Subsingleton ((Stacks.AlgebraicGeometry.InternalHomModules.sheafHomModules
      (Scheme.Hom.relativeDifferentials f₀) (SheafOfModules.unit X₀.ringCatSheaf)).H 2))
    (m : ℕ) {Xm : Scheme.{u}} (qm : Xm ⟶ adicThickening A I m) [Smooth qm]
    [IsAffineHom (pullback.diagonal (terminal.from Xm))] (j : X₀ ⟶ Xm)
    (hj : IsPullback j f₀ qm (adicThickeningZeroTo A I m)) :
    ∃ (X : ℕ → Scheme.{u}) (q : ∀ k, X k ⟶ adicThickening A I (m + k))
      (i : ∀ k, X k ⟶ X (k + 1)) (e : X 0 = Xm), (∀ k, Smooth (q k)) ∧ q 0 = eqToHom e ≫ qm ∧
        ∀ k, IsPullback (i k) (q k) (q (k + 1)) (adicThickeningSucc A I (m + k)) := by
  have step (k : ℕ) (X : Scheme.{u}) (q : X ⟶ adicThickening A I (m + k)) (_ : Smooth q)
      (_ : IsAffineHom (pullback.diagonal (terminal.from X))) (j : X₀ ⟶ X)
      (hj : IsPullback j f₀ q (adicThickeningZeroTo A I (m + k))) :=
    exists_smooth_lift_of_projective A I f₀ h (m + k) q j hj
  choose Y g k hg hk hdY hj' using step
  let seq : ∀ k, Σ X : Scheme.{u}, Σ' (q : X ⟶ adicThickening A I (m + k)) (_ : Smooth q)
      (_ : IsAffineHom (pullback.diagonal (terminal.from X)))
      (j : X₀ ⟶ X), IsPullback j f₀ q (adicThickeningZeroTo A I (m + k)) := fun k ↦
    Nat.rec ⟨Xm, qm, inferInstance, inferInstance, j, hj⟩
      (fun k d ↦ ⟨Y k d.1 d.2.1 d.2.2.1 d.2.2.2.1 d.2.2.2.2.1 d.2.2.2.2.2,
        g k _ _ _ _ _ _, hg k _ _ _ _ _ _, hdY k _ _ _ _ _ _, _, hj' k _ _ _ _ _ _⟩) k
  exact ⟨fun n ↦ (seq n).1, fun n ↦ (seq n).2.1,
    fun n ↦ k n _ _ (seq n).2.2.1 (seq n).2.2.2.1 (seq n).2.2.2.2.1 (seq n).2.2.2.2.2, rfl,
    fun n ↦ (seq n).2.2.1, (Category.id_comp _).symm, fun n ↦ hk n _ _ _ _ _ _⟩

/-- One step of the uniqueness in III.6.10: an isomorphism `Xₙ ≅ X'ₙ` over `Sₙ` extends to smooth
lifts `Xₙ₊₁`, `X'ₙ₊₁`, when `H¹(X₀, 𝔤) = 0`. -/
lemma exists_iso_lift_of_projective
    (h : Subsingleton ((Stacks.AlgebraicGeometry.InternalHomModules.sheafHomModules
      (Scheme.Hom.relativeDifferentials f₀) (SheafOfModules.unit X₀.ringCatSheaf)).H 1))
    (n : ℕ) {X X' Y Y' : Scheme.{u}} {q : X ⟶ adicThickening A I n}
    {q' : X' ⟶ adicThickening A I n} {g : Y ⟶ adicThickening A I (n + 1)} [Smooth g]
    {g' : Y' ⟶ adicThickening A I (n + 1)} [Smooth g'] {k : X ⟶ Y} {k' : X' ⟶ Y'}
    (hk : IsPullback k q g (adicThickeningSucc A I n))
    (hk' : IsPullback k' q' g' (adicThickeningSucc A I n)) (j : X₀ ⟶ X)
    (hj : IsPullback j f₀ q (adicThickeningZeroTo A I n)) (e : X ≅ X') (he : e.hom ≫ q' = q) :
    ∃ e' : Y ≅ Y', e'.hom ≫ g' = g ∧ k ≫ e'.hom = e.hom ≫ k' := by
  have hth := isFirstOrderThickening_adicThickeningSucc A I n
  have := hth.1
  have := subsingleton_H_liftBandModule_of_projective A I n f₀ q j hj 1 h
  have hk'' : IsPullback (e.hom ≫ k') q g' (adicThickeningSucc A I n) :=
    hk'.of_iso e.symm (Iso.refl _) (Iso.refl _) (Iso.refl _) (by simp) (by simp [← he]) (by simp)
      (by simp)
  let a : SmoothLift q (adicThickeningSucc A I n) :=
    ⟨{ X' := Y, f' := g, i := k, isPullback := hk }, inferInstance⟩
  let b : SmoothLift q (adicThickeningSucc A I n) :=
    ⟨{ X' := Y', f' := g', i := e.hom ≫ k', isPullback := hk'' }, inferInstance⟩
  obtain ⟨φ⟩ := nonempty_iso_of_subsingleton_H hth.2 inferInstance a b
  exact ⟨φ.e, φ.comm_f', φ.comm_i⟩

/-- III.6.10, uniqueness: under the hypotheses on `I` of `exists_smooth_tower_of_projective`, let
`(Xₘ₊ₖ)` and `(X'ₘ₊ₖ)` be two systems of smooth schemes over the `Sₘ₊ₖ` with cartesian transition
squares, and `X₀ = Xₘ ×_{Sₘ} S₀`. If `H¹(X₀, 𝔤) = 0`, every isomorphism `Xₘ ≅ X'ₘ` over `Sₘ` extends
to a compatible system of isomorphisms. -/
theorem exists_isoTower_of_projective
    (h : Subsingleton ((Stacks.AlgebraicGeometry.InternalHomModules.sheafHomModules
      (Scheme.Hom.relativeDifferentials f₀) (SheafOfModules.unit X₀.ringCatSheaf)).H 1))
    (m : ℕ) {X X' : ℕ → Scheme.{u}} {q : ∀ k, X k ⟶ adicThickening A I (m + k)}
    {q' : ∀ k, X' k ⟶ adicThickening A I (m + k)} [∀ k, Smooth (q k)] [∀ k, Smooth (q' k)]
    {i : ∀ k, X k ⟶ X (k + 1)} {i' : ∀ k, X' k ⟶ X' (k + 1)}
    (hi : ∀ k, IsPullback (i k) (q k) (q (k + 1)) (adicThickeningSucc A I (m + k)))
    (hi' : ∀ k, IsPullback (i' k) (q' k) (q' (k + 1)) (adicThickeningSucc A I (m + k)))
    (j : X₀ ⟶ X 0) (hj : IsPullback j f₀ (q 0) (adicThickeningZeroTo A I m))
    (e₀ : X 0 ≅ X' 0) (he₀ : e₀.hom ≫ q' 0 = q 0) :
    ∃ e : ∀ k, X k ≅ X' k, e 0 = e₀ ∧ (∀ k, (e k).hom ≫ q' k = q k) ∧
      ∀ k, i k ≫ (e (k + 1)).hom = (e k).hom ≫ i' k := by
  have hjk : ∀ k, ∃ jk : X₀ ⟶ X k, IsPullback jk f₀ (q k) (adicThickeningZeroTo A I (m + k)) := by
    intro k
    induction k with
    | zero => exact ⟨j, hj⟩
    | succ k ih =>
      obtain ⟨jk, hjk⟩ := ih
      refine ⟨jk ≫ i k, ?_⟩
      have := hjk.paste_horiz (hi k)
      rwa [adicThickeningZeroTo_comp_succ] at this
  choose jk hjk using hjk
  have step (k : ℕ) (e : {e : X k ≅ X' k // e.hom ≫ q' k = q k}) :
      ∃ e' : {e : X (k + 1) ≅ X' (k + 1) // e.hom ≫ q' (k + 1) = q (k + 1)},
        i k ≫ e'.1.hom = e.1.hom ≫ i' k := by
    obtain ⟨e', h₁, h₂⟩ := exists_iso_lift_of_projective A I f₀ h (m + k) (hi k) (hi' k) (jk k)
      (hjk k) e.1 e.2
    exact ⟨⟨e', h₁⟩, h₂⟩
  choose G hG using step
  let seq : ∀ k, {e : X k ≅ X' k // e.hom ≫ q' k = q k} := fun k ↦
    Nat.rec ⟨e₀, he₀⟩ (fun k e ↦ G k e) k
  exact ⟨fun k ↦ (seq k).1, rfl, fun k ↦ (seq k).2, fun k ↦ hG k (seq k)⟩

end Adic

end SGA.SGA1.ExposeIII
