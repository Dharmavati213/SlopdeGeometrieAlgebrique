/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.QuasiCoherent.AdditiveProjectiveTensor
import SGA.SGA1.ExposeIII.ObstructionGroupReduction

/-!
# The groups that contain the obstructions are tensor products (III.5.6, III.6.9)

Let `A` be a ring and `I` an ideal such that `grⁿ⁺¹ = Iⁿ⁺¹/Iⁿ⁺²` is a finitely generated projective
module over `A/I` (that is, locally free of finite rank).

* `homCohomologyTensorEquiv`: `Hⁱ(X₀, ℋom(M, 𝒪)) ⊗ P ≅ Hⁱ(X₀, ℋom(M, q^* P^~))` for `q : X₀ ⟶ Spec R`
  and a finitely generated projective `R`-module `P`.
* `liftBandCohomologyTensorEquiv`, `gradedLiftObstruction_eq_zero_iff`, `gradedLiftClassesAddTorsor`:
  III.6.9.
* `extensionCohomologyTensorEquiv`, `gradedExtensionObstruction_eq_zero_iff`: III.5.6.
-/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace TensorProduct
open Stacks.Thickenings Stacks.Cohomology.SheafTorsor
open Stacks.AlgebraicGeometry.InternalHomModules (sheafHomModules)

namespace SGA.SGA1.ExposeIII

attribute [local implicit_reducible]
  TopCat.Sheaf
  structureSheafRing
  SheafOfModules.toSheaf

attribute [local instance] Stacks.Thickenings.hasExtAbelianSheaf

section Tensor

variable {R : CommRingCat.{u}} {X₀ : Scheme.{u}} (q : X₀ ⟶ Spec R) (M : X₀.Modules) (n : ℕ)

/-- `Hⁿ(X₀, ℋom(M, 𝒪))` is the value at `R` of the functor `P ↦ Hⁿ(X₀, ℋom(M, q^* P^~))`. -/
noncomputable def homUnitCohomologyEquiv :
    (sheafHomModules M (SheafOfModules.unit X₀.ringCatSheaf)).H n ≃+
      (sheafHHomPullbackTilde q M n).obj (ModuleCat.of R R) :=
  (Scheme.Modules.H.addEquivSheafH _ n).trans
    (Stacks.Thickenings.cohomologyEquivOfIso
      ((SheafOfModules.toSheaf (structureSheafRing X₀.toSheafedSpace)).mapIso
        (homPullbackTildeSelfIso q M)) n).symm

/-- `Hⁿ(X₀, ℋom(M, 𝒪))` is a module over `R`, for a scheme `X₀` over `Spec R`: `r` acts through the
multiplication by `r` on `q^* R^~ = 𝒪`. -/
@[implicit_reducible]
noncomputable def homUnitCohomologyModule :
    Module R ((sheafHomModules M (SheafOfModules.unit X₀.ringCatSheaf)).H n) :=
  letI := ModuleCat.selfModule (sheafHHomPullbackTilde q M n)
  (homUnitCohomologyEquiv q M n).module R

/-- `homUnitCohomologyEquiv` is linear. -/
noncomputable def homUnitCohomologyLinearEquiv :
    letI := homUnitCohomologyModule q M n
    letI := ModuleCat.selfModule (sheafHHomPullbackTilde q M n)
    (sheafHomModules M (SheafOfModules.unit X₀.ringCatSheaf)).H n ≃ₗ[R]
      (sheafHHomPullbackTilde q M n).obj (ModuleCat.of R R) :=
  letI := homUnitCohomologyModule q M n
  letI := ModuleCat.selfModule (sheafHHomPullbackTilde q M n)
  { homUnitCohomologyEquiv q M n with
    map_smul' := fun _ _ ↦ (homUnitCohomologyEquiv q M n).apply_symm_apply _ }

/-- III.6.9, the identity of cohomology groups: `Hⁿ(X₀, ℋom(M, q^* P^~)) ≅ Hⁿ(X₀, ℋom(M, 𝒪)) ⊗ P` for
`q : X₀ ⟶ Spec R` and a finitely generated projective `R`-module `P`. -/
noncomputable def homCohomologyTensorEquiv (P : ModuleCat.{u} R) [Module.Finite R P]
    [Module.Projective R P] :
    letI := homUnitCohomologyModule q M n
    (sheafHomModules M ((Scheme.Modules.pullback q).obj (tilde P))).H n ≃+
      (sheafHomModules M (SheafOfModules.unit X₀.ringCatSheaf)).H n ⊗[R] P :=
  letI := homUnitCohomologyModule q M n
  letI := ModuleCat.selfModule (sheafHHomPullbackTilde q M n)
  ((Scheme.Modules.H.addEquivSheafH _ n).trans
    (ModuleCat.tensorSelfEquiv (sheafHHomPullbackTilde q M n) P).symm).trans
      (TensorProduct.congr (homUnitCohomologyLinearEquiv q M n)
        (LinearEquiv.refl R P)).symm.toAddEquiv

end Tensor

/-- A principal homogeneous space under `G` is one under any group isomorphic to `G`. -/
@[implicit_reducible]
def addTorsorOfAddEquiv {G G' T : Type*} [AddGroup G] [AddGroup G'] (e : G ≃+ G')
    (h : AddTorsor G T) : AddTorsor G' T :=
  { vadd := fun g x ↦ e.symm g +ᵥ x
    vsub := fun x y ↦ e (x -ᵥ y)
    nonempty := h.nonempty
    zero_vadd := fun x ↦ by
      change e.symm 0 +ᵥ x = x
      rw [map_zero, zero_vadd]
    add_vadd := fun g g' x ↦ by
      change e.symm (g + g') +ᵥ x = e.symm g +ᵥ (e.symm g' +ᵥ x)
      rw [map_add, add_vadd]
    vsub_vadd' := fun x y ↦ by
      change e.symm (e (x -ᵥ y)) +ᵥ y = x
      rw [AddEquiv.symm_apply_apply, vsub_vadd]
    vadd_vsub' := fun g x ↦ by
      change e ((e.symm g +ᵥ x) -ᵥ x) = g
      rw [vadd_vsub, AddEquiv.apply_symm_apply] }

variable (A : Type u) [CommRing A] (I : Ideal A) (n : ℕ)
  [Module.Finite (A ⧸ I ^ (0 + 1)) (AdicGraded A I n)]
  [Module.Projective (A ⧸ I ^ (0 + 1)) (AdicGraded A I n)]

/-! ### III.6.9 -/

section Lift

variable {X₀ Xn : Scheme.{u}} (f₀ : X₀ ⟶ adicThickening A I 0) (fn : Xn ⟶ adicThickening A I n)
  (j : X₀ ⟶ Xn) (hj : IsPullback j f₀ fn (adicThickeningZeroTo A I n))

/-- III.6.9: let `I` be an ideal of a ring `A` such that `grⁿ⁺¹ = Iⁿ⁺¹/Iⁿ⁺²` is a finitely generated
projective `A/I`-module (= locally free of finite rank), `Xₙ` a scheme over `Sₙ = Spec (A/Iⁿ⁺¹)` and
`X₀` its reduction over `S₀`. Then `Hⁱ(Xₙ, 𝒢) ≅ Hⁱ(X₀, 𝔤) ⊗ grⁿ⁺¹` for every `i`, where
`𝒢 = ℋom(Ω_{Xₙ/Sₙ}, fₙ^*𝒞)` is the group of III.6.3 and `𝔤 = ℋom(Ω_{X₀/S₀}, 𝒪)`.

Differences from SGA: `Xₙ` need not be smooth; `A` is any ring (SGA: noetherian); the tensor product
is over `A/I`, the same as over `A`; `A/I` acts on `Hⁱ(X₀, 𝔤)` by `homUnitCohomologyModule`. -/
noncomputable def liftBandCohomologyTensorEquiv (i : ℕ) :
    letI := homUnitCohomologyModule (R := CommRingCat.of (A ⧸ I ^ (0 + 1))) f₀
      (Scheme.Hom.relativeDifferentials f₀) i
    (liftBandModule fn (adicThickeningSucc A I n)).H i ≃+
      (sheafHomModules (Scheme.Hom.relativeDifferentials f₀)
        (SheafOfModules.unit X₀.ringCatSheaf)).H i ⊗[A ⧸ I ^ (0 + 1)] AdicGraded A I n :=
  letI := homUnitCohomologyModule (R := CommRingCat.of (A ⧸ I ^ (0 + 1))) f₀
    (Scheme.Hom.relativeDifferentials f₀) i
  haveI : IsClosedImmersion j := MorphismProperty.of_isPullback hj.flip inferInstance
  (sheafHAddEquivGraded (adicThickeningSucc A I n) (adicGradedSheaf A I n) hj
    (nonempty_conormalSheafIso_adicGraded A I n).some i).trans
      (homCohomologyTensorEquiv (R := CommRingCat.of (A ⧸ I ^ (0 + 1))) f₀
        (Scheme.Hom.relativeDifferentials f₀) i (ModuleCat.of _ (AdicGraded A I n)))

variable [Smooth fn]

/-- III.6.9: the obstruction class in `H²(X₀, 𝔤) ⊗ grⁿ⁺¹` to lifting the smooth scheme `Xₙ` over `Sₙ`
to a smooth scheme over `Sₙ₊₁`: the image of the class of III.6.3 under the isomorphism
`liftBandCohomologyTensorEquiv`. -/
noncomputable def gradedLiftObstruction [IsAffineHom (pullback.diagonal (terminal.from Xn))] :
    letI := homUnitCohomologyModule (R := CommRingCat.of (A ⧸ I ^ (0 + 1))) f₀
      (Scheme.Hom.relativeDifferentials f₀) 2
    (sheafHomModules (Scheme.Hom.relativeDifferentials f₀)
      (SheafOfModules.unit X₀.ringCatSheaf)).H 2 ⊗[A ⧸ I ^ (0 + 1)] AdicGraded A I n :=
  haveI := (isFirstOrderThickening_adicThickeningSucc A I n).1
  liftBandCohomologyTensorEquiv A I n f₀ fn j hj 2
    (liftObstruction (isFirstOrderThickening_adicThickeningSucc A I n).2 fn)

/-- III.6.9: let `A`, `I` be as in `liftBandCohomologyTensorEquiv` and let `Xₙ` be smooth over `Sₙ`,
with affine diagonal (e.g. separated). The class `gradedLiftObstruction` in `H²(X₀, 𝔤) ⊗ grⁿ⁺¹`
vanishes if and only if `Xₙ` is the reduction of a smooth scheme over `Sₙ₊₁`. -/
theorem gradedLiftObstruction_eq_zero_iff [IsAffineHom (pullback.diagonal (terminal.from Xn))] :
    gradedLiftObstruction A I n f₀ fn j hj = 0 ↔
      ∃ (Y : Scheme.{u}) (g : Y ⟶ adicThickening A I (n + 1)) (_ : Smooth g) (k : Xn ⟶ Y),
        IsPullback k fn g (adicThickeningSucc A I n) := by
  have := (isFirstOrderThickening_adicThickeningSucc A I n).1
  rw [gradedLiftObstruction, EmbeddingLike.map_eq_zero_iff]
  exact liftObstruction_eq_zero_iff (isFirstOrderThickening_adicThickeningSucc A I n).2 fn

/-- III.6.9: if `Xₙ` lifts to a smooth scheme over `Sₙ₊₁`, the set of isomorphism classes of its lifts
is a principal homogeneous space under `H¹(X₀, 𝔤) ⊗ grⁿ⁺¹`. -/
@[implicit_reducible]
noncomputable def gradedLiftClassesAddTorsor
    (h : Nonempty (SmoothLift fn (adicThickeningSucc A I n))) :
    letI := homUnitCohomologyModule (R := CommRingCat.of (A ⧸ I ^ (0 + 1))) f₀
      (Scheme.Hom.relativeDifferentials f₀) 1
    AddTorsor ((sheafHomModules (Scheme.Hom.relativeDifferentials f₀)
        (SheafOfModules.unit X₀.ringCatSheaf)).H 1 ⊗[A ⧸ I ^ (0 + 1)] AdicGraded A I n)
      (SmoothLiftClasses fn (adicThickeningSucc A I n)) :=
  haveI := (isFirstOrderThickening_adicThickeningSucc A I n).1
  letI := homUnitCohomologyModule (R := CommRingCat.of (A ⧸ I ^ (0 + 1))) f₀
    (Scheme.Hom.relativeDifferentials f₀) 1
  addTorsorOfAddEquiv (liftBandCohomologyTensorEquiv A I n f₀ fn j hj 1)
    (smoothLiftClassesAddTorsor (isFirstOrderThickening_adicThickeningSucc A I n).2 h)

end Lift

/-! ### III.5.6 -/

section Extension

variable {Y Y' Y₀ : Scheme.{u}} {q : Y ⟶ adicThickening A I n}
  {q' : Y' ⟶ adicThickening A I (n + 1)} [Flat q'] {kY : Y ⟶ Y'} [IsClosedImmersion kY]
  (hY : IsPullback kY q q' (adicThickeningSucc A I n))
  {q₀ : Y₀ ⟶ adicThickening A I 0} {jY : Y₀ ⟶ Y}
  (hjY : IsPullback jY q₀ q (adicThickeningZeroTo A I n))
  {X' X₀ : Scheme.{u}} {p' : X' ⟶ adicThickening A I (n + 1)}
  {p₀ : X₀ ⟶ adicThickening A I 0} {jX : X₀ ⟶ X'}
  (hX : IsPullback jX p₀ p' (adicThickeningZeroTo A I (n + 1)))
  (h : Y ⟶ X') (g₀ : Y₀ ⟶ X₀) (hg₀ : g₀ ≫ jX = jY ≫ h)

/-- III.5.6, the group: let `I` be an ideal of a ring `A` such that `grⁿ⁺¹ = Iⁿ⁺¹/Iⁿ⁺²` is a finitely
generated projective `A/I`-module, `Y'` flat over `Sₙ₊₁`, `Y` and `Y₀` its reductions over `Sₙ` and
`S₀`. The group `H¹(Y', kY_* 𝒢)`, `𝒢 = ℋom(h^* Ω, 𝒞_{Y/Y'})`, which contains the obstruction to
extending `h : Y ⟶ X'` to `Y'`, is `H¹(Y₀, 𝒢₀) ⊗ grⁿ⁺¹`, `𝒢₀ = ℋom(g₀^* Ω_{X₀/S₀}, 𝒪_{Y₀})`. -/
noncomputable def extensionCohomologyTensorEquiv :
    letI := homUnitCohomologyModule (R := CommRingCat.of (A ⧸ I ^ (0 + 1))) q₀
      ((Scheme.Modules.pullback g₀).obj (Scheme.Hom.relativeDifferentials p₀)) 1
    sheafCohomologyOne.{u, u} Y'.carrier (extensionGroupSheaf p' kY h) ≃+
      (sheafHomModules ((Scheme.Modules.pullback g₀).obj (Scheme.Hom.relativeDifferentials p₀))
        (SheafOfModules.unit Y₀.ringCatSheaf)).H 1 ⊗[A ⧸ I ^ (0 + 1)] AdicGraded A I n :=
  letI := homUnitCohomologyModule (R := CommRingCat.of (A ⧸ I ^ (0 + 1))) q₀
    ((Scheme.Modules.pullback g₀).obj (Scheme.Hom.relativeDifferentials p₀)) 1
  haveI : IsClosedImmersion jY := MorphismProperty.of_isPullback hjY.flip inferInstance
  (extensionCohomologyEquiv p' kY h jY ((Scheme.Modules.pullback q₀).obj (adicGradedSheaf A I n))
    (nonempty_conormalSheafIso_graded_of_flat A I n hY hjY).some).trans <|
  (sheafHomModulesHEquivLeft (pullbackDifferentialsReductionIso hX jY h g₀ hg₀) _ 1).trans <|
  homCohomologyTensorEquiv (R := CommRingCat.of (A ⧸ I ^ (0 + 1))) q₀ _ 1
    (ModuleCat.of _ (AdicGraded A I n))

variable [Smooth p'] (hh : h ≫ p' = kY ≫ q')

include hY in
omit [Flat q'] [IsClosedImmersion kY] [Module.Finite (A ⧸ I ^ (0 + 1)) (AdicGraded A I n)]
  [Module.Projective (A ⧸ I ^ (0 + 1)) (AdicGraded A I n)] in
lemma ker_sq_eq_bot_of_isPullback_adic : kY.ker ^ 2 = ⊥ :=
  ker_pow_eq_bot_of_isPullback hY inferInstance (isFirstOrderThickening_adicThickeningSucc A I n).2

/-- III.5.6: the obstruction class in `H¹(Y₀, 𝒢₀) ⊗ grⁿ⁺¹` to extending `h : Y ⟶ X'` to `Y'`. -/
noncomputable def gradedExtensionObstruction :
    letI := homUnitCohomologyModule (R := CommRingCat.of (A ⧸ I ^ (0 + 1))) q₀
      ((Scheme.Modules.pullback g₀).obj (Scheme.Hom.relativeDifferentials p₀)) 1
    (sheafHomModules ((Scheme.Modules.pullback g₀).obj (Scheme.Hom.relativeDifferentials p₀))
      (SheafOfModules.unit Y₀.ringCatSheaf)).H 1 ⊗[A ⧸ I ^ (0 + 1)] AdicGraded A I n :=
  extensionCohomologyTensorEquiv A I n hY hjY hX h g₀ hg₀
    (extensionObstruction p' q' kY h (ker_sq_eq_bot_of_isPullback_adic A I n hY) hh)

/-- III.5.6, first assertion: let `I` be an ideal of a ring `A` such that `grⁿ⁺¹ = Iⁿ⁺¹/Iⁿ⁺²` is a
finitely generated projective `A/I`-module (= locally free of finite rank), `X'` smooth and `Y'` flat
over `Sₙ₊₁ = Spec (A/Iⁿ⁺²)`, `Y = Yₙ` the reduction of `Y'` over `Sₙ`, `X₀` and `Y₀` the reductions
over `S₀`, and `h : Yₙ ⟶ X'` an `Sₙ₊₁`-morphism which induces `g₀ : Y₀ ⟶ X₀`. The class
`gradedExtensionObstruction` in `H¹(Y₀, 𝒢₀) ⊗ grⁿ⁺¹` vanishes if and only if `h` extends to an
`Sₙ₊₁`-morphism `Y' ⟶ X'`.

Differences from SGA: `A` is any ring (SGA: noetherian); `𝒢₀` is written `ℋom(g₀^* Ω_{X₀/S₀}, 𝒪_{Y₀})`,
which is `g₀^* 𝔤` by `pullbackTangentIso`; the tensor product is over `A/I`, the same as over `A`; `A/I`
acts on `H¹(Y₀, 𝒢₀)` by `homUnitCohomologyModule`. The second assertion is
`exists_homTower_of_projective`. -/
theorem gradedExtensionObstruction_eq_zero_iff :
    gradedExtensionObstruction A I n hY hjY hX h g₀ hg₀ hh = 0 ↔
      ∃ g : Y' ⟶ X', g ≫ p' = q' ∧ kY ≫ g = h := by
  rw [gradedExtensionObstruction, EmbeddingLike.map_eq_zero_iff]
  exact extensionObstruction_eq_zero_iff p' q' kY h _ hh

end Extension

end SGA.SGA1.ExposeIII
