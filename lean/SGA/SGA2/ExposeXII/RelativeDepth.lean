/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA2.ExposeXII.FibreSyzygy
import SGA.SGA2.ExposeXII.ProjectingCone
import StacksFrontier.AlgebraicGeometry.Chow.RelativeCycles.ModuleSpecialization.StalkLengths
import StacksFrontier.AlgebraicGeometry.FiniteLocallyFree.FreeNeighbourhood

/-!
# The depth of a module on the fibres of a morphism

Let `f : X → S` be a morphism and `F` a module on `X`. The *fibre depth* of `F` at `x` is the depth of
`F_x/𝔪F_x`, where `𝔪` is the maximal ideal of the local ring of `S` at `f(x)`.

* `sheafDepthAt_pullback_fiberι`: this is the depth of `F_s` at `x`, where `F_s` is the restriction of `F` to
  the fibre `X_s`.
* `le_sheafFibreDepth_of_shortExact`: the fibre depth of the kernel of a map onto `F`.
* `isFiniteLocallyFree_of_le_sheafFibreDepth`: if `f` is smooth of relative dimension `r`, `F` is coherent and
  flat over `S`, and the fibre depth is `≥ r` at every point that is closed in its fibre, then `F` is locally
  free.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite TopologicalSpace AlgebraicGeometry IsLocalRing TensorProduct

namespace SGA.SGA2.ExposeXII

open Stacks.Algebraization (sheafDepthAt)

variable {X S : Scheme.{u}} (f : X ⟶ S)

/-- The depth of `F_x/𝔪F_x`, where `𝔪` is the maximal ideal of the local ring of `S` at `f(x)`. -/
def sheafFibreDepth (F : X.Modules) (x : X) : ℕ∞ :=
  letI : Algebra (S.presheaf.stalk (f x)) (X.presheaf.stalk x) := (f.stalkMap x).hom.toAlgebra
  fibreDepth (S.presheaf.stalk (f x)) (X.presheaf.stalk x) (F.presheaf.stalk x)

/-- The depth at `z` of the restriction `F_s` of `F` to the fibre `X_s` is the fibre depth of `F` at `z`. -/
theorem sheafDepthAt_pullback_fiberι (F : X.Modules) (s : S) (z : f.fiber s) :
    sheafDepthAt ((Scheme.Modules.pullback (f.fiberι s)).obj F) z =
      sheafFibreDepth f F (f.fiberι s z) := by
  let x := f.fiberι s z
  let A := S.presheaf.stalk (f x)
  let B := X.presheaf.stalk x
  let C := (f.fiber s).presheaf.stalk z
  let : Algebra A B := (f.stalkMap x).hom.toAlgebra
  let : Algebra B C := ((f.fiberι s).stalkMap z).hom.toAlgebra
  let M := F.presheaf.stalk x
  have hs : Function.Surjective (algebraMap B C) := (f.fiberι s).stalkMap_surjective z
  have hker : RingHom.ker (algebraMap B C) = fibreIdeal A B :=
    Stacks.Chow.ModuleSpecialization.fiber_stalkMap_ker f s z
  let N := ((Scheme.Modules.pullback (f.fiberι s)).obj F).presheaf.stalk z
  let e₁ : N ≃ₗ[C] C ⊗[B] M := Scheme.Modules.pullbackStalkEquiv (f.fiberι s) F z
  let e₂ : (B ⧸ fibreIdeal A B) ≃ₗ[B] C :=
    (Submodule.quotEquivOfEq _ _ hker.symm).trans
      ((Algebra.linearMap B C).quotKerEquivOfSurjective hs)
  let e₃ : (C ⊗[B] M) ≃ₗ[B] (M ⧸ (fibreIdeal A B • (⊤ : Submodule B M))) :=
    (TensorProduct.congr e₂.symm (LinearEquiv.refl B M)).trans
      (TensorProduct.quotTensorEquivQuotSMul M (fibreIdeal A B))
  have h1 : sheafDepthAt ((Scheme.Modules.pullback (f.fiberι s)).obj F) z =
    Module.depth C (maximalIdeal C) (C ⊗[B] M) := Module.depth_eq_depth_of_linearEquiv _ e₁
  rw [h1, ← IsLocalRing.map_maximalIdeal_of_surjective _ hs,
    ← Module.depth_eq_depth_map_algebraMap hs, Module.depth_eq_depth_of_linearEquiv _ e₃]
  rfl

/-- The condition of SGA 2 XII.1.5 and XII.2.1: on every fibre `X_s`, the depth of `F_s` is greater than `n` at
the closed points of `X_s`. -/
def HasRelativeDepthGT (F : X.Modules) (n : ℕ) : Prop :=
  ∀ (s : S) (z : f.fiber s), IsClosed ({z} : Set (f.fiber s)) →
    (n : ℕ∞) < sheafDepthAt ((Scheme.Modules.pullback (f.fiberι s)).obj F) z

variable {f}

theorem HasRelativeDepthGT.le_sheafFibreDepth {F : X.Modules} {n : ℕ}
    (h : HasRelativeDepthGT f F n) {s : S} {z : f.fiber s}
    (hz : IsClosed ({z} : Set (f.fiber s))) :
    ((n + 1 : ℕ) : ℕ∞) ≤ sheafFibreDepth f F (f.fiberι s z) := by
  rw [← sheafDepthAt_pullback_fiberι]
  exact Order.add_one_le_of_lt (h s z hz)

variable (f)

theorem sheafFibreDepth_congr {F G : X.Modules} (e : F ≅ G) (x : X) :
    sheafFibreDepth f F x = sheafFibreDepth f G x := by
  let : Algebra (S.presheaf.stalk (f x)) (X.presheaf.stalk x) := (f.stalkMap x).hom.toAlgebra
  exact fibreDepth_congr (LinearEquiv.ofBijective (AlgebraicGeometry.stalkLinearMap _ _ e.hom x)
    (Stacks.EnriquesSeveriZariski.bijective_stalkLinearMap_of_inverse _ _
      e.hom_inv_id e.inv_hom_id x))

section Smooth

variable (r : ℕ) [SmoothOfRelativeDimension r f]

/-- The fibre of a smooth morphism of relative dimension `r` at a closed point `z` of `X_s`: the local ring
is regular of dimension `r`. -/
theorem isRegularLocalRing_quotient_fibreIdeal (s : S) (z : f.fiber s)
    (hz : IsClosed ({z} : Set (f.fiber s))) :
    letI : Algebra (S.presheaf.stalk (f (f.fiberι s z))) (X.presheaf.stalk (f.fiberι s z)) :=
      (f.stalkMap (f.fiberι s z)).hom.toAlgebra
    IsRegularLocalRing (X.presheaf.stalk (f.fiberι s z) ⧸
      fibreIdeal (S.presheaf.stalk (f (f.fiberι s z))) (X.presheaf.stalk (f.fiberι s z))) ∧
    ringKrullDim (X.presheaf.stalk (f.fiberι s z) ⧸
      fibreIdeal (S.presheaf.stalk (f (f.fiberι s z))) (X.presheaf.stalk (f.fiberι s z))) = r := by
  let x := f.fiberι s z
  let A := S.presheaf.stalk (f x)
  let B := X.presheaf.stalk x
  let C := (f.fiber s).presheaf.stalk z
  let : Algebra A B := (f.stalkMap x).hom.toAlgebra
  have hs : Function.Surjective ((f.fiberι s).stalkMap z).hom := (f.fiberι s).stalkMap_surjective z
  have hker : RingHom.ker ((f.fiberι s).stalkMap z).hom = fibreIdeal A B :=
    Stacks.Chow.ModuleSpecialization.fiber_stalkMap_ker f s z
  let e : (B ⧸ fibreIdeal A B) ≃+* C :=
    (Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hs)
  let p : f.fiber s ⟶ Spec (.of (S.residueField s)) := f.fiberToSpecResidueField s
  have hp : SmoothOfRelativeDimension r p :=
    have : MorphismProperty.IsStableUnderBaseChange (@SmoothOfRelativeDimension.{u} r) :=
      smoothOfRelativeDimension_isStableUnderBaseChange r
    MorphismProperty.of_isPullback (P := @SmoothOfRelativeDimension r)
      (IsPullback.of_hasPullback f (S.fromSpecResidueField s)) inferInstance
  have hp' : AlgebraicGeometry.Smooth p := SmoothOfRelativeDimension.smooth r p
  have hreg : IsRegularLocalRing C := SGA.SGA1.ExposeII.isRegularLocalRing_stalk_of_smooth_field _ p z
  have hdim : ringKrullDim C = r := by
    rw [← topologicalKrullDimAt_eq_ringKrullDim_stalk_of_closed_point p z hz]
    exact topologicalKrullDimAt_eq_of_smoothOfRelativeDimension_over_field r p z
  exact ⟨IsRegularLocalRing.of_ringEquiv e.symm, (ringKrullDim_eq_of_ringEquiv e).trans hdim⟩

variable [IsLocallyNoetherian X]

/-- If `0 → K → E → F → 0` is exact, `E` is finite locally free and `F` is flat over `S`, then the fibre depth of
`K` at a closed point of a fibre is one more than that of `F`, up to the bound `r`. -/
theorem le_sheafFibreDepth_of_shortExact {T : ShortComplex X.Modules} (hT : T.ShortExact)
    (h₂ : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} (R := X.ringCatSheaf) T.X₂)
    (h₃ : IsFlatOver f.toLRSHom.toShHom T.X₃) (s : S) (z : f.fiber s)
    (hz : IsClosed ({z} : Set (f.fiber s))) {j : ℕ} (hj : j + 1 ≤ r)
    (h : (j : ℕ∞) ≤ sheafFibreDepth f T.X₃ (f.fiberι s z)) :
    ((j + 1 : ℕ) : ℕ∞) ≤ sheafFibreDepth f T.X₁ (f.fiberι s z) := by
  let x := f.fiberι s z
  let A := S.presheaf.stalk (f x)
  let B := X.presheaf.stalk x
  let : Algebra A B := (f.stalkMap x).hom.toAlgebra
  obtain ⟨hreg, hdim⟩ := isRegularLocalRing_quotient_fibreIdeal f r s z hz
  obtain ⟨a, b, ha, hab, hb⟩ :=
    Stacks.SheafOfModules.FlatShortExact.stalkShortExact (X := X.toRingedSpace) _ hT x
  let a' : ↥(T.X₁.presheaf.stalk x) →ₗ[B] ↥(T.X₂.presheaf.stalk x) := a
  let b' : ↥(T.X₂.presheaf.stalk x) →ₗ[B] ↥(T.X₃.presheaf.stalk x) := b
  have hff := Stacks.StalkFreeBridge.freeAndFinite_stalk_of_isFiniteLocallyFree T.X₂ x
  have : Module.Free B (T.X₂.presheaf.stalk x) := hff.1
  have : Module.Finite B (T.X₂.presheaf.stalk x) := hff.2
  let : Module A (T.X₃.presheaf.stalk x) := Module.compHom _ (algebraMap A B)
  have : IsScalarTower A B (T.X₃.presheaf.stalk x) := .of_algebraMap_smul fun _ _ ↦ rfl
  have : Module.Flat A (T.X₃.presheaf.stalk x) := h₃ x
  exact add_one_le_fibreDepth_of_exact (A := A) (B := B) (f := a') (g := b') hdim ha hab hb hj h

omit [IsLocallyNoetherian X] in
/-- If `0 → K → E → F → 0` is exact and `E`, `F` are flat over `S`, then `K` is flat over `S`. -/
theorem isFlatOver_of_shortExact {T : ShortComplex X.Modules} (hT : T.ShortExact)
    (h₂ : IsFlatOver f.toLRSHom.toShHom T.X₂) (h₃ : IsFlatOver f.toLRSHom.toShHom T.X₃) :
    IsFlatOver f.toLRSHom.toShHom T.X₁ := by
  intro x
  let A := S.presheaf.stalk (f x)
  let B := X.presheaf.stalk x
  let : Algebra A B := (f.stalkMap x).hom.toAlgebra
  obtain ⟨a, b, ha, hab, hb⟩ :=
    Stacks.SheafOfModules.FlatShortExact.stalkShortExact (X := X.toRingedSpace) _ hT x
  let a' : ↥(T.X₁.presheaf.stalk x) →ₗ[B] ↥(T.X₂.presheaf.stalk x) := a
  let b' : ↥(T.X₂.presheaf.stalk x) →ₗ[B] ↥(T.X₃.presheaf.stalk x) := b
  let : Module A (T.X₁.presheaf.stalk x) := Module.compHom _ (algebraMap A B)
  let : Module A (T.X₂.presheaf.stalk x) := Module.compHom _ (algebraMap A B)
  let : Module A (T.X₃.presheaf.stalk x) := Module.compHom _ (algebraMap A B)
  have : IsScalarTower A B (T.X₁.presheaf.stalk x) := .of_algebraMap_smul fun _ _ ↦ rfl
  have : IsScalarTower A B (T.X₂.presheaf.stalk x) := .of_algebraMap_smul fun _ _ ↦ rfl
  have : IsScalarTower A B (T.X₃.presheaf.stalk x) := .of_algebraMap_smul fun _ _ ↦ rfl
  have : Module.Flat A (T.X₂.presheaf.stalk x) := h₂ x
  have : Module.Flat A (T.X₃.presheaf.stalk x) := h₃ x
  have key : Module.Flat A (T.X₁.presheaf.stalk x) :=
    StacksDraft.DegreewiseChase.flat_of_flat_quotient (R := A) (u := a'.restrictScalars A) ha
      (b'.restrictScalars A) hb hab
  exact key

omit [IsLocallyNoetherian X] in
/-- If `f` is flat, a finite locally free module on `X` is flat over `S`. -/
theorem isFlatOver_of_isFiniteLocallyFree [Flat f] (E : X.Modules)
    (hE : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} (R := X.ringCatSheaf) E) :
    IsFlatOver f.toLRSHom.toShHom E := by
  intro x
  let A := S.presheaf.stalk (f x)
  let B := X.presheaf.stalk x
  let : Algebra A B := (f.stalkMap x).hom.toAlgebra
  have : Module.Free B (E.presheaf.stalk x) :=
    (Stacks.StalkFreeBridge.freeAndFinite_stalk_of_isFiniteLocallyFree E x).1
  let : Module A (E.presheaf.stalk x) := Module.compHom _ (algebraMap A B)
  have : IsScalarTower A B (E.presheaf.stalk x) := .of_algebraMap_smul fun _ _ ↦ rfl
  have : Module.Flat A B := Flat.stalkMap f x
  exact Module.Flat.trans A B (E.presheaf.stalk x)

/-- Let `f` be smooth of relative dimension `r`, and let `F` be coherent and flat over `S`. If the fibre depth
of `F` is at least `r` at every point that is closed in its fibre, then `F` is locally free. -/
theorem isFiniteLocallyFree_of_le_sheafFibreDepth [QuasiCompact f] [IsLocallyNoetherian S]
    (F : X.Modules) [SheafOfModules.IsCoherent F] (hF : IsFlatOver f.toLRSHom.toShHom F)
    (h : ∀ (s : S) (z : f.fiber s), IsClosed ({z} : Set (f.fiber s)) →
      (r : ℕ∞) ≤ sheafFibreDepth f F (f.fiberι s z)) :
    Scheme.Modules.IsFiniteLocallyFree F := by
  intro y
  -- a closed point `z` of the fibre that is a specialization of `y`
  obtain ⟨z, hz, hyz⟩ : ∃ z : f.fiber (f y), IsClosed ({z} : Set (f.fiber (f y))) ∧
      f.asFiber y ⤳ z := by
    have : CompactSpace (f.fiber (f y)) :=
      QuasiCompact.compactSpace_of_compactSpace (f.fiberToSpecResidueField (f y))
    obtain ⟨z, hz, hcl⟩ := (isClosed_closure (s := ({f.asFiber y} : Set (f.fiber (f y))))
      ).exists_closed_singleton ⟨_, subset_closure rfl⟩
    exact ⟨z, hcl, specializes_iff_mem_closure.mpr hz⟩
  let x := f.fiberι (f y) z
  let A := S.presheaf.stalk (f x)
  let B := X.presheaf.stalk x
  let : Algebra A B := (f.stalkMap x).hom.toAlgebra
  obtain ⟨hreg, hdim⟩ := isRegularLocalRing_quotient_fibreIdeal f r (f y) z hz
  have : Module.Finite B (F.presheaf.stalk x) :=
    AlgebraicGeometry.Scheme.Modules.finite_stalk_of_isCoherent F x
  let : Module A (F.presheaf.stalk x) := Module.compHom _ (algebraMap A B)
  have : IsScalarTower A B (F.presheaf.stalk x) := .of_algebraMap_smul fun _ _ ↦ rfl
  have : Module.Flat A (F.presheaf.stalk x) := hF x
  have : IsLocalHom (algebraMap A B) := inferInstanceAs (IsLocalHom (f.stalkMap x).hom)
  have hfree : Module.Free B (F.presheaf.stalk x) :=
    free_of_le_fibreDepth (A := A) (B := B) hdim _ (h (f y) z hz)
  obtain ⟨W, hxW, n, e⟩ := Scheme.Modules.exists_free_restrict_of_free_stalk F inferInstance x hfree
  refine ⟨W, ?_, ULift.{u} (Fin n), inferInstance, e⟩
  have hsp : y ⤳ x := by
    have := hyz.map (f.fiberι (f y)).continuous
    rwa [Scheme.Hom.fiberι_asFiber] at this
  exact hsp.mem_open W.isOpen hxW

end Smooth

end SGA.SGA2.ExposeXII
