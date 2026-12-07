/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA2.ExposeXII.CohomologyVanishing
import SGA.SGA2.ExposeXII.DepthVanishingIff
import StacksFrontier.AlgebraicGeometry.Divisors.AssociatedPoints.PullbackStalk
import StacksFrontier.AlgebraicGeometry.Modules.StalkFreePullback
import StacksFrontier.RingTheory.Depth.AlgebraMap
import StacksFrontier.RingTheory.Depth.FlatLocalHom
import SGA.Foundations.CommAlg.RegularQuotient
import SGA.Foundations.Dimension.Scheme

/-!
# SGA 2, Exposé XII, 1.3 (iv) and 1.4 (iii): the punctured projecting cone

In SGA, `X̃` is the punctured projecting cone of `X`. Only one property of the projection
`π : X̃ ⟶ X` is used: it is smooth of relative dimension `1` and surjective. The statements below are
for any such `π`.

* `forall_isZero_localCohomology_iff_pullback`: XII.1.3, (iii) ⇔ (iv), on `X = ℙʳ_k`.
* `forall_lt_sheafDepthAt_iff_pullback`: XII.1.4, (ii) ⇔ (iii), for `X` of finite type over a field.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite TopologicalSpace AlgebraicGeometry IsLocalRing TensorProduct

namespace SGA.SGA2.ExposeXII

section ClosedPoints

variable {k : Type u} [Field k] {X X' : Scheme.{u}} (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f]
  (π : X' ⟶ X) [LocallyOfFiniteType π]

include f in
/-- A morphism of finite type between schemes of finite type over a field sends closed points to
closed points. -/
theorem isClosed_singleton_apply {x : X'} (hx : IsClosed ({x} : Set X')) :
    IsClosed ({π x} : Set X) := by
  have : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace f
  exact π.closePoints_subset_preimage_closedPoints hx

include f in
/-- A closed point of `X` is the image of a closed point of `X'`, if `X' ⟶ X` is surjective. -/
theorem exists_isClosed_singleton_apply_eq [Surjective π] {x : X} (hx : IsClosed ({x} : Set X)) :
    ∃ y : X', IsClosed ({y} : Set X') ∧ π y = x := by
  have : JacobsonSpace X' := LocallyOfFiniteType.jacobsonSpace (π ≫ f)
  obtain ⟨z, hz⟩ := π.surjective x
  have hcl : IsClosed (π ⁻¹' {x}) := hx.preimage π.continuous
  obtain ⟨y, hy, hcy⟩ := nonempty_inter_closedPoints (Z := π ⁻¹' {x}) ⟨z, hz⟩ hcl.isLocallyClosed
  exact ⟨y, hcy, hy⟩

end ClosedPoints

section ProjectiveSpace

variable (k : Type u) [Field k] (r : ℕ)

/-- **XII.1.3**, (iii) ⇔ (iv): let `F` be coherent on `X = ℙʳ_k` and let `π : X' ⟶ X` be smooth of
relative dimension `1` and surjective, for example the projection of the punctured projecting cone.
Then, for `i ≤ r`, `Hⁱ_x(F_x) = 0` at all closed points of `X` if and only if
`Hⁱ⁺¹_y((π^* F)_y) = 0` at all closed points of `X'`.

Compared with SGA: `π` is more general. -/
theorem forall_isZero_localCohomology_iff_pullback {X' : Scheme.{u}}
    (π : X' ⟶ projectiveSpaceOver r (Spec (CommRingCat.of k))) [SmoothOfRelativeDimension 1 π]
    [Surjective π] (F : (projectiveSpaceOver r (Spec (CommRingCat.of k))).Modules)
    [SheafOfModules.IsCoherent F] (i : ℕ) (hi : i ≤ r) :
    (∀ x : projectiveSpaceOver r (Spec (CommRingCat.of k)), IsClosed ({x} : Set _) →
        IsZero ((_root_.localCohomology (maximalIdeal
          ((projectiveSpaceOver r (Spec (CommRingCat.of k))).presheaf.stalk x)) i).obj
          (ModuleCat.of _ (F.presheaf.stalk x)))) ↔
      ∀ y : X', IsClosed ({y} : Set X') →
        IsZero ((_root_.localCohomology (maximalIdeal (X'.presheaf.stalk y)) (i + 1)).obj
          (ModuleCat.of _ (((Scheme.Modules.pullback π).obj F).presheaf.stalk y))) := by
  let X := projectiveSpaceOver r (Spec (CommRingCat.of k))
  let f := projectiveSpaceToSpec k r
  have hf : SmoothOfRelativeDimension r f := inferInstance
  have hf' : AlgebraicGeometry.Smooth f := SmoothOfRelativeDimension.smooth r f
  have hπ : AlgebraicGeometry.Smooth π := SmoothOfRelativeDimension.smooth 1 π
  have hg : SmoothOfRelativeDimension (1 + r) (π ≫ f) := inferInstance
  have hg' : AlgebraicGeometry.Smooth (π ≫ f) := SmoothOfRelativeDimension.smooth (1 + r) _
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have : IsLocallyNoetherian X' := LocallyOfFiniteType.isLocallyNoetherian (π ≫ f)
  have key (y : X') (hy : IsClosed ({y} : Set X')) :
      IsZero ((_root_.localCohomology (maximalIdeal (X.presheaf.stalk (π y))) i).obj
        (ModuleCat.of _ (F.presheaf.stalk (π y)))) ↔
      IsZero ((_root_.localCohomology (maximalIdeal (X'.presheaf.stalk y)) (i + 1)).obj
          (ModuleCat.of _ (((Scheme.Modules.pullback π).obj F).presheaf.stalk y))) := by
    have hx := isClosed_singleton_apply f π hy
    let A := X.presheaf.stalk (π y)
    let B := X'.presheaf.stalk y
    have hA : IsRegularLocalRing A :=
      SGA.SGA1.ExposeII.isRegularLocalRing_stalk_of_smooth_field k f (π y)
    have hB : IsRegularLocalRing B :=
      SGA.SGA1.ExposeII.isRegularLocalRing_stalk_of_smooth_field k (π ≫ f) y
    have hdA : ringKrullDim A = r := by
      rw [← topologicalKrullDimAt_eq_ringKrullDim_stalk_of_closed_point f (π y) hx]
      exact topologicalKrullDimAt_eq_of_smoothOfRelativeDimension_over_field r f (π y)
    have hdB : ringKrullDim B = (r + 1 : ℕ) := by
      rw [← topologicalKrullDimAt_eq_ringKrullDim_stalk_of_closed_point (π ≫ f) y hy,
        topologicalKrullDimAt_eq_of_smoothOfRelativeDimension_over_field (1 + r) (π ≫ f) y, add_comm]
    let : Algebra A B := (π.stalkMap y).hom.toAlgebra
    have hloc : IsLocalHom (algebraMap A B) := inferInstanceAs (IsLocalHom (π.stalkMap y).hom)
    have hflat : Module.Flat A B := Flat.stalkMap π y
    have hff : Module.FaithfullyFlat A B := Module.FaithfullyFlat.of_flat_of_isLocalHom
    have hfin : Module.Finite A (F.presheaf.stalk (π y)) :=
      AlgebraicGeometry.Scheme.Modules.finite_stalk_of_isCoherent F (π y)
    have e : ((Scheme.Modules.pullback π).obj F).presheaf.stalk y ≃ₗ[B]
        B ⊗[A] F.presheaf.stalk (π y) := Scheme.Modules.pullbackStalkEquiv π F y
    have hfin' : Module.Finite B (((Scheme.Modules.pullback π).obj F).presheaf.stalk y) :=
      Module.Finite.equiv e.symm
    rw [isZero_localCohomology_iff_subsingleton_ext r hdA i (r - i) (by omega)
        (ModuleCat.of A (F.presheaf.stalk (π y))),
      isZero_localCohomology_iff_subsingleton_ext (r + 1) hdB (i + 1) (r - i) (by omega)
        (ModuleCat.of B (((Scheme.Modules.pullback π).obj F).presheaf.stalk y)),
      ← ModuleCat.subsingleton_ext_tensor_iff B (ModuleCat.of A (F.presheaf.stalk (π y)))]
    exact subsingleton_ext_iff_of_iso (LinearEquiv.toModuleIso e.symm)
      (LinearEquiv.toModuleIso (TensorProduct.AlgebraTensorModule.rid A B B)) (r - i)
  constructor
  · exact fun h y hy ↦ (key y hy).mp (h (π y) (isClosed_singleton_apply f π hy))
  · intro h x hx
    obtain ⟨y, hy, rfl⟩ := exists_isClosed_singleton_apply_eq f π hx
    exact (key y hy).mpr (h y hy)

end ProjectiveSpace

section Depth

open Stacks.Algebraization (sheafDepthAt)

variable {X X' : Scheme.{u}} (π : X' ⟶ X) [SmoothOfRelativeDimension 1 π]

/-- The depth of the local ring of the fibre, at a closed point of a scheme that is smooth of
relative dimension `1`, is `1`. -/
theorem depth_quotient_map_maximalIdeal_eq_one {y : X'} (hy : IsClosed ({y} : Set X')) :
    Module.depth (X'.presheaf.stalk y) (maximalIdeal (X'.presheaf.stalk y))
      (X'.presheaf.stalk y ⧸ (maximalIdeal (X.presheaf.stalk (π y))).map (π.stalkMap y).hom) = 1 := by
  let z := π.asFiber y
  let ι := π.fiberι (π y)
  suffices h : ∀ w : X', ι z = w → Module.depth (X'.presheaf.stalk w) (maximalIdeal _)
      (X'.presheaf.stalk w ⧸ (maximalIdeal (X.presheaf.stalk (π w))).map (π.stalkMap w).hom) = 1 from
    h y (π.fiberι_asFiber y)
  rintro w rfl
  let p : π.fiber (π y) ⟶ Spec (.of (X.residueField (π y))) := π.fiberToSpecResidueField (π y)
  have hsm : SmoothOfRelativeDimension 1 p :=
    inferInstanceAs (SmoothOfRelativeDimension 1 (π.fiberToSpecResidueField (π y)))
  have hsm' : AlgebraicGeometry.Smooth p := SmoothOfRelativeDimension.smooth 1 p
  have hz : IsClosed ({z} : Set (π.fiber (π y))) := by
    have h : ({z} : Set (π.fiber (π y))) = ι ⁻¹' {y} := by
      ext t
      refine ⟨fun ht ↦ ?_, fun ht ↦ ?_⟩
      · rw [Set.mem_singleton_iff.mp ht]
        exact π.fiberι_asFiber y
      · exact (π.fiberι (π y)).isEmbedding.injective
          ((Set.mem_singleton_iff.mp ht).trans (π.fiberι_asFiber y).symm)
    rw [h]
    exact hy.preimage ι.continuous
  let A := X'.presheaf.stalk (ι z)
  let F := (π.fiber (π y)).presheaf.stalk z
  have hF : IsRegularLocalRing F :=
    SGA.SGA1.ExposeII.isRegularLocalRing_stalk_of_smooth_field _ p z
  have hdF : ringKrullDim F = (1 : ℕ) := by
    rw [← topologicalKrullDimAt_eq_ringKrullDim_stalk_of_closed_point p z hz]
    exact topologicalKrullDimAt_eq_of_smoothOfRelativeDimension_over_field 1 p z
  have hdepth : Module.depth F (maximalIdeal F) F = 1 := by
    have h := (IsRegularQuotient.of_isRegularLocalRing hdF).depth_eq
    exact_mod_cast h
  let φ : A →+* F := (ι.stalkMap z).hom
  have hφ : Function.Surjective φ := ι.stalkMap_surjective z
  let : Algebra A F := φ.toAlgebra
  have hmax : (maximalIdeal A).map (algebraMap A F) = maximalIdeal F :=
    IsLocalRing.map_maximalIdeal_of_surjective φ hφ
  have h₁ := Module.depth_eq_depth_map_algebraMap (A := A) (B := F) hφ (maximalIdeal A) F
  rw [hmax, hdepth] at h₁
  refine Eq.trans ?_ h₁
  refine Module.depth_eq_depth_of_linearEquiv (maximalIdeal A) ?_
  have hker : RingHom.ker φ = Ideal.map (π.stalkMap (ι z)).hom
      (maximalIdeal (X.presheaf.stalk (π (ι z)))) :=
    Stacks.Divisors.ker_stalkMap_fiberι_asFiber π y
  exact (Submodule.quotEquivOfEq _ _ hker.symm).trans
    ((Algebra.linearMap A F).quotKerEquivOfSurjective hφ)

/-- The depth of the inverse image of a coherent module by a morphism that is smooth of relative
dimension `1`, at a closed point, is one more than the depth of the module. -/
theorem sheafDepthAt_pullback [IsLocallyNoetherian X] (F : X.Modules)
    [SheafOfModules.IsCoherent F] {y : X'} (hy : IsClosed ({y} : Set X')) :
    sheafDepthAt ((Scheme.Modules.pullback π).obj F) y = sheafDepthAt F (π y) + 1 := by
  have hπ : AlgebraicGeometry.Smooth π := SmoothOfRelativeDimension.smooth 1 π
  have : IsLocallyNoetherian X' := LocallyOfFiniteType.isLocallyNoetherian π
  let A := X.presheaf.stalk (π y)
  let B := X'.presheaf.stalk y
  let : Algebra A B := (π.stalkMap y).hom.toAlgebra
  have hloc : IsLocalHom (algebraMap A B) := inferInstanceAs (IsLocalHom (π.stalkMap y).hom)
  have hflat : Module.Flat A B := Flat.stalkMap π y
  have hfin : Module.Finite A (F.presheaf.stalk (π y)) :=
    AlgebraicGeometry.Scheme.Modules.finite_stalk_of_isCoherent F (π y)
  have e : ((Scheme.Modules.pullback π).obj F).presheaf.stalk y ≃ₗ[B]
      B ⊗[A] F.presheaf.stalk (π y) := Scheme.Modules.pullbackStalkEquiv π F y
  have h := Module.depth_tensorProduct_of_flat (R := A) (S := B) (M := F.presheaf.stalk (π y))
    (N := B)
  refine (Module.depth_eq_depth_of_linearEquiv (maximalIdeal B) e).trans (h.trans ?_)
  congr 1
  refine Eq.trans ?_ (depth_quotient_map_maximalIdeal_eq_one π hy)
  exact Module.depth_eq_depth_of_linearEquiv _ (Submodule.quotEquivOfEq _ _ (by simp; rfl))

/-- **XII.1.4**, (ii) ⇔ (iii): let `X` be of finite type over a field, `F` coherent on `X` and
`π : X' ⟶ X` smooth of relative dimension `1` and surjective, for example the projection of the
punctured projecting cone. Then `depth F_x > n` at all closed points of `X` if and only if
`depth (π^* F)_y > n + 1` at all closed points of `X'`.

Compared with SGA: `X` and `π` are more general. With `depthVanishingStatement` this gives
(i) ⇔ (iii). -/
theorem forall_lt_sheafDepthAt_iff_pullback {k : Type u} [Field k] (f : X ⟶ Spec (.of k))
    [LocallyOfFiniteType f] [Surjective π] (F : X.Modules) [SheafOfModules.IsCoherent F] (n : ℕ) :
    (∀ x : X, IsClosed ({x} : Set X) → (n : ℕ∞) < sheafDepthAt F x) ↔
      ∀ y : X', IsClosed ({y} : Set X') →
        ((n + 1 : ℕ) : ℕ∞) < sheafDepthAt ((Scheme.Modules.pullback π).obj F) y := by
  have hπ : AlgebraicGeometry.Smooth π := SmoothOfRelativeDimension.smooth 1 π
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have key (y : X') (hy : IsClosed ({y} : Set X')) : (n : ℕ∞) < sheafDepthAt F (π y) ↔
      ((n + 1 : ℕ) : ℕ∞) < sheafDepthAt ((Scheme.Modules.pullback π).obj F) y := by
    rw [sheafDepthAt_pullback π F hy, Nat.cast_add, Nat.cast_one]
    exact (ENat.add_lt_add_iff_right (by norm_num)).symm
  constructor
  · exact fun h y hy ↦ (key y hy).mp (h (π y) (isClosed_singleton_apply f π hy))
  · intro h x hx
    obtain ⟨y, hy, rfl⟩ := exists_isClosed_singleton_apply_eq f π hx
    exact (key y hy).mpr (h y hy)

end Depth

end SGA.SGA2.ExposeXII
