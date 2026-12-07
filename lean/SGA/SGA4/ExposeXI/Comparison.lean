/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA4.ExposeXI.Effaceable

/-!
# SGA 4, Exposé XI, 4.4: preparations

Let `Y` be locally of finite type over `ℂ`, and `ε_*` the direct image from sheaves on `Y(ℂ)` to étale sheaves on `Y`
(Weil's `analyticDirectImage`).

* `IsEffaceable`: every class of degree `q > 0` on an étale scheme vanishes étale locally (`R^q ε_* G = 0`).
* `edgeMap_bijective`: then `Ext^n(A, ε_* G) = Ext^n(ε^* A, G)` for all `A` and `n`.

The comparison theorems are in `SGA.SGA4.ExposeXI.ComparisonTheorem` (constant sheaves) and
`SGA.SGA4.ExposeXI.ComparisonLocallyConstant`.
-/

open CategoryTheory CategoryTheory.Limits Topology TopologicalSpace Abelian Opposite
open AlgebraicGeometry AlgebraicGeometry.Scheme AlgebraicGeometry.Scheme.ComplexPoints
open SGA.SGA1.ExposeXII
open TopCat.SheafCohomology TopCat.SheafH

/-- Let `L ⊣ R` be adjoint functors with `L` exact, and `P` a class of objects containing the injectives, such that
short exact sequences with first term in `P` stay exact under `R`, and the third term is in `P` if the others are. Then
`Extⁿ(A, R G) = Extⁿ(L A, G)` for `G` in `P`. -/
theorem CategoryTheory.Abelian.Ext.edge_bijective {C D : Type*} [Category C] [Abelian C] [HasExt.{1} C]
    [EnoughInjectives C] [Category D] [Abelian D] [HasExt.{1} D] [EnoughInjectives D] {L : D ⥤ C} {R : C ⥤ D}
    (adj : L ⊣ R) [L.Additive] [PreservesFiniteLimits L] [PreservesFiniteColimits L] [R.Additive]
    (P : C → Prop) (hinj : ∀ (J : C) [Injective J], P J)
    (hP : ∀ {S : ShortComplex C}, S.ShortExact → P S.X₁ → P S.X₂ → P S.X₃)
    (hR : ∀ {S : ShortComplex C}, S.ShortExact → P S.X₁ → (S.map R).ShortExact)
    (A : D) (n : ℕ) (G : C) (hG : P G) :
    Function.Bijective fun x : Ext.{1} A (R.obj G) n =>
      (x.mapExactFunctor L : Ext.{1} (L.obj A) (L.obj (R.obj G)) n).comp
        (Ext.mk₀ (adj.counit.app G)) (add_zero n) := by
  let E : ∀ (G : C) (n : ℕ), Ext.{1} A (R.obj G) n →+ Ext.{1} (L.obj A) G n := fun G n =>
    ((Ext.mk₀ (adj.counit.app G)).postcomp _ (add_zero n)).comp (L.mapExtAddHom A (R.obj G) n)
  have hE : ∀ (G : C) (n : ℕ) (x : Ext.{1} A (R.obj G) n), E G n x =
      (x.mapExactFunctor L : Ext.{1} (L.obj A) (L.obj (R.obj G)) n).comp
        (Ext.mk₀ (adj.counit.app G)) (add_zero n) := fun _ _ _ => rfl
  refine CategoryTheory.Abelian.Ext.bijective_of_dimension_shifting R P _ _ E ?_ ?_ ?_ hinj
    (fun J _ => Adjunction.map_injective adj J inferInstance) hP hR n G hG
  · intro G G' φ n x
    rw [hE, hE, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀, Ext.comp_assoc_of_third_deg_zero,
      Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, Ext.mk₀_comp_mk₀]
    congr 2
    exact adj.counit.naturality φ
  · intro S hS hS' n x
    let φ : (S.map R).map L ⟶ S :=
      { τ₁ := adj.counit.app S.X₁
        τ₂ := adj.counit.app S.X₂
        τ₃ := adj.counit.app S.X₃
        comm₁₂ := (adj.counit.naturality S.f).symm
        comm₂₃ := (adj.counit.naturality S.g).symm }
    have hnat := ShortComplex.ShortExact.extClass_naturality (hS'.map_of_exact L) hS φ
    rw [hE, hE, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_extClass, Ext.comp_assoc_of_third_deg_zero,
      Ext.comp_assoc_of_second_deg_zero]
    exact congrArg (fun z => Ext.comp (x.mapExactFunctor L) z rfl) hnat
  · intro G
    have h1 : (E G 0) ∘ Ext.mk₀ = Ext.mk₀ ∘ (adj.homEquiv A G).symm := by
      funext φ
      rw [Function.comp_apply, hE, Ext.mapExactFunctor_mk₀, Ext.mk₀_comp_mk₀, Function.comp_apply,
        Adjunction.homEquiv_counit]
    refine (Function.Bijective.of_comp_iff _ (Ext.mk₀_bijective _ _)).1 ?_
    rw [h1]
    exact (Ext.mk₀_bijective _ _).comp (adj.homEquiv A G).symm.bijective

namespace SGA.SGA4.ExposeXI

/-- An open set which contains the images of all complex points is everything. -/
theorem eq_univ_of_complexPoints {X : Scheme.{0}} (x : X ⟶ Spec (.of ℂ)) [LocallyOfFiniteType x] (O : Set X)
    (hO : IsOpen O) (h : ∀ u : ComplexPoints x, u.hom (default : Spec (.of ℂ)) ∈ O) : O = Set.univ := by
  by_contra hne
  -- a point outside, and an affine neighbourhood
  obtain ⟨w, hw⟩ := (Set.ne_univ_iff_exists_notMem O).1 hne
  obtain ⟨W, hW, hwW, -⟩ := exists_isAffineOpen_mem_and_subset (X := X) (x := w) (U := ⊤) trivial
  let A : Type := Γ(X, W)
  let j : Spec (.of A) ⟶ X := hW.fromSpec
  let Z : Set (PrimeSpectrum A) := j ⁻¹' Oᶜ
  have hZ : IsClosed Z := hO.isClosed_compl.preimage j.continuous
  let I : Ideal A := PrimeSpectrum.vanishingIdeal Z
  let i : Spec (.of (A ⧸ I)) ⟶ Spec (.of A) := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))
  have hrange : Set.range i = Z := by
    have h1 : Set.range (PrimeSpectrum.comap (Ideal.Quotient.mk I)) = PrimeSpectrum.zeroLocus (I : Set A) := by
      rw [range_comap_of_surjective _ _ Ideal.Quotient.mk_surjective, Ideal.mk_ker]
    refine h1.trans ?_
    rw [PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure, hZ.closure_eq]
  obtain ⟨w', hw'⟩ : w ∈ Set.range j := by
    rw [hW.range_fromSpec]
    exact hwW
  have hne' : Nonempty (Spec (.of (A ⧸ I))) := by
    have h1 : w' ∈ Set.range i := by
      rw [hrange]
      change j w' ∈ Oᶜ
      rw [hw']
      exact hw
    obtain ⟨r, -⟩ := h1
    exact ⟨r⟩
  have hi : LocallyOfFiniteType i := by
    have h1 : (Ideal.Quotient.mk I).FiniteType :=
      RingHom.FiniteType.of_surjective _ Ideal.Quotient.mk_surjective
    exact (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).2 h1
  have hj : LocallyOfFiniteType j := inferInstance
  have hz : LocallyOfFiniteType (i ≫ j ≫ x) := inferInstance
  obtain ⟨q⟩ := nonempty_of_locallyOfFiniteType (z := i ≫ j ≫ x)
  let u : ComplexPoints x := ComplexPoints.map (i ≫ j) (Category.assoc _ _ _) q
  have h1 := h u
  have h4 : i (q.hom default) ∈ Z := by
    rw [← hrange]
    exact ⟨_, rfl⟩
  exact h4 h1

variable {Y : Scheme.{0}} (y : Y ⟶ Spec (.of ℂ)) [LocallyOfFiniteType y]

/-- A sieve on an étale `Y`-scheme `U` is covering if every complex point of `U` comes from a member of the sieve. -/
theorem mem_smallEtaleTopology_of_points {U : Y.Etale} (T : Sieve U)
    (h : ∀ u : ComplexPoints (U.hom ≫ y), ∃ (V : Y.Etale) (f : V ⟶ U) (v : ComplexPoints (V.hom ≫ y)),
      T f ∧ etaleHomMap y f v = u) : T ∈ Y.smallEtaleTopology U := by
  have hUet : Etale U.hom := U.prop
  choose V f v hf hv using h
  refine Y.smallEtaleTopology.superset_covering ?_ (ofArrows_mem_smallEtaleTopology_iff f |>.2 ?_)
  · rw [Sieve.ofArrows, Sieve.generate_le_iff]
    rintro _ _ ⟨u⟩
    exact hf u
  · refine eq_univ_of_complexPoints (U.hom ≫ y) _ (isOpen_iUnion fun u => ?_) fun u => ?_
    · have h1 : Etale ((f u).left ≫ U.hom) := by
        rw [MorphismProperty.Over.w (f u)]
        exact (V u).prop
      have h2 : Etale (f u).left := Etale.of_comp (f u).left U.hom
      exact (f u).left.isOpenMap.isOpen_range
    · refine Set.mem_iUnion.2 ⟨u, (v u).hom default, ?_⟩
      have h2 : (etaleHomMap y (f u) (v u)).hom (default : Spec (.of ℂ)) = u.hom default := by rw [hv u]
      exact h2

/-! ### Acyclic sheaves for the direct image -/

/-- The classes of positive degree on étale schemes with coefficients in `G` vanish étale locally: `R^q ε_* G = 0` for
`q > 0`. -/
def IsEffaceable (G : AnSheaf y) : Prop :=
  ∀ (q : ℕ) (_ : 0 < q) (U : Y.Etale) (ξ : Ext.{1} ((freeSectionsFunctor y).obj U) G q)
    (u : ComplexPoints (U.hom ≫ y)), ∃ (V : Y.Etale) (f : V ⟶ U) (v : ComplexPoints (V.hom ≫ y)),
      etaleHomMap y f v = u ∧ (Ext.mk₀ ((freeSectionsFunctor y).map f)).comp ξ (zero_add q) = 0

omit [LocallyOfFiniteType y] in
theorem isEffaceable_of_injective (J : AnSheaf y) [Injective J] : IsEffaceable y J := by
  intro q hq U ξ u
  obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne'
  refine ⟨U, 𝟙 U, u, etaleHomMap_id y U u, ?_⟩
  rw [Ext.eq_zero_of_injective ξ, Ext.comp_zero]

omit [LocallyOfFiniteType y] in
theorem IsEffaceable.X₃ {T : ShortComplex (AnSheaf y)} (hT : T.ShortExact) (h₁ : IsEffaceable y T.X₁)
    (h₂ : IsEffaceable y T.X₂) : IsEffaceable y T.X₃ := by
  intro q hq U ξ u
  obtain ⟨V, f, v, hv, hf⟩ := h₁ (q + 1) q.succ_pos U (ξ.comp hT.extClass rfl) u
  rw [← Ext.comp_assoc (h₁₂ := zero_add q) (h₂₃ := rfl) (h := by omega)] at hf
  obtain ⟨η, hη⟩ := Ext.covariant_sequence_exact₃ _ hT _ rfl hf
  obtain ⟨V', f', v', hv', hf'⟩ := h₂ q hq V η v
  refine ⟨V', f' ≫ f, v', by rw [etaleHomMap_comp, hv', hv], ?_⟩
  rw [Functor.map_comp, ← Ext.mk₀_comp_mk₀_assoc, ← hη, ← Ext.comp_assoc_of_third_deg_zero, hf',
    Ext.zero_comp]

/-- If `R¹ ε_* T₁ = 0`, the direct images of a short exact sequence `T` form a short exact sequence. -/
theorem shortExact_map_analyticDirectImage {T : ShortComplex (AnSheaf y)} (hT : T.ShortExact)
    (h₁ : IsEffaceable y T.X₁) : (T.map (analyticDirectImage y)).ShortExact := by
  have hmono : Mono ((analyticDirectImage y).map T.f) := by
    have := hT.mono_f
    infer_instance
  have hex : (T.map (analyticDirectImage y)).Exact :=
    hT.exact.map_of_mono_of_preservesKernel _ hT.mono_f inferInstance
  have hepi : Epi ((analyticDirectImage y).map T.g) := by
    refine (Sheaf.isLocallySurjective_iff_epi' AddCommGrpCat.{1} ((analyticDirectImage y).map T.g)).1 ?_
    refine ⟨fun {U} t => ?_⟩
    refine mem_smallEtaleTopology_of_points y _ fun u => ?_
    let φ : (freeSectionsFunctor y).obj U ⟶ T.X₃ := t
    obtain ⟨V, f, v, hv, hf⟩ := h₁ 1 one_pos U ((Ext.mk₀ φ).comp hT.extClass (zero_add 1)) u
    rw [Ext.mk₀_comp_mk₀_assoc] at hf
    obtain ⟨η, hη⟩ := Ext.covariant_sequence_exact₃ _ hT _ (zero_add 1) hf
    obtain ⟨ψ, rfl⟩ := (Ext.mk₀_bijective _ _).2 η
    rw [Ext.mk₀_comp_mk₀] at hη
    have hη' : ψ ≫ T.g = (freeSectionsFunctor y).map f ≫ φ := (Ext.mk₀_bijective _ _).1 hη
    exact ⟨V, f, v, ⟨ψ, hη'⟩, hv⟩
  exact ShortComplex.ShortExact.mk' hex hmono hepi

/-! ### The edge map -/

/-- The inverse image is additive and exact; the map `Extⁿ(A, ε_* G) → Extⁿ(ε^* A, G)`. -/
noncomputable def edgeMap (A : EtSheaf Y) (G : AnSheaf y) (n : ℕ) :
    Ext.{1} A ((analyticDirectImage y).obj G) n →+ Ext.{1} ((analyticInverseImage y).obj A) G n :=
  ((Ext.mk₀ ((analyticAdjunction y).counit.app G)).postcomp _ (add_zero n)).comp
    ((analyticInverseImage y).mapExtAddHom A ((analyticDirectImage y).obj G) n)

theorem edgeMap_apply (A : EtSheaf Y) (G : AnSheaf y) (n : ℕ)
    (x : Ext.{1} A ((analyticDirectImage y).obj G) n) :
    edgeMap y A G n x = (x.mapExactFunctor (analyticInverseImage y)).comp
      (Ext.mk₀ ((analyticAdjunction y).counit.app G)) (add_zero n) := rfl

/-- If `R^q ε_* G = 0` for all `q > 0`, then `Extⁿ(A, ε_* G) = Extⁿ(ε^* A, G)`. -/
theorem edgeMap_bijective (A : EtSheaf Y) (n : ℕ) (G : AnSheaf y) (hG : IsEffaceable y G) :
    Function.Bijective (edgeMap y A G n) := by
  exact CategoryTheory.Abelian.Ext.edge_bijective (analyticAdjunction y) (IsEffaceable y)
    (fun J _ => isEffaceable_of_injective y J) (fun hS h₁ h₂ => IsEffaceable.X₃ y hS h₁ h₂)
    (fun hS h₁ => shortExact_map_analyticDirectImage y hS h₁) A n G hG

end SGA.SGA4.ExposeXI
