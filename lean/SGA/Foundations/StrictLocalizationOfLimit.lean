/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.Algebra.Category.Ring.FilteredColimits
import SGA.Foundations.StrictLocalizationFunctorial
import SGA.Foundations.StrictLocalizationLift

/-!
# The strict localization of a limit of schemes

Let `X = lim Xᵢ` be a cofiltered limit of schemes and `x̄` a geometric point of `X` with values in a separably closed field. Then the strict
localization of `X` at `x̄` is the limit of the strict localizations of the `Xᵢ` at the images `x̄ᵢ` of `x̄` (compare EGA IV 18.8; this is the
limit argument of SGA 4 XV 1.3).

* `Scheme.Hom.strictLocalizationHom h ξ₁ ξ₂ e`: the map of strict localizations along `h : X ⟶ Y`, for geometric points with `e : ξ₁ ≫ h = ξ₂`.
* `Scheme.Hom.strictLocalizationDiagram c ξ`: the diagram `i ↦ Spec 𝒪^{sh}_{Xᵢ, x̄ᵢ}`, and `Scheme.Hom.strictLocalizationCone c ξ`, the cone with
  vertex `Spec 𝒪^{sh}_{X, x̄}`.
* `Scheme.Hom.isLimitStrictLocalizationCone`: this cone is a limit.

No hypothesis is put on the transition maps.

How it works: the colimit `A` of the rings `𝒪^{sh}_{Xᵢ, x̄ᵢ}` is a henselian local ring. Its residue field is separably closed, so it contains the
separable closure of the residue field of `x`. By the universal property of strict localizations, `A` and `𝒪^{sh}_{X, x̄}` map to each other, and the
two maps are inverse to each other.
-/

universe u

open CategoryTheory Limits Opposite IsLocalRing Polynomial

noncomputable section

-- As in `SGA.Foundations.StrictLocalizationFunctorial`.
set_option backward.isDefEq.respectTransparency false

namespace AlgebraicGeometry.Scheme.Hom

variable {Ω : Type u} [Field Ω]

section Hom

variable {X Y Z : Scheme.{u}}

/-- Along `h : X ⟶ Y`, with geometric points `ξ₁` of `X` and `ξ₂ = ξ₁ ≫ h` of `Y`, there is exactly one map of strict localizations over `h`
which is compatible with the geometric points. -/
lemma existsUnique_strictLocalizationHom (h : X ⟶ Y) (ξ₁ : Spec (.of Ω) ⟶ X) (ξ₂ : Spec (.of Ω) ⟶ Y) (e : ξ₁ ≫ h = ξ₂) :
    ∃! φ : Spec ξ₁.strictLocalization ⟶ Spec ξ₂.strictLocalization,
      φ ≫ ξ₂.fromSpecStrictLocalization = ξ₁.fromSpecStrictLocalization ≫ h ∧
        ξ₁.toSpecStrictLocalization ≫ φ = ξ₂.toSpecStrictLocalization := by
  subst e
  exact ⟨h.strictLocalizationMap ξ₁, ⟨strictLocalizationMap_fromSpecStrictLocalization ξ₁ h,
    toSpecStrictLocalization_strictLocalizationMap ξ₁ h⟩, fun φ hφ ↦ eq_strictLocalizationMap ξ₁ h hφ.1 hφ.2⟩

/-- The map of strict localizations along `h : X ⟶ Y`, for geometric points with `ξ₁ ≫ h = ξ₂`. It is `strictLocalizationMap` when
`ξ₂` is `ξ₁ ≫ h`; here `ξ₂` may be any morphism equal to it. -/
def strictLocalizationHom (h : X ⟶ Y) (ξ₁ : Spec (.of Ω) ⟶ X) (ξ₂ : Spec (.of Ω) ⟶ Y) (e : ξ₁ ≫ h = ξ₂) :
    Spec ξ₁.strictLocalization ⟶ Spec ξ₂.strictLocalization :=
  (existsUnique_strictLocalizationHom h ξ₁ ξ₂ e).exists.choose

variable (h : X ⟶ Y) (ξ₁ : Spec (.of Ω) ⟶ X) (ξ₂ : Spec (.of Ω) ⟶ Y) (e : ξ₁ ≫ h = ξ₂)

@[reassoc]
lemma strictLocalizationHom_fromSpecStrictLocalization :
    h.strictLocalizationHom ξ₁ ξ₂ e ≫ ξ₂.fromSpecStrictLocalization = ξ₁.fromSpecStrictLocalization ≫ h :=
  (existsUnique_strictLocalizationHom h ξ₁ ξ₂ e).exists.choose_spec.1

@[reassoc]
lemma toSpecStrictLocalization_strictLocalizationHom :
    ξ₁.toSpecStrictLocalization ≫ h.strictLocalizationHom ξ₁ ξ₂ e = ξ₂.toSpecStrictLocalization :=
  (existsUnique_strictLocalizationHom h ξ₁ ξ₂ e).exists.choose_spec.2

/-- A map of strict localizations over `h` which is compatible with the geometric points is `strictLocalizationHom`. -/
lemma eq_strictLocalizationHom {φ : Spec ξ₁.strictLocalization ⟶ Spec ξ₂.strictLocalization}
    (h₁ : φ ≫ ξ₂.fromSpecStrictLocalization = ξ₁.fromSpecStrictLocalization ≫ h)
    (h₂ : ξ₁.toSpecStrictLocalization ≫ φ = ξ₂.toSpecStrictLocalization) : φ = h.strictLocalizationHom ξ₁ ξ₂ e :=
  (existsUnique_strictLocalizationHom h ξ₁ ξ₂ e).unique ⟨h₁, h₂⟩
    ⟨strictLocalizationHom_fromSpecStrictLocalization h ξ₁ ξ₂ e, toSpecStrictLocalization_strictLocalizationHom h ξ₁ ξ₂ e⟩

end Hom

section Limit

variable {I : Type u} [Category.{u} I] {D : I ⥤ Scheme.{u}} (c : Cone D) (ξ : Spec (.of Ω) ⟶ c.pt)

lemma comp_π_app_comp_map {i j : I} (g : i ⟶ j) : (ξ ≫ c.π.app i) ≫ D.map g = ξ ≫ c.π.app j := by
  rw [Category.assoc, c.w]

/-- The rings `𝒪^{sh}_{Dᵢ, ξ ≫ πᵢ}`, as a diagram on `Iᵒᵖ`. -/
@[simps]
def strictLocalizationRingDiagram : Iᵒᵖ ⥤ CommRingCat.{u} where
  obj i := (ξ ≫ c.π.app i.unop).strictLocalization
  map {i j} g := Spec.preimage ((D.map g.unop).strictLocalizationHom _ _ (comp_π_app_comp_map c ξ g.unop))
  map_id i := Spec.map_injective (by
    rw [Spec.map_preimage, Spec.map_id]
    exact (eq_strictLocalizationHom _ _ _ _ (by simp) (by simp)).symm)
  map_comp {i j k} f g := Spec.map_injective (by
    rw [Spec.map_comp, Spec.map_preimage, Spec.map_preimage, Spec.map_preimage]
    refine (eq_strictLocalizationHom _ _ _ _ ?_ ?_).symm
    · rw [Category.assoc, strictLocalizationHom_fromSpecStrictLocalization, strictLocalizationHom_fromSpecStrictLocalization_assoc, unop_comp,
        D.map_comp]
    · rw [toSpecStrictLocalization_strictLocalizationHom_assoc, toSpecStrictLocalization_strictLocalizationHom])

instance (i : Iᵒᵖ) : HenselianLocalRing ((strictLocalizationRingDiagram c ξ).obj i) :=
  inferInstanceAs (HenselianLocalRing (ξ ≫ c.π.app i.unop).strictLocalization)

/-- The schemes `Spec 𝒪^{sh}_{Dᵢ, ξ ≫ πᵢ}`, as a diagram on `I`. -/
def strictLocalizationDiagram : I ⥤ Scheme.{u} :=
  (strictLocalizationRingDiagram c ξ).rightOp ⋙ Scheme.Spec

lemma strictLocalizationDiagram_obj (i : I) :
    (strictLocalizationDiagram c ξ).obj i = Spec (ξ ≫ c.π.app i).strictLocalization :=
  rfl

lemma strictLocalizationDiagram_map_eq {i j : I} (g : i ⟶ j) :
    (strictLocalizationDiagram c ξ).map g = Spec.map ((strictLocalizationRingDiagram c ξ).map g.op) :=
  rfl

lemma strictLocalizationDiagram_map {i j : I} (g : i ⟶ j) :
    (strictLocalizationDiagram c ξ).map g = (D.map g).strictLocalizationHom _ _ (comp_π_app_comp_map c ξ g) :=
  Spec.map_preimage _

/-- The cone of the maps `Spec 𝒪^{sh}_{X, ξ} ⟶ Spec 𝒪^{sh}_{Dᵢ, ξ ≫ πᵢ}`. -/
@[simps]
def strictLocalizationCone : Cone (strictLocalizationDiagram c ξ) where
  pt := Spec ξ.strictLocalization
  π.app i := (c.π.app i).strictLocalizationHom ξ (ξ ≫ c.π.app i) rfl
  π.naturality i j g := by
    simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.id_comp]
    rw [strictLocalizationDiagram_map]
    refine (eq_strictLocalizationHom (c.π.app j) ξ (ξ ≫ c.π.app j) rfl ?_ ?_).symm
    · rw [Category.assoc, strictLocalizationHom_fromSpecStrictLocalization, strictLocalizationHom_fromSpecStrictLocalization_assoc, c.w]
    · rw [toSpecStrictLocalization_strictLocalizationHom_assoc, toSpecStrictLocalization_strictLocalizationHom]

/-- The points `𝒪^{sh}_{Dᵢ, ξ ≫ πᵢ} → Ω`, as a cocone. -/
@[simps]
def strictLocalizationPointCocone : Cocone (strictLocalizationRingDiagram c ξ) where
  pt := CommRingCat.of Ω
  ι.app i := (ξ ≫ c.π.app i.unop).strictLocalizationToField
  ι.naturality i j g := by
    simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.comp_id]
    apply Spec.map_injective
    rw [Spec.map_comp, strictLocalizationRingDiagram_map, Spec.map_preimage]
    exact toSpecStrictLocalization_strictLocalizationHom _ _ _ _

/-- The colimit of the rings `𝒪^{sh}_{Dᵢ, ξ ≫ πᵢ}`. -/
abbrev strictLocalizationColimit : CommRingCat.{u} :=
  colimit (strictLocalizationRingDiagram c ξ)

/-- The point `colim 𝒪^{sh}_{Dᵢ, ξ ≫ πᵢ} → Ω`. -/
def strictLocalizationColimitToField : strictLocalizationColimit c ξ ⟶ CommRingCat.of Ω :=
  colimit.desc _ (strictLocalizationPointCocone c ξ)

@[simp]
lemma strictLocalizationColimitToField_ι (i : Iᵒᵖ) (b : (ξ ≫ c.π.app i.unop).strictLocalization) :
    strictLocalizationColimitToField c ξ (colimit.ι (strictLocalizationRingDiagram c ξ) i b) = (ξ ≫ c.π.app i.unop).strictLocalizationToField b := by
  rw [← ConcreteCategory.comp_apply, strictLocalizationColimitToField, colimit.ι_desc]
  rfl

lemma ι_comp_strictLocalizationColimitToField (i : Iᵒᵖ) :
    colimit.ι (strictLocalizationRingDiagram c ξ) i ≫ strictLocalizationColimitToField c ξ = (ξ ≫ c.π.app i.unop).strictLocalizationToField :=
  colimit.ι_desc _ _

/-- For a local homomorphism to a field, the kernel is the maximal ideal. -/
private lemma map_eq_zero_iff_mem {A K : Type*} [CommRing A] [IsLocalRing A] [Field K] (φ : A →+* K) [IsLocalHom φ] (a : A) :
    φ a = 0 ↔ a ∈ maximalIdeal A := by
  rw [mem_maximalIdeal, mem_nonunits_iff, ← isUnit_map_iff φ, isUnit_iff_ne_zero, not_not]

variable [IsCofiltered I]

lemma exists_ι_eq (a : strictLocalizationColimit c ξ) :
    ∃ (i : Iᵒᵖ) (b : (ξ ≫ c.π.app i.unop).strictLocalization), colimit.ι (strictLocalizationRingDiagram c ξ) i b = a :=
  Concrete.colimit_exists_rep _ a

lemma range_ι_subset {i j : Iᵒᵖ} (g : i ⟶ j) :
    Set.range (colimit.ι (strictLocalizationRingDiagram c ξ) i) ⊆ Set.range (colimit.ι (strictLocalizationRingDiagram c ξ) j) := by
  rintro _ ⟨y, rfl⟩
  exact ⟨(strictLocalizationRingDiagram c ξ).map g y, by rw [← ConcreteCategory.comp_apply, colimit.w]⟩

/-- Finitely many elements of the colimit come from one ring of the diagram. -/
lemma exists_forall_mem_range (s : Finset (strictLocalizationColimit c ξ)) :
    ∃ i, ∀ a ∈ s, a ∈ Set.range (colimit.ι (strictLocalizationRingDiagram c ξ) i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨(IsFiltered.nonempty (C := Iᵒᵖ)).some, by simp⟩
  | insert a s _ ih =>
    obtain ⟨i, hi⟩ := ih
    obtain ⟨j, b, rfl⟩ := exists_ι_eq c ξ a
    refine ⟨IsFiltered.max i j, fun x hx ↦ ?_⟩
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact range_ι_subset c ξ (IsFiltered.rightToMax i j) ⟨b, rfl⟩
    · exact range_ι_subset c ξ (IsFiltered.leftToMax i j) (hi x hx)

/-- A polynomial over the colimit comes from one ring of the diagram, together with finitely many elements. -/
lemma exists_mem_lifts (p : Polynomial (strictLocalizationColimit c ξ)) (s : Finset (strictLocalizationColimit c ξ)) :
    ∃ i, p ∈ lifts (colimit.ι (strictLocalizationRingDiagram c ξ) i).hom ∧
      ∀ a ∈ s, a ∈ Set.range (colimit.ι (strictLocalizationRingDiagram c ξ) i) := by
  classical
  obtain ⟨i, hi⟩ := exists_forall_mem_range c ξ (s ∪ p.support.image p.coeff)
  refine ⟨i, (lifts_iff_coeff_lifts p).2 fun n ↦ ?_, fun a ha ↦ hi a (Finset.mem_union_left _ ha)⟩
  by_cases hn : n ∈ p.support
  · exact hi _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hn))
  · exact ⟨0, by rw [map_zero, notMem_support_iff.1 hn]⟩

lemma isUnit_iff_strictLocalizationColimitToField_ne_zero (a : strictLocalizationColimit c ξ) :
    IsUnit a ↔ strictLocalizationColimitToField c ξ a ≠ 0 := by
  refine ⟨fun h ↦ (h.map (strictLocalizationColimitToField c ξ).hom).ne_zero, fun h ↦ ?_⟩
  obtain ⟨i, b, rfl⟩ := exists_ι_eq c ξ a
  rw [strictLocalizationColimitToField_ι] at h
  exact ((isUnit_map_iff (ξ ≫ c.π.app i.unop).strictLocalizationToField.hom b).1 (Ne.isUnit h)).map _

/-- The colimit of the strict localizations is a local ring. -/
instance : IsLocalRing (strictLocalizationColimit c ξ) :=
  have : Nontrivial (strictLocalizationColimit c ξ) :=
    nontrivial_of_ne 1 0 fun h ↦ by simpa using congrArg (strictLocalizationColimitToField c ξ).hom h
  IsLocalRing.of_nonunits_add fun a b ha hb ↦ by
    rw [mem_nonunits_iff, isUnit_iff_strictLocalizationColimitToField_ne_zero, not_not] at ha hb ⊢
    rw [map_add, ha, hb, add_zero]

instance : IsLocalHom (strictLocalizationColimitToField c ξ).hom :=
  ⟨fun a ha ↦ (isUnit_iff_strictLocalizationColimitToField_ne_zero c ξ a).2 ha.ne_zero⟩

/-- The colimit of the strict localizations is a henselian local ring. -/
instance : HenselianLocalRing (strictLocalizationColimit c ξ) where
  is_henselian f hf a₀ h₁ h₂ := by
    obtain ⟨i, hfi, ha₀⟩ := exists_mem_lifts c ξ f {a₀}
    obtain ⟨b₀, rfl⟩ := ha₀ a₀ (Finset.mem_singleton_self _)
    obtain ⟨g, rfl, -, hg⟩ := lifts_and_degree_eq_and_monic hfi hf
    let φ := (colimit.ι (strictLocalizationRingDiagram c ξ) i).hom
    let ψ := (ξ ≫ c.π.app i.unop).strictLocalizationToField.hom
    have hφψ (y) : strictLocalizationColimitToField c ξ (φ y) = ψ y := strictLocalizationColimitToField_ι c ξ i y
    have hα (a) := map_eq_zero_iff_mem (strictLocalizationColimitToField c ξ).hom a
    rw [eval_map, eval₂_at_apply] at h₁
    rw [derivative_map, eval_map, eval₂_at_apply, isUnit_iff_strictLocalizationColimitToField_ne_zero] at h₂
    have k₁ : g.eval b₀ ∈ maximalIdeal ((strictLocalizationRingDiagram c ξ).obj i) := by
      have h : ψ (g.eval b₀) = 0 := by
        rw [← hφψ]
        exact (hα _).2 h₁
      exact (map_eq_zero_iff_mem ψ _).1 h
    have k₂ : IsUnit ((derivative g).eval b₀) := by
      have h : ψ ((derivative g).eval b₀) ≠ 0 := by
        rw [← hφψ]
        exact h₂
      exact (isUnit_map_iff ψ _).1 (Ne.isUnit h)
    obtain ⟨r, hr, hrb⟩ := HenselianLocalRing.is_henselian g hg b₀ k₁ k₂
    refine ⟨φ r, ?_, ?_⟩
    · rw [IsRoot, eval_map, eval₂_at_apply, hr.eq_zero, map_zero]
    · rw [← map_sub, ← hα]
      change strictLocalizationColimitToField c ξ (φ (r - b₀)) = 0
      rw [hφψ]
      exact (map_eq_zero_iff_mem ψ _).2 hrb

variable [IsSepClosed Ω]

/-- The residue field of the colimit is separably closed: a root of a monic separable polynomial whose coefficients are values of
`strictLocalizationColimitToField` is a value too. -/
lemma mem_range_of_isRoot {P : Polynomial Ω} (hP : P.Monic) (hs : P.Separable)
    (hc : ∀ n, P.coeff n ∈ Set.range (strictLocalizationColimitToField c ξ)) {y : Ω} (hy : P.IsRoot y) :
    y ∈ Set.range (strictLocalizationColimitToField c ξ) := by
  classical
  choose a ha using hc
  obtain ⟨i, -, hi⟩ := exists_mem_lifts c ξ 0 (P.support.image a)
  let ψ := (ξ ≫ c.π.app i.unop).strictLocalizationToField.hom
  have hP' : P ∈ lifts ψ := by
    refine (lifts_iff_coeff_lifts P).2 fun n ↦ ?_
    by_cases hn : n ∈ P.support
    · obtain ⟨b, hb⟩ := hi (a n) (Finset.mem_image_of_mem a hn)
      refine ⟨b, ?_⟩
      rw [← ha n, ← hb, strictLocalizationColimitToField_ι]
    · exact ⟨0, by rw [map_zero, notMem_support_iff.1 hn]⟩
  obtain ⟨Q, hQ, -, hQm⟩ := lifts_and_degree_eq_and_monic hP' hP
  let ρ := ResidueField.lift ψ
  let τ := IsLocalRing.residue (ξ ≫ c.π.app i.unop).strictLocalization
  have hρ : ρ.comp τ = ψ := ResidueField.lift_comp_residue ψ
  have hQ' : (Q.map τ).map ρ = P := by rw [map_map, hρ, hQ]
  have hsep : (Q.map τ).Separable := (separable_map ρ).1 (hQ' ▸ hs)
  have hy' : y ∈ ((Q.map τ).map ρ).roots := by
    rw [hQ']
    exact (mem_roots hP.ne_zero).2 hy
  rw [(IsSepClosed.splits_of_separable _ hsep).roots_map ρ] at hy'
  obtain ⟨r, -, rfl⟩ := Multiset.mem_map.1 hy'
  obtain ⟨z, rfl⟩ := IsLocalRing.residue_surjective r
  refine ⟨colimit.ι (strictLocalizationRingDiagram c ξ) i z, ?_⟩
  rw [strictLocalizationColimitToField_ι]
  exact (RingHom.congr_fun hρ z).symm

attribute [local instance] residueFieldAlgebra stalkAlgebra isScalarTower_stalkAlgebra in
/-- The values of the point of `𝒪^{sh}_{X, ξ}` are values of the point of the colimit: they are separable over the residue field at the image of
`ξ`, whose image in `Ω` consists of values of the point of the colimit. -/
lemma strictLocalizationToField_mem_range_colimit (g : Spec (strictLocalizationColimit c ξ) ⟶ c.pt)
    (hg : Spec.map (strictLocalizationColimitToField c ξ) ≫ g = ξ) (z : ξ.strictLocalization) :
    ξ.strictLocalizationToField z ∈ Set.range (strictLocalizationColimitToField c ξ) := by
  let A := strictLocalizationColimit c ξ
  let α := strictLocalizationColimitToField c ξ
  have hgx : g (closedPoint A) = ξ.imagePoint :=
    calc g (closedPoint A) = (Spec.map α ≫ g) (closedPoint Ω) := by rw [Scheme.Hom.comp_apply, Spec_closedPoint]
      _ = ξ.imagePoint := by rw [hg, ξ.apply_eq_imagePoint]
  obtain ⟨β, -, hβ⟩ := Scheme.exists_SpecMap_fromSpecStalk_eq g hgx
  have hαβ : β ≫ α = CommRingCat.ofHom (algebraMap (c.pt.presheaf.stalk ξ.imagePoint) Ω) := by
    apply Scheme.SpecMap_comp_fromSpecStalk_injective
    rw [SpecMap_algebraMap_fromSpecStalk, Spec.map_comp, Category.assoc, hβ, hg]
  let k := ResidueField (c.pt.presheaf.stalk ξ.imagePoint)
  have hy : IsSeparable k (ξ.strictLocalizationToField z) :=
    mem_separableClosure_iff.1 (StrictHenselization.pointHom_mem_separableClosure (R := c.pt.presheaf.stalk ξ.imagePoint) (K := Ω) z)
  have hk (x : k) : algebraMap k Ω x ∈ Set.range α := by
    obtain ⟨r, rfl⟩ := IsLocalRing.residue_surjective x
    refine ⟨β r, ?_⟩
    rw [← IsLocalRing.ResidueField.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
    exact ConcreteCategory.congr_hom hαβ r
  refine mem_range_of_isRoot c ξ ((minpoly.monic hy.isIntegral).map (algebraMap k Ω)) (Polynomial.Separable.map (f := algebraMap k Ω) hy)
    (fun n ↦ ?_) ?_
  · rw [coeff_map]
    exact hk _
  · rw [IsRoot, eval_map_algebraMap]
    exact minpoly.aeval k _

/-- The morphism `Spec (colim 𝒪^{sh}_{Dᵢ, ξ ≫ πᵢ}) ⟶ X`, given by the maps `Spec 𝒪^{sh}_{Dᵢ, ξ ≫ πᵢ} ⟶ Dᵢ`. -/
def strictLocalizationColimitCone : Cone D where
  pt := Spec (strictLocalizationColimit c ξ)
  π.app i := Spec.map (colimit.ι (strictLocalizationRingDiagram c ξ) (op i)) ≫ (ξ ≫ c.π.app i).fromSpecStrictLocalization
  π.naturality i j g := by
    simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.id_comp]
    rw [Category.assoc, ← strictLocalizationHom_fromSpecStrictLocalization (D.map g) _ _
      (comp_π_app_comp_map c ξ g), ← strictLocalizationDiagram_map, ← Category.assoc]
    congr 1
    rw [strictLocalizationDiagram_map_eq, ← Spec.map_comp, colimit.w]

/-- **The strict localization of a limit is the limit of the strict localizations.** Let `X` be the limit of a cofiltered diagram `D` of schemes
and `ξ` a geometric point of `X`, with values in a separably closed field. Then `Spec 𝒪^{sh}_{X, ξ}` is the limit of the schemes
`Spec 𝒪^{sh}_{Dᵢ, ξ ≫ πᵢ}`. -/
def isLimitStrictLocalizationCone (hc : IsLimit c) : IsLimit (strictLocalizationCone c ξ) := by
  let R := strictLocalizationRingDiagram c ξ
  let α := strictLocalizationColimitToField c ξ
  let hL := isLimitOfPreserves Scheme.Spec (isLimitConeRightOpOfCocone R (colimit.isColimit R))
  let L := Scheme.Spec.mapCone (coneRightOpOfCocone (colimit.cocone R))
  have hLπ (i : I) : L.π.app i = Spec.map (colimit.ι R (op i)) := rfl
  let g : Spec (strictLocalizationColimit c ξ) ⟶ c.pt := hc.lift (strictLocalizationColimitCone c ξ)
  have hgπ (i : I) : g ≫ c.π.app i = Spec.map (colimit.ι R (op i)) ≫ (ξ ≫ c.π.app i).fromSpecStrictLocalization :=
    hc.fac _ i
  have hαι (i : I) : Spec.map α ≫ Spec.map (colimit.ι R (op i)) = (ξ ≫ c.π.app i).toSpecStrictLocalization := by
    rw [← Spec.map_comp, ι_comp_strictLocalizationColimitToField]
    rfl
  have hg : Spec.map α ≫ g = ξ := hc.hom_ext fun i ↦ by
    rw [Category.assoc, hgπ, ← Category.assoc, hαι, toSpecStrictLocalization_fromSpecStrictLocalization]
  have hex := ξ.existsUnique_lift_strictLocalization α g hg (strictLocalizationToField_mem_range_colimit c ξ g hg)
  let ψ := hex.exists.choose
  have hψ₁ : ψ ≫ ξ.fromSpecStrictLocalization = g := hex.exists.choose_spec.1
  have hψ₂ : Spec.map α ≫ ψ = ξ.toSpecStrictLocalization := hex.exists.choose_spec.2
  let κ := hL.lift (strictLocalizationCone c ξ)
  have hκπ (i : I) : κ ≫ Spec.map (colimit.ι R (op i)) = (c.π.app i).strictLocalizationHom ξ (ξ ≫ c.π.app i) rfl :=
    hL.fac _ i
  -- `ψ ≫ πᵢ` is `Spec` of the map to the colimit, by the universal property of `𝒪^{sh}_{Dᵢ, ξ ≫ πᵢ}`
  have hψπ (i : I) : ψ ≫ (c.π.app i).strictLocalizationHom ξ (ξ ≫ c.π.app i) rfl = Spec.map (colimit.ι R (op i)) := by
    have hgi : Spec.map α ≫ Spec.map (colimit.ι R (op i)) ≫ (ξ ≫ c.π.app i).fromSpecStrictLocalization = ξ ≫ c.π.app i := by
      rw [← Category.assoc, hαι, toSpecStrictLocalization_fromSpecStrictLocalization]
    refine ((ξ ≫ c.π.app i).existsUnique_lift_strictLocalization α _ hgi (fun z ↦ ⟨colimit.ι R (op i) z, ?_⟩)).unique ⟨?_, ?_⟩ ⟨rfl, hαι i⟩
    · exact strictLocalizationColimitToField_ι c ξ (op i) z
    · rw [Category.assoc, strictLocalizationHom_fromSpecStrictLocalization, ← Category.assoc, hψ₁, hgπ]
    · rw [← Category.assoc, hψ₂, toSpecStrictLocalization_strictLocalizationHom]
  have hκg : κ ≫ g = ξ.fromSpecStrictLocalization := hc.hom_ext fun i ↦ by
    rw [Category.assoc, hgπ, ← Category.assoc, hκπ, strictLocalizationHom_fromSpecStrictLocalization]
  have htκ : ξ.toSpecStrictLocalization ≫ κ = Spec.map α := hL.hom_ext fun i ↦ by
    rw [Category.assoc, hLπ, hκπ, toSpecStrictLocalization_strictLocalizationHom, hαι]
  have h₁ : κ ≫ ψ = 𝟙 _ := ξ.eq_id_of_strictLocalization (by rw [Category.assoc, hψ₁, hκg])
    (by rw [← Category.assoc, htκ, hψ₂])
  have h₂ : ψ ≫ κ = 𝟙 _ := hL.hom_ext fun i ↦ by
    rw [Category.assoc, hLπ, hκπ, hψπ, Category.id_comp]
  refine hL.ofIsoLimit (Cone.ext ⟨ψ, κ, h₂, h₁⟩ fun i ↦ ?_)
  exact (hψπ i).symm

end Limit

end AlgebraicGeometry.Scheme.Hom
