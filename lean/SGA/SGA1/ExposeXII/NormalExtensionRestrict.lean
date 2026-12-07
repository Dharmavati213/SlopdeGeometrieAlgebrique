/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXII.NormalExtensionLarger

/-!
# Normal extensions: restriction to an open subspace

* `nonempty_normalExtension_restrict`: the restriction of a normal extension to an open subspace.
* `NormalExtension.nonempty_of_iso`: a normal extension of `U'` is a normal extension of every space isomorphic to `U'`.
* `interior_preimage_of_isLocalIsomorphism`: the inverse image, by a local isomorphism, of a set without interior points.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace AlgebraicGeometry Topology Filter AnalyticGeometry
  LocallyRingedSpace

namespace SGA.SGA1.ExposeXII

/-- The inverse image, by a local isomorphism, of a set without interior points has no interior points. -/
lemma interior_preimage_of_isLocalIsomorphism {A B : LocallyRingedSpace.{0}} {p : A ⟶ B} (hp : IsLocalIsomorphism p) {Y : Set B}
    (hY : interior Y = ∅) : interior (p.base ⁻¹' Y) = ∅ := by
  by_contra hne
  obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr hne
  have h1 : IsOpen (p.base '' interior (p.base ⁻¹' Y)) := isOpenMap_of_isLocalIsomorphism hp _ isOpen_interior
  have h2 : p.base '' interior (p.base ⁻¹' Y) ⊆ Y := by
    rintro _ ⟨y, hy, rfl⟩
    have h3 : y ∈ p.base ⁻¹' Y := interior_subset hy
    exact h3
  have h4 := interior_maximal h2 h1 ⟨x, hx, rfl⟩
  rw [hY] at h4
  exact h4

section

variable {X U' : LocallyRingedSpace.{0}} {s : X ⟶ specField ℂ} {r : U' ⟶ X} {Y : Set X} {hY : IsClosed Y}

/-- A normal extension of `U'` is a normal extension of every space isomorphic to `U'`. -/
theorem NormalExtension.nonempty_of_iso (E : NormalExtension s r hY) {s₂ : X ⟶ specField ℂ} (hs : s = s₂) {Y₂ : Set X}
    (hYY : Y = Y₂) {U₂ : LocallyRingedSpace.{0}} (i : U' ≅ U₂) {r₂ : U₂ ⟶ X} (hi : i.hom ≫ r₂ = r) (hY₂ : IsClosed Y₂) :
    Nonempty (NormalExtension s₂ r₂ hY₂) := by
  subst hs hYY
  exact ⟨
    { X' := E.X'
      p := E.p
      t2 := E.t2
      isAnalytic := E.isAnalytic
      isNormal := E.isNormal
      isFiniteCovering := E.isFiniteCovering
      e := E.e ≪≫ i
      e_comp := by rw [Iso.trans_hom, Category.assoc, hi, E.e_comp] }⟩

/-- A finite map whose part over the complement of `Y` is dense is a finite covering if this part is. -/
lemma isFiniteCovering_of_part {X' : LocallyRingedSpace.{0}} {p : X' ⟶ X} (hp : IsFiniteMap p) (hY : IsClosed Y)
    (hdense : interior (p.base ⁻¹' Y) = ∅) (e : X'.restrict (partOver p hY).isOpenEmbedding ≅ U')
    (he : e.hom ≫ r = partOverι p hY ≫ p)
    (hcov : ∀ Y₁ : Set X, IsAnalyticSubset Y₁ → interior Y₁ = ∅ → interior (r.base ⁻¹' Y₁) = ∅) : IsFiniteCovering p := by
  refine ⟨hp, fun Y₁ hY₁ hY₁int ↦ ?_⟩
  by_contra hne
  have hne' : (interior (p.base ⁻¹' Y₁) ∩ (p.base ⁻¹' Y)ᶜ).Nonempty :=
    (interior_eq_empty_iff_dense_compl.mp hdense).inter_open_nonempty _ isOpen_interior (Set.nonempty_iff_ne_empty.mpr hne)
  obtain ⟨z, hz, hzY⟩ := hne'
  let N : Set (X'.restrict (partOver p hY).isOpenEmbedding) := (partOverι p hY).base ⁻¹' interior (p.base ⁻¹' Y₁)
  have hN : IsOpen N := isOpen_interior.preimage (partOverι p hY).base.hom.continuous
  have heo : LocallyRingedSpace.IsOpenImmersion e.hom := inferInstance
  have h1 : IsOpen (e.hom.base '' N) := heo.base_open.isOpenMap _ hN
  have h2 : e.hom.base '' N ⊆ r.base ⁻¹' Y₁ := by
    rintro _ ⟨z', hz', rfl⟩
    have h3 : (partOverι p hY).base z' ∈ p.base ⁻¹' Y₁ := interior_subset hz'
    change r.base (e.hom.base z') ∈ Y₁
    rw [← base_comp_apply, he]
    exact h3
  obtain ⟨z', rfl⟩ := exists_partOverι_eq hY z hzY
  have h4 := interior_maximal h2 h1 ⟨z', hz, rfl⟩
  rw [hcov Y₁ hY₁ hY₁int] at h4
  exact h4

/-- The restriction of a normal extension to an open subspace `X₁` of `X`. -/
theorem nonempty_normalExtension_restrict (E : NormalExtension s r hY) (hdense : interior (E.p.base ⁻¹' Y) = ∅)
    {X₁ U'₁ : LocallyRingedSpace.{0}} (ω : X₁ ⟶ X) [hω : LocallyRingedSpace.IsOpenImmersion ω] (u : U'₁ ⟶ U')
    [hu' : LocallyRingedSpace.IsOpenImmersion u] (r₁ : U'₁ ⟶ X₁) (hr₁ : r₁ ≫ ω = u ≫ r)
    (hu : Set.range u.base = r.base ⁻¹' Set.range ω.base) (hY₁ : IsClosed (ω.base ⁻¹' Y))
    (hcov : ∀ Y₁ : Set X₁, IsAnalyticSubset Y₁ → interior Y₁ = ∅ → interior (r₁.base ⁻¹' Y₁) = ∅) :
    Nonempty (NormalExtension (ω ≫ s) r₁ hY₁) := by
  let W : Opens E.X' := ⟨E.p.base ⁻¹' Set.range ω.base, hω.base_open.isOpen_range.preimage E.p.base.hom.continuous⟩
  let k := E.X'.ofRestrict W.isOpenEmbedding
  have hk : Set.range k.base = E.p.base ⁻¹' Set.range ω.base := TopologicalSpace.Opens.set_range_inclusion' W
  have hkr : Set.range (k ≫ E.p).base ⊆ Set.range ω.base := by
    rintro _ ⟨z, rfl⟩
    have h1 : k.base z ∈ Set.range k.base := ⟨z, rfl⟩
    rw [hk] at h1
    exact h1
  let p₁ := LocallyRingedSpace.IsOpenImmersion.lift ω (k ≫ E.p) hkr
  have hp₁ : p₁ ≫ ω = k ≫ E.p := LocallyRingedSpace.IsOpenImmersion.lift_fac _ _ _
  have hfin : IsFiniteMap p₁ := isFiniteMap_of_cartesian E.isFiniteCovering.isFiniteMap ω k p₁ hp₁ hk
  have hdense₁ : interior (p₁.base ⁻¹' (ω.base ⁻¹' Y)) = ∅ := by
    have h1 : p₁.base ⁻¹' (ω.base ⁻¹' Y) = k.base ⁻¹' (E.p.base ⁻¹' Y) := by
      ext z
      have h2 : ω.base (p₁.base z) = E.p.base (k.base z) := base_congr hp₁ z
      change ω.base (p₁.base z) ∈ Y ↔ E.p.base (k.base z) ∈ Y
      rw [h2]
    rw [h1]
    exact interior_preimage_of_isOpenImmersion k hdense
  -- the part over the complement of `Y`
  have hlr : Set.range (partOverι p₁ hY₁ ≫ k).base ⊆ Set.range (partOverι E.p hY).base := by
    rw [range_partOverι]
    rintro _ ⟨z, rfl⟩
    have h1 : ω.base (p₁.base ((partOverι p₁ hY₁).base z)) ∉ Y := z.2
    have h2 : ω.base (p₁.base ((partOverι p₁ hY₁).base z)) = E.p.base (k.base ((partOverι p₁ hY₁).base z)) := base_congr hp₁ _
    rw [h2] at h1
    exact h1
  let l := LocallyRingedSpace.IsOpenImmersion.lift (partOverι E.p hY) (partOverι p₁ hY₁ ≫ k) hlr
  have hl : l ≫ partOverι E.p hY = partOverι p₁ hY₁ ≫ k := LocallyRingedSpace.IsOpenImmersion.lift_fac _ _ _
  have hlo : LocallyRingedSpace.IsOpenImmersion l := LocallyRingedSpace.IsOpenImmersion.isOpenImmersion_lift _ _ _
  have hler : (l ≫ E.e.hom) ≫ r = partOverι p₁ hY₁ ≫ p₁ ≫ ω := by
    rw [Category.assoc, E.e_comp, reassoc_of% hl, hp₁]
  have hrange : Set.range (l ≫ E.e.hom).base = Set.range u.base := by
    rw [hu]
    ext z
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨p₁.base ((partOverι p₁ hY₁).base y), (base_congr hler y).symm⟩
    · rintro ⟨x, hx⟩
      let y := E.e.inv.base z
      have hy : E.e.hom.base y = z := base_congr E.e.inv_hom_id z
      have h1 : E.p.base ((partOverι E.p hY).base y) = r.base z := by
        rw [← hy]
        exact (base_congr E.e_comp y).symm
      have h2 : (partOverι E.p hY).base y ∈ E.p.base ⁻¹' Set.range ω.base := ⟨x, by rw [h1]; exact hx⟩
      rw [← hk] at h2
      obtain ⟨w, hw⟩ := h2
      have hwY : w ∈ partOver p₁ hY₁ := by
        change ω.base (p₁.base w) ∉ Y
        have h3 : ω.base (p₁.base w) = E.p.base (k.base w) := base_congr hp₁ w
        rw [h3, hw]
        exact y.2
      obtain ⟨w', rfl⟩ := exists_partOverι_eq hY₁ w hwY
      refine ⟨w', ?_⟩
      have h4 : (partOverι E.p hY).base (l.base w') = (partOverι E.p hY).base y := (base_congr hl w').trans hw
      have h5 : l.base w' = y := Subtype.ext h4
      rw [base_comp_apply, h5, hy]
  obtain ⟨e, he⟩ := exists_iso_of_range_eq (l ≫ E.e.hom) u hrange
  have hecomp : e.hom ≫ r₁ = partOverι p₁ hY₁ ≫ p₁ := by
    rw [← cancel_mono ω, Category.assoc, hr₁, reassoc_of% he, ← Category.assoc, hler, Category.assoc]
  have := E.t2
  exact ⟨
    { X' := E.X'.restrict W.isOpenEmbedding
      p := p₁
      t2 := t2Space_restrict W
      isAnalytic := by
        rw [← Category.assoc, hp₁, Category.assoc]
        exact E.isAnalytic.of_isOpenImmersion k
      isNormal := E.isNormal.of_isOpenImmersion k
      isFiniteCovering := isFiniteCovering_of_part hfin hY₁ hdense₁ e hecomp hcov
      e := e
      e_comp := hecomp }⟩

end

end SGA.SGA1.ExposeXII
