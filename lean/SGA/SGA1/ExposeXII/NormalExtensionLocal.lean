/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXII.NormalExtensionGluing

/-!
# SGA 1, XII.5.4: the problem is local on `X`

Let `X` be a Hausdorff analytic space over `ℂ`, `Y` a closed analytic subset with dense complement `U`, and `U'` a finite covering of `U`.
If `U'` extends to a normal finite covering near every point of `Y`, then `U'` extends to a normal finite covering of `X`
(`nonempty_normalExtension_of_local`). SGA says: "Uniqueness follows from 5.3. The problem of extending `U'` is therefore local on `X`."

* `IsAnalyticSubset.preimage`: the inverse image of an analytic subset is analytic.
* `extendsOver_of_normalExtension`: a normal finite covering of an open subset `W` that extends `U'` is the universal extension over `W`.
* `nonempty_normalExtension_of_extendsOver`: the gluing.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace AlgebraicGeometry Topology Filter AnalyticGeometry
  LocallyRingedSpace

namespace SGA.SGA1.ExposeXII

section Preliminaries

/-- The inverse image of an analytic subset is analytic. -/
lemma isAnalyticSubset_preimage {X X₁ : LocallyRingedSpace.{0}} (f : X₁ ⟶ X) {Y : Set X} (hY : IsAnalyticSubset Y) :
    IsAnalyticSubset (X := X₁) (f.base ⁻¹' Y) := by
  intro x
  obtain ⟨W, hxW, k, a, ha⟩ := hY (f.base x)
  refine ⟨(Opens.map f.base).obj W, hxW, k, fun i ↦ f.c.app (op W) (a i), fun y hy ↦ ?_⟩
  refine (ha (f.base y) hy).trans (forall_congr' fun i ↦ not_congr ?_)
  have e := LocallyRingedSpace.stalkMap_germ_apply f W y hy (a i)
  refine Iff.trans ⟨fun h ↦ h.map (f.stalkMap y).hom, fun h ↦ isUnit_of_map_unit (f.stalkMap y).hom _ h⟩ (iff_of_eq ?_)
  exact congrArg IsUnit e

/-- The inverse image of a set without interior points by an open immersion. -/
lemma interior_preimage_of_isOpenImmersion {X X₁ : LocallyRingedSpace.{0}} (f : X₁ ⟶ X)
    [hf : LocallyRingedSpace.IsOpenImmersion f] {Y : Set X} (hY : interior Y = ∅) : interior (f.base ⁻¹' Y) = ∅ := by
  by_contra hne
  obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr hne
  have h1 : IsOpen (f.base '' interior (f.base ⁻¹' Y)) := hf.base_open.isOpenMap _ isOpen_interior
  have h2 : f.base '' interior (f.base ⁻¹' Y) ⊆ Y := by
    rintro _ ⟨y, hy, rfl⟩
    have h3 : y ∈ f.base ⁻¹' Y := interior_subset hy
    exact h3
  have h4 := interior_maximal h2 h1 ⟨x, hx, rfl⟩
  rw [hY] at h4
  exact h4

/-- A closed map with finite fibres is a finite map. -/
lemma isFiniteMap_of_isClosedMap {X Z : LocallyRingedSpace.{0}} (p : Z ⟶ X) (hp : IsClosedMap p.base)
    (hfin : ∀ x, (p.base ⁻¹' {x}).Finite) : IsFiniteMap p :=
  ⟨isProperMap_iff_isClosedMap_and_compact_fibers.mpr ⟨p.base.hom.continuous, hp, fun x ↦ (hfin x).isCompact⟩, hfin⟩

end Preliminaries

section LocalExtension

variable {X U' : LocallyRingedSpace.{0}} {s : X ⟶ specField ℂ} {r : U' ⟶ X} {Y : Set X}

lemma exists_partIso {X₁ T : LocallyRingedSpace.{0}} (ω : X₁ ⟶ X) (hY : IsClosed Y) (hY₁ : IsClosed (ω.base ⁻¹' Y))
    (g₁ : T ⟶ X₁) : ∃ i : T.restrict (partOver (g₁ ≫ ω) hY).isOpenEmbedding ≅ T.restrict (partOver g₁ hY₁).isOpenEmbedding,
      i.hom ≫ partOverι g₁ hY₁ = partOverι (g₁ ≫ ω) hY := by
  refine exists_iso_of_range_eq _ _ ?_
  rw [range_partOverι, range_partOverι]
  rfl

/-- The part of `T` over the complement of `Y`, computed over `X` and over `X₁`. -/
def partIso {X₁ T : LocallyRingedSpace.{0}} (ω : X₁ ⟶ X) (hY : IsClosed Y) (hY₁ : IsClosed (ω.base ⁻¹' Y)) (g₁ : T ⟶ X₁) :
    T.restrict (partOver (g₁ ≫ ω) hY).isOpenEmbedding ≅ T.restrict (partOver g₁ hY₁).isOpenEmbedding :=
  (exists_partIso ω hY hY₁ g₁).choose

@[reassoc]
lemma partIso_hom_ι {X₁ T : LocallyRingedSpace.{0}} (ω : X₁ ⟶ X) (hY : IsClosed Y) (hY₁ : IsClosed (ω.base ⁻¹' Y))
    (g₁ : T ⟶ X₁) : (partIso ω hY hY₁ g₁).hom ≫ partOverι g₁ hY₁ = partOverι (g₁ ≫ ω) hY :=
  (exists_partIso ω hY hY₁ g₁).choose_spec

@[reassoc]
lemma partIso_inv_ι {X₁ T : LocallyRingedSpace.{0}} (ω : X₁ ⟶ X) (hY : IsClosed Y) (hY₁ : IsClosed (ω.base ⁻¹' Y))
    (g₁ : T ⟶ X₁) : (partIso ω hY hY₁ g₁).inv ≫ partOverι (g₁ ≫ ω) hY = partOverι g₁ hY₁ := by
  rw [Iso.inv_comp_eq, partIso_hom_ι]

/-- A normal finite covering of an open subspace `X₁` of `X` that extends the part of `U'` over `X₁` is the universal extension. -/
theorem extendsOver_of_normalExtension (hX : IsAnalyticSpaceOver ℂ X s) (hY : IsAnalyticSubset Y) (hint : interior Y = ∅)
    {X₁ U'₁ : LocallyRingedSpace.{0}} (ω : X₁ ⟶ X) [LocallyRingedSpace.IsOpenImmersion ω] (u : U'₁ ⟶ U')
    [LocallyRingedSpace.IsOpenImmersion u] (r₁ : U'₁ ⟶ X₁) (hr₁ : r₁ ≫ ω = u ≫ r)
    (hu : Set.range u.base = r.base ⁻¹' Set.range ω.base) (hY₁ : IsClosed (ω.base ⁻¹' Y))
    (E : NormalExtension (ω ≫ s) r₁ hY₁) {W : Opens X} (hW : (W : Set X) = Set.range ω.base) :
    ExtendsOver s r hY.isClosed W (E.p ≫ ω) ((partIso ω hY.isClosed hY₁ E.p).hom ≫ E.e.hom ≫ u) where
  isDenseNormal :=
    { isAnalytic := by
        rw [Category.assoc]
        exact E.isAnalytic
      isNormal := E.isNormal
      interior_preimage := E.isFiniteCovering.interior_preimage _ (isAnalyticSubset_preimage ω hY)
        (interior_preimage_of_isOpenImmersion ω hint) }
  base_mem z := by
    rw [← SetLike.mem_coe, hW]
    exact ⟨E.p.base z, rfl⟩
  comp := by
    rw [Category.assoc, Category.assoc, ← hr₁, reassoc_of% E.e_comp, partIso_hom_ι_assoc]
  existsUnique {T} g hg hgW v hv := by
    have hgr : Set.range g.base ⊆ Set.range ω.base := by
      rintro _ ⟨t, rfl⟩
      have := hgW t
      rwa [← SetLike.mem_coe, hW] at this
    obtain ⟨g₁, rfl⟩ : ∃ g₁ : T ⟶ X₁, g₁ ≫ ω = g :=
      ⟨LocallyRingedSpace.IsOpenImmersion.lift ω g hgr, LocallyRingedSpace.IsOpenImmersion.lift_fac _ _ _⟩
    have hvr : Set.range v.base ⊆ Set.range u.base := by
      rintro _ ⟨t, rfl⟩
      rw [hu]
      refine ⟨g₁.base ((partOverι (g₁ ≫ ω) hY.isClosed).base t), ?_⟩
      exact (base_congr hv t).symm
    let v₁ := LocallyRingedSpace.IsOpenImmersion.lift u v hvr
    have hv₁ : v₁ ≫ u = v := LocallyRingedSpace.IsOpenImmersion.lift_fac _ _ _
    let j := partIso ω hY.isClosed hY₁ g₁
    let jE := partIso ω hY.isClosed hY₁ E.p
    have hv₁r : (j.inv ≫ v₁) ≫ r₁ = partOverι g₁ hY₁ ≫ g₁ := by
      rw [← cancel_mono ω, Category.assoc, Category.assoc, hr₁, reassoc_of% hv₁, hv, partIso_inv_ι_assoc, Category.assoc]
    have hX₁ : IsAnalyticSpaceOver ℂ X₁ (ω ≫ s) := hX.of_isOpenImmersion ω
    have hT : IsAnalyticSpaceOver ℂ T (g₁ ≫ ω ≫ s) := by
      have := hg.isAnalytic
      rwa [Category.assoc] at this
    have := E.t2
    have hbij := bijective_restrict_of_isAnalyticSubset (p₁ := g₁) (p₂ := E.p) hX₁ hT E.isAnalytic E.isFiniteCovering.isFiniteMap
      hg.isNormal (isAnalyticSubset_preimage ω hY) hg.interior_preimage
    have hw : ((j.inv ≫ v₁) ≫ E.e.inv ≫ partOverι E.p hY₁) ≫ E.p = partOverι g₁ hY₁ ≫ g₁ := by
      rw [← hv₁r, Category.assoc, Category.assoc, Category.assoc, Category.assoc, ← E.e_comp, Iso.inv_hom_id_assoc]
    obtain ⟨⟨f, hf⟩, hfw⟩ := hbij.2 ⟨_, hw⟩
    have hfw' : partOverι g₁ hY₁ ≫ f = (j.inv ≫ v₁) ≫ E.e.inv ≫ partOverι E.p hY₁ := congrArg Subtype.val hfw
    -- the maps on the parts over the complement of `Y`
    have key (f' : T ⟶ E.X') (h : f' ≫ E.p ≫ ω = g₁ ≫ ω) :
        partMap hY.isClosed f' (E.p ≫ ω) (g₁ ≫ ω) h ≫ jE.hom ≫ partOverι E.p hY₁ = j.hom ≫ partOverι g₁ hY₁ ≫ f' := by
      rw [partIso_hom_ι, partMap_ι, partIso_hom_ι_assoc]
    refine ⟨f, ⟨by rw [← Category.assoc, hf], ?_⟩, ?_⟩
    · have e₁ : partMap hY.isClosed f (E.p ≫ ω) (g₁ ≫ ω) (by rw [← Category.assoc, hf]) ≫ jE.hom = v₁ ≫ E.e.inv := by
        rw [← cancel_mono (partOverι E.p hY₁), Category.assoc, key f, hfw', Category.assoc, Iso.hom_inv_id_assoc,
          Category.assoc]
      rw [reassoc_of% e₁, Iso.inv_hom_id_assoc, hv₁]
    · rintro f' ⟨hf', hf'v⟩
      have hf'p : f' ≫ E.p = g₁ := by
        rw [← cancel_mono ω, Category.assoc, hf']
      have e₂ : partMap hY.isClosed f' (E.p ≫ ω) (g₁ ≫ ω) hf' ≫ jE.hom = v₁ ≫ E.e.inv := by
        rw [← cancel_mono E.e.hom, ← cancel_mono u, Category.assoc, Category.assoc, Category.assoc, hf'v, Category.assoc,
          Iso.inv_hom_id_assoc, hv₁]
      have e₃ : partOverι g₁ hY₁ ≫ f' = (j.inv ≫ v₁) ≫ E.e.inv ≫ partOverι E.p hY₁ := by
        rw [← cancel_epi j.hom, ← key f' hf', reassoc_of% e₂, Category.assoc, Iso.hom_inv_id_assoc]
      have e₄ := hbij.1 (a₁ := ⟨f', hf'p⟩) (a₂ := ⟨f, hf⟩) (Subtype.ext (e₃.trans hfw'.symm))
      exact congrArg Subtype.val e₄

end LocalExtension

section Global

variable {X U' : LocallyRingedSpace.{0}} {s : X ⟶ specField ℂ} {r : U' ⟶ X} {Y : Set X} {hY : IsClosed Y} {ι : Type}
  {O : ι → Opens X} {Z : ι → LocallyRingedSpace.{0}} {a : ∀ i, Z i ⟶ X}
  {τ : ∀ i, (Z i).restrict (partOver (a i) hY).isOpenEmbedding ⟶ U'} (H : ∀ i, ExtendsOver s r hY (O i) (a i) (τ i))

open RepresentsAnalytic

/-- The map from the part of the glued space over the complement of `Y` to `U'`. -/
lemma exists_extensionGlued_part : ∃ σ : (extensionSpace H).restrict
    (partOver (extensionGlued H) hY).isOpenEmbedding ⟶ U', ∀ i,
      partMap hY (extensionι H i) (extensionGlued H) (a i) (ι_extensionGlued H i) ≫ σ = τ i := by
  let A := extensionGlued H
  let m (i : ι) := partMap hY (extensionι H i) A (a i) (ι_extensionGlued H i)
  have hmι (i : ι) : m i ≫ partOverι A hY = partOverι (a i) hY ≫ extensionι H i := partMap_ι _ _ _ _ _
  have hmo (i : ι) : LocallyRingedSpace.IsOpenImmersion (m i) :=
    LocallyRingedSpace.IsOpenImmersion.isOpenImmersion_lift _ _ _
  have hcov (z : (extensionSpace H).restrict (partOver A hY).isOpenEmbedding) :
      ∃ (i : ι) (y : (Z i).restrict (partOver (a i) hY).isOpenEmbedding), (m i).base y = z := by
    obtain ⟨i, y, hy⟩ := exists_extensionι_eq H ((partOverι A hY).base z)
    have hyY : y ∈ partOver (a i) hY := by
      change (a i).base y ∈ Yᶜ
      rw [← base_congr (ι_extensionGlued H i) y, base_comp_apply, hy]
      exact z.2
    obtain ⟨y', rfl⟩ := exists_partOverι_eq hY y hyY
    exact ⟨i, y', Subtype.ext ((base_congr (hmι i) y').trans hy)⟩
  obtain ⟨σ, hσ, -⟩ := LocallyRingedSpace.GlueData.existsUnique_hom_of_openCover m hcov τ fun i j ↦ by
    let P := pullback (m i) (m j)
    let p : P ⟶ _ := pullback.fst (m i) (m j)
    let q : P ⟶ _ := pullback.snd (m i) (m j)
    have hpq : p ≫ m i = q ≫ m j := pullback.condition
    -- the map to the overlap
    have hc : (p ≫ partOverι (a i) hY) ≫ extensionι H i = (q ≫ partOverι (a j) hY) ≫ extensionι H j := by
      rw [Category.assoc, Category.assoc, ← hmι, ← hmι, ← Category.assoc, ← Category.assoc, hpq]
    obtain ⟨l, hl₁, hl₂⟩ := exists_lift_overlap H _ _ hc
    -- it lies over the complement of `Y`
    have hr : Set.range l.base ⊆ Set.range (partOverι (overlapι a O i j ≫ a i) hY).base := by
      rw [range_partOverι]
      rintro _ ⟨x, rfl⟩
      change (a i).base ((l ≫ overlapι a O i j).base x) ∈ Yᶜ
      rw [hl₁]
      exact (p.base x).2
    let l' := LocallyRingedSpace.IsOpenImmersion.lift (partOverι (overlapι a O i j ≫ a i) hY) l hr
    have hl' : l' ≫ partOverι (overlapι a O i j ≫ a i) hY = l := LocallyRingedSpace.IsOpenImmersion.lift_fac _ _ _
    have h1 : l' ≫ partMap hY (overlapι a O i j) (a i) (overlapι a O i j ≫ a i) rfl = p := by
      rw [← cancel_mono (partOverι (a i) hY), Category.assoc, partMap_ι, ← Category.assoc, hl', hl₁]
    have h2 : l' ≫ partMap hY (extensionT H i j) (overlapι a O j i ≫ a j) (overlapι a O i j ≫ a i) (extensionT_comp H i j) ≫
        partMap hY (overlapι a O j i) (a j) (overlapι a O j i ≫ a j) rfl = q := by
      rw [← cancel_mono (partOverι (a j) hY), Category.assoc, Category.assoc, partMap_ι, partMap_ι_assoc, ← Category.assoc, hl',
        hl₂]
    change p ≫ τ i = q ≫ τ j
    rw [← h1, ← h2, Category.assoc, Category.assoc, Category.assoc, extensionT_part]
  exact ⟨σ, hσ⟩

include H in
/-- Extensions over the members of an open cover that are finite over them give a normal extension. -/
theorem nonempty_normalExtension_of_extendsOver [T2Space X.toPresheafedSpace] (hO : ∀ x, ∃ i, x ∈ O i)
    (ht2 : ∀ i, T2Space (Z i).toPresheafedSpace)
    (hfin : ∀ i, ∃ a' : Z i ⟶ X.restrict (O i).isOpenEmbedding, a' ≫ X.ofRestrict (O i).isOpenEmbedding = a i ∧ IsFiniteMap a')
    (hτ : ∀ i, LocallyRingedSpace.IsOpenImmersion (τ i)) (hτr : ∀ i, Set.range (τ i).base = r.base ⁻¹' (O i : Set X))
    (hcov : ∀ Y₁ : Set X, IsAnalyticSubset Y₁ → interior Y₁ = ∅ → interior (r.base ⁻¹' Y₁) = ∅) :
    Nonempty (NormalExtension s r hY) := by
  let A := extensionGlued H
  have hιA (i : ι) : extensionι H i ≫ A = a i := ι_extensionGlued H i
  have hrange (i : ι) : Set.range (extensionι H i).base = A.base ⁻¹' (O i : Set X) := range_extensionι H i
  have hdense : interior (A.base ⁻¹' Y) = ∅ := by
    by_contra hne
    obtain ⟨z, hz⟩ := Set.nonempty_iff_ne_empty.mpr hne
    obtain ⟨i, y, rfl⟩ := exists_extensionι_eq H z
    have h1 : IsOpen ((extensionι H i).base ⁻¹' interior (A.base ⁻¹' Y)) :=
      isOpen_interior.preimage (extensionι H i).base.hom.continuous
    have h2 : (extensionι H i).base ⁻¹' interior (A.base ⁻¹' Y) ⊆ (a i).base ⁻¹' Y := by
      intro y' hy'
      have h3 : (extensionι H i).base y' ∈ A.base ⁻¹' Y := interior_subset hy'
      have h4 : A.base ((extensionι H i).base y') ∈ Y := h3
      rw [← base_comp_apply, hιA] at h4
      exact h4
    have h5 := interior_maximal h2 h1 hz
    rw [(H i).isDenseNormal.interior_preimage] at h5
    exact h5
  obtain ⟨σ, hσ⟩ := exists_extensionGlued_part H
  let m (i : ι) := partMap hY (extensionι H i) A (a i) (hιA i)
  have hmι (i : ι) : m i ≫ partOverι A hY = partOverι (a i) hY ≫ extensionι H i := partMap_ι _ _ _ _ _
  have hmo (i : ι) : LocallyRingedSpace.IsOpenImmersion (m i) :=
    LocallyRingedSpace.IsOpenImmersion.isOpenImmersion_lift _ _ _
  have hmcov (z : (extensionSpace H).restrict (partOver A hY).isOpenEmbedding) (i : ι)
      (hz : A.base ((partOverι A hY).base z) ∈ O i) :
      ∃ y : (Z i).restrict (partOver (a i) hY).isOpenEmbedding, (m i).base y = z := by
    have hz' : (partOverι A hY).base z ∈ A.base ⁻¹' (O i : Set X) := hz
    rw [← hrange] at hz'
    obtain ⟨y, hy⟩ := hz'
    have hyY : y ∈ partOver (a i) hY := by
      change (a i).base y ∈ Yᶜ
      rw [← base_congr (hιA i) y, base_comp_apply, hy]
      exact z.2
    obtain ⟨y', rfl⟩ := exists_partOverι_eq hY y hyY
    exact ⟨y', Subtype.ext ((base_congr (hmι i) y').trans hy)⟩
  have hσr : σ ≫ r = partOverι A hY ≫ A := by
    refine LocallyRingedSpace.GlueData.hom_ext_of_openCover m hmo (fun z ↦ ?_) _ _ fun i ↦ ?_
    · obtain ⟨i, hi⟩ := hO (A.base ((partOverι A hY).base z))
      exact ⟨i, hmcov z i hi⟩
    · rw [← Category.assoc, hσ i, (H i).comp, ← Category.assoc (m i), hmι, Category.assoc, hιA]
  have hσl : IsLocalIsomorphism σ := by
    refine (isLocalIsomorphism_iff σ).mpr ⟨?_, fun z ↦ ?_⟩
    · refine IsLocalHomeomorph.mk _ fun z ↦ ?_
      obtain ⟨i, hi⟩ := hO (A.base ((partOverι A hY).base z))
      obtain ⟨y, rfl⟩ := hmcov z i hi
      have hloc : IsLocalHomeomorphOn σ.base (Set.range (m i).base) := by
        have h1 : IsLocalHomeomorph (σ.base ∘ (m i).base) := by
          have h2 : ⇑σ.base ∘ ⇑(m i).base = ⇑(τ i).base := by
            funext y'
            exact base_congr (hσ i) y'
          rw [h2]
          exact (hτ i).base_open.isLocalHomeomorph
        rw [← Set.image_univ]
        exact IsLocalHomeomorphOn.of_comp_right (h1.isLocalHomeomorphOn) (hmo i).base_open.isLocalHomeomorph.isLocalHomeomorphOn
      obtain ⟨φ, hφ, hφ'⟩ := hloc ((m i).base y) ⟨y, rfl⟩
      exact ⟨φ, hφ, fun x _ ↦ congrFun hφ' x⟩
    · obtain ⟨i, hi⟩ := hO (A.base ((partOverι A hY).base z))
      obtain ⟨y, rfl⟩ := hmcov z i hi
      have h1 : IsIso ((m i ≫ σ).stalkMap y) := by
        rw [hσ i]
        infer_instance
      have h2 : (m i ≫ σ).stalkMap y = σ.stalkMap ((m i).base y) ≫ (m i).stalkMap y := stalkMap_comp _ _ _
      rw [h2] at h1
      have h3 : IsIso ((m i).stalkMap y) := inferInstance
      exact @IsIso.of_isIso_comp_right _ _ _ _ _ (σ.stalkMap ((m i).base y)) ((m i).stalkMap y) h3 h1
  have hσinj : Function.Injective σ.base := by
    intro z z' hzz'
    obtain ⟨i, hi⟩ := hO (A.base ((partOverι A hY).base z))
    have e1 : A.base ((partOverι A hY).base z) = A.base ((partOverι A hY).base z') := by
      have h1 := base_congr hσr z
      have h2 := base_congr hσr z'
      rw [base_comp_apply, base_comp_apply] at h1 h2
      rw [← h1, ← h2, hzz']
    obtain ⟨y, rfl⟩ := hmcov z i hi
    obtain ⟨y', rfl⟩ := hmcov z' i (e1 ▸ hi)
    rw [← base_comp_apply, ← base_comp_apply, hσ i] at hzz'
    rw [(hτ i).base_open.injective hzz']
  have hσo : LocallyRingedSpace.IsOpenImmersion σ := by
    obtain ⟨h1, h2⟩ := (isLocalIsomorphism_iff σ).mp hσl
    exact LocallyRingedSpace.IsOpenImmersion.of_stalk_iso σ (h1.isOpenEmbedding_of_injective hσinj)
  have hσs : Set.range σ.base = Set.range (𝟙 U' : U' ⟶ U').base := by
    have h1 : Set.range (𝟙 U' : U' ⟶ U').base = Set.univ := Set.eq_univ_of_forall fun x ↦ ⟨x, rfl⟩
    rw [h1, Set.eq_univ_iff_forall]
    intro x
    obtain ⟨i, hi⟩ := hO (r.base x)
    have hx : x ∈ r.base ⁻¹' (O i : Set X) := hi
    rw [← hτr] at hx
    obtain ⟨y, hy⟩ := hx
    refine ⟨(m i).base y, ?_⟩
    rw [← base_comp_apply, hσ i, hy]
  obtain ⟨e, he⟩ := exists_iso_of_range_eq σ (𝟙 U') hσs
  rw [Category.comp_id] at he
  refine ⟨
    { X' := extensionSpace H
      p := A
      t2 := ?_
      isAnalytic := ?_
      isNormal := ?_
      isFiniteCovering := ⟨?_, ?_⟩
      e := e
      e_comp := by rw [he, hσr] }⟩
  · refine ⟨fun z z' hne ↦ ?_⟩
    by_cases hA : A.base z = A.base z'
    · obtain ⟨i, hi⟩ := hO (A.base z)
      have hz : z ∈ A.base ⁻¹' (O i : Set X) := hi
      have hz' : z' ∈ A.base ⁻¹' (O i : Set X) := by
        change A.base z' ∈ O i
        rwa [← hA]
      rw [← hrange] at hz hz'
      obtain ⟨y, rfl⟩ := hz
      obtain ⟨y', rfl⟩ := hz'
      have := ht2 i
      obtain ⟨V, V', hV, hV', hy, hy', hVV'⟩ := t2_separation (X := (Z i).toPresheafedSpace) (x := y) (y := y')
        (fun h ↦ hne (by rw [h]))
      have hinj : Function.Injective (extensionι H i).base := (isOpenImmersion_extensionι H i).base_open.injective
      exact ⟨_, _, (isOpenImmersion_extensionι H i).base_open.isOpenMap _ hV, (isOpenImmersion_extensionι H i).base_open.isOpenMap _ hV', ⟨y, hy, rfl⟩, ⟨y', hy', rfl⟩,
        (Set.disjoint_image_iff hinj).mpr hVV'⟩
    · obtain ⟨V, V', hV, hV', hy, hy', hVV'⟩ := t2_separation (X := X.toPresheafedSpace) hA
      exact ⟨_, _, hV.preimage A.base.hom.continuous, hV'.preimage A.base.hom.continuous, hy, hy', hVV'.preimage _⟩
  · refine isAnalyticSpaceOver_of_openCover fun z ↦ ?_
    obtain ⟨i, y, rfl⟩ := exists_extensionι_eq H z
    refine ⟨Z i, extensionι H i, inferInstance, ⟨y, rfl⟩, ?_⟩
    rw [← Category.assoc, hιA]
    exact (H i).isDenseNormal.isAnalytic
  · intro z
    obtain ⟨i, y, rfl⟩ := exists_extensionι_eq H z
    let e : (extensionSpace H).presheaf.stalk ((extensionι H i).base y) ≃+* (Z i).presheaf.stalk y :=
      (asIso ((extensionι H i).stalkMap y)).commRingCatIsoToRingEquiv
    obtain ⟨h1, h2⟩ := (H i).isDenseNormal.isNormal y
    exact ⟨e.toMulEquiv.isDomain _, IsIntegrallyClosed.of_equiv e.symm⟩
  · refine isFiniteMap_of_isClosedMap _ ?_ fun x ↦ ?_
    · intro C hC
      rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
      intro x hx
      obtain ⟨i, hi⟩ := hO x
      obtain ⟨a', ha', hfa'⟩ := hfin i
      have h1 : IsClosed (a'.base '' ((extensionι H i).base ⁻¹' C)) :=
        hfa'.1.isClosedMap _ (hC.preimage (extensionι H i).base.hom.continuous)
      have h2 : IsOpen ((X.ofRestrict (O i).isOpenEmbedding).base '' (a'.base '' ((extensionι H i).base ⁻¹' C))ᶜ) :=
        (O i).isOpenEmbedding.isOpenMap _ h1.isOpen_compl
      refine Filter.mem_of_superset (h2.mem_nhds ⟨⟨x, hi⟩, ?_, rfl⟩) ?_
      · rintro ⟨y, hy, hyx⟩
        refine hx ⟨(extensionι H i).base y, hy, ?_⟩
        rw [← base_comp_apply, hιA, ← ha', base_comp_apply, hyx]
        rfl
      · rintro _ ⟨x', hx', rfl⟩ ⟨z, hz, hzx⟩
        have hzO : z ∈ A.base ⁻¹' (O i : Set X) := by
          change A.base z ∈ O i
          rw [hzx]
          exact x'.2
        rw [← hrange] at hzO
        obtain ⟨y, rfl⟩ := hzO
        refine hx' ⟨y, hz, ?_⟩
        rw [← base_comp_apply, hιA, ← ha', base_comp_apply] at hzx
        exact (O i).isOpenEmbedding.injective hzx
    · obtain ⟨i, hi⟩ := hO x
      obtain ⟨a', ha', hfa'⟩ := hfin i
      have h1 := (hfa'.2 ⟨x, hi⟩).image (extensionι H i).base
      refine h1.subset ?_
      intro z hz
      have hzx : A.base z = x := hz
      have hzO : z ∈ A.base ⁻¹' (O i : Set X) := by
        change A.base z ∈ O i
        rwa [hzx]
      rw [← hrange] at hzO
      obtain ⟨y, rfl⟩ := hzO
      refine ⟨y, ?_, rfl⟩
      rw [← base_comp_apply, hιA, ← ha', base_comp_apply] at hzx
      exact (O i).isOpenEmbedding.injective hzx
  · intro Y₁ hY₁ hY₁int
    by_contra hne
    have hne' : (interior (A.base ⁻¹' Y₁) ∩ (A.base ⁻¹' Y)ᶜ).Nonempty :=
      (interior_eq_empty_iff_dense_compl.mp hdense).inter_open_nonempty _ isOpen_interior (Set.nonempty_iff_ne_empty.mpr hne)
    obtain ⟨z, hz, hzY⟩ := hne'
    let N : Set ((extensionSpace H).restrict (partOver A hY).isOpenEmbedding) :=
      (partOverι A hY).base ⁻¹' interior (A.base ⁻¹' Y₁)
    have hN : IsOpen N := isOpen_interior.preimage (partOverι A hY).base.hom.continuous
    have h1 : IsOpen (σ.base '' N) := hσo.base_open.isOpenMap _ hN
    have h2 : σ.base '' N ⊆ r.base ⁻¹' Y₁ := by
      rintro _ ⟨z', hz', rfl⟩
      have h3 : (partOverι A hY).base z' ∈ A.base ⁻¹' Y₁ := interior_subset hz'
      change r.base (σ.base z') ∈ Y₁
      rw [← base_comp_apply, hσr]
      exact h3
    have h4 := interior_maximal h2 h1 ⟨⟨z, hzY⟩, hz, rfl⟩
    rw [hcov Y₁ hY₁ hY₁int] at h4
    exact h4

end Global

section Main

variable {X : LocallyRingedSpace.{0}} {s : X ⟶ specField ℂ} {Y : Set X}

/-- The data of an extension over a neighbourhood of `x`. -/
lemma exists_extendsOver_of_normalExtension {U' : LocallyRingedSpace.{0}} {r : U' ⟶ X} (hX : IsAnalyticSpaceOver ℂ X s)
    (hY : IsAnalyticSubset Y) (hint : interior Y = ∅) {X₁ U'₁ : LocallyRingedSpace.{0}} (ω : X₁ ⟶ X)
    [hω : LocallyRingedSpace.IsOpenImmersion ω] (u : U'₁ ⟶ U') [hu' : LocallyRingedSpace.IsOpenImmersion u] (r₁ : U'₁ ⟶ X₁)
    (hr₁ : r₁ ≫ ω = u ≫ r) (hu : Set.range u.base = r.base ⁻¹' Set.range ω.base) (hY₁ : IsClosed (ω.base ⁻¹' Y))
    (E : NormalExtension (ω ≫ s) r₁ hY₁) (x : X) (hx : x ∈ Set.range ω.base) :
    ∃ (O : Opens X) (Z : LocallyRingedSpace.{0}) (a : Z ⟶ X) (τ : Z.restrict (partOver a hY.isClosed).isOpenEmbedding ⟶ U'),
      x ∈ O ∧ ExtendsOver s r hY.isClosed O a τ ∧ T2Space Z.toPresheafedSpace ∧
      (∃ a' : Z ⟶ X.restrict O.isOpenEmbedding, a' ≫ X.ofRestrict O.isOpenEmbedding = a ∧ IsFiniteMap a') ∧
      LocallyRingedSpace.IsOpenImmersion τ ∧ Set.range τ.base = r.base ⁻¹' (O : Set X) := by
  let O : Opens X := ⟨Set.range ω.base, hω.base_open.isOpen_range⟩
  have hOr : Set.range ω.base = Set.range (X.ofRestrict O.isOpenEmbedding).base :=
    (TopologicalSpace.Opens.set_range_inclusion' O).symm
  obtain ⟨i, hi⟩ := exists_iso_of_range_eq ω (X.ofRestrict O.isOpenEmbedding) hOr
  refine ⟨O, E.X', E.p ≫ ω, (partIso ω hY.isClosed hY₁ E.p).hom ≫ E.e.hom ≫ u, hx,
    extendsOver_of_normalExtension hX hY hint ω u r₁ hr₁ hu hY₁ E rfl, E.t2, ⟨E.p ≫ i.hom, ?_, ?_⟩, inferInstance, ?_⟩
  · rw [Category.assoc, hi]
  · exact isFiniteMap_comp_iso E.isFiniteCovering.isFiniteMap i
  · refine Eq.trans ?_ hu
    refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨z, rfl⟩
      exact ⟨_, rfl⟩
    · rintro _ ⟨z, rfl⟩
      let m := E.e.inv ≫ (partIso ω hY.isClosed hY₁ E.p).inv
      refine ⟨m.base z, ?_⟩
      have h : m ≫ (partIso ω hY.isClosed hY₁ E.p).hom ≫ E.e.hom ≫ u = u := by
        simp only [m, Category.assoc, Iso.inv_hom_id_assoc]
      exact base_congr h z

/-- XII.5.4: **the problem is local on `X`**. Let `X` be a Hausdorff analytic space, `Y` a closed analytic subset with dense complement
`U`, and `r₀ : U' ⟶ U` a normal finite covering. Assume that every `y ∈ Y` has an open neighbourhood `ω : X₁ ⟶ X` such that the part
`U'₁` of `U'` over `X₁` extends to a normal finite covering of `X₁`. Then `U'` extends to a normal finite covering of `X`. -/
theorem nonempty_normalExtension_of_local [T2Space X.toPresheafedSpace] (hX : IsAnalyticSpaceOver ℂ X s) (hY : IsAnalyticSubset Y)
    (hdense : Dense Yᶜ) {U' : LocallyRingedSpace.{0}} [T2Space U'.toPresheafedSpace]
    (r₀ : U' ⟶ X.restrict (partOver (𝟙 X) hY.isClosed).isOpenEmbedding)
    (hU' : IsAnalyticSpaceOver ℂ U' ((r₀ ≫ partOverι (𝟙 X) hY.isClosed) ≫ s)) (hn : IsNormalSpace U') (hr₀ : IsFiniteCovering r₀)
    (hloc : ∀ y ∈ Y, ∃ (X₁ U'₁ : LocallyRingedSpace.{0}) (ω : X₁ ⟶ X) (u : U'₁ ⟶ U') (r₁ : U'₁ ⟶ X₁)
      (hY₁ : IsClosed (ω.base ⁻¹' Y)), LocallyRingedSpace.IsOpenImmersion ω ∧ LocallyRingedSpace.IsOpenImmersion u ∧
        y ∈ Set.range ω.base ∧ r₁ ≫ ω = u ≫ r₀ ≫ partOverι (𝟙 X) hY.isClosed ∧
        Set.range u.base = (r₀ ≫ partOverι (𝟙 X) hY.isClosed).base ⁻¹' Set.range ω.base ∧
        Nonempty (NormalExtension (ω ≫ s) r₁ hY₁)) :
    Nonempty (NormalExtension s (r₀ ≫ partOverι (𝟙 X) hY.isClosed) hY.isClosed) := by
  let ω₀ := partOverι (𝟙 X) hY.isClosed
  have hω₀ : Set.range ω₀.base = Yᶜ := range_partOverι hY.isClosed (𝟙 X)
  have hint : interior Y = ∅ := interior_eq_empty_iff_dense_compl.mpr hdense
  have hlocal (x : X) : ∃ (O : Opens X) (Z : LocallyRingedSpace.{0}) (a : Z ⟶ X)
      (τ : Z.restrict (partOver a hY.isClosed).isOpenEmbedding ⟶ U'),
      x ∈ O ∧ ExtendsOver s (r₀ ≫ ω₀) hY.isClosed O a τ ∧ T2Space Z.toPresheafedSpace ∧
      (∃ a' : Z ⟶ X.restrict O.isOpenEmbedding, a' ≫ X.ofRestrict O.isOpenEmbedding = a ∧ IsFiniteMap a') ∧
      LocallyRingedSpace.IsOpenImmersion τ ∧ Set.range τ.base = (r₀ ≫ ω₀).base ⁻¹' (O : Set X) := by
    by_cases hx : x ∈ Y
    · obtain ⟨X₁, U'₁, ω, u, r₁, hY₁, hω, hu, hxω, hr₁, hur, ⟨E⟩⟩ := hloc x hx
      exact exists_extendsOver_of_normalExtension hX hY hint ω u r₁ hr₁ hur hY₁ E x hxω
    · have hY₁ : IsClosed (ω₀.base ⁻¹' Y) := hY.isClosed.preimage ω₀.base.hom.continuous
      have hempty (z : X.restrict (partOver (𝟙 X) hY.isClosed).isOpenEmbedding) : ω₀.base z ∉ Y := fun hz ↦ z.2 hz
      obtain ⟨e, he⟩ := exists_iso_of_range_eq (partOverι r₀ hY₁) (𝟙 U') (by
        rw [range_partOverι]
        ext z
        exact iff_of_true (hempty _) ⟨z, rfl⟩)
      rw [Category.comp_id] at he
      let E : NormalExtension (ω₀ ≫ s) r₀ hY₁ :=
        { X' := U'
          p := r₀
          t2 := inferInstance
          isAnalytic := by rw [← Category.assoc]; exact hU'
          isNormal := hn
          isFiniteCovering := hr₀
          e := e
          e_comp := by rw [he] }
      refine exists_extendsOver_of_normalExtension hX hY hint ω₀ (𝟙 U') r₀ (Category.id_comp _).symm ?_ hY₁ E x (by rwa [hω₀])
      ext z
      exact iff_of_true ⟨z, rfl⟩ ⟨r₀.base z, rfl⟩
  choose O Z a τ hxO H ht2 hfin hτ hτr using hlocal
  refine nonempty_normalExtension_of_extendsOver H (fun x ↦ ⟨x, hxO x⟩) ht2 hfin hτ hτr fun Y₁ hY₁ hY₁int ↦ ?_
  exact hr₀.interior_preimage _ (isAnalyticSubset_preimage ω₀ hY₁) (interior_preimage_of_isOpenImmersion ω₀ hY₁int)

end Main

end SGA.SGA1.ExposeXII
