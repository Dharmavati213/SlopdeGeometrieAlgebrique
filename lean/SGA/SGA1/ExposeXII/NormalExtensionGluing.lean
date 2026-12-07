/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Analytic.Representing
import SGA.SGA1.ExposeXII.GrauertRemmertAlgebraic

/-!
# SGA 1, XII.5.4: gluing of local extensions

Let `X` be an analytic space over `ℂ`, `Y` a closed analytic subset, and `r : U' ⟶ X` a space over the complement of `Y`. We say that
`a : Z ⟶ X` *extends `U'` over an open subset `W`* (`ExtendsOver`) if `Z` is normal, the part of `Z` over the complement of `Y` is dense and
has a map `τ` to `U'`, and every such pair over `W` comes from `Z` in exactly one way. An extension is unique, so extensions over the
members of an open cover can be glued.

* `ExtendsOver.of_isOpenImmersion`: the part of an extension over a smaller open subset.
* `extensionGlued`: the space glued from extensions over the members of an open cover.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace AlgebraicGeometry Topology Filter AnalyticGeometry
  LocallyRingedSpace

namespace SGA.SGA1.ExposeXII

section PartMap

variable {X T T' T'' : LocallyRingedSpace.{0}} {Y : Set X} (hY : IsClosed Y)

lemma range_partOverι (g : T ⟶ X) : Set.range (partOverι g hY).base = g.base ⁻¹' Yᶜ :=
  TopologicalSpace.Opens.set_range_inclusion' (partOver g hY)

lemma base_comp_apply (f : T' ⟶ T) (g : T ⟶ X) (t : T') : (f ≫ g).base t = g.base (f.base t) := rfl

lemma base_congr {f g : T ⟶ X} (h : f = g) (t : T) : f.base t = g.base t := by rw [h]

lemma range_partOverι_comp_subset {f : T' ⟶ T} {g : T ⟶ X} {g' : T' ⟶ X} (h : f ≫ g = g') :
    Set.range (partOverι g' hY ≫ f).base ⊆ Set.range (partOverι g hY).base := by
  rw [range_partOverι]
  rintro _ ⟨t, rfl⟩
  have h1 : g'.base ((partOverι g' hY).base t) ∈ Yᶜ := t.2
  change g.base (f.base ((partOverι g' hY).base t)) ∈ Yᶜ
  rwa [← base_comp_apply, h]

/-- A morphism `f : T' ⟶ T` over `X`, on the parts over the complement of `Y`. -/
def partMap (f : T' ⟶ T) (g : T ⟶ X) (g' : T' ⟶ X) (h : f ≫ g = g') :
    T'.restrict (partOver g' hY).isOpenEmbedding ⟶ T.restrict (partOver g hY).isOpenEmbedding :=
  LocallyRingedSpace.IsOpenImmersion.lift (partOverι g hY) (partOverι g' hY ≫ f) (range_partOverι_comp_subset hY h)

@[reassoc]
lemma partMap_ι (f : T' ⟶ T) (g : T ⟶ X) (g' : T' ⟶ X) (h : f ≫ g = g') :
    partMap hY f g g' h ≫ partOverι g hY = partOverι g' hY ≫ f :=
  LocallyRingedSpace.IsOpenImmersion.lift_fac _ _ _

@[reassoc]
lemma partMap_comp (f' : T'' ⟶ T') (f : T' ⟶ T) (g : T ⟶ X) (g' : T' ⟶ X) (g'' : T'' ⟶ X) (h' : f' ≫ g' = g'')
    (h : f ≫ g = g') (h'' : (f' ≫ f) ≫ g = g'') :
    partMap hY f' g' g'' h' ≫ partMap hY f g g' h = partMap hY (f' ≫ f) g g'' h'' := by
  rw [← cancel_mono (partOverι g hY), Category.assoc, partMap_ι, partMap_ι_assoc, partMap_ι]

lemma partMap_id (g : T ⟶ X) (h : 𝟙 T ≫ g = g) : partMap hY (𝟙 T) g g h = 𝟙 _ := by
  rw [← cancel_mono (partOverι g hY), partMap_ι, Category.comp_id, Category.id_comp]

lemma partMap_congr {f₁ f₂ : T' ⟶ T} (e : f₁ = f₂) (g : T ⟶ X) (g' : T' ⟶ X) (h₁ : f₁ ≫ g = g') (h₂ : f₂ ≫ g = g') :
    partMap hY f₁ g g' h₁ = partMap hY f₂ g g' h₂ := by
  subst e
  rfl

end PartMap

section Dense

variable {X : LocallyRingedSpace.{0}} (s : X ⟶ specField ℂ) (Y : Set X)

/-- A normal analytic space over `X` whose part over the complement of `Y` is dense. -/
structure IsDenseNormal {T : LocallyRingedSpace.{0}} (g : T ⟶ X) : Prop where
  isAnalytic : IsAnalyticSpaceOver ℂ T (g ≫ s)
  isNormal : IsNormalSpace T
  interior_preimage : interior (g.base ⁻¹' Y) = ∅

variable {s Y}

/-- An open subspace of a normal space is normal. -/
lemma IsNormalSpace.of_isOpenImmersion {T T' : LocallyRingedSpace.{0}} (h : IsNormalSpace T) (f : T' ⟶ T)
    [LocallyRingedSpace.IsOpenImmersion f] : IsNormalSpace T' := fun t ↦ by
  let e : T.presheaf.stalk (f.base t) ≃+* T'.presheaf.stalk t := (asIso (f.stalkMap t)).commRingCatIsoToRingEquiv
  obtain ⟨h1, h2⟩ := h (f.base t)
  exact ⟨e.symm.toMulEquiv.isDomain _, IsIntegrallyClosed.of_equiv e⟩

lemma IsDenseNormal.of_isOpenImmersion {T T' : LocallyRingedSpace.{0}} {g : T ⟶ X} (h : IsDenseNormal s Y g) (f : T' ⟶ T)
    [hf : LocallyRingedSpace.IsOpenImmersion f] {g' : T' ⟶ X} (hg : f ≫ g = g') : IsDenseNormal s Y g' where
  isAnalytic := by
    rw [← hg, Category.assoc]
    exact h.isAnalytic.of_isOpenImmersion f
  isNormal := h.isNormal.of_isOpenImmersion f
  interior_preimage := by
    subst hg
    by_contra hne
    obtain ⟨t, ht⟩ := Set.nonempty_iff_ne_empty.mpr hne
    have h1 : IsOpen (f.base '' interior ((f ≫ g).base ⁻¹' Y)) := hf.base_open.isOpenMap _ isOpen_interior
    have h2 : f.base '' interior ((f ≫ g).base ⁻¹' Y) ⊆ g.base ⁻¹' Y := by
      rintro _ ⟨t', ht', rfl⟩
      have h3 : t' ∈ (f ≫ g).base ⁻¹' Y := interior_subset ht'
      exact h3
    have h4 := interior_maximal h2 h1 ⟨t, ht, rfl⟩
    rw [h.interior_preimage] at h4
    exact h4

end Dense

section Extends

variable {X U' : LocallyRingedSpace.{0}} (s : X ⟶ specField ℂ) (r : U' ⟶ X) {Y : Set X} (hY : IsClosed Y)

/-- The space `a : Z ⟶ X` over the open subset `W`, with the map `τ` from its part over the complement of `Y` to `U'`, is the universal
extension of `U'` over `W` to a normal space. -/
structure ExtendsOver (W : Opens X) {Z : LocallyRingedSpace.{0}} (a : Z ⟶ X)
    (τ : Z.restrict (partOver a hY).isOpenEmbedding ⟶ U') : Prop where
  isDenseNormal : IsDenseNormal s Y a
  base_mem : ∀ z, a.base z ∈ W
  comp : τ ≫ r = partOverι a hY ≫ a
  existsUnique : ∀ {T : LocallyRingedSpace.{0}} (g : T ⟶ X), IsDenseNormal s Y g → (∀ t, g.base t ∈ W) →
    ∀ v : T.restrict (partOver g hY).isOpenEmbedding ⟶ U', v ≫ r = partOverι g hY ≫ g →
      ∃! f : T ⟶ Z, ∃ h : f ≫ a = g, partMap hY f a g h ≫ τ = v

namespace ExtendsOver

variable {s r hY} {W : Opens X} {Z : LocallyRingedSpace.{0}} {a : Z ⟶ X}
  {τ : Z.restrict (partOver a hY).isOpenEmbedding ⟶ U'} (H : ExtendsOver s r hY W a τ)

section Lift

variable {T : LocallyRingedSpace.{0}} {g : T ⟶ X} (hg : IsDenseNormal s Y g) (hW : ∀ t, g.base t ∈ W)
  (v : T.restrict (partOver g hY).isOpenEmbedding ⟶ U') (hv : v ≫ r = partOverι g hY ≫ g)

/-- The morphism to the extension. -/
def lift : T ⟶ Z := (H.existsUnique g hg hW v hv).choose

@[reassoc]
lemma lift_comp : H.lift hg hW v hv ≫ a = g := (H.existsUnique g hg hW v hv).choose_spec.1.choose

@[reassoc]
lemma lift_part : partMap hY (H.lift hg hW v hv) a g (H.lift_comp hg hW v hv) ≫ τ = v :=
  (H.existsUnique g hg hW v hv).choose_spec.1.choose_spec

include H hg in
lemma hom_ext {f f' : T ⟶ Z} (h : f ≫ a = g) (h' : f' ≫ a = g)
    (e : partMap hY f a g h ≫ τ = partMap hY f' a g h' ≫ τ) : f = f' := by
  have hW : ∀ t, g.base t ∈ W := fun t ↦ by
    rw [← h]
    exact H.base_mem _
  refine (H.existsUnique g hg hW (partMap hY f a g h ≫ τ) ?_).unique ⟨h, rfl⟩ ⟨h', e.symm⟩
  rw [Category.assoc, H.comp, partMap_ι_assoc, h]

end Lift

include H in
/-- The part of an extension over a smaller open subset. -/
theorem of_isOpenImmersion {Z' : LocallyRingedSpace.{0}} (j : Z' ⟶ Z) [LocallyRingedSpace.IsOpenImmersion j] {W' : Opens X}
    (hW : W' ≤ W) (hj : ∀ z, a.base z ∈ W' ↔ z ∈ Set.range j.base) :
    ExtendsOver s r hY W' (j ≫ a) (partMap hY j a (j ≫ a) rfl ≫ τ) where
  isDenseNormal := H.isDenseNormal.of_isOpenImmersion j rfl
  base_mem z := (hj _).mpr ⟨z, rfl⟩
  comp := by rw [Category.assoc, H.comp, partMap_ι_assoc]
  existsUnique {T} g hg hgW v hv := by
    have hgW' : ∀ t, g.base t ∈ W := fun t ↦ hW (hgW t)
    have hr : Set.range (H.lift hg hgW' v hv).base ⊆ Set.range j.base := by
      rintro _ ⟨x, rfl⟩
      rw [← hj, ← base_comp_apply, H.lift_comp]
      exact hgW x
    have h1 : LocallyRingedSpace.IsOpenImmersion.lift j _ hr ≫ j ≫ a = g := by
      rw [← Category.assoc, LocallyRingedSpace.IsOpenImmersion.lift_fac, H.lift_comp]
    refine ⟨LocallyRingedSpace.IsOpenImmersion.lift j _ hr, ⟨h1, ?_⟩, ?_⟩
    · rw [← Category.assoc, partMap_comp hY _ j a (j ≫ a) g h1 rfl (by rw [Category.assoc, h1]),
        partMap_congr hY (LocallyRingedSpace.IsOpenImmersion.lift_fac j _ hr) a g _ (H.lift_comp hg hgW' v hv), H.lift_part]
    · rintro f ⟨hf, hfv⟩
      rw [← cancel_mono j, LocallyRingedSpace.IsOpenImmersion.lift_fac]
      refine H.hom_ext hg (by rw [Category.assoc, hf]) (H.lift_comp hg hgW' v hv) ?_
      rw [H.lift_part, ← hfv]
      exact (congrArg (· ≫ τ) (partMap_comp hY f j a (j ≫ a) g hf rfl _)).symm.trans (Category.assoc _ _ _)

end ExtendsOver

end Extends

section Glue

variable {X U' : LocallyRingedSpace.{0}} {s : X ⟶ specField ℂ} {r : U' ⟶ X} {Y : Set X} {hY : IsClosed Y} {ι : Type}
  {O : ι → Opens X} {Z : ι → LocallyRingedSpace.{0}} {a : ∀ i, Z i ⟶ X}
  {τ : ∀ i, (Z i).restrict (partOver (a i) hY).isOpenEmbedding ⟶ U'} (H : ∀ i, ExtendsOver s r hY (O i) (a i) (τ i))

open RepresentsAnalytic

include H in
/-- The part of `Zᵢ` over `Oⱼ` is the extension over `Oᵢ ∩ Oⱼ`. -/
lemma extendsOver_overlap (i j : ι) : ExtendsOver s r hY (O i ⊓ O j) (overlapι a O i j ≫ a i)
    (partMap hY (overlapι a O i j) (a i) (overlapι a O i j ≫ a i) rfl ≫ τ i) :=
  (H i).of_isOpenImmersion _ inf_le_left fun z ↦
    (and_iff_right ((H i).base_mem z)).trans (base_mem_iff_mem_range_preimageι (a i) (O j) z)

/-- The transition maps of the gluing data. -/
def extensionT (i j : ι) : overlap a O i j ⟶ overlap a O j i :=
  (extendsOver_overlap H j i).lift (extendsOver_overlap H i j).isDenseNormal
    (fun x ↦ ((extendsOver_overlap H i j).base_mem x).symm) _ (extendsOver_overlap H i j).comp

@[reassoc]
lemma extensionT_comp (i j : ι) : extensionT H i j ≫ overlapι a O j i ≫ a j = overlapι a O i j ≫ a i :=
  (extendsOver_overlap H j i).lift_comp _ _ _ _

lemma extensionT_part (i j : ι) :
    partMap hY (extensionT H i j) (overlapι a O j i ≫ a j) (overlapι a O i j ≫ a i) (extensionT_comp H i j) ≫
      partMap hY (overlapι a O j i) (a j) (overlapι a O j i ≫ a j) rfl ≫ τ j =
        partMap hY (overlapι a O i j) (a i) (overlapι a O i j ≫ a i) rfl ≫ τ i :=
  (extendsOver_overlap H j i).lift_part _ _ _ _

include H in
lemma isDenseNormal_triple (i j k : ι) : IsDenseNormal s Y (tripleMap a O i j k) :=
  (extendsOver_overlap H i j).isDenseNormal.of_isOpenImmersion (pullback.fst (overlapι a O i j) (overlapι a O i k)) rfl

include H in
lemma tripleMap_mem' (i j k : ι) (x : ↑(pullback (overlapι a O i j) (overlapι a O i k))) :
    (tripleMap a O i j k).base x ∈ O i ∧ (tripleMap a O i j k).base x ∈ O j ∧ (tripleMap a O i j k).base x ∈ O k := by
  refine ⟨(H i).base_mem _, ((pullback.fst (overlapι a O i j) (overlapι a O i k)).base x).2, ?_⟩
  have e : tripleMap a O i j k = pullback.snd _ _ ≫ overlapι a O i k ≫ a i := pullback.condition_assoc _
  rw [e]
  exact ((pullback.snd (overlapι a O i j) (overlapι a O i k)).base x).2

/-- The map from the part of a triple overlap over the complement of `Y` to `U'`. -/
def tripleV (τ : ∀ i, (Z i).restrict (partOver (a i) hY).isOpenEmbedding ⟶ U') (O : ι → Opens X) (i j k : ι) :
    (pullback (overlapι a O i j) (overlapι a O i k)).restrict (partOver (tripleMap a O i j k) hY).isOpenEmbedding ⟶ U' :=
  partMap hY (pullback.fst _ _ ≫ overlapι a O i j) (a i) (tripleMap a O i j k) (Category.assoc _ _ _) ≫ τ i

include H in
lemma tripleV_comp (i j k : ι) : tripleV τ O i j k ≫ r = partOverι (tripleMap a O i j k) hY ≫ tripleMap a O i j k := by
  rw [tripleV, Category.assoc, (H i).comp, partMap_ι_assoc, Category.assoc]

/-- The transition maps on triple overlaps, first component. -/
def extensionT'₁ (i j k : ι) : pullback (overlapι a O i j) (overlapι a O i k) ⟶ overlap a O j k :=
  (extendsOver_overlap H j k).lift (isDenseNormal_triple H i j k)
    (fun x ↦ ⟨(tripleMap_mem' H i j k x).2.1, (tripleMap_mem' H i j k x).2.2⟩) (tripleV τ O i j k) (tripleV_comp H i j k)

/-- The transition maps on triple overlaps, second component. -/
def extensionT'₂ (i j k : ι) : pullback (overlapι a O i j) (overlapι a O i k) ⟶ overlap a O j i :=
  (extendsOver_overlap H j i).lift (isDenseNormal_triple H i j k)
    (fun x ↦ ⟨(tripleMap_mem' H i j k x).2.1, (tripleMap_mem' H i j k x).1⟩) (tripleV τ O i j k) (tripleV_comp H i j k)

@[reassoc]
lemma extensionT'₁_comp (i j k : ι) : extensionT'₁ H i j k ≫ overlapι a O j k ≫ a j = tripleMap a O i j k :=
  (extendsOver_overlap H j k).lift_comp _ _ _ _

@[reassoc]
lemma extensionT'₂_comp (i j k : ι) : extensionT'₂ H i j k ≫ overlapι a O j i ≫ a j = tripleMap a O i j k :=
  (extendsOver_overlap H j i).lift_comp _ _ _ _

lemma extensionT'₁_part (i j k : ι) :
    partMap hY (extensionT'₁ H i j k ≫ overlapι a O j k) (a j) (tripleMap a O i j k)
      ((Category.assoc _ _ _).trans (extensionT'₁_comp H i j k)) ≫ τ j = tripleV τ O i j k := by
  have h : partMap hY (extensionT'₁ H i j k) (overlapι a O j k ≫ a j) (tripleMap a O i j k)
      (extensionT'₁_comp H i j k) ≫
        partMap hY (overlapι a O j k) (a j) (overlapι a O j k ≫ a j) rfl ≫ τ j = tripleV τ O i j k :=
    (extendsOver_overlap H j k).lift_part (isDenseNormal_triple H i j k)
      (fun x ↦ ⟨(tripleMap_mem' H i j k x).2.1, (tripleMap_mem' H i j k x).2.2⟩) (tripleV τ O i j k) (tripleV_comp H i j k)
  rw [← Category.assoc, partMap_comp hY _ _ _ _ _ _ _ ((Category.assoc _ _ _).trans (extensionT'₁_comp H i j k))] at h
  exact h

lemma extensionT'₂_part (i j k : ι) :
    partMap hY (extensionT'₂ H i j k ≫ overlapι a O j i) (a j) (tripleMap a O i j k)
      ((Category.assoc _ _ _).trans (extensionT'₂_comp H i j k)) ≫ τ j = tripleV τ O i j k := by
  have h : partMap hY (extensionT'₂ H i j k) (overlapι a O j i ≫ a j) (tripleMap a O i j k)
      (extensionT'₂_comp H i j k) ≫
        partMap hY (overlapι a O j i) (a j) (overlapι a O j i ≫ a j) rfl ≫ τ j = tripleV τ O i j k :=
    (extendsOver_overlap H j i).lift_part (isDenseNormal_triple H i j k)
      (fun x ↦ ⟨(tripleMap_mem' H i j k x).2.1, (tripleMap_mem' H i j k x).1⟩) (tripleV τ O i j k) (tripleV_comp H i j k)
  rw [← Category.assoc, partMap_comp hY _ _ _ _ _ _ _ ((Category.assoc _ _ _).trans (extensionT'₂_comp H i j k))] at h
  exact h

/-- The transition maps of the gluing data on triple overlaps. -/
def extensionT' (i j k : ι) : pullback (overlapι a O i j) (overlapι a O i k) ⟶
    pullback (overlapι a O j k) (overlapι a O j i) :=
  pullback.lift (extensionT'₁ H i j k) (extensionT'₂ H i j k)
    ((H j).hom_ext (isDenseNormal_triple H i j k) ((Category.assoc _ _ _).trans (extensionT'₁_comp H i j k))
      ((Category.assoc _ _ _).trans (extensionT'₂_comp H i j k))
      ((extensionT'₁_part H i j k).trans (extensionT'₂_part H i j k).symm))

@[reassoc]
lemma extensionT'_tripleMap (i j k : ι) : extensionT' H i j k ≫ tripleMap a O j k i = tripleMap a O i j k := by
  rw [extensionT', pullback.lift_fst_assoc, extensionT'₁_comp]

lemma extensionT'_tripleV (i j k : ι) :
    partMap hY (extensionT' H i j k) (tripleMap a O j k i) (tripleMap a O i j k) (extensionT'_tripleMap H i j k) ≫
      tripleV τ O j k i = tripleV τ O i j k := by
  rw [tripleV, ← Category.assoc, partMap_comp hY _ _ _ _ _ _ _ (by
    rw [Category.assoc, Category.assoc]
    exact extensionT'_tripleMap H i j k)]
  refine Eq.trans ?_ (extensionT'₁_part H i j k)
  congr 1
  refine partMap_congr hY ?_ _ _ _ _
  rw [extensionT', pullback.lift_fst_assoc]

/-- The gluing data of the extensions over the members of an open cover. -/
def extensionGlueData : LocallyRingedSpace.GlueData where
  J := ι
  U := Z
  V ij := overlap a O ij.1 ij.2
  f i j := overlapι a O i j
  f_id i := by
    have hr : Set.range (show Z i ⟶ Z i from 𝟙 (Z i)).base ⊆ Set.range (overlapι a O i i).base := by
      rintro _ ⟨x, rfl⟩
      rw [← base_mem_iff_mem_range_preimageι]
      exact (H i).base_mem x
    refine ⟨LocallyRingedSpace.IsOpenImmersion.lift (overlapι a O i i) (𝟙 _) hr, ?_,
      LocallyRingedSpace.IsOpenImmersion.lift_fac _ _ _⟩
    rw [← cancel_mono (overlapι a O i i), Category.assoc, LocallyRingedSpace.IsOpenImmersion.lift_fac, Category.comp_id,
      Category.id_comp]
  f_open i j := inferInstance
  t i j := extensionT H i j
  t_id i := (extendsOver_overlap H i i).hom_ext (extendsOver_overlap H i i).isDenseNormal (extensionT_comp H i i)
    (Category.id_comp _) ((extensionT_part H i i).trans (by rw [partMap_id, Category.id_comp]))
  t' i j k := extensionT' H i j k
  t_fac i j k := by
    have h1 : (pullback.fst (overlapι a O i j) (overlapι a O i k) ≫ extensionT H i j) ≫ overlapι a O j i ≫ a j =
        tripleMap a O i j k := by rw [Category.assoc, extensionT_comp]
    have h2 : (extensionT' H i j k ≫ pullback.snd _ _) = extensionT'₂ H i j k := by rw [extensionT', pullback.lift_snd]
    rw [h2]
    refine (extendsOver_overlap H j i).hom_ext (isDenseNormal_triple H i j k) (extensionT'₂_comp H i j k) h1 ?_
    have e1 := extensionT'₂_part H i j k
    rw [← Category.assoc, ← Category.assoc, partMap_comp hY _ _ _ _ _ _ _
      ((Category.assoc _ _ _).trans (extensionT'₂_comp H i j k)), e1,
      ← partMap_comp hY (pullback.fst (overlapι a O i j) (overlapι a O i k)) (extensionT H i j)
      (overlapι a O j i ≫ a j) (overlapι a O i j ≫ a i) (tripleMap a O i j k) rfl (extensionT_comp H i j) h1, Category.assoc,
      Category.assoc, extensionT_part, ← Category.assoc, partMap_comp hY _ _ _ _ _ _ _ (Category.assoc _ _ _)]
    rfl
  cocycle i j k := by
    have h1 : (extensionT' H i j k ≫ extensionT' H j k i ≫ extensionT' H k i j) ≫ tripleMap a O i j k =
        tripleMap a O i j k := by
      rw [Category.assoc, Category.assoc, extensionT'_tripleMap, extensionT'_tripleMap, extensionT'_tripleMap]
    have h2 : (extensionT' H j k i ≫ extensionT' H k i j) ≫ tripleMap a O i j k = tripleMap a O j k i := by
      rw [Category.assoc, extensionT'_tripleMap, extensionT'_tripleMap]
    have hV : partMap hY (extensionT' H i j k ≫ extensionT' H j k i ≫ extensionT' H k i j) (tripleMap a O i j k)
        (tripleMap a O i j k) h1 ≫ tripleV τ O i j k = tripleV τ O i j k := by
      rw [← partMap_comp hY (extensionT' H i j k) (extensionT' H j k i ≫ extensionT' H k i j) (tripleMap a O i j k)
        (tripleMap a O j k i) (tripleMap a O i j k) (extensionT'_tripleMap H i j k) h2,
        ← partMap_comp hY (extensionT' H j k i) (extensionT' H k i j) (tripleMap a O i j k) (tripleMap a O k i j)
        (tripleMap a O j k i) (extensionT'_tripleMap H j k i) (extensionT'_tripleMap H k i j), Category.assoc, Category.assoc,
        extensionT'_tripleV, extensionT'_tripleV, extensionT'_tripleV]
    rw [← cancel_mono (pullback.fst (overlapι a O i j) (overlapι a O i k)), ← cancel_mono (overlapι a O i j), Category.assoc,
      Category.id_comp]
    refine (H i).hom_ext (isDenseNormal_triple H i j k) (by rw [Category.assoc, Category.assoc]; exact h1)
      (Category.assoc _ _ _) ?_
    rw [← partMap_comp hY _ (pullback.fst (overlapι a O i j) (overlapι a O i k) ≫ overlapι a O i j) (a i)
      (tripleMap a O i j k) (tripleMap a O i j k) h1 (Category.assoc _ _ _), Category.assoc]
    exact hV

/-- The space glued from the extensions over the members of an open cover. -/
def extensionSpace : LocallyRingedSpace.{0} := (extensionGlueData H).glued

/-- The inclusion of `Zᵢ` in the glued space. -/
def extensionι (i : ι) : Z i ⟶ extensionSpace H := (extensionGlueData H).ι i

instance isOpenImmersion_extensionι (i : ι) : LocallyRingedSpace.IsOpenImmersion (extensionι H i) :=
  (extensionGlueData H).ι_isOpenImmersion i

lemma exists_extensionι_eq (z : extensionSpace H) : ∃ (i : ι) (y : Z i), (extensionι H i).base y = z :=
  (extensionGlueData H).ι_jointly_surjective z

lemma extensionT_extensionι (i j : ι) : extensionT H i j ≫ overlapι a O j i ≫ extensionι H j = overlapι a O i j ≫ extensionι H i :=
  (extensionGlueData H).glue_condition i j

/-- Two maps to `Zᵢ` and `Zⱼ` that agree in the glued space come from a map to the overlap. -/
lemma exists_lift_overlap {P : LocallyRingedSpace.{0}} {i j : ι} (p : P ⟶ Z i) (q : P ⟶ Z j)
    (h : p ≫ extensionι H i = q ≫ extensionι H j) :
    ∃ l : P ⟶ overlap a O i j, l ≫ overlapι a O i j = p ∧ l ≫ extensionT H i j ≫ overlapι a O j i = q := by
  let c : PullbackCone ((extensionGlueData H).ι i) ((extensionGlueData H).ι j) := PullbackCone.mk p q h
  exact ⟨((extensionGlueData H).vPullbackConeIsLimit i j).lift c,
    ((extensionGlueData H).vPullbackConeIsLimit i j).fac c WalkingCospan.left,
    ((extensionGlueData H).vPullbackConeIsLimit i j).fac c WalkingCospan.right⟩

/-- The map from the glued space to `X`. -/
def extensionGlued : extensionSpace H ⟶ X :=
  Multicoequalizer.desc _ _ a (by
    rintro ⟨i, j⟩
    exact (extensionT_comp H i j).symm.trans (Category.assoc _ _ _).symm)

@[reassoc]
lemma ι_extensionGlued (i : ι) : extensionι H i ≫ extensionGlued H = a i :=
  Multicoequalizer.π_desc (extensionGlueData H).toGlueData.diagram _ _ _ i

/-- The image of `Zᵢ` is the part of the glued space over `Oᵢ`. -/
lemma range_extensionι (i : ι) : Set.range (extensionι H i).base = (extensionGlued H).base ⁻¹' (O i : Set X) := by
  ext z
  constructor
  · rintro ⟨y, rfl⟩
    have e := base_congr (ι_extensionGlued H i) y
    exact (congrArg (· ∈ O i) e).mpr ((H i).base_mem y)
  · intro hz
    obtain ⟨k, y, rfl⟩ := exists_extensionι_eq H z
    have e := base_congr (ι_extensionGlued H k) y
    have hy : (a k).base y ∈ O i := (congrArg (· ∈ O i) e).mp hz
    refine ⟨(extensionT H k i ≫ overlapι a O i k).base ⟨y, hy⟩, ?_⟩
    exact congrArg (fun m : overlap a O k i ⟶ _ ↦ m.base ⟨y, hy⟩) ((Category.assoc _ _ _).trans (extensionT_extensionι H k i))

end Glue

end SGA.SGA1.ExposeXII
