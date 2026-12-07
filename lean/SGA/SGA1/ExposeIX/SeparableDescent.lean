/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeIX.QuasiAffineDescent
import SGA.SGA1.ExposeIX.ExactSequence
import SGA.SGA1.ExposeIX.ComponentPoints
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.ConnectedComponentSection.BaseChange
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.GenericFibre.ShrinkingConsequences
import StacksFrontier.AlgebraicGeometry.Spaces.ReducedClosedSubspace

/-!
# SGA 1, IX.6.10, corrected: coverings that are trivial on the fibres

IX.6.7 says: for `f : X ⟶ S` proper and surjective with geometrically connected fibres, an étale covering
of `X` that is geometrically trivial on every fibre comes from `S`. At the end of IX.6.10, SGA 1 says that
"proper" can be replaced by "universally open". This is false (`UniversallyOpenCounterexample`): the
counterexample has a fibre that is not reduced.

Here we prove the statement for `f` flat, of finite presentation, with geometrically reduced and
geometrically connected fibres.

* `exists_descentDatum`: an étale covering that is geometrically trivial on every fibre has a descent datum
  relative to `f`.
* `isGeometricallyTrivial_of_section`: if `f` has a section, the covering comes from `S`.
* `isGeometricallyTrivial_of_flat`: if `f` is surjective, the covering comes from `S`.
* `isGeometricallyTrivial_iff_of_flat`: the two conditions are equivalent.

The proof: in `Y ×_S Y`, consider the pairs `(y, y')` such that `y'` lies on the same connected component
as `y` in the fibre of `Y` over `S`. They form an open set (EGA IV 15.6.5), and this open set is isomorphic
to `Y ×_S X`.
-/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace SGA.SGA1.ExposeIX

local notation "FEt" => (SGA.SGA1.ExposeV.finiteEtaleHom : MorphismProperty Scheme)
local notation "pb" => MorphismProperty.Over.pullback FEt ⊤

namespace SeparableDescent

variable {S X : Scheme.{u}} (f : X ⟶ S) (Y : MorphismProperty.Over FEt ⊤ X)

instance : IsFinite (Y.hom : Y.left ⟶ X) := Y.prop.1
instance : Etale (Y.hom : Y.left ⟶ X) := Y.prop.2

/-- The structure morphism of the covering, as a scheme over `S`. -/
noncomputable abbrev toBase : Y.left ⟶ S := (Y.hom : Y.left ⟶ X) ≫ f

/-- The base change of the covering. -/
noncomputable abbrev coverMap {Z : Scheme.{u}} (t : Z ⟶ S) : pullback (toBase f Y) t ⟶ pullback f t :=
  pullback.lift (pullback.fst _ _ ≫ Y.hom) (pullback.snd _ _) (by
    rw [Category.assoc]; exact pullback.condition)

lemma isPullback_coverMap {Z : Scheme.{u}} (t : Z ⟶ S) :
    IsPullback (pullback.fst (toBase f Y) t) (coverMap f Y t) (Y.hom : Y.left ⟶ X) (pullback.fst f t) := by
  refine IsPullback.of_bot ?_ (pullback.lift_fst _ _ _).symm (IsPullback.of_hasPullback f t)
  rw [show coverMap f Y t ≫ pullback.snd f t = pullback.snd (toBase f Y) t from pullback.lift_snd _ _ _]
  exact IsPullback.of_hasPullback (toBase f Y) t

instance {Z : Scheme.{u}} (t : Z ⟶ S) : Etale (coverMap f Y t) :=
  MorphismProperty.of_isPullback (P := @Etale) (isPullback_coverMap f Y t) inferInstance

instance {Z : Scheme.{u}} (t : Z ⟶ S) : IsFinite (coverMap f Y t) :=
  MorphismProperty.of_isPullback (P := @IsFinite) (isPullback_coverMap f Y t) inferInstance

section Lift

variable (hY : ∀ s, IsGeometricallyTrivial (f.fiberToSpecResidueField s) ((pb (f.fiberι s)).obj Y))

include hY in
/-- If the covering is trivial on the fibres, then a point of the covering with values in a field extends
to a section over the fibre. -/
lemma exists_fibre_section {K : Type u} [Field K] (t : Spec (.of K) ⟶ S) (y : Spec (.of K) ⟶ Y.left)
    (hy : y ≫ toBase f Y = t) : ∃ ℓ : pullback f t ⟶ Y.left, ℓ ≫ Y.hom = pullback.fst f t ∧
      ∀ x : Spec (.of K) ⟶ pullback f t, x ≫ pullback.fst f t = y ≫ Y.hom →
        x ≫ pullback.snd f t = 𝟙 _ → x ≫ ℓ = y := by
  obtain ⟨⟨s, φ⟩, rfl⟩ := (S.SpecToEquivOfField K).symm.surjective t
  let ρ : Spec (.of K) ⟶ Spec (S.residueField s) := Spec.map φ
  have hρ : (S.SpecToEquivOfField K).symm ⟨s, φ⟩ = ρ ≫ S.fromSpecResidueField s := rfl
  obtain ⟨T, ⟨e⟩⟩ := hY s
  let e' : pullback T.hom (f.fiberToSpecResidueField s) ≅ pullback Y.hom (f.fiberι s) :=
    (MorphismProperty.Over.forget _ ⊤ _ ⋙ CategoryTheory.Over.forget _).mapIso e
  have he : e'.hom ≫ pullback.snd Y.hom (f.fiberι s) = pullback.snd T.hom (f.fiberToSpecResidueField s) :=
    CategoryTheory.Over.w ((MorphismProperty.Over.forget _ ⊤ _).map e.hom)
  have he' : e'.inv ≫ pullback.snd T.hom (f.fiberToSpecResidueField s) = pullback.snd Y.hom (f.fiberι s) := by
    rw [← he, Iso.inv_hom_id_assoc]
  have hF : IsPullback (f.fiberι s) (f.fiberToSpecResidueField s) f (S.fromSpecResidueField s) :=
    IsPullback.of_hasPullback _ _
  generalize (S.SpecToEquivOfField K).symm ⟨s, φ⟩ = t at hρ hy ⊢
  let xs : Spec (.of K) ⟶ f.fiber s := hF.lift (y ≫ Y.hom) ρ (by
    rw [Category.assoc]; exact hy.trans hρ)
  have hxs : xs ≫ f.fiberι s = y ≫ Y.hom := hF.lift_fst _ _ _
  have hxs' : xs ≫ f.fiberToSpecResidueField s = ρ := hF.lift_snd _ _ _
  let ys : Spec (.of K) ⟶ pullback Y.hom (f.fiberι s) := pullback.lift y xs hxs.symm
  have hys : ys ≫ pullback.snd Y.hom (f.fiberι s) = xs := pullback.lift_snd _ _ _
  have hys' : ys ≫ pullback.fst Y.hom (f.fiberι s) = y := pullback.lift_fst _ _ _
  let τ : Spec (.of K) ⟶ T.left := ys ≫ e'.inv ≫ pullback.fst T.hom (f.fiberToSpecResidueField s)
  have hτ : τ ≫ T.hom = ρ := by
    simp only [τ, Category.assoc]
    rw [pullback.condition, reassoc_of% he', reassoc_of% hys, hxs']
  let g : pullback f t ⟶ f.fiber s := hF.lift (pullback.fst f t) (pullback.snd f t ≫ ρ) (by
    rw [pullback.condition, Category.assoc, ← hρ])
  have hg : g ≫ f.fiberι s = pullback.fst f t := hF.lift_fst _ _ _
  have hg' : g ≫ f.fiberToSpecResidueField s = pullback.snd f t ≫ ρ := hF.lift_snd _ _ _
  let h : pullback f t ⟶ pullback T.hom (f.fiberToSpecResidueField s) :=
    pullback.lift (pullback.snd f t ≫ τ) g (by rw [Category.assoc, hτ, hg'])
  have hh : h ≫ pullback.snd T.hom (f.fiberToSpecResidueField s) = g := pullback.lift_snd _ _ _
  have hh' : h ≫ pullback.fst T.hom (f.fiberToSpecResidueField s) = pullback.snd f t ≫ τ :=
    pullback.lift_fst _ _ _
  refine ⟨h ≫ e'.hom ≫ pullback.fst Y.hom (f.fiberι s), ?_, fun x hx₁ hx₂ ↦ ?_⟩
  · rw [Category.assoc, Category.assoc, pullback.condition, reassoc_of% he, reassoc_of% hh, hg]
  · have hx : x ≫ g = xs := by
      refine hF.hom_ext ?_ ?_
      · rw [Category.assoc, hg, hx₁, hxs]
      · rw [Category.assoc, hg', reassoc_of% hx₂, hxs']
    have hx' : x ≫ h = ys ≫ e'.inv := by
      refine pullback.hom_ext ?_ ?_
      · rw [Category.assoc, hh', reassoc_of% hx₂, Category.assoc]
      · rw [Category.assoc, hh, hx, Category.assoc, he', hys]
    rw [reassoc_of% hx', Iso.inv_hom_id_assoc, hys']

end Lift

/-- A point with values in a field whose image lies in a closed subscheme comes from the subscheme. -/
lemma exists_lift_of_range_subset {V W : Scheme.{u}} (m : V ⟶ W) [IsClosedImmersion m] {K : Type u}
    [Field K] (e : Spec (.of K) ⟶ W) (h : Set.range e ⊆ Set.range m) :
    ∃ w : Spec (.of K) ⟶ V, w ≫ m = e := by
  have h1 : IsClosedImmersion (pullback.snd m e) := inferInstance
  have h2 : Surjective (pullback.snd m e) := by
    refine ⟨fun a ↦ ?_⟩
    obtain ⟨v, hv⟩ := h ⟨a, rfl⟩
    obtain ⟨b, -, hb⟩ := Scheme.Pullback.exists_preimage_pullback v a hv
    exact ⟨b, hb⟩
  have h3 : IsIso (pullback.snd m e) := isIso_of_isClosedImmersion_of_surjective _
  exact ⟨inv (pullback.snd m e) ≫ pullback.fst m e, by
    rw [Category.assoc, pullback.condition, IsIso.inv_hom_id_assoc]⟩

section Pairs

/-- `Y ×_S Y`, as a scheme over the first factor `Y`, with the diagonal. -/
noncomputable def pairs : ConnectedAlongSection.{u} where
  X := pullback (toBase f Y) (toBase f Y)
  Y := Y.left
  f := pullback.fst _ _
  s := pullback.lift (𝟙 _) (𝟙 _) rfl
  section_fac := pullback.lift_fst _ _ _

/-- The pairs whose first member is a given point with values in a field. -/
noncomputable def pairsAt {K : Type u} [Field K] (y : Spec (.of K) ⟶ Y.left) : ConnectedAlongSection.{u} where
  X := pullback (toBase f Y) (y ≫ toBase f Y)
  Y := Spec (.of K)
  f := pullback.snd _ _
  s := pullback.lift y (𝟙 _) (Category.id_comp _).symm
  section_fac := pullback.lift_snd _ _ _

/-- The map from the pairs whose first member is `y` to all pairs. -/
noncomputable def pairsAtι {K : Type u} [Field K] (y : Spec (.of K) ⟶ Y.left) :
    pullback (toBase f Y) (y ≫ toBase f Y) ⟶ pullback (toBase f Y) (toBase f Y) :=
  pullback.lift (pullback.snd _ _ ≫ y) (pullback.fst _ _) (by
    rw [Category.assoc]; exact pullback.condition.symm)

lemma isPullback_pairsAtι {K : Type u} [Field K] (y : Spec (.of K) ⟶ Y.left) :
    IsPullback (pairsAtι f Y y) (pullback.snd (toBase f Y) (y ≫ toBase f Y))
      (pullback.fst (toBase f Y) (toBase f Y)) y := by
  refine IsPullback.of_right (h₁₂ := pullback.snd (toBase f Y) (toBase f Y)) (h₂₂ := toBase f Y)
    (v₁₃ := toBase f Y) ?_ (pullback.lift_fst _ _ _) (IsPullback.of_hasPullback _ _).flip
  rw [show pairsAtι f Y y ≫ pullback.snd (toBase f Y) (toBase f Y) =
    pullback.fst (toBase f Y) (y ≫ toBase f Y) from pullback.lift_snd _ _ _]
  exact IsPullback.of_hasPullback _ _

/-- The open set of pairs on the same component, for a given first member. -/
lemma locus_pairsAt {K : Type u} [Field K] (y : Spec (.of K) ⟶ Y.left) :
    (pairsAt f Y y).locus = pairsAtι f Y y ⁻¹' (pairs f Y).locus := by
  refine ConnectedAlongSection.locus_eq_preimage_of_isPullback (pairs f Y) (pairsAt f Y y)
    (pairsAtι f Y y) y (isPullback_pairsAtι f Y y) ?_
  change pullback.lift y (𝟙 _) _ ≫ pairsAtι f Y y = y ≫ pullback.lift (𝟙 _) (𝟙 _) rfl
  refine pullback.hom_ext ?_ ?_
  · rw [Category.assoc, Category.assoc, pullback.lift_fst, pairsAtι, pullback.lift_fst,
      pullback.lift_snd_assoc, Category.id_comp, Category.comp_id]
  · rw [Category.assoc, Category.assoc, pullback.lift_snd, pairsAtι, pullback.lift_snd,
      pullback.lift_fst, Category.comp_id]

/-- Over a field, the locus is a connected component. -/
lemma locus_eq_connectedComponent {K : Type u} [Field K] (D : ConnectedAlongSection.{u})
    (hD : D.Y = Spec (.of K)) (z : D.Y) : D.locus = connectedComponent (D.s z) := by
  have hsub : ∀ a b : D.Y, a = b := by
    rw [hD]
    exact fun a b ↦ Subsingleton.elim a b
  have hr : Set.range (D.f.fiberι z) = Set.univ := by
    rw [Scheme.Hom.range_fiberι]
    exact Set.eq_univ_of_forall fun x ↦ hsub _ _
  let e : D.f.fiber z ≃ₜ D.X :=
    (D.f.fiberι z).isEmbedding.toHomeomorph.trans ((Homeomorph.setCongr hr).trans (Homeomorph.Set.univ _))
  have he (w : D.f.fiber z) : e w = D.f.fiberι z w := rfl
  have h1 : D.locus = e '' D.fiberComponent z := by
    ext x
    rw [D.mem_locus]
    constructor
    · rintro ⟨y, w, hw, rfl⟩
      obtain rfl := hsub y z
      exact ⟨w, hw, rfl⟩
    · rintro ⟨w, hw, rfl⟩
      exact ⟨z, w, hw, rfl⟩
  have h2 : e (D.sectionPoint z) = D.s z := (he _).trans (D.fiberι_sectionPoint z)
  rw [h1, ConnectedAlongSection.fiberComponent, ← h2]
  refine Set.Subset.antisymm ?_ fun x hx ↦ ⟨e.symm x, ?_, e.apply_symm_apply x⟩
  · exact (isPreconnected_connectedComponent.image e e.continuous.continuousOn).subset_connectedComponent
      ⟨_, mem_connectedComponent, rfl⟩
  · have h3 := (isPreconnected_connectedComponent (x := e (D.sectionPoint z))).image e.symm
      e.symm.continuous.continuousOn
    exact h3.subset_connectedComponent ⟨_, mem_connectedComponent, e.symm_apply_apply _⟩ ⟨x, hx, rfl⟩

variable [GeometricallyConnected f]
  (hY : ∀ s, IsGeometricallyTrivial (f.fiberToSpecResidueField s) ((pb (f.fiberι s)).obj Y))

include hY in
/-- For a first member `y` with values in a field there is a section `ℓ` of the covering over the fibre
such that the component of `y` in the fibre is the image of the section. -/
lemma exists_fibre_section_locus {K : Type u} [Field K] (y : Spec (.of K) ⟶ Y.left)
    (t : Spec (.of K) ⟶ S) (ht : y ≫ toBase f Y = t) :
    ∃ (ℓ : pullback f t ⟶ Y.left) (m : pullback f t ⟶ pullback (toBase f Y) t),
      ℓ ≫ Y.hom = pullback.fst f t ∧ IsClosedImmersion m ∧ m ≫ pullback.fst (toBase f Y) t = ℓ ∧
      m ≫ coverMap f Y t = 𝟙 _ ∧
      ∀ d : Spec (.of K) ⟶ pullback (toBase f Y) t, d ≫ pullback.fst (toBase f Y) t = y →
        d ≫ pullback.snd (toBase f Y) t = 𝟙 _ →
        connectedComponent (d default) = Set.range m := by
  obtain ⟨ℓ, h1, h2⟩ := exists_fibre_section f Y hY t y ht
  let m : pullback f t ⟶ pullback (toBase f Y) t := pullback.lift ℓ (pullback.snd f t) (by
    rw [← Category.assoc, h1, pullback.condition])
  have hm₁ : m ≫ pullback.fst (toBase f Y) t = ℓ := pullback.lift_fst _ _ _
  have hm₂ : m ≫ pullback.snd (toBase f Y) t = pullback.snd f t := pullback.lift_snd _ _ _
  have hm : m ≫ coverMap f Y t = 𝟙 _ := by
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, pullback.lift_fst, reassoc_of% hm₁, h1, Category.id_comp]
    · rw [Category.assoc, pullback.lift_snd, hm₂, Category.id_comp]
  have hmc : IsClosedImmersion m := by
    have : IsClosedImmersion (m ≫ coverMap f Y t) := by rw [hm]; infer_instance
    exact IsClosedImmersion.of_comp m (coverMap f Y t)
  have hme : Etale m := by
    have : Etale (m ≫ coverMap f Y t) := by rw [hm]; infer_instance
    exact Etale.of_comp m (coverMap f Y t)
  refine ⟨ℓ, m, h1, hmc, hm₁, hm, fun d hd₁ hd₂ ↦ ?_⟩
  have hcl : IsClopen (Set.range m) := ⟨m.isClosedEmbedding.isClosed_range, m.isOpenMap.isOpen_range⟩
  have hcon : ConnectedSpace ↥(pullback f t) :=
    GeometricallyConnected.geometrically_connectedSpace (f := f) t _ _ (IsPullback.of_hasPullback f t)
  have hd : (d ≫ coverMap f Y t) ≫ m = d := by
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, hm₁, hd₁]
      refine h2 _ ?_ ?_
      · rw [Category.assoc, pullback.lift_fst, reassoc_of% hd₁]
      · rw [Category.assoc, pullback.lift_snd, hd₂]
    · rw [Category.assoc, hm₂, Category.assoc, pullback.lift_snd]
  have hdm : d default ∈ Set.range m := ⟨(d ≫ coverMap f Y t) default, by
    rw [← Scheme.Hom.comp_apply, hd]⟩
  refine Set.Subset.antisymm (hcl.connectedComponent_subset hdm) ?_
  exact (isConnected_range m.continuous).isPreconnected.subset_connectedComponent hdm

omit [GeometricallyConnected f] in
lemma geometricallyReduced_toBase [GeometricallyReduced f] : GeometricallyReduced (toBase f Y) := by
  refine ⟨fun K _ t Z p q h ↦ ?_⟩
  have hred : IsReduced (pullback f t) :=
    GeometricallyReduced.geometrically_isReduced (f := f) t _ _ (IsPullback.of_hasPullback f t)
  have : IsReduced (pullback (toBase f Y) t) := AlgebraicGeometry.isReduced_of_etale (coverMap f Y t)
  exact isReduced_of_isOpenImmersion (h.isoPullback).hom

variable [Flat f] [LocallyOfFinitePresentation f] [QuasiCompact f] [QuasiSeparated f]
  [GeometricallyReduced f]

omit [GeometricallyConnected f] in
/-- The pairs on the same component form an open set. -/
lemma isOpen_locus_pairs : IsOpen (pairs f Y).locus := by
  have := geometricallyReduced_toBase f Y
  have h1 : Flat (toBase f Y) := inferInstance
  have h2 : LocallyOfFinitePresentation (toBase f Y) := inferInstance
  have h3 : QuasiCompact (toBase f Y) := inferInstance
  have h4 : QuasiSeparated (toBase f Y) := inferInstance
  have e1 : FinitePresentation (pullback.fst (toBase f Y) (toBase f Y)) :=
    FinitePresentation.mk inferInstance inferInstance inferInstance
  have e2 : GeometricallyReduced (pullback.fst (toBase f Y) (toBase f Y)) := inferInstance
  have e3 : Flat (pullback.fst (toBase f Y) (toBase f Y)) := inferInstance
  exact @ConnectedAlongSection.isOpen_locus (pairs f Y) e1 e3 e2

/-- The open subscheme of the pairs on the same component. -/
noncomputable def samePairs : (pullback (toBase f Y) (toBase f Y)).Opens :=
  ⟨(pairs f Y).locus, isOpen_locus_pairs f Y⟩

/-- A pair `(y, y')` on the same component gives the pair of `y` and of the image of `y'` in `X`. -/
noncomputable def samePairsMap : (samePairs f Y).toScheme ⟶ pullback (toBase f Y) f :=
  (samePairs f Y).ι ≫ pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ Y.hom) (by
    rw [Category.assoc]; exact pullback.condition)

omit [GeometricallyConnected f] in
lemma samePairsMap_fst : samePairsMap f Y ≫ pullback.fst (toBase f Y) f =
    (samePairs f Y).ι ≫ pullback.fst (toBase f Y) (toBase f Y) := by
  rw [samePairsMap, Category.assoc, pullback.lift_fst]

omit [GeometricallyConnected f] in
lemma samePairsMap_snd : samePairsMap f Y ≫ pullback.snd (toBase f Y) f =
    (samePairs f Y).ι ≫ pullback.snd (toBase f Y) (toBase f Y) ≫ Y.hom := by
  rw [samePairsMap, Category.assoc, pullback.lift_snd]

omit [GeometricallyConnected f] in
lemma etale_samePairsMap : Etale (samePairsMap f Y) := by
  have h : IsPullback (pullback.snd (toBase f Y) (toBase f Y))
      (pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ Y.hom) (by
        rw [Category.assoc]; exact pullback.condition) :
          pullback (toBase f Y) (toBase f Y) ⟶ pullback (toBase f Y) f) (Y.hom : Y.left ⟶ X)
      (pullback.snd (toBase f Y) f) := by
    refine IsPullback.of_bot (h₃₁ := toBase f Y) (v₂₁ := pullback.fst (toBase f Y) f) (v₂₂ := f) ?_
      (pullback.lift_snd _ _ _).symm (IsPullback.of_hasPullback _ _).flip
    rw [pullback.lift_fst]
    exact (IsPullback.of_hasPullback (toBase f Y) (toBase f Y)).flip
  have : Etale (pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ Y.hom) (by
        rw [Category.assoc]; exact pullback.condition) :
          pullback (toBase f Y) (toBase f Y) ⟶ pullback (toBase f Y) f) :=
    MorphismProperty.of_isPullback (P := @Etale) h inferInstance
  rw [samePairsMap]
  infer_instance

include hY in
/-- Two pairs on the same component with the same image are equal, and every pair `(y, x)` is an image. -/
lemma samePairs_fieldPoints {K : Type u} [Field K] (z : Spec (.of K) ⟶ pullback (toBase f Y) f) :
    ∃! p : Spec (.of K) ⟶ (samePairs f Y).toScheme, p ≫ samePairsMap f Y = z := by
  let y : Spec (.of K) ⟶ Y.left := z ≫ pullback.fst (toBase f Y) f
  let t : Spec (.of K) ⟶ S := y ≫ toBase f Y
  let x : Spec (.of K) ⟶ pullback f t := pullback.lift (z ≫ pullback.snd (toBase f Y) f) (𝟙 _) (by
    rw [Category.assoc, ← pullback.condition, Category.id_comp]
    exact (Category.assoc _ _ _).symm)
  have hx₁ : x ≫ pullback.fst f t = z ≫ pullback.snd (toBase f Y) f := pullback.lift_fst _ _ _
  have hx₂ : x ≫ pullback.snd f t = 𝟙 _ := pullback.lift_snd _ _ _
  obtain ⟨ℓ, m, hℓ, hmc, hm₁, hm, hcomp⟩ := exists_fibre_section_locus f Y hY y t rfl
  let d : Spec (.of K) ⟶ pullback (toBase f Y) t := pullback.lift y (𝟙 _) (Category.id_comp _).symm
  have hd := hcomp d (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)
  have hloc : (pairsAt f Y y).locus = Set.range m :=
    (locus_eq_connectedComponent (pairsAt f Y y) rfl (default : Spec (.of K))).trans hd
  have hloc' : pairsAtι f Y y ⁻¹' (pairs f Y).locus = Set.range m := (locus_pairsAt f Y y).symm.trans hloc
  have hι₁ : pairsAtι f Y y ≫ pullback.fst (toBase f Y) (toBase f Y) = pullback.snd (toBase f Y) t ≫ y :=
    pullback.lift_fst _ _ _
  have hι₂ : pairsAtι f Y y ≫ pullback.snd (toBase f Y) (toBase f Y) = pullback.fst (toBase f Y) t :=
    pullback.lift_snd _ _ _
  have hms : m ≫ pullback.snd (toBase f Y) t = pullback.snd f t := by
    have h0 : coverMap f Y t ≫ pullback.snd f t = pullback.snd (toBase f Y) t := pullback.lift_snd _ _ _
    rw [← h0, ← Category.assoc, hm, Category.id_comp]
  -- the pair `(y, ℓ(x))`
  let q : Spec (.of K) ⟶ pullback (toBase f Y) (toBase f Y) := x ≫ m ≫ pairsAtι f Y y
  have hq₁ : q ≫ pullback.fst (toBase f Y) (toBase f Y) = y := by
    simp only [q, Category.assoc]
    rw [hι₁, reassoc_of% hms, reassoc_of% hx₂]
  have hq₂ : q ≫ pullback.snd (toBase f Y) (toBase f Y) = x ≫ ℓ := by
    simp only [q, Category.assoc]
    rw [hι₂, hm₁]
  have hqr : Set.range q ⊆ Set.range (samePairs f Y).ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨a, rfl⟩
    have h1 : (m (x a)) ∈ pairsAtι f Y y ⁻¹' (pairs f Y).locus := by
      rw [hloc']
      exact ⟨_, rfl⟩
    exact h1
  refine ⟨IsOpenImmersion.lift (samePairs f Y).ι q hqr, ?_, fun p hp ↦ ?_⟩
  · refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, samePairsMap_fst, IsOpenImmersion.lift_fac_assoc, hq₁]
    · rw [Category.assoc, samePairsMap_snd, IsOpenImmersion.lift_fac_assoc, reassoc_of% hq₂, hℓ, hx₁]
  · -- a pair on the same component over `(y, x)`
    let p₂ : Spec (.of K) ⟶ Y.left := p ≫ (samePairs f Y).ι ≫ pullback.snd (toBase f Y) (toBase f Y)
    have hp₁ : p ≫ (samePairs f Y).ι ≫ pullback.fst (toBase f Y) (toBase f Y) = y := by
      rw [← samePairsMap_fst, reassoc_of% hp]
    have hp₂ : p₂ ≫ Y.hom = z ≫ pullback.snd (toBase f Y) f := by
      simp only [p₂, Category.assoc]
      rw [← samePairsMap_snd, reassoc_of% hp]
    have hp₂' : p₂ ≫ toBase f Y = t := by
      rw [← Category.assoc, hp₂, Category.assoc, ← pullback.condition]
      exact (Category.assoc _ _ _).symm
    let e : Spec (.of K) ⟶ pullback (toBase f Y) t := pullback.lift p₂ (𝟙 _) (by
      rw [hp₂', Category.id_comp])
    have he₁ : e ≫ pullback.fst (toBase f Y) t = p₂ := pullback.lift_fst _ _ _
    have he₂ : e ≫ pullback.snd (toBase f Y) t = 𝟙 _ := pullback.lift_snd _ _ _
    have heι : e ≫ pairsAtι f Y y = p ≫ (samePairs f Y).ι := by
      refine pullback.hom_ext ?_ ?_
      · rw [Category.assoc, hι₁, reassoc_of% he₂, Category.assoc, hp₁]
      · rw [Category.assoc, hι₂, he₁, Category.assoc]
    have her : Set.range e ⊆ Set.range m := by
      rintro _ ⟨a, rfl⟩
      rw [← hloc']
      change (pairsAtι f Y y) (e a) ∈ (pairs f Y).locus
      rw [← Scheme.Hom.comp_apply, heι, Scheme.Hom.comp_apply]
      exact (p a).2
    obtain ⟨w, hw⟩ : ∃ w : Spec (.of K) ⟶ pullback f t, w ≫ m = e := by
      exact exists_lift_of_range_subset m e her
    have hwx : w = x := by
      have h1 : w = e ≫ coverMap f Y t := by rw [← hw, Category.assoc, hm, Category.comp_id]
      rw [h1]
      refine pullback.hom_ext ?_ ?_
      · rw [Category.assoc, pullback.lift_fst, reassoc_of% he₁, hp₂, hx₁]
      · rw [Category.assoc, pullback.lift_snd, he₂, hx₂]
    rw [← cancel_mono (samePairs f Y).ι, IsOpenImmersion.lift_fac, ← heι, ← hw, hwx, Category.assoc]

end Pairs

section Descent

variable [GeometricallyConnected f] [Flat f] [LocallyOfFinitePresentation f] [QuasiCompact f]
  [QuasiSeparated f] [GeometricallyReduced f]
  (hY : ∀ s, IsGeometricallyTrivial (f.fiberToSpecResidueField s) ((pb (f.fiberι s)).obj Y))

include hY in
/-- The pairs `(y, y')` on the same component are the pairs `(y, x)`, where `y` is a point of the covering
and `x` is a point of `X` over the same point of `S`. -/
theorem isIso_samePairsMap : IsIso (samePairsMap f Y) := by
  have het := etale_samePairsMap f Y
  have hinj : UniversallyInjective (samePairsMap f Y) := by
    refine ((tfae_universallyInjective (samePairsMap f Y)).out 1 2).mpr ?_
    intro K hK p q hpq
    exact (samePairs_fieldPoints f Y hY (p ≫ samePairsMap f Y)).unique rfl hpq.symm
  have hsurj : Surjective (samePairsMap f Y) := by
    refine ⟨fun z ↦ ?_⟩
    obtain ⟨p, hp, -⟩ := samePairs_fieldPoints f Y hY
      ((pullback (toBase f Y) f).fromSpecResidueField z)
    refine ⟨p default, ?_⟩
    rw [← Scheme.Hom.comp_apply, hp]
    have : (pullback (toBase f Y) f).fromSpecResidueField z default ∈
      Set.range ((pullback (toBase f Y) f).fromSpecResidueField z) := ⟨_, rfl⟩
    rwa [Scheme.range_fromSpecResidueField] at this
  exact isIso_of_etale_of_universallyInjective_of_surjective _

omit [Flat f] [LocallyOfFinitePresentation f] [QuasiCompact f] [QuasiSeparated f] [GeometricallyReduced f] in
/-- Two morphisms over `X` from `Z` to the covering are equal, if `Z` has a map to a scheme `B` with
connected fibres, and they are equal on a section of this map. -/
lemma hom_ext_of_section {Z B : Scheme.{u}} (p : Z ⟶ B) [GeometricallyConnected p] (σ : B ⟶ Z)
    (hσ : σ ≫ p = 𝟙 B) {a b : Z ⟶ Y.left} (hab : a ≫ Y.hom = b ≫ Y.hom) (h : σ ≫ a = σ ≫ b) :
    a = b := by
  let Δ := pullback.diagonal (Y.hom : Y.left ⟶ X)
  let w : Z ⟶ pullback Y.hom Y.hom := pullback.lift a b hab
  have hop : IsOpenImmersion (pullback.fst w Δ) := inferInstance
  have hcl : IsClosedImmersion (pullback.fst w Δ) := inferInstance
  have hclopen : IsClopen (Set.range (pullback.fst w Δ)) :=
    ⟨(pullback.fst w Δ).isClosedEmbedding.isClosed_range, (pullback.fst w Δ).isOpenEmbedding.isOpen_range⟩
  have hsec : ∀ y : B, σ y ∈ Set.range (pullback.fst w Δ) := by
    intro y
    have h1 : σ ≫ w = (σ ≫ a) ≫ Δ := by
      refine pullback.hom_ext ?_ ?_
      · rw [Category.assoc, Category.assoc, pullback.diagonal_fst, Category.comp_id]
        exact congrArg (σ ≫ ·) (pullback.lift_fst a b hab)
      · rw [Category.assoc, Category.assoc, pullback.diagonal_snd, Category.comp_id, h]
        exact congrArg (σ ≫ ·) (pullback.lift_snd a b hab)
    refine ⟨pullback.lift σ (σ ≫ a) h1 y, ?_⟩
    rw [← Scheme.Hom.comp_apply, pullback.lift_fst]
  have hsurj : Surjective (pullback.fst w Δ) := by
    refine ⟨fun z ↦ ?_⟩
    have hc : _root_.IsPreconnected (p ⁻¹' {p z}) := (p.isConnected_preimage_singleton (p z)).isPreconnected
    have h1 : σ (p z) ∈ p ⁻¹' {p z} := by
      change p (σ (p z)) = p z
      rw [← Scheme.Hom.comp_apply, hσ]
      rfl
    exact hc.subset_isClopen hclopen ⟨σ (p z), h1, hsec _⟩ rfl
  have : IsIso (pullback.fst w Δ) := (isIso_iff_isOpenImmersion_and_surjective _).mpr ⟨hop, hsurj⟩
  have h2 : pullback.fst w Δ ≫ a = pullback.fst w Δ ≫ b := by
    have h3 := pullback.condition (f := w) (g := Δ)
    have h4 := congrArg (· ≫ pullback.fst Y.hom Y.hom) h3
    have h5 := congrArg (· ≫ pullback.snd Y.hom Y.hom) h3
    simp only [Category.assoc] at h4 h5
    rw [pullback.lift_fst, pullback.diagonal_fst, Category.comp_id] at h4
    rw [pullback.lift_snd, pullback.diagonal_snd, Category.comp_id] at h5
    rw [h4, h5]
  rwa [cancel_epi] at h2

include hY in
/-- A covering that is trivial on the fibres has a descent datum relative to `f`: it sends `(y, x)` to the
point over `x` on the component of `y`. -/
theorem exists_descentDatum : Nonempty (DescentDatum f (Y.hom : Y.left ⟶ X)) := by
  have hiso := isIso_samePairsMap f Y hY
  let act : pullback (toBase f Y) f ⟶ Y.left :=
    inv (samePairsMap f Y) ≫ (samePairs f Y).ι ≫ pullback.snd (toBase f Y) (toBase f Y)
  have hact : act ≫ Y.hom = pullback.snd (toBase f Y) f := by
    simp only [act, Category.assoc]
    rw [← samePairsMap_snd, IsIso.inv_hom_id_assoc]
  have hunit : pullback.lift (𝟙 Y.left) Y.hom (Category.id_comp _) ≫ act = 𝟙 Y.left := by
    have hr : Set.range (pullback.lift (𝟙 Y.left) (𝟙 Y.left) rfl :
        Y.left ⟶ pullback (toBase f Y) (toBase f Y)) ⊆ Set.range (samePairs f Y).ι := by
      rw [Scheme.Opens.range_ι]
      rintro _ ⟨y, rfl⟩
      exact ((pairs f Y).mem_locus _).mpr ⟨y, (pairs f Y).sectionPoint y,
        (pairs f Y).sectionPoint_mem_fiberComponent y, (pairs f Y).fiberι_sectionPoint y⟩
    let d : Y.left ⟶ (samePairs f Y).toScheme := IsOpenImmersion.lift (samePairs f Y).ι _ hr
    have hd : d ≫ (samePairs f Y).ι = pullback.lift (𝟙 Y.left) (𝟙 Y.left) rfl := IsOpenImmersion.lift_fac _ _ _
    have hd' : d ≫ samePairsMap f Y = pullback.lift (𝟙 Y.left) Y.hom (Category.id_comp _) := by
      refine pullback.hom_ext ?_ ?_
      · rw [Category.assoc, samePairsMap_fst, reassoc_of% hd, pullback.lift_fst, pullback.lift_fst]
      · rw [Category.assoc, samePairsMap_snd, reassoc_of% hd, pullback.lift_snd_assoc, pullback.lift_snd,
          Category.id_comp]
    rw [← hd', Category.assoc, IsIso.hom_inv_id_assoc, reassoc_of% hd, pullback.lift_snd]
  refine ⟨{ act := act, act_comp := hact, unit := hunit, assoc := ?_ }⟩
  -- both sides agree where the third member is the second one
  let Z := pullback (pullback.snd (toBase f Y) f ≫ f) f
  let p : Z ⟶ pullback (toBase f Y) f := pullback.fst _ _
  have hp : GeometricallyConnected p := inferInstance
  let σ : pullback (toBase f Y) f ⟶ Z := pullback.lift (𝟙 _) (pullback.snd (toBase f Y) f)
    (Category.id_comp _)
  have hσ : σ ≫ p = 𝟙 _ := pullback.lift_fst _ _ _
  have hσ' : σ ≫ pullback.snd (pullback.snd (toBase f Y) f ≫ f) f = pullback.snd (toBase f Y) f :=
    pullback.lift_snd _ _ _
  have hside {W : Scheme.{u}} (u : W ⟶ pullback (toBase f Y) f) :
      (u ≫ act) ≫ Y.hom = u ≫ pullback.snd (toBase f Y) f := by rw [Category.assoc, hact]
  refine hom_ext_of_section Y p σ hσ ?_ ?_
  · refine (hside _).trans (Eq.trans ?_ (hside _).symm)
    exact (pullback.lift_snd _ _ _).trans (pullback.lift_snd _ _ _).symm
  · have key {a : Z ⟶ Y.left} {b : Z ⟶ X} (h : a ≫ toBase f Y = b ≫ f)
        {c : pullback (toBase f Y) f ⟶ Y.left} {d : pullback (toBase f Y) f ⟶ X}
        (h' : c ≫ toBase f Y = d ≫ f) (hc : σ ≫ a = c) (hd : σ ≫ b = d) :
        σ ≫ pullback.lift a b h = pullback.lift c d h' := by
      subst hc hd
      refine pullback.hom_ext ?_ ?_
      · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst]
      · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd]
    have hl (c : pullback (toBase f Y) f ⟶ Y.left) : σ ≫ p ≫ c = c := by
      rw [← Category.assoc, hσ, Category.id_comp]
    have hact' : act ≫ toBase f Y = pullback.snd (toBase f Y) f ≫ f := by
      rw [← Category.assoc, hact]
    have e1 : pullback.lift act (pullback.snd (toBase f Y) f) hact' ≫ act = act := by
      have h1 : pullback.lift act (pullback.snd (toBase f Y) f) hact' =
          act ≫ pullback.lift (𝟙 Y.left) Y.hom (Category.id_comp _) := by
        refine pullback.hom_ext ?_ ?_
        · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst, Category.comp_id]
        · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, hact]
      rw [h1, Category.assoc, hunit, Category.comp_id]
    have e2 : pullback.lift (pullback.fst (toBase f Y) f) (pullback.snd (toBase f Y) f)
        pullback.condition = 𝟙 _ := by
      refine pullback.hom_ext ?_ ?_
      · rw [pullback.lift_fst, Category.id_comp]
      · rw [pullback.lift_snd, Category.id_comp]
    refine (Category.assoc _ _ _).symm.trans (Eq.trans ?_ (Category.assoc _ _ _))
    refine (congrArg (· ≫ act) (key _ hact' (hl act) hσ')).trans ?_
    refine Eq.trans ?_ (congrArg (· ≫ act) (key _ pullback.condition (hl _) hσ')).symm
    rw [e1, e2, Category.id_comp]

end Descent

end SeparableDescent

section Main

variable {S X : Scheme.{u}} (f : X ⟶ S) (Y : MorphismProperty.Over FEt ⊤ X)
  [GeometricallyConnected f] [Flat f] [LocallyOfFinitePresentation f] [QuasiCompact f]
  [QuasiSeparated f] [GeometricallyReduced f]

/-- **IX.6.10, corrected**, for a morphism with a section. Let `f : X ⟶ S` be flat and of finite
presentation, with geometrically reduced and geometrically connected fibres, and with a section. An étale
covering `Y` of `X` that is geometrically trivial on every fibre of `f` is isomorphic to `X ×_S S'` for a
finite étale `S'` over `S`.

SGA claims this for `f` universally open of finite presentation. That is false, see
`exists_universallyOpen_and_not_exists_iso_pullback`. SGA takes `Y` étale over `X`, and the conclusion is
that `S'` is étale; here `Y` is finite étale. -/
theorem isGeometricallyTrivial_of_section (σ : S ⟶ X) (hσ : σ ≫ f = 𝟙 S)
    (hY : ∀ s, IsGeometricallyTrivial (f.fiberToSpecResidueField s) ((pb (f.fiberι s)).obj Y)) :
    IsGeometricallyTrivial f Y := by
  obtain ⟨D⟩ := SeparableDescent.exists_descentDatum f Y hY
  obtain ⟨S', b, v, hb, hv, -⟩ := D.isEffective_of_section hσ FEt Y.prop
  exact ⟨MorphismProperty.Over.mk ⊤ b hb,
    ⟨MorphismProperty.Over.isoMk hv.isoPullback.symm (hv.isoPullback_inv_snd)⟩⟩

/-- **IX.6.10, corrected.** Let `f : X ⟶ S` be flat, surjective and of finite presentation, with
geometrically reduced and geometrically connected fibres. An étale covering `Y` of `X` that is
geometrically trivial on every fibre of `f` is isomorphic to `X ×_S S'` for a finite étale `S'` over `S`.

SGA claims this for `f` universally open of finite presentation. That is false, see
`exists_universallyOpen_and_not_exists_iso_pullback`. SGA takes `Y` étale over `X`, and the conclusion is
that `S'` is étale; here `Y` is finite étale. -/
theorem isGeometricallyTrivial_of_flat [Surjective f]
    (hY : ∀ s, IsGeometricallyTrivial (f.fiberToSpecResidueField s) ((pb (f.fiberι s)).obj Y)) :
    IsGeometricallyTrivial f Y := by
  obtain ⟨D⟩ := SeparableDescent.exists_descentDatum f Y hY
  have hP : etaleSeparatedFiniteType (Y.hom : Y.left ⟶ X) := ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩
  obtain ⟨S', b, v, hb, hv, -⟩ := (isEffectiveDescentMorphism_of_flat f).2 _ D hP
  have hfin : FEt b :=
    ⟨MorphismProperty.of_isPullback_of_descendsAlong (P := @IsFinite)
      (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact) hv.flip ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩
      (inferInstance : IsFinite (Y.hom : Y.left ⟶ X)), hb.1.1⟩
  exact ⟨MorphismProperty.Over.mk ⊤ b hfin,
    ⟨MorphismProperty.Over.isoMk hv.isoPullback.symm (hv.isoPullback_inv_snd)⟩⟩

/-- **IX.6.10, corrected**: for `f` as in `isGeometricallyTrivial_of_flat`, an étale covering of `X` comes
from `S` if and only if it is geometrically trivial on every fibre of `f`. -/
theorem isGeometricallyTrivial_iff_of_flat [Surjective f] : IsGeometricallyTrivial f Y ↔
    ∀ s, IsGeometricallyTrivial (f.fiberToSpecResidueField s) ((pb (f.fiberι s)).obj Y) := by
  refine ⟨fun ⟨T, ⟨e⟩⟩ s ↦ ?_, isGeometricallyTrivial_of_flat f Y⟩
  refine ⟨(pb (S.fromSpecResidueField s)).obj T, ⟨?_⟩⟩
  exact ((MorphismProperty.Over.pullbackComp (f.fiberToSpecResidueField s)
      (S.fromSpecResidueField s)).app T).symm ≪≫
    (MorphismProperty.Over.pullbackCongr (f.fiber_fac s).symm).app T ≪≫
    (MorphismProperty.Over.pullbackComp (f.fiberι s) f).app T ≪≫ (pb (f.fiberι s)).mapIso e

end Main

end SGA.SGA1.ExposeIX
