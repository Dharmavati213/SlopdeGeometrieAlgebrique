/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.CategoryTheory.Localization.Opposite
import SGA.SGA4.ExposeVI.LimitSiteCoherent
import SGA.SGA4.ExposeVI.SectionsOfFibredTopos

/-!
# SGA 4 VI 8.2.9: sheaves on the limit of a fibred site

Let `p : C ⥤ I` be a fibred site over a cofiltered category, with limit site `Q : C ⥤ L` (see `LimitSite`).

* A presheaf on `L` is a sheaf iff its composite with `Q` is a sheaf on the total site (`isSheaf_limitTopology_iff`).
* 8.2.9: the direct image functor of `Q` is fully faithful. Its image consists of the sheaves on the total site that send the
  cartesian arrows to bijections (`isEquivalence_limitDirectImage`). With 7.4.7: the sheaves on `L` are the cartesian
  sections of the fibred topos (`isEquivalence_toCartesianSections`).
-/

universe w v₁ u₁ v₂ u₂ v₃ u₃ t

open CategoryTheory Limits Functor Opposite SGA.SGA1.ExposeVI

namespace SGA.SGA4.ExposeVI

variable {I : Type u₁} {C : Type u₂} [Category.{v₁} I] [Category.{v₂} C] {p : C ⥤ I}

namespace FibredSite

/-- Let `R` be a sieve on an object `Z` of `L`, and let `Z` be isomorphic to `Q(X)`. Suppose that the arrows of `R` are, up to
the isomorphism, the arrows that factor through an arrow of `S`, for a sieve `S` on `X`. Then `G` has the sheaf property for
`R` if `G ∘ Q` has it for `S`. -/
theorem isSheafFor_of_sieve {L : Type u₃} [Category.{v₃} L] (Q : C ⥤ L) {G : Lᵒᵖ ⥤ Type t} {X : C} {Z : L} (e : Q.obj X ≅ Z) (S : Sieve X) (R : Sieve Z)
    (h₁ : ∀ ⦃Y : C⦄ (f : Y ⟶ X), S f → R (Q.map f ≫ e.hom))
    (h₂ : ∀ ⦃W : L⦄ (g : W ⟶ Z), R g → ∃ (Y : C) (f : Y ⟶ X) (a : W ⟶ Q.obj Y), S f ∧ g = a ≫ Q.map f ≫ e.hom)
    (hG : Presieve.IsSheafFor (Q.op ⋙ G) S.arrows) : Presieve.IsSheafFor G R.arrows := by
  intro y hy
  let x : Presieve.FamilyOfElements (Q.op ⋙ G) S.arrows := fun Y f hf => y (Q.map f ≫ e.hom) (h₁ f hf)
  have hx : x.Compatible := by
    intro Y₁ Y₂ W a₁ a₂ f₁ f₂ hf₁ hf₂ haf
    refine hy (Q.map a₁) (Q.map a₂) (h₁ f₁ hf₁) (h₁ f₂ hf₂) ?_
    rw [← Category.assoc, ← Category.assoc, ← Q.map_comp, ← Q.map_comp, haf]
  obtain ⟨s, hs, hu⟩ := hG x hx
  have hmap : ∀ {Y : C} (f : Y ⟶ X) (s : G.obj (op (Q.obj X))),
      G.map (Q.map f ≫ e.hom).op (G.map e.inv.op s) = (Q.op ⋙ G).map f.op s := by
    intro Y f s
    rw [← Functor.map_comp_apply, ← op_comp, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rfl
  refine ⟨G.map e.inv.op s, fun W g hg => ?_, fun s' hs' => ?_⟩
  · obtain ⟨Y, f, a, hf, rfl⟩ := h₂ g hg
    rw [op_comp, Functor.map_comp_apply, hmap, hs f hf]
    have h3 := hy (Y₁ := Q.obj Y) (Y₂ := W) (Z := W) a (𝟙 W) (h₁ f hf) hg (by rw [Category.id_comp])
    rw [op_id, Functor.map_id_apply] at h3
    exact h3
  · have h4 : G.map e.hom.op s' = s := by
      refine hu _ fun Y f hf => ?_
      have h5 := hs' (Q.map f ≫ e.hom) (h₁ f hf)
      rw [op_comp, Functor.map_comp_apply] at h5
      exact h5
    rw [← h4, ← Functor.map_comp_apply, ← op_comp, Iso.inv_hom_id, op_id, Functor.map_id_apply]

variable (A : FibredSite p) [p.IsFibered] [IsCofiltered I] {L : Type u₃} [Category.{v₃} L] (Q : C ⥤ L)
  [Q.IsLocalization (cartesianArrows p)]

/-- A presheaf of sets on the limit is a sheaf iff its composite with `Q` is a sheaf on the total site. -/
theorem isSheaf_limitTopology_iff (G : Lᵒᵖ ⥤ Type t) :
    Presieve.IsSheaf (A.limitTopology Q) G ↔ Presieve.IsSheaf A.totalTopology (Q.op ⋙ G) := by
  constructor
  · intro hG
    have := A.isContinuous_limitTopology Q
    exact Functor.op_comp_isSheaf_of_isSheaf_type Q _ hG
  · intro hG X R hR
    have hflat : RepresentablyFlat Q := representablyFlat_of_fractions (cartesianArrows p) Q
    have hflat' := Functor.isCoveringFlat_of_representablyFlat Q ⊥
    -- The images of the covering sieves cover for the finest topology for which `G` is a sheaf.
    have h : CoverPreserving A.totalTopology (Sheaf.finestTopologySingle G) Q := by
      refine ⟨fun {X S} hS Z h => ?_⟩
      have := Localization.essSurj Q (cartesianArrows p)
      let e := Q.objObjPreimageIso Z
      obtain ⟨φ, hφ⟩ := Localization.exists_rightFraction Q (cartesianArrows p) (e.hom ≫ h)
      have h1 : Q.map φ.s ≫ e.hom ≫ h = Q.map φ.f := by
        rw [hφ]
        exact φ.map_s_comp_map Q _
      have hs : IsIso (Q.map φ.s) := Localization.inverts Q (cartesianArrows p) φ.s φ.hs
      have h1' : (asIso (Q.map φ.s) ≪≫ e).hom ≫ h = Q.map φ.f := by simpa using h1
      refine isSheafFor_of_sieve Q (asIso (Q.map φ.s) ≪≫ e) (S.pullback φ.f) _ (fun Y f hf => ?_)
        (fun W g hg => ?_) (hG _ (A.totalTopology.pullback_stable φ.f hS))
      · change (S.functorPushforward Q) ((Q.map f ≫ (asIso (Q.map φ.s) ≪≫ e).hom) ≫ h)
        rw [Category.assoc, h1', ← Q.map_comp]
        exact Sieve.image_mem_functorPushforward _ _ hf
      · obtain ⟨Y, f, a, hf, hg'⟩ := hg
        -- Two arrows with the same image come from one object.
        let g' : W ⟶ Q.obj φ.X' := g ≫ (asIso (Q.map φ.s) ≪≫ e).inv
        have hg'' : g' ≫ Q.map φ.f = a ≫ Q.map f := by
          rw [← hg', ← h1']
          simp [g']
        obtain ⟨Z', q₁, q₂, c, hc₁, hc₂⟩ := GrothendieckTopology.HoldsLocally.of_bot (hflat'.pair g' a)
        have e1 : c ≫ Q.map (q₁ ≫ φ.f) = c ≫ Q.map (q₂ ≫ f) := by
          rw [Q.map_comp, Q.map_comp, reassoc_of% hc₁, reassoc_of% hc₂]
          simpa using hg''
        obtain ⟨Z'', i, c', hi, hc'⟩ :=
          GrothendieckTopology.HoldsLocally.of_bot (hflat'.parallel c (q₁ ≫ φ.f) (q₂ ≫ f) e1)
        refine ⟨Z'', i ≫ q₁, c', ?_, ?_⟩
        · change S ((i ≫ q₁) ≫ φ.f)
          rw [Category.assoc, hi, ← Category.assoc]
          exact S.downward_closed hf _
        · have e2 : c' ≫ Q.map (i ≫ q₁) = g' := by
            rw [Q.map_comp, reassoc_of% hc', hc₁]
            simp
          rw [← Category.assoc, e2]
          simp [g']
    have h2 : R ∈ Sheaf.finestTopologySingle G X := hR _ h
    have h3 : Presieve.IsSheafFor G (R.pullback (𝟙 X)).arrows := h2 X (𝟙 X)
    rwa [Sieve.pullback_id] at h3

/-- VI.8.2.9: the sheaves on the total site that send the cartesian arrows to bijections. -/
def cartesianSheaves : ObjectProperty (Sheaf A.totalTopology (Type t)) := fun G =>
  ∀ ⦃X Y : C⦄ (m : X ⟶ Y), cartesianArrows p m → IsIso (G.obj.map m.op)

/-- VI.8.2.9: the direct image functor of `Q`, with values in the sheaves that send the cartesian arrows to bijections. -/
def limitDirectImage : Sheaf (A.limitTopology Q) (Type t) ⥤ (A.cartesianSheaves).FullSubcategory :=
  have := A.isContinuous_limitTopology Q
  (A.cartesianSheaves).lift (Q.sheafPushforwardContinuous (Type t) A.totalTopology (A.limitTopology Q)) fun G X Y m hm => by
    have := Localization.inverts Q (cartesianArrows p) m hm
    exact inferInstanceAs (IsIso (G.obj.map (Q.map m).op))

/-- VI.8.2.9, in terms of the total site: the direct image functor of `Q` is an equivalence from the sheaves on the limit site
to the sheaves on the total site that send the cartesian arrows to bijections. -/
theorem isEquivalence_limitDirectImage :
    (A.limitDirectImage Q : Sheaf (A.limitTopology Q) (Type t) ⥤ _).IsEquivalence := by
  have := A.isContinuous_limitTopology Q
  have hloc : Q.op.IsLocalization (cartesianArrows p).op := inferInstance
  have hfaith := Localization.faithful_whiskeringLeft Q.op (cartesianArrows p).op (Type t)
  have hfull := Localization.full_whiskeringLeft Q.op (cartesianArrows p).op (Type t)
  refine ⟨⟨fun {G G'} τ τ' h => ?_⟩, ⟨fun {G G'} τ => ?_⟩, ⟨fun G => ?_⟩⟩
  · refine (sheafToPresheaf _ _).map_injective (((whiskeringLeft _ _ (Type t)).obj Q.op).map_injective ?_)
    exact congrArg (fun k => k.hom.hom) h
  · obtain ⟨σ, hσ⟩ := ((whiskeringLeft _ _ (Type t)).obj Q.op).map_surjective τ.hom.hom
    exact ⟨⟨σ⟩, ObjectProperty.hom_ext _ ((sheafToPresheaf _ _).map_injective hσ)⟩
  · have hinv : (cartesianArrows p).op.IsInvertedBy G.obj.obj := fun X Y m hm => G.property m.unop hm
    let G' : Lᵒᵖ ⥤ Type t := Localization.lift G.obj.obj hinv Q.op
    let e : Q.op ⋙ G' ≅ G.obj.obj := Localization.fac G.obj.obj hinv Q.op
    have hG' : Presieve.IsSheaf (A.limitTopology Q) G' := by
      rw [A.isSheaf_limitTopology_iff Q]
      exact Presieve.isSheaf_iso _ e.symm ((isSheaf_iff_isSheaf_of_type _ _).1 G.obj.property)
    refine ⟨⟨G', (isSheaf_iff_isSheaf_of_type _ _).2 hG'⟩, ⟨ObjectProperty.isoMk _ ?_⟩⟩
    exact (fullyFaithfulSheafToPresheaf _ _).preimageIso e

/-- VI.8.2.9: a section is cartesian if all the maps `γ_f : F_j ⟶ f_* F_i` are bijective. -/
def cartesianSections : ObjectProperty (Sections.{v₁, u₁, v₂, u₂, t} A) := fun σ =>
  ∀ ⦃i j : I⦄ (f : i ⟶ j) (X : Fiber p j), Function.Bijective ((σ.γ f).app (op X))

omit [p.IsFibered] [IsCofiltered I] in
/-- A sheaf on the total site sends the cartesian arrows to bijections iff its section is cartesian. -/
theorem cartesianSections_iff (G : Sheaf A.totalTopology (Type t)) :
    A.cartesianSections (A.toSections.obj G) ↔ A.cartesianSheaves G := by
  constructor
  · intro h X Y m hm
    -- A cartesian arrow is a transport, up to an isomorphism.
    have hm' : p.IsCartesian (p.map m) m := hm
    let Y₀ := toFibre p Y
    let t := A.cleavage.transport (p.map m) Y₀
    have ht : p.IsCartesian (p.map m) t := A.cleavage.transport_isCartesian _ _
    let e := IsCartesian.domainUniqueUpToIso p (p.map m) t m
    have he : e.hom ≫ t = m := IsCartesian.fac p (p.map m) t m
    have h1 : IsIso (G.obj.map t.op) := (isIso_iff_bijective _).2 (h (p.map m) Y₀)
    rw [← he, op_comp, G.obj.map_comp]
    infer_instance
  · intro h i j f X
    exact (isIso_iff_bijective _).1 (h _ (cartesianArrows_transport A.cleavage f X))

/-- VI.8.2.9: the functor from the sheaves on the limit site to the cartesian sections of the fibred topos. It sends a sheaf to
the family of its direct images on the fibres. -/
noncomputable def toCartesianSections :
    Sheaf (A.limitTopology Q) (Type t) ⥤ (A.cartesianSections : ObjectProperty (Sections.{v₁, u₁, v₂, u₂, t} A)).FullSubcategory :=
  (A.cartesianSections).lift (A.limitDirectImage Q ⋙ (A.cartesianSheaves).ι ⋙ A.toSections) fun G =>
    (A.cartesianSections_iff _).2 ((A.limitDirectImage Q).obj G).property

/-- VI.8.2.9: the sheaves on the limit site are the same as the cartesian sections of the fibred topos. SGA says this for
fibred topoi; by 8.2.3 the limit of the topoi is the topos of the limit site. -/
theorem isEquivalence_toCartesianSections :
    (A.toCartesianSections Q : Sheaf (A.limitTopology Q) (Type t) ⥤ _).IsEquivalence := by
  have h1 := isEquivalence_limitDirectImage.{v₁, u₁, v₂, u₂, v₃, u₃, t} A Q
  have h2 := isEquivalence_toSections.{v₁, u₁, v₂, u₂, t} A
  have hff : (A.limitDirectImage Q ⋙ (A.cartesianSheaves).ι ⋙ A.toSections :
    Sheaf (A.limitTopology Q) (Type t) ⥤ _).FullyFaithful :=
    (FullyFaithful.ofFullyFaithful _).comp ((FullyFaithful.ofFullyFaithful _).comp (FullyFaithful.ofFullyFaithful _))
  refine ⟨⟨fun {G G'} τ τ' h => ?_⟩, ⟨fun {G G'} τ => ?_⟩, ⟨fun σ => ?_⟩⟩
  · exact hff.map_injective (congrArg (fun k => k.hom) h)
  · exact ⟨hff.preimage τ.hom, ObjectProperty.hom_ext _ (hff.map_preimage τ.hom)⟩
  · let G := (toSections.{v₁, u₁, v₂, u₂, t} A).objPreimage σ.obj
    let e : A.toSections.obj G ≅ σ.obj := (toSections.{v₁, u₁, v₂, u₂, t} A).objObjPreimageIso σ.obj
    -- "Cartesian" passes through an isomorphism.
    have hG : A.cartesianSections (A.toSections.obj G) := by
      intro i j f X
      let en (i : I) (X : Fiber p i) : Function.Bijective ((Sections.Hom.app e.hom i).hom.app (op X)) := by
        have hinv : ∀ {σ₁ σ₂ : Sections.{v₁, u₁, v₂, u₂, t} A} (α : σ₁ ⟶ σ₂) (β : σ₂ ⟶ σ₁), α ≫ β = 𝟙 _ →
            ∀ s, (Sections.Hom.app β i).hom.app (op X) ((Sections.Hom.app α i).hom.app (op X) s) = s := by
          intro σ₁ σ₂ α β hαβ s
          exact congrArg (fun k : Sections.Hom _ _ => (ConcreteCategory.hom ((k.app i).hom.app (op X))) s) hαβ
        refine Function.bijective_iff_has_inverse.2 ⟨fun s => (Sections.Hom.app e.inv i).hom.app (op X) s, ?_, ?_⟩
        · exact fun s => hinv e.hom e.inv e.hom_inv_id s
        · exact fun s => hinv e.inv e.hom e.inv_hom_id s
      have hcomm : (fun s => (Sections.Hom.app e.hom i).hom.app (op ((A.cleavage.pullback f).obj X))
          (((A.toSections.obj G).γ f).app (op X) s)) =
          (fun s => (σ.obj.γ f).app (op X) ((Sections.Hom.app e.hom j).hom.app (op X) s)) :=
        funext fun s => Sections.Hom.comm e.hom f X s
      have h3 : Function.Bijective (fun s => (σ.obj.γ f).app (op X) ((Sections.Hom.app e.hom j).hom.app (op X) s)) :=
        (σ.property f X).comp (en j X)
      rw [← hcomm] at h3
      exact (Function.Bijective.of_comp_iff' (en i _) _).1 h3
    let G₀ : (A.cartesianSheaves).FullSubcategory := ⟨G, (A.cartesianSections_iff G).1 hG⟩
    let e₀ : (A.limitDirectImage Q).obj ((A.limitDirectImage Q).objPreimage G₀) ≅ G₀ :=
      (A.limitDirectImage Q).objObjPreimageIso G₀
    refine ⟨(A.limitDirectImage Q).objPreimage G₀, ⟨ObjectProperty.isoMk _ ?_⟩⟩
    exact ((A.cartesianSheaves).ι ⋙ A.toSections).mapIso e₀ ≪≫ e

end FibredSite

end SGA.SGA4.ExposeVI
