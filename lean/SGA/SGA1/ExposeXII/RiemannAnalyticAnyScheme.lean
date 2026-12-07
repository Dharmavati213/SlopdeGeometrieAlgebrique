/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXII.MorphismComparisonAnyScheme
import SGA.SGA1.ExposeXII.RiemannAnalytic

/-!
# SGA 1, XII.5.1, for schemes that need not be separated

Let `X` be a scheme locally of finite type over `ℂ`, separated or not, and `X^an = AnalyticOf.space X`. Then
`X' ↦ X'^an` is an equivalence between the finite étale coverings of `X` and the finite étale coverings of the
analytic space `X^an` (`AnalyticOf.analyticRiemannExistence_anyScheme`). `RiemannAnalytic` proves this if `X`
is separated.

If `X` is not separated, the space `X^an` is not Hausdorff. "Finite" then means: proper, separated, with finite
fibres, as in XII.3.2 (vi).
-/

noncomputable section

open CategoryTheory AlgebraicGeometry AnalyticGeometry Topology

namespace SGA.SGA1.ExposeXII

/-- Let `f : E → B` be a proper local homeomorphism with finite fibres, and a separated map. If `B` is locally
Hausdorff, then `f` is a covering map. -/
lemma isCoveringMap_of_isSeparatedMap {E B : Type*} [TopologicalSpace E] [TopologicalSpace B] {f : E → B}
    (hloc : IsLocalHomeomorph f) (hprop : IsProperMap f) (hsep : IsSeparatedMap f)
    (hfin : ∀ b, (f ⁻¹' {b}).Finite) (hB : ∀ b : B, ∃ s : Set B, IsOpen s ∧ b ∈ s ∧ T2Space s) :
    IsCoveringMap f := by
  intro b
  obtain ⟨s, hs, hbs, hT2⟩ := hB b
  have hfs : IsOpen (f ⁻¹' s) := hs.preimage hloc.continuous
  let g : f ⁻¹' s → s := s.restrictPreimage f
  -- `f⁻¹(s)` is Hausdorff
  have : T2Space (f ⁻¹' s) := by
    refine ⟨fun x y hxy ↦ ?_⟩
    by_cases h : f x = f y
    · obtain ⟨U, V, hU, hV, hxU, hyV, hd⟩ := hsep x.1 y.1 h fun e ↦ hxy (Subtype.ext e)
      exact ⟨Subtype.val ⁻¹' U, Subtype.val ⁻¹' V, hU.preimage continuous_subtype_val,
        hV.preimage continuous_subtype_val, hxU, hyV, hd.preimage _⟩
    · obtain ⟨U, V, hU, hV, hxU, hyV, hd⟩ := t2_separation (X := s) (x := g x) (y := g y)
        fun e ↦ h (congrArg Subtype.val e)
      have hg : Continuous g := hloc.continuous.restrictPreimage
      exact ⟨g ⁻¹' U, g ⁻¹' V, hU.preimage hg, hV.preimage hg, hxU, hyV, hd.preimage _⟩
  have hgloc : IsLocalHomeomorph g := by
    have h1 : IsLocalHomeomorph (Subtype.val ∘ g) :=
      hloc.comp hfs.isOpenEmbedding_subtypeVal.isLocalHomeomorph
    exact IsLocalHomeomorph.of_comp h1 hs.isOpenEmbedding_subtypeVal.isLocalHomeomorph
      hloc.continuous.restrictPreimage
  have hgprop : IsProperMap g := hprop.restrictPreimage s
  have hgfin (c : s) : (g ⁻¹' {c}).Finite := by
    refine Set.Finite.of_finite_image ((hfin c.1).subset ?_) Subtype.val_injective.injOn
    rintro _ ⟨x, hx, rfl⟩
    exact congrArg Subtype.val hx
  have hcov := hgprop.isClosedMap.isCoveringMapOn_of_isLocalHomeomorphOn
    (s := Set.univ) (fun x _ ↦ hgfin x) hgloc.isLocalHomeomorphOn ⟨b, hbs⟩ trivial
  have h2 := IsEvenlyCovered.subtypeVal_comp s hs hcov
  exact (IsEvenlyCovered.comp_subtypeVal s hs hfs hbs h2).to_isEvenlyCovered_preimage

/-- `X(ℂ)` is locally Hausdorff. -/
lemma SchemePoints.exists_isOpen_t2Space (X : Scheme.{0}) [X.Over (Spec (.of ℂ))] (p : SchemePoints ℂ X) :
    ∃ s : Set (SchemePoints ℂ X), IsOpen s ∧ p ∈ s ∧ T2Space s := by
  obtain ⟨U, hU, hp⟩ := exists_isAffineOpen_mem p
  have h := isOpenEmbedding_chart (K := ℂ) hU
  refine ⟨Set.range (chart (K := ℂ) hU), h.isOpen_range, ?_, ?_⟩
  · rw [range_chart]
    exact hp
  · exact h.isEmbedding.toHomeomorph.symm.isEmbedding.t2Space

namespace AnalyticOf

variable {X : Scheme.{0}} [X.Over (Spec (.of ℂ))] [LocallyOfFiniteType (X ↘ Spec (.of ℂ))]

section Morphisms

variable {X' X'' : Scheme.{0}} [X'.Over (Spec (.of ℂ))] [LocallyOfFiniteType (X' ↘ Spec (.of ℂ))]
  [X''.Over (Spec (.of ℂ))] [LocallyOfFiniteType (X'' ↘ Spec (.of ℂ))]
  (f' : X' ⟶ X) [f'.IsOver (Spec (.of ℂ))] (f'' : X'' ⟶ X) [f''.IsOver (Spec (.of ℂ))]

/-- The map `g ↦ g^an` from the `X`-morphisms `X' → X''` to the `X^an`-morphisms `X'^an → X''^an`. -/
def mapOver (g : {g : X' ⟶ X'' // g ≫ f'' = f'}) :
    {h : space X' ⟶ space X'' // h ≫ map f'' = map f'} :=
  have : g.1.IsOver (Spec (.of ℂ)) := isOver_of_comp_eq f' f'' g.2
  ⟨map g.1, by
    rw [← map_comp]
    refine eq_map f' ?_
    rw [map_toScheme]
    exact congrArg (fun φ : X' ⟶ X ↦ toScheme X' ≫ φ.toLRSHom) g.2⟩

/-- XII.5.1, full faithfulness: for `f''` finite étale, `g ↦ g^an` is a bijection. -/
theorem bijective_mapOver [IsFinite f''] [Etale f''] : Function.Bijective (mapOver f' f'') := by
  have hl := (etale_iff_isLocalIsomorphism f'').1 inferInstance
  have hstalk := LocallyRingedSpace.isIso_stalkMap_of_isLocalIsomorphism hl
  refine ⟨fun g₁ g₂ h ↦ ?_, fun h ↦ ?_⟩
  · have := isOver_of_comp_eq f' f'' g₁.2
    have := isOver_of_comp_eq f' f'' g₂.2
    have h' : map g₁.1 = map g₂.1 := congrArg Subtype.val h
    refine Subtype.ext (SchemePoints.eq_of_forall_comp_eq (K := ℂ) f'' g₁.1 g₂.1
      (g₁.2.trans g₂.2.symm) fun q ↦ ?_)
    obtain ⟨z, rfl⟩ := (pointsHomeomorph X').surjective q
    have e₁ : (map g₁.1).base z = (map g₂.1).base z := by rw [h']
    have e₂ : SchemePoints.map g₁.1 (pointsHomeomorph X' z) =
        SchemePoints.map g₂.1 (pointsHomeomorph X' z) := by
      rw [← pointsHomeomorph_map, ← pointsHomeomorph_map, e₁]
    exact congrArg Subtype.val e₂
  · let u : SchemePoints ℂ X' → SchemePoints ℂ X'' :=
      pointsHomeomorph X'' ∘ h.1.base ∘ (pointsHomeomorph X').symm
    have hu : Continuous u := (pointsHomeomorph X'').continuous.comp
      (h.1.base.hom.continuous.comp (pointsHomeomorph X').symm.continuous)
    have hpu (q : SchemePoints ℂ X') : SchemePoints.map f'' (u q) = SchemePoints.map f' q := by
      obtain ⟨z, rfl⟩ := (pointsHomeomorph X').surjective q
      simp only [u, Function.comp_apply, Homeomorph.symm_apply_apply]
      rw [← pointsHomeomorph_map f'', ← pointsHomeomorph_map f']
      exact congrArg (pointsHomeomorph X) (AnalyticGluing.base_apply_eq_of_eq h.2 z)
    obtain ⟨g, hg, hgo, hgu⟩ := SchemePoints.exists_hom_map_eq f' f'' u hu hpu
    refine ⟨⟨g, hg⟩, Subtype.ext ?_⟩
    refine AnalyticGeometry.hom_ext_of_isIso_stalkMap (p := map f') (p' := map f'')
      (mapOver f' f'' ⟨g, hg⟩).2 h.2 ?_
    refine ConcreteCategory.hom_ext _ _ fun z ↦ (pointsHomeomorph X'').injective ?_
    refine (pointsHomeomorph_map g z).trans ?_
    rw [hgu]
    simp only [u, Function.comp_apply, Homeomorph.symm_apply_apply]

end Morphisms

/-- A finite and separated local isomorphism `p : Y → X^an` gives a finite covering of `X(ℂ)`. -/
def finiteCoveringOfSeparated {Y : LocallyRingedSpace.{0}} (p : Y ⟶ space X) (hp : IsFiniteMap p)
    (hs : IsSeparatedMap p.base) (hl : IsLocalIsomorphism p) :
    TopCat.FiniteCovering (TopCat.of (SchemePoints ℂ X)) :=
  have hloc : IsLocalHomeomorph (pointsHomeomorph X ∘ p.base) :=
    (pointsHomeomorph X).isLocalHomeomorph.comp
      (LocallyRingedSpace.isLocalHomeomorph_of_isLocalIsomorphism hl)
  have hprop : IsProperMap (pointsHomeomorph X ∘ p.base) :=
    (pointsHomeomorph X).isProperMap.comp hp.1
  have hsep : IsSeparatedMap (pointsHomeomorph X ∘ p.base) := fun x y hxy hne ↦
    hs x y ((pointsHomeomorph X).injective hxy) hne
  have hfin (x : SchemePoints ℂ X) : ((pointsHomeomorph X ∘ p.base) ⁻¹' {x}).Finite := by
    have : (pointsHomeomorph X ∘ p.base) ⁻¹' {x} = p.base ⁻¹' {(pointsHomeomorph X).symm x} := by
      ext y
      simp only [Set.mem_preimage, Function.comp_apply, Set.mem_singleton_iff,
        Homeomorph.eq_symm_apply]
    rw [this]
    exact hp.2 _
  ⟨Over.mk (TopCat.ofHom ⟨pointsHomeomorph X ∘ p.base, hloc.continuous⟩),
    isCoveringMap_of_isSeparatedMap hloc hprop hsep hfin (SchemePoints.exists_isOpen_t2Space X), hfin⟩

/-- XII.5.1, essential surjectivity: every finite and separated local isomorphism `p : Y → X^an` comes from a
finite étale covering of `X`. -/
theorem exists_iso_space_of_isLocalIsomorphism {Y : LocallyRingedSpace.{0}} (p : Y ⟶ space X)
    (hp : IsFiniteMap p) (hs : IsSeparatedMap p.base) (hl : IsLocalIsomorphism p) :
    ∃ (X' : Scheme.{0}) (_ : X'.Over (Spec (.of ℂ))) (_ : LocallyOfFiniteType (X' ↘ Spec (.of ℂ)))
      (f' : X' ⟶ X) (_ : f'.IsOver (Spec (.of ℂ))) (e : Y ≅ space X'),
      (IsFinite f' ∧ Etale f') ∧ e.hom ≫ map f' = p := by
  have := schemeRiemannExistenceStatement X
  let E := finiteCoveringOfSeparated p hp hs hl
  obtain ⟨Y', ⟨α⟩⟩ := Functor.EssSurj.mem_essImage (F := schemePointsFunctor ℂ X) E
  let _ : Y'.left.Over (Spec (.of ℂ)) := overOfCovering ℂ X Y'
  have : Y'.hom'.IsOver (Spec (.of ℂ)) := isOver_hom ℂ X Y'
  have : IsFinite Y'.hom' := Y'.prop.1
  have : Etale Y'.hom' := Y'.prop.2
  have : LocallyOfFiniteType (Y'.left ↘ Spec (.of ℂ)) := by
    change LocallyOfFiniteType (Y'.hom' ≫ X ↘ Spec (.of ℂ))
    infer_instance
  let Ψ := TopCat.homeoOfIso
    ((ObjectProperty.ι _ ⋙ CategoryTheory.Over.forget _).mapIso α)
  let Φ : space Y'.left ≃ₜ Y := (pointsHomeomorph Y'.left).trans Ψ
  have hΦ (z : space Y'.left) : p.base (Φ z) = (map Y'.hom').base z := by
    apply (pointsHomeomorph X).injective
    rw [pointsHomeomorph_map]
    exact TopCat.FiniteCovering.hom_left_apply α.hom (pointsHomeomorph Y'.left z)
  have := LocallyRingedSpace.isIso_stalkMap_of_isLocalIsomorphism
    ((etale_iff_isLocalIsomorphism Y'.hom').1 inferInstance)
  have := LocallyRingedSpace.isIso_stalkMap_of_isLocalIsomorphism hl
  obtain ⟨e, he⟩ := AnalyticGeometry.exists_iso_of_homeomorph (map Y'.hom') p Φ hΦ
  refine ⟨Y'.left, _, ‹_›, Y'.hom', ‹_›, e.symm, ⟨‹_›, ‹_›⟩, ?_⟩
  rw [Iso.symm_hom, ← he, Iso.inv_hom_id_assoc]

/-- **XII.5.1** (Riemann existence theorem), for every scheme `X` locally of finite type over `ℂ`:

* if `f' : X' → X` is finite étale, then `f'^an : X'^an → X^an` is finite, separated and a local isomorphism;
* for `X'`, `X''` finite étale over `X`, `g ↦ g^an` is a bijection from the `X`-morphisms `X' → X''` to the
  `X^an`-morphisms `X'^an → X''^an`;
* every finite and separated local isomorphism `p : Y → X^an` is isomorphic over `X^an` to `X'^an → X^an`, for
  some `X'` finite étale over `X`.

As in SGA, `X` need not be separated. "Finite" means proper with finite fibres, and "étale" means local
isomorphism. If `X^an` is Hausdorff, "separated" means that `Y` is Hausdorff. -/
theorem analyticRiemannExistence_anyScheme (X : Scheme.{0}) [X.Over (Spec (.of ℂ))]
    [LocallyOfFiniteType (X ↘ Spec (.of ℂ))] :
    (∀ (X' : Scheme.{0}) [X'.Over (Spec (.of ℂ))] [LocallyOfFiniteType (X' ↘ Spec (.of ℂ))]
      (f' : X' ⟶ X) [f'.IsOver (Spec (.of ℂ))] [IsFinite f'] [Etale f'],
      IsFiniteMap (map f') ∧ IsSeparatedMap (map f').base ∧ IsLocalIsomorphism (map f')) ∧
    (∀ (X' X'' : Scheme.{0}) [X'.Over (Spec (.of ℂ))] [LocallyOfFiniteType (X' ↘ Spec (.of ℂ))]
      [X''.Over (Spec (.of ℂ))] [LocallyOfFiniteType (X'' ↘ Spec (.of ℂ))]
      (f' : X' ⟶ X) [f'.IsOver (Spec (.of ℂ))] (f'' : X'' ⟶ X) [f''.IsOver (Spec (.of ℂ))]
      [IsFinite f''] [Etale f''], Function.Bijective (mapOver f' f'')) ∧
    ∀ (Y : LocallyRingedSpace.{0}) (p : Y ⟶ space X), IsFiniteMap p → IsSeparatedMap p.base →
      IsLocalIsomorphism p →
      ∃ (X' : Scheme.{0}) (_ : X'.Over (Spec (.of ℂ))) (_ : LocallyOfFiniteType (X' ↘ Spec (.of ℂ)))
        (f' : X' ⟶ X) (_ : f'.IsOver (Spec (.of ℂ))) (e : Y ≅ space X'),
        (IsFinite f' ∧ Etale f') ∧ e.hom ≫ map f' = p := by
  refine ⟨fun X' _ _ f' _ _ _ ↦ ?_, fun X' X'' _ _ _ _ f' _ f'' _ _ _ ↦ bijective_mapOver f' f'',
    fun Y p hp hs hl ↦ exists_iso_space_of_isLocalIsomorphism p hp hs hl⟩
  obtain ⟨⟨h1, h2⟩, h3⟩ := (isFinite_iff_map f').1 inferInstance
  exact ⟨⟨h1, h3⟩, h2, (etale_iff_isLocalIsomorphism f').1 inferInstance⟩

end AnalyticOf

end SGA.SGA1.ExposeXII
