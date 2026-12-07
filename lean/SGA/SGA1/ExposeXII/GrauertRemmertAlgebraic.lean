/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXII.GrauertRemmert
import SGA.SGA1.ExposeXII.LocalRingsScheme
import SGA.SGA1.ExposeXII.MorphismComparisonOpenImmersion
import SGA.SGA1.ExposeXII.RiemannAnalytic
import StacksFrontier.AlgebraicGeometry.Descent.EtaleLocal.Normal
import StacksFrontier.AlgebraicGeometry.Morphisms.Normalization.RelativeNormal
import StacksFrontier.AlgebraicGeometry.NagataNormalization.FiniteType

/-!
# SGA 1, XII.5.4: the theorem of Grauert and Remmert on the analytic space of a scheme

Let `S` be a normal scheme, separated and locally of finite type over `ℂ`, and `U` an open subscheme. Let
`U'` be a finite étale covering of the open subspace `U^an` of `S^an`. Then `U'` extends to a normal finite
covering of `S^an` (`nonempty_normalExtension_of_scheme`).

The proof does not use resolution of singularities. By the Riemann existence theorem (XII.5.1, proved in
this repository without resolution) `U'` is the analytic space of a finite étale covering `V` of `U`. The
normalization of `S` in `V` is finite over `S` and normal, and its analytic space is the extension.
-/

noncomputable section

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry Topology Filter AnalyticGeometry LocallyRingedSpace

namespace SGA.SGA1.ExposeXII

section Schemes

/-- The normalization of a normal scheme in a finite étale covering of an open part. -/
theorem exists_normalization (S : Scheme.{0}) [S.Over (Spec (.of ℂ))]
    [LocallyOfFiniteType (S ↘ Spec (.of ℂ))] [IsNormal S] (U : S.Opens) {V : Scheme.{0}}
    (f : V ⟶ U.toScheme) [IsFinite f] [Etale f] :
    ∃ (S' : Scheme.{0}) (ν : S' ⟶ S) (j : V ⟶ S'), IsFinite ν ∧ IsNormal S' ∧ IsOpenImmersion j ∧
      j ≫ ν = f ≫ U.ι ∧ Set.range j = ν ⁻¹' U ∧ DenseRange j := by
  have hSN : IsLocallyNoetherian S := LocallyOfFiniteType.isLocallyNoetherian (S ↘ Spec (.of ℂ))
  let g : V ⟶ S := f ≫ U.ι
  have hgt : LocallyOfFiniteType g := inferInstance
  have hVN : IsLocallyNoetherian V := LocallyOfFiniteType.isLocallyNoetherian g
  have hUn : IsNormal U.toScheme := isNormal_of_etale U.ι
  have hVn : IsNormal V := isNormal_of_etale f
  have hcomp : ∀ W : V.Opens, IsCompact (W : Set V) → (irreducibleComponents W).Finite := by
    intro W hW
    have : IsNoetherian W :=
      { toIsLocallyNoetherian := inferInstance
        toCompactSpace := isCompact_iff_compactSpace.mp hW }
    exact finite_irreducibleComponents_of_isNoetherian
  have hNagata : IsNagataScheme S := isNagataScheme_of_locallyOfFiniteType_over_field ℂ (S ↘ Spec (.of ℂ))
  have hfin : IsFinite g.fromNormalization := isFinite_fromNormalization_of_locallyOfFiniteType g hNagata
  have hopen : IsOpenImmersion g.toNormalization := inferInstance
  have hfac : g.toNormalization ≫ g.fromNormalization = g := g.toNormalization_fromNormalization
  have hdense : DenseRange g.toNormalization := g.toNormalization.denseRange
  have happ (v : V) : g.fromNormalization (g.toNormalization v) = U.ι (f v) := by
    rw [← Scheme.Hom.comp_apply, hfac, Scheme.Hom.comp_apply]
  refine ⟨g.normalization, g.fromNormalization, g.toNormalization, hfin, isNormal_normalization g hcomp, hopen,
    hfac, ?_, hdense⟩
  -- the range is closed in the inverse image of `U`
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨v, rfl⟩
    change g.fromNormalization (g.toNormalization v) ∈ U
    rw [happ]
    exact (f v).2
  · let W : g.normalization.Opens := g.fromNormalization ⁻¹ᵁ U
    have hr : Set.range g.toNormalization ⊆ Set.range W.ι := by
      rw [Scheme.Opens.range_ι]
      rintro _ ⟨v, rfl⟩
      change g.fromNormalization (g.toNormalization v) ∈ U
      rw [happ]
      exact (f v).2
    let l : V ⟶ W := IsOpenImmersion.lift W.ι g.toNormalization hr
    have hl : l ≫ W.ι = g.toNormalization := IsOpenImmersion.lift_fac _ _ _
    have hlf : l ≫ (g.fromNormalization ∣_ U) = f := by
      rw [← cancel_mono U.ι, Category.assoc, morphismRestrict_ι, reassoc_of% hl, hfac]
    have hlfin : IsFinite l := by
      have : IsFinite (l ≫ (g.fromNormalization ∣_ U)) := by rw [hlf]; infer_instance
      exact IsFinite.of_comp l (g.fromNormalization ∣_ U)
    have hcl : IsClosed (Set.range l) := l.isClosedMap.isClosed_range
    have hdl : Dense (Set.range l) := by
      have h1 : Set.range l = W.ι ⁻¹' Set.range g.toNormalization := by
        ext w
        constructor
        · rintro ⟨v, rfl⟩
          exact ⟨v, by rw [← hl, Scheme.Hom.comp_apply]⟩
        · rintro ⟨v, hv⟩
          refine ⟨v, W.ι.isOpenEmbedding.injective ?_⟩
          rw [← Scheme.Hom.comp_apply, hl, hv]
      rw [h1]
      exact hdense.preimage W.ι.isOpenEmbedding.isOpenMap
    intro x hx
    obtain ⟨v, hv⟩ : (⟨x, hx⟩ : W) ∈ Set.range l := by
      rw [← hcl.closure_eq]
      exact hdl _
    exact ⟨v, by rw [← hl, Scheme.Hom.comp_apply, hv]; rfl⟩

end Schemes

section Spaces

/-- Two open immersions with the same image have isomorphic sources. -/
lemma exists_iso_of_range_eq {A B X : LocallyRingedSpace.{0}} (a : A ⟶ X) (b : B ⟶ X)
    [LocallyRingedSpace.IsOpenImmersion a] [LocallyRingedSpace.IsOpenImmersion b]
    (h : Set.range a.base = Set.range b.base) : ∃ e : A ≅ B, e.hom ≫ b = a := by
  let l := LocallyRingedSpace.IsOpenImmersion.lift b a h.le
  let m := LocallyRingedSpace.IsOpenImmersion.lift a b h.ge
  have hl : l ≫ b = a := LocallyRingedSpace.IsOpenImmersion.lift_fac b a h.le
  have hm : m ≫ a = b := LocallyRingedSpace.IsOpenImmersion.lift_fac a b h.ge
  refine ⟨⟨l, m, ?_, ?_⟩, hl⟩
  · rw [← cancel_mono a, Category.assoc, hm, hl, Category.id_comp]
  · rw [← cancel_mono b, Category.assoc, hl, hm, Category.id_comp]

/-- A local isomorphism is an open map. -/
lemma isOpenMap_of_isLocalIsomorphism {A X : LocallyRingedSpace.{0}} {p : A ⟶ X}
    (hp : IsLocalIsomorphism p) : IsOpenMap p.base := by
  intro O hO
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨a, ha, rfl⟩
  obtain ⟨W, haW, hW⟩ := hp a
  have h1 : IsOpenMap (A.ofRestrict W.isOpenEmbedding ≫ p).base := hW.base_open.isOpenMap
  have h2 : IsOpen ((A.ofRestrict W.isOpenEmbedding).base ⁻¹' O) :=
    hO.preimage (A.ofRestrict W.isOpenEmbedding).base.hom.continuous
  refine Filter.mem_of_superset ((h1 _ h2).mem_nhds ⟨⟨a, haW⟩, ha, rfl⟩) ?_
  rintro _ ⟨w, hw, rfl⟩
  exact ⟨_, hw, rfl⟩

/-- A local isomorphism, followed by an isomorphism. -/
lemma isLocalIsomorphism_comp_iso {A X X' : LocallyRingedSpace.{0}} {p : A ⟶ X} (hp : IsLocalIsomorphism p)
    (e : X ≅ X') : IsLocalIsomorphism (p ≫ e.hom) := by
  intro a
  obtain ⟨W, haW, hW⟩ := hp a
  refine ⟨W, haW, ?_⟩
  rw [← Category.assoc]
  infer_instance

/-- A finite map, followed by an isomorphism. -/
lemma isFiniteMap_comp_iso {A X X' : LocallyRingedSpace.{0}} {p : A ⟶ X} (hp : IsFiniteMap p)
    (e : X ≅ X') : IsFiniteMap (p ≫ e.hom) := by
  have h1 (z : X) : e.inv.base (e.hom.base z) = z := congrArg (fun f : X ⟶ X ↦ f.base z) e.hom_inv_id
  have h2 (z : X') : e.hom.base (e.inv.base z) = z := congrArg (fun f : X' ⟶ X' ↦ f.base z) e.inv_hom_id
  have hb : Function.Injective e.hom.base := Function.LeftInverse.injective h1
  let hom : X ≃ₜ X' :=
    { toFun := e.hom.base
      invFun := e.inv.base
      left_inv := h1
      right_inv := h2
      continuous_toFun := e.hom.base.hom.continuous
      continuous_invFun := e.inv.base.hom.continuous }
  have hh : IsHomeomorph e.hom.base := hom.isHomeomorph
  refine ⟨?_, fun x ↦ ?_⟩
  · exact hh.isClosedEmbedding.isProperMap.comp hp.1
  · obtain ⟨y, rfl⟩ := hh.surjective x
    have : (p ≫ e.hom).base ⁻¹' {e.hom.base y} = p.base ⁻¹' {y} := by
      ext a
      exact hb.eq_iff
    rw [this]
    exact hp.2 y

end Spaces

section Analytic

open AnalyticGluing

/-- The image of the analytic space of an open subscheme. -/
lemma range_analyticMap_of_isOpenImmersion {V S : Scheme.{0}} [V.Over (Spec (.of ℂ))]
    [LocallyOfFiniteType (V ↘ Spec (.of ℂ))] [IsSeparated (V ↘ Spec (.of ℂ))] [S.Over (Spec (.of ℂ))]
    [LocallyOfFiniteType (S ↘ Spec (.of ℂ))] [IsSeparated (S ↘ Spec (.of ℂ))] (j : V ⟶ S)
    [j.IsOver (Spec (.of ℂ))] [IsOpenImmersion j] :
    Set.range (analyticMap j).base = (toScheme S).base ⁻¹' Set.range j := by
  have hsq (v : analyticSpace V) : (toScheme S).base ((analyticMap j).base v) = j ((toScheme V).base v) := by
    have := congrArg (fun f : analyticSpace V ⟶ S.toLocallyRingedSpace ↦ f.base v) (analyticMap_toScheme j)
    exact this
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨v, rfl⟩
    exact ⟨_, (hsq v).symm⟩
  · rintro x ⟨w, hw⟩
    have h1 : (toScheme S).base x ∈ closedPoints S := by
      rw [← range_toScheme_base]
      exact ⟨x, rfl⟩
    have h2 : w ∈ closedPoints V := by
      have : ({w} : Set V) = j ⁻¹' {(toScheme S).base x} := by
        ext z
        rw [Set.mem_singleton_iff, Set.mem_preimage, Set.mem_singleton_iff, ← hw]
        exact j.isOpenEmbedding.injective.eq_iff.symm
      change IsClosed ({w} : Set V)
      rw [this]
      exact IsClosed.preimage j.continuous h1
    rw [← range_toScheme_base] at h2
    obtain ⟨v, rfl⟩ := h2
    refine ⟨v, injective_toScheme_base ?_⟩
    rw [hsq, hw]

variable (S : Scheme.{0}) [S.Over (Spec (.of ℂ))] [LocallyOfFiniteType (S ↘ Spec (.of ℂ))]
  [IsSeparated (S ↘ Spec (.of ℂ))] (U : S.Opens)

/-- The points of `S^an` that are not in the open subscheme `U`. -/
def analyticCompl : Set (analyticSpace S) := (toScheme S).base ⁻¹' (U : Set S)ᶜ

lemma isClosed_analyticCompl : IsClosed (analyticCompl S U) :=
  U.isOpen.isClosed_compl.preimage (toScheme S).base.hom.continuous

/-- The map `f^an` is a map over `ℂ`. -/
lemma structureMorphism_comp {V S : Scheme.{0}} [V.Over (Spec (.of ℂ))]
    [LocallyOfFiniteType (V ↘ Spec (.of ℂ))] [IsSeparated (V ↘ Spec (.of ℂ))] [S.Over (Spec (.of ℂ))]
    [LocallyOfFiniteType (S ↘ Spec (.of ℂ))] [IsSeparated (S ↘ Spec (.of ℂ))] (f : V ⟶ S)
    [f.IsOver (Spec (.of ℂ))] : analyticMap f ≫ structureMorphism S = structureMorphism V := by
  have h1 : f.toLRSHom ≫ (S ↘ Spec (.of ℂ)).toLRSHom = (V ↘ Spec (.of ℂ)).toLRSHom :=
    congrArg Scheme.Hom.toLRSHom (comp_over f (Spec (.of ℂ)))
  have h2 : analyticMap f ≫ toScheme S ≫ (S ↘ Spec (.of ℂ)).toLRSHom =
      toScheme V ≫ (V ↘ Spec (.of ℂ)).toLRSHom := by
    rw [← h1, ← Category.assoc, analyticMap_toScheme, Category.assoc]
  exact h2

/-- **XII.5.4 for the analytic space of a scheme.** Let `S` be a normal scheme, separated and locally of
finite type over `ℂ`, and `U` an open subscheme. Let `U'` be a Hausdorff space with a finite map to the part
of `S^an` over `U` that is a local isomorphism (a finite étale covering of `U^an`). Then `U'` extends to a
normal finite covering of `S^an`.

Differences from SGA: the space is `S^an`, the subset `Y` of SGA is the set of points that are not in an open
subscheme, and `U'` is étale over all of `U^an`. -/
theorem nonempty_normalExtension_of_scheme [IsNormal S] {U' : LocallyRingedSpace.{0}}
    [T2Space U'.toPresheafedSpace]
    (r : U' ⟶ (analyticSpace S).restrict
      (partOver (𝟙 (analyticSpace S)) (isClosed_analyticCompl S U)).isOpenEmbedding)
    (hr : IsFiniteMap r) (hl : IsLocalIsomorphism r) :
    Nonempty (NormalExtension (structureMorphism S)
      (r ≫ partOverι (𝟙 (analyticSpace S)) (isClosed_analyticCompl S U)) (isClosed_analyticCompl S U)) := by
  let hY := isClosed_analyticCompl S U
  -- the analytic space of `U`
  let _ : U.toScheme.Over (Spec (.of ℂ)) := ⟨U.ι ≫ S ↘ Spec (.of ℂ)⟩
  have hUt : LocallyOfFiniteType (U.toScheme ↘ Spec (.of ℂ)) :=
    inferInstanceAs (LocallyOfFiniteType (U.ι ≫ S ↘ Spec (.of ℂ)))
  have hUs : IsSeparated (U.toScheme ↘ Spec (.of ℂ)) :=
    inferInstanceAs (IsSeparated (U.ι ≫ S ↘ Spec (.of ℂ)))
  have hUo : U.ι.IsOver (Spec (.of ℂ)) := ⟨rfl⟩
  have hk : LocallyRingedSpace.IsOpenImmersion (analyticMap U.ι) := isOpenImmersion_analyticMap U.ι
  have hrange : Set.range (analyticMap U.ι).base = Set.range (partOverι (𝟙 (analyticSpace S)) hY).base := by
    rw [range_analyticMap_of_isOpenImmersion]
    ext x
    constructor
    · rintro ⟨u, hu⟩
      refine ⟨⟨x, ?_⟩, rfl⟩
      change ¬ (toScheme S).base x ∈ (U : Set S)ᶜ
      rw [← hu]
      exact fun h ↦ h u.2
    · rintro ⟨y, rfl⟩
      have h1 : ¬ (toScheme S).base ((partOverι (𝟙 (analyticSpace S)) hY).base y) ∈ (U : Set S)ᶜ := y.2
      exact ⟨⟨_, not_not.mp h1⟩, rfl⟩
  obtain ⟨e₀, he₀⟩ := exists_iso_of_range_eq _ _ hrange
  -- the covering is algebraic
  have hT2 : T2Space U' := ‹T2Space U'.toPresheafedSpace›
  obtain ⟨V, hVo, hVt, hVs, f, hfo, eV, ⟨hffin, hfet⟩, heV⟩ :=
    (analyticRiemannExistence U.toScheme).2.2 U' (r ≫ e₀.inv) (isFiniteMap_comp_iso hr e₀.symm)
      (isLocalIsomorphism_comp_iso hl e₀.symm)
  obtain ⟨S', ν, j, hνfin, hS'n, hjo, hjν, hjr, hjd⟩ := exists_normalization S U f
  let _ : S'.Over (Spec (.of ℂ)) := ⟨ν ≫ S ↘ Spec (.of ℂ)⟩
  have hS't : LocallyOfFiniteType (S' ↘ Spec (.of ℂ)) :=
    inferInstanceAs (LocallyOfFiniteType (ν ≫ S ↘ Spec (.of ℂ)))
  have hS's : IsSeparated (S' ↘ Spec (.of ℂ)) := inferInstanceAs (IsSeparated (ν ≫ S ↘ Spec (.of ℂ)))
  have hνo : ν.IsOver (Spec (.of ℂ)) := ⟨rfl⟩
  have hjover : j.IsOver (Spec (.of ℂ)) := ⟨by
    change j ≫ ν ≫ S ↘ Spec (.of ℂ) = _
    rw [← Category.assoc, hjν, Category.assoc]
    exact hfo.1⟩
  have hfover : (f ≫ U.ι).IsOver (Spec (.of ℂ)) := inferInstance
  have hjνover : (j ≫ ν).IsOver (Spec (.of ℂ)) := inferInstance
  let p : analyticSpace S' ⟶ analyticSpace S := analyticMap ν
  have hmaps : analyticMap j ≫ p = analyticMap f ≫ analyticMap U.ι := by
    rw [← analyticMap_comp, ← analyticMap_comp]
    congr 1
  have hjoi : LocallyRingedSpace.IsOpenImmersion (analyticMap j) := isOpenImmersion_analyticMap j
  have hpsq (x : analyticSpace S') : (toScheme S).base (p.base x) = ν ((toScheme S').base x) :=
    congrArg (fun g : analyticSpace S' ⟶ S.toLocallyRingedSpace ↦ g.base x) (analyticMap_toScheme ν)
  have hrange' : Set.range (partOverι p hY).base = Set.range (analyticMap j).base := by
    rw [range_analyticMap_of_isOpenImmersion, hjr]
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      have h1 : ¬ (toScheme S).base (p.base ((partOverι p hY).base y)) ∈ (U : Set S)ᶜ := y.2
      rw [hpsq] at h1
      exact not_not.mp h1
    · intro hx
      refine ⟨⟨x, ?_⟩, rfl⟩
      change ¬ (toScheme S).base (p.base x) ∈ (U : Set S)ᶜ
      rw [hpsq]
      exact fun h ↦ h hx
  obtain ⟨i, hi⟩ := exists_iso_of_range_eq _ _ hrange'
  -- the part over `U` is dense, and the map is open there
  have hdense : DenseRange (analyticMap j).base := by
    have hS'N : IsLocallyNoetherian S' := LocallyOfFiniteType.isLocallyNoetherian (S' ↘ Spec (.of ℂ))
    have hjq : QuasiCompact j := inferInstance
    have h1 := (SchemePoints.denseRange_map_iff' j).mpr hjd
    have h2 : Set.range (analyticMap j).base =
        (pointsHomeomorph S') ⁻¹' Set.range (SchemePoints.map (K := ℂ) j) := by
      ext x
      constructor
      · rintro ⟨v, rfl⟩
        exact ⟨pointsHomeomorph V v, (pointsHomeomorph_analyticMap j v).symm⟩
      · rintro ⟨w, hw⟩
        obtain ⟨v, rfl⟩ := (pointsHomeomorph V).surjective w
        refine ⟨v, (pointsHomeomorph S').injective ?_⟩
        rw [pointsHomeomorph_analyticMap, hw]
    change Dense (Set.range (analyticMap j).base)
    rw [h2]
    exact Dense.preimage h1 (pointsHomeomorph S').isOpenMap
  have hfopen : IsOpenMap (analyticMap f ≫ analyticMap U.ι).base := by
    have h1 := isOpenMap_of_isLocalIsomorphism ((analyticRiemannExistence U.toScheme).1 V f).2
    exact hk.base_open.isOpenMap.comp h1
  have hcov : ∀ Y₁ : Set (analyticSpace S), IsAnalyticSubset Y₁ → interior Y₁ = ∅ →
      interior (p.base ⁻¹' Y₁) = ∅ := by
    intro Y₁ _ hY₁
    by_contra hne
    obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr hne
    obtain ⟨_, hxO, v, rfl⟩ := hdense.inter_open_nonempty _ isOpen_interior ⟨x, hx⟩
    have h1 : IsOpen ((analyticMap j).base ⁻¹' interior (p.base ⁻¹' Y₁)) :=
      isOpen_interior.preimage (analyticMap j).base.hom.continuous
    have h2 := hfopen _ h1
    have h3 : (analyticMap f ≫ analyticMap U.ι).base '' ((analyticMap j).base ⁻¹' interior (p.base ⁻¹' Y₁)) ⊆
        Y₁ := by
      rintro _ ⟨w, hw, rfl⟩
      have h4 : (analyticMap f ≫ analyticMap U.ι).base w = p.base ((analyticMap j).base w) :=
        (congrArg (fun g : analyticSpace V ⟶ analyticSpace S ↦ g.base w) hmaps).symm
      rw [h4]
      have h6 : (analyticMap j).base w ∈ interior (p.base ⁻¹' Y₁) := hw
      have h7 : (analyticMap j).base w ∈ p.base ⁻¹' Y₁ := interior_subset h6
      exact h7
    have h5 := interior_maximal h3 h2 ⟨v, hxO, rfl⟩
    rw [hY₁] at h5
    exact h5
  refine ⟨
    { X' := analyticSpace S'
      p := p
      t2 := t2Space_analyticSpace
      isAnalytic := ?_
      isNormal := ?_
      isFiniteCovering := ⟨isFiniteMap_analyticMap ν, hcov⟩
      e := i ≪≫ eV.symm
      e_comp := ?_ }⟩
  · rw [structureMorphism_comp]
    exact isAnalyticSpaceOver_analyticSpace
  · exact (isNormal_iff_forall_stalk_analyticSpace S').mp hS'n
  · have h1 : r = (r ≫ e₀.inv) ≫ e₀.hom := by rw [Category.assoc, e₀.inv_hom_id, Category.comp_id]
    rw [Iso.trans_hom, Iso.symm_hom, Category.assoc]
    conv_lhs => rw [h1, ← heV]
    rw [Category.assoc, Category.assoc, Iso.inv_hom_id_assoc, he₀, ← hmaps, ← Category.assoc, hi]

end Analytic

end SGA.SGA1.ExposeXII
