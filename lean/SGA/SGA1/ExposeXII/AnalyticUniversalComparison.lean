/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXII.AnalyticUniversal
import SGA.SGA1.ExposeXII.EtaleLocalIsomorphism
import SGA.SGA1.ExposeXII.LocalRingsGlobal
import SGA.SGA1.ExposeXII.LocalRingsScheme
import SGA.SGA1.ExposeXII.MorphismComparisonNormal
import SGA.SGA1.ExposeXII.MorphismComparisonReduced
import SGA.SGA1.ExposeXII.MorphismComparisonSmooth

/-!
# SGA 1, Exposé XII, 2.1, 3.1, 3.2 for schemes that need not be separated

Let `X`, `Y` be schemes locally of finite type over `ℂ`, not necessarily separated, and
`f : X ⟶ Y` a `ℂ`-morphism. `X^an` is `AnalyticOf.space X` and `f^an` is `AnalyticOf.map f`
(`AnalyticUniversal.lean`).

* XII.2.1 (ii)–(viii): `forall_isMaximalCohenMacaulay_iff`, `hasPropertySk_iff`,
  `forall_isRegularLocalRing_iff`, `isRegularInCodimension_iff`, `isNormal_iff`, `isReduced_iff`,
  `topologicalKrullDim_eq`.
* XII.3.1 (i)–(vi): `flat_iff`, `formallyUnramified_iff`, `etale_iff_isLocalIsomorphism`,
  `smooth_iff`, `isNormal_map_iff`, `flat_and_geometricallyReduced_iff`; one direction of (xi):
  `isOpenImmersion_map`.
* XII.3.2 (i), (ii): `surjective_map_iff`, `denseRange_map_iff`.

The proofs are those of the separated case.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry AnalyticGeometry TopologicalSpace IsLocalRing

/-- Being a local isomorphism can be checked on an open cover of the source. -/
theorem AnalyticGeometry.isLocalIsomorphism_of_openCover {X Y : LocallyRingedSpace.{0}} (f : X ⟶ Y)
    (H : ∀ x : X, ∃ (U : LocallyRingedSpace.{0}) (j : U ⟶ X),
      LocallyRingedSpace.IsOpenImmersion j ∧ x ∈ Set.range j.base ∧ IsLocalIsomorphism (j ≫ f)) :
    IsLocalIsomorphism f := by
  intro x
  obtain ⟨U, j, hj, ⟨u, rfl⟩, h⟩ := H x
  obtain ⟨W, hu, hW⟩ := h u
  let k := U.ofRestrict W.isOpenEmbedding ≫ j
  have hk : LocallyRingedSpace.IsOpenImmersion k := inferInstance
  let O : Opens X := ⟨Set.range k.base, hk.base_open.isOpen_range⟩
  have hO : Set.range (X.ofRestrict O.isOpenEmbedding).base = Set.range k.base :=
    Opens.set_range_inclusion' O
  let l := LocallyRingedSpace.IsOpenImmersion.lift k (X.ofRestrict O.isOpenEmbedding) hO.le
  have hl : LocallyRingedSpace.IsOpenImmersion l :=
    LocallyRingedSpace.IsOpenImmersion.isOpenImmersion_lift _ _ _
  have hlk : l ≫ k = X.ofRestrict O.isOpenEmbedding :=
    LocallyRingedSpace.IsOpenImmersion.lift_fac _ _ hO.le
  refine ⟨O, ⟨⟨u, hu⟩, rfl⟩, ?_⟩
  have e : X.ofRestrict O.isOpenEmbedding ≫ f = l ≫ U.ofRestrict W.isOpenEmbedding ≫ j ≫ f := by
    rw [← hlk, Category.assoc, Category.assoc]
  rw [e]
  infer_instance

namespace SGA.SGA1.ExposeXII

namespace AnalyticOf

open AnalyticGluing SchemePoints LocallyRingedSpaceComparison

section Space

variable (X : Scheme.{0}) [X.Over (Spec (.of ℂ))] [LocallyOfFiniteType (X ↘ Spec (.of ℂ))]

/-- XII.2.1 (ii): `X` is Cohen–Macaulay (all its local rings are) if and only if `X^an` is. -/
theorem forall_isMaximalCohenMacaulay_iff :
    (∀ x : X, Module.IsMaximalCohenMacaulay (X.presheaf.stalk x) (X.presheaf.stalk x)) ↔
      ∀ x : space X, Module.IsMaximalCohenMacaulay ((space X).presheaf.stalk x)
        ((space X).presheaf.stalk x) :=
  have : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace (X ↘ Spec (.of ℂ))
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of ℂ))
  forall_isMaximalCohenMacaulay_iff_of_comparison (isComparison_toScheme X)
    (range_toScheme_base X).symm.subset

/-- XII.2.1 (iii): `X` satisfies `(Sₖ)` if and only if all the local rings of `X^an` do. -/
theorem hasPropertySk_iff (k : ℕ) [IsLocallyNoetherian X] :
    HasPropertySk X k ↔ ∀ x : space X, HasSerreCondition ((space X).presheaf.stalk x) k :=
  (hasPropertySk_iff_forall_stalk k).trans
    (forall_hasSerreCondition_iff_of_comparison (X ↘ Spec (.of ℂ)) (isComparison_toScheme X)
      (range_toScheme_base X).symm.subset k)

/-- XII.2.1 (iv): `X` is regular if and only if `X^an` is. -/
theorem forall_isRegularLocalRing_iff :
    (∀ x : X, IsRegularLocalRing (X.presheaf.stalk x)) ↔
      ∀ x : space X, IsRegularLocalRing ((space X).presheaf.stalk x) :=
  have : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace (X ↘ Spec (.of ℂ))
  forall_isRegularLocalRing_stalk_iff_of_comparison (isComparison_toScheme X)
    (range_toScheme_base X).symm.subset

/-- XII.2.1 (v): `X` satisfies `(Rₖ)` if and only if all the local rings of `X^an` do. -/
theorem isRegularInCodimension_iff (k : ℕ) :
    IsRegularInCodimension X k ↔
      ∀ x : space X, HasPropertyRk ((space X).presheaf.stalk x) k :=
  (isRegularInCodimension_iff_forall_stalk k).trans
    (forall_hasPropertyRk_iff_of_comparison (X ↘ Spec (.of ℂ)) (isComparison_toScheme X)
      (range_toScheme_base X).symm.subset k)

/-- XII.2.1 (vi): `X` is normal if and only if all the local rings of `X^an` are normal domains. -/
theorem isNormal_iff :
    IsNormal X ↔ ∀ x : space X, IsDomain ((space X).presheaf.stalk x) ∧
      IsIntegrallyClosed ((space X).presheaf.stalk x) :=
  isNormal_iff_forall_stalk_of_comparison (X ↘ Spec (.of ℂ)) (isComparison_toScheme X)
    (range_toScheme_base X).symm.subset

/-- XII.2.1 (vii): `X` is reduced if and only if all the local rings of `X^an` are. -/
theorem isReduced_iff :
    IsReduced X ↔ ∀ x : space X, IsReduced ((space X).presheaf.stalk x) :=
  isReduced_iff_forall_isReduced_stalk_of_comparison (X ↘ Spec (.of ℂ)) (isComparison_toScheme X)
    (range_toScheme_base X).symm.subset

/-- XII.2.1 (viii): `X` and `X^an` have the same dimension (for `X^an`: the supremum of the
dimensions of the local rings). -/
theorem topologicalKrullDim_eq :
    topologicalKrullDim X = ⨆ x : space X, ringKrullDim ((space X).presheaf.stalk x) :=
  have : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace (X ↘ Spec (.of ℂ))
  topologicalKrullDim_eq_iSup_ringKrullDim_stalk_of_comparison (isComparison_toScheme X)
    (range_toScheme_base X).symm.subset

end Space

variable {X Y : Scheme.{0}} [X.Over (Spec (.of ℂ))] [LocallyOfFiniteType (X ↘ Spec (.of ℂ))]
  [Y.Over (Spec (.of ℂ))] [LocallyOfFiniteType (Y ↘ Spec (.of ℂ))]
  (f : X ⟶ Y) [f.IsOver (Spec (.of ℂ))]

/-- XII.3.1 (i): `f` is flat if and only if `f^an` is. -/
theorem flat_iff : Flat f ↔ ∀ x, ((map f).stalkMap x).hom.Flat := by
  have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian (Y ↘ Spec (.of ℂ))
  have := locallyOfFiniteType_of_isOver f
  have : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace (X ↘ Spec (.of ℂ))
  exact flat_iff_forall_flat_stalkMap_of_comparison (map_toScheme f)
    (isComparison_toScheme X) (isComparison_toScheme Y) (range_toScheme_base X).symm.subset

/-- XII.3.1 (ii): `f` is unramified if and only if `f^an` is, that is, `𝔪_{f^an(x)} 𝒪_x = 𝔪_x`. -/
theorem formallyUnramified_iff :
    FormallyUnramified f ↔ ∀ x, (maximalIdeal _).map ((map f).stalkMap x).hom = maximalIdeal _ := by
  have := locallyOfFiniteType_of_isOver f
  exact formallyUnramified_iff_forall_map_maximalIdeal_of_comparison (X ↘ Spec (.of ℂ))
    (Y ↘ Spec (.of ℂ)) (CategoryTheory.comp_over f _) (map_toScheme f) (isComparison_toScheme X)
    (isComparison_toScheme Y) (range_toScheme_base X) (range_toScheme_base Y).subset

/-- XII.3.1 (iii): `f` is étale if and only if `f^an` is flat and unramified. -/
theorem etale_iff :
    Etale f ↔ ∀ x, ((map f).stalkMap x).hom.Flat ∧
      (maximalIdeal _).map ((map f).stalkMap x).hom = maximalIdeal _ := by
  have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian (Y ↘ Spec (.of ℂ))
  have := locallyOfFiniteType_of_isOver f
  exact etale_iff_forall_of_comparison (X ↘ Spec (.of ℂ)) (Y ↘ Spec (.of ℂ))
    (CategoryTheory.comp_over f _) (map_toScheme f) (isComparison_toScheme X)
    (isComparison_toScheme Y) (range_toScheme_base X) (range_toScheme_base Y).subset

/-- XII.3.1 (iv): `f` is smooth if and only if `f^an` is flat with regular fibres. -/
theorem smooth_iff :
    Smooth f ↔ ∀ x, ((map f).stalkMap x).hom.Flat ∧
      IsRegularLocalRing (_ ⧸ (maximalIdeal _).map ((map f).stalkMap x).hom) := by
  have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian (Y ↘ Spec (.of ℂ))
  have := locallyOfFiniteType_of_isOver f
  exact smooth_iff_forall_of_comparison (X ↘ Spec (.of ℂ)) (Y ↘ Spec (.of ℂ))
    (CategoryTheory.comp_over f _) (map_toScheme f) (isComparison_toScheme X)
    (isComparison_toScheme Y) (range_toScheme_base X) (range_toScheme_base Y).subset

/-- XII.3.1 (v): `f` is normal (flat with geometrically normal fibres) if and only if `f^an` is: it
is flat, and the local rings of its fibres are normal domains. -/
theorem isNormal_map_iff :
    f.IsNormal ↔
      ∀ x, ((map f).stalkMap x).hom.Flat ∧
        IsDomain ((space X).presheaf.stalk x ⧸ (maximalIdeal _).map ((map f).stalkMap x).hom) ∧
        IsIntegrallyClosed
          ((space X).presheaf.stalk x ⧸ (maximalIdeal _).map ((map f).stalkMap x).hom) := by
  have hfib (x : space X) := isDomain_and_isIntegrallyClosed_fibre_iff (X ↘ Spec (.of ℂ))
    (map_toScheme f) (isComparison_toScheme X) (isComparison_toScheme Y) x
  rw [forall_and, ← flat_iff]
  constructor
  · intro h
    exact ⟨((Scheme.Hom.isNormal_iff_flat_and_geometricallyNormalFibers f).mp h).1,
      fun x ↦ (hfib x).mp (isDomain_and_isIntegrallyClosed_fibre_of_isNormal f h _)⟩
  · rintro ⟨hfl, hr⟩
    refine isNormal_of_forall_closedPoints (X ↘ Spec (.of ℂ)) (Y ↘ Spec (.of ℂ)) f
      (comp_over f (Spec (.of ℂ))) fun y hy ↦ ?_
    obtain ⟨x, rfl⟩ := (range_toScheme_base X).symm.subset hy
    exact (hfib x).mpr (hr x)

/-- XII.3.1 (vi): `f` is reduced (flat with geometrically reduced fibres) if and only if `f^an` is:
it is flat, and the local rings of its fibres are reduced. -/
theorem flat_and_geometricallyReduced_iff :
    (Flat f ∧ GeometricallyReduced f) ↔
      ∀ x, ((map f).stalkMap x).hom.Flat ∧
        IsReduced ((space X).presheaf.stalk x ⧸ (maximalIdeal _).map ((map f).stalkMap x).hom) := by
  have hfib (x : space X) := isReduced_fibre_iff (X ↘ Spec (.of ℂ))
    (map_toScheme f) (isComparison_toScheme X) (isComparison_toScheme Y) x
  rw [forall_and, ← flat_iff]
  refine and_congr_right fun hfl ↦ ⟨fun h x ↦ (hfib x).mp ?_, fun hr ↦ ?_⟩
  · exact isReduced_fibre_of_geometricallyReduced f _
  · refine geometricallyReduced_of_forall_closedPoints (X ↘ Spec (.of ℂ)) (Y ↘ Spec (.of ℂ)) f
      (comp_over f (Spec (.of ℂ))) fun y hy ↦ ?_
    obtain ⟨x, rfl⟩ := (range_toScheme_base X).symm.subset hy
    exact (hfib x).mpr (hr x)

/-- On points, `f^an` is `f(ℂ)`, up to `X^an ≃ₜ X(ℂ)` and `Y^an ≃ₜ Y(ℂ)`. -/
lemma map_base_eq : ⇑(map f).base =
    (pointsHomeomorph Y).symm ∘ SchemePoints.map f ∘ pointsHomeomorph X := by
  funext x
  simp only [Function.comp_apply, ← pointsHomeomorph_map, Homeomorph.symm_apply_apply]

/-- XII.3.2 (i): a quasi-compact `f` is surjective if and only if `f^an` is. -/
theorem surjective_map_iff [QuasiCompact f] :
    Function.Surjective (map f).base ↔ Function.Surjective f := by
  rw [map_base_eq, ← SchemePoints.surjective_map_iff (K := ℂ) f]
  simp only [EquivLike.comp_surjective, EquivLike.surjective_comp]

/-- XII.3.2 (ii): a quasi-compact `f` is dominant if and only if `f^an` has dense image. -/
theorem denseRange_map_iff [QuasiCompact f] : DenseRange (map f).base ↔ DenseRange f := by
  rw [map_base_eq, ← denseRange_map_iff' f, DenseRange, DenseRange, Set.range_comp,
    Set.range_comp, (pointsHomeomorph X).surjective.range_eq, Set.image_univ,
    (pointsHomeomorph Y).symm.isDenseEmbedding.dense_image]

/-- XII.3.2 (v), one direction: if `f` is proper, `f^an` is a proper map. -/
theorem isProperMap_map [IsProper f] : IsProperMap (map f).base := by
  rw [map_base_eq]
  exact (pointsHomeomorph Y).symm.isProperMap.comp
    ((isProperMap_map_of_isProper (K := ℂ) f).comp (pointsHomeomorph X).isProperMap)

/-- XII.3.1 (xi), one direction: if `f` is an open immersion, so is `f^an`. -/
theorem isOpenImmersion_map [IsOpenImmersion f] : LocallyRingedSpace.IsOpenImmersion (map f) := by
  let O : Opens Y.toLocallyRingedSpace := f.opensRange
  have hY := (representsAnalytic_toScheme Y).restrict (le_top : O ≤ ⊤)
  have hfo : LocallyRingedSpace.IsOpenImmersion f.toLRSHom := ‹IsOpenImmersion f›
  -- `X^an ⟶ X ⟶ Y` represents the image of `f`
  have hX : RepresentsAnalytic (overLRS Y) O (toScheme X ≫ f.toLRSHom) := by
    refine ⟨isAnalyticSpaceOver_comp f, fun z ↦ ⟨(toScheme X).base z, rfl⟩, fun {T} g hT hg ↦ ?_⟩
    have hr : Set.range g.base ⊆ Set.range f.toLRSHom.base := by
      rintro _ ⟨x, rfl⟩
      exact hg x
    let g' := LocallyRingedSpace.IsOpenImmersion.lift f.toLRSHom g hr
    have hg' : g' ≫ f.toLRSHom = g := LocallyRingedSpace.IsOpenImmersion.lift_fac _ _ hr
    obtain ⟨k, hk, huniq⟩ := (representsAnalytic_toScheme X).existsUnique g'
      (by rwa [← toLRSHom_overLRS f, ← Category.assoc, hg']) fun _ ↦ trivial
    refine ⟨k, ?_, fun k' hk' ↦ huniq k' ?_⟩
    · dsimp only
      rw [← Category.assoc, hk, hg']
    · dsimp only at hk' ⊢
      rw [← cancel_mono f.toLRSHom, hg', ← hk', Category.assoc]
  have e : (hX.iso hY).hom ≫ RepresentsAnalytic.preimageι (toScheme Y) O = map f :=
    eq_map f ((Category.assoc _ _ _).trans (hX.iso_hom_comp hY))
  rw [← e]
  infer_instance

/-- For separated schemes, `f^an` is the `f^an` of `AnalyticGluingMap.lean`. -/
lemma map_eq_analyticMap [IsSeparated (X ↘ Spec (.of ℂ))] [IsSeparated (Y ↘ Spec (.of ℂ))] :
    map f = (isoAnalyticSpace X).hom ≫ analyticMap f ≫ (isoAnalyticSpace Y).inv := by
  refine (eq_map f ?_).symm
  have e : (isoAnalyticSpace Y).inv ≫ toScheme Y = AnalyticGluing.toScheme Y :=
    RepresentsAnalytic.iso_inv_comp _ _
  rw [Category.assoc, Category.assoc, e, analyticMap_toScheme, isoAnalyticSpace_hom_toScheme_assoc]

omit [X.Over (Spec (.of ℂ))] [LocallyOfFiniteType (X ↘ Spec (.of ℂ))] [Y.Over (Spec (.of ℂ))]
  [LocallyOfFiniteType (Y ↘ Spec (.of ℂ))] [f.IsOver (Spec (.of ℂ))] in
/-- Every point of `X` has an affine neighbourhood that `f` sends into an affine open of `Y`. -/
lemma exists_affineOpens_le (x : X) : ∃ (U : X.Opens) (V : Y.Opens), IsAffineOpen U ∧
    IsAffineOpen V ∧ x ∈ U ∧ U ≤ f ⁻¹ᵁ V := by
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, -⟩ := Y.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ (f x)) isOpen_univ
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, hUV⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
    (show x ∈ f ⁻¹ᵁ V from hxV) (f ⁻¹ᵁ V).2
  exact ⟨U, V, hU, hV, hxU, hUV⟩

/-- XII.3.1 (iii), one direction: if `f` is étale, `f^an` is a local isomorphism. -/
theorem isLocalIsomorphism_map [Etale f] : IsLocalIsomorphism (map f) := by
  refine isLocalIsomorphism_of_openCover _ fun x ↦ ?_
  obtain ⟨U, V, hU, hV, hxU, hle⟩ := exists_affineOpens_le f ((toScheme X).base x)
  let : U.toScheme.Over (Spec (.of ℂ)) := ⟨U.ι ≫ X ↘ Spec (.of ℂ)⟩
  let : V.toScheme.Over (Spec (.of ℂ)) := ⟨V.ι ≫ Y ↘ Spec (.of ℂ)⟩
  have : U.ι.IsOver (Spec (.of ℂ)) := ⟨rfl⟩
  have : V.ι.IsOver (Spec (.of ℂ)) := ⟨rfl⟩
  have : LocallyOfFiniteType (U.toScheme ↘ Spec (.of ℂ)) :=
    inferInstanceAs (LocallyOfFiniteType (U.ι ≫ X ↘ Spec (.of ℂ)))
  have : LocallyOfFiniteType (V.toScheme ↘ Spec (.of ℂ)) :=
    inferInstanceAs (LocallyOfFiniteType (V.ι ≫ Y ↘ Spec (.of ℂ)))
  have : IsAffine U.toScheme := hU
  have : IsAffine V.toScheme := hV
  have : IsSeparated (U.toScheme ↘ Spec (.of ℂ)) := inferInstance
  have : IsSeparated (V.toScheme ↘ Spec (.of ℂ)) := inferInstance
  let f' : U.toScheme ⟶ V.toScheme := f.resLE V U hle
  have hf' : f' ≫ V.ι = U.ι ≫ f := Scheme.Hom.resLE_comp_ι f hle
  have : f'.IsOver (Spec (.of ℂ)) := ⟨by
    change f' ≫ V.ι ≫ Y ↘ Spec (.of ℂ) = U.ι ≫ X ↘ Spec (.of ℂ)
    rw [← Category.assoc, hf', Category.assoc, comp_over]⟩
  have : Etale f' := inferInstance
  have hopen := isOpenImmersion_map U.ι
  have hopenV := isOpenImmersion_map V.ι
  refine ⟨_, map U.ι, hopen, ?_, ?_⟩
  · obtain ⟨p, hp⟩ := SchemePoints.exists_map_eq (K := ℂ) U.ι (pointsHomeomorph X x)
      (by
        rw [pt_pointsHomeomorph]
        exact ⟨⟨_, hxU⟩, rfl⟩)
    obtain ⟨u, rfl⟩ := (pointsHomeomorph U.toScheme).surjective p
    rw [← pointsHomeomorph_map] at hp
    exact ⟨u, (pointsHomeomorph X).injective hp⟩
  · have e : map U.ι ≫ map f = ((isoAnalyticSpace U.toScheme).hom ≫ analyticMap f' ≫
        (isoAnalyticSpace V.toScheme).inv) ≫ map V.ι := by
      rw [← map_eq_analyticMap f']
      have h₁ : map U.ι ≫ map f = map (U.ι ≫ f) := (map_comp U.ι f).symm
      have h₂ : map f' ≫ map V.ι = map (f' ≫ V.ι) := (map_comp f' V.ι).symm
      rw [h₁, h₂]
      refine eq_map (f' ≫ V.ι) ?_
      rw [map_toScheme, hf']
    rw [e]
    exact ((isLocalIsomorphism_of_isIso _).comp
      ((isLocalIsomorphism_analyticMap_of_etale f').comp (isLocalIsomorphism_of_isIso _))).comp
      (isLocalIsomorphism_of_isOpenImmersion _)

/-- XII.3.1 (iii): `f` is étale if and only if `f^an` is a local isomorphism of analytic spaces. -/
theorem etale_iff_isLocalIsomorphism : Etale f ↔ IsLocalIsomorphism (map f) := by
  refine ⟨fun hf ↦ isLocalIsomorphism_map f, fun h ↦ ?_⟩
  rw [etale_iff]
  intro x
  have := LocallyRingedSpace.isIso_stalkMap_of_isLocalIsomorphism h x
  have hb := (ConcreteCategory.isIso_iff_bijective _).mp this
  exact ⟨RingHom.Flat.of_bijective hb, map_maximalIdeal_of_surjective _ hb.2⟩

end AnalyticOf

end SGA.SGA1.ExposeXII
