/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXII.AnalyticUniversalComparison
import SGA.SGA1.ExposeXII.MorphismComparisonImmersion

/-!
# SGA 1, XII.3.1 (vii)–(xi) and XII.3.2 (iii)–(vi), for schemes that need not be separated

Let `X`, `Y` be schemes locally of finite type over `ℂ`, separated or not, and `f : X ⟶ Y` a
`ℂ`-morphism. `X^an` is `AnalyticOf.space X` and `f^an` is `AnalyticOf.map f` (`AnalyticUniversal`).

* XII.3.1 (vii): `injective_iff_injective_map`.
* XII.3.1 (viii): `isSeparated_iff_isSeparatedMap_map`.
* XII.3.1 (xi): `isOpenImmersion_iff_map`; XII.3.1 (ix): `isIso_iff_map`.
* XII.3.1 (x): `mono_tfae`.
* XII.3.2, for `f` of finite type: (v) `isProper_iff_map`; (vi) `isFinite_iff_map`;
  (iii) `isClosedImmersion_iff_map`; (iv) `isImmersion_iff_map`.

With `AnalyticUniversalComparison` this is all of XII.3.1 and XII.3.2 with the hypotheses of SGA. The
proofs are those of the separated case.
-/

noncomputable section

open CategoryTheory Limits AlgebraicGeometry Topology Set

namespace SGA.SGA1.ExposeXII.AnalyticOf

variable {X Y : Scheme.{0}} [X.Over (Spec (.of ℂ))] [LocallyOfFiniteType (X ↘ Spec (.of ℂ))]
  [Y.Over (Spec (.of ℂ))] [LocallyOfFiniteType (Y ↘ Spec (.of ℂ))] (f : X ⟶ Y)
  [f.IsOver (Spec (.of ℂ))]

/-- `f^an` on points, read on `X(ℂ)` and `Y(ℂ)`. -/
lemma schemePointsMap_eq : SchemePoints.map (K := ℂ) f =
    pointsHomeomorph Y ∘ (map f).base ∘ (pointsHomeomorph X).symm := by
  rw [map_base_eq f]
  funext p
  simp only [Function.comp_apply, Homeomorph.apply_symm_apply]

lemma toScheme_base_map (z : space X) :
    (toScheme Y).base ((map f).base z) = f ((toScheme X).base z) :=
  congrArg (fun k : space X ⟶ Y.toLocallyRingedSpace ↦ k.base z) (map_toScheme f)

lemma injective_schemePointsMap_iff :
    Function.Injective (SchemePoints.map (K := ℂ) f) ↔ Function.Injective (map f).base := by
  rw [schemePointsMap_eq f]
  simp only [EquivLike.injective_comp, EquivLike.comp_injective]

lemma isSeparatedMap_schemePointsMap_iff :
    IsSeparatedMap (SchemePoints.map (K := ℂ) f) ↔ IsSeparatedMap (map f).base := by
  constructor
  · intro h
    have h1 : ⇑(map f).base =
        (pointsHomeomorph Y).symm ∘ SchemePoints.map f ∘ pointsHomeomorph X := map_base_eq f
    rw [h1]
    intro x x' hx hne
    obtain ⟨U, V, hU, hV, hxU, hxV, hd⟩ := h _ _ ((pointsHomeomorph Y).symm.injective hx)
      ((pointsHomeomorph X).injective.ne hne)
    exact ⟨_, _, hU.preimage (pointsHomeomorph X).continuous, hV.preimage (pointsHomeomorph X).continuous,
      hxU, hxV, hd.preimage _⟩
  · intro h
    rw [schemePointsMap_eq f]
    intro x x' hx hne
    obtain ⟨U, V, hU, hV, hxU, hxV, hd⟩ := h _ _ ((pointsHomeomorph Y).injective hx)
      ((pointsHomeomorph X).symm.injective.ne hne)
    exact ⟨_, _, hU.preimage (pointsHomeomorph X).symm.continuous,
      hV.preimage (pointsHomeomorph X).symm.continuous, hxU, hxV, hd.preimage _⟩

lemma isProperMap_schemePointsMap_iff :
    IsProperMap (SchemePoints.map (K := ℂ) f) ↔ IsProperMap (map f).base := by
  constructor
  · intro h
    rw [map_base_eq f]
    exact (pointsHomeomorph Y).symm.isProperMap.comp (h.comp (pointsHomeomorph X).isProperMap)
  · intro h
    rw [schemePointsMap_eq f]
    exact (pointsHomeomorph Y).isProperMap.comp (h.comp (pointsHomeomorph X).symm.isProperMap)

/-- The points of `f^an(X^an)` are the points of `Y^an` over `f(X)`. -/
lemma range_map_base : range (map f).base = (toScheme Y).base ⁻¹' range f := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨(toScheme X).base x, (toScheme_base_map f x).symm⟩
  · intro hy
    have := AnalyticGluing.locallyOfFiniteType_of_isOver f
    obtain ⟨p, hp⟩ := SchemePoints.exists_map_eq (K := ℂ) f (pointsHomeomorph Y y)
      (by rw [pt_pointsHomeomorph]; exact hy)
    obtain ⟨x, rfl⟩ := (pointsHomeomorph X).surjective p
    rw [← pointsHomeomorph_map] at hp
    exact ⟨x, (pointsHomeomorph Y).injective hp⟩

section Injective

omit [LocallyOfFiniteType (Y ↘ Spec (.of ℂ))] in
/-- If `X(ℂ) → Y(ℂ)` is injective, the diagonal of `X` over `Y` is surjective. -/
lemma surjective_diagonal_of_injective (hinj : Function.Injective (SchemePoints.map (K := ℂ) f)) :
    Surjective (pullback.diagonal f) := by
  have : LocallyOfFiniteType (f ≫ Y ↘ Spec (.of ℂ)) := by rw [comp_over]; infer_instance
  have : LocallyOfFiniteType f := locallyOfFiniteType_of_comp f (Y ↘ Spec (.of ℂ))
  let P := pullback f f
  let : P.Over (Spec (.of ℂ)) := SchemePoints.pullbackOver f f
  have : LocallyOfFiniteType (P ↘ Spec (.of ℂ)) :=
    show LocallyOfFiniteType (pullback.fst f f ≫ X ↘ Spec (.of ℂ)) from inferInstance
  have hJ : JacobsonSpace P := LocallyOfFiniteType.jacobsonSpace (P ↘ Spec (.of ℂ))
  have : IsLocallyNoetherian P := LocallyOfFiniteType.isLocallyNoetherian (P ↘ Spec (.of ℂ))
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of ℂ))
  let Δ := pullback.diagonal f
  have hlc : IsLocallyConstructible (range Δ) := by
    have h1 : IsLocallyClosed (range Δ) := IsImmersion.isLocallyClosed_range (f := Δ)
    obtain ⟨U, Z, hU, hZ, h⟩ := h1
    rw [h]
    exact (SchemePoints.isLocallyConstructible_of_isClosed hU.isClosed_compl).compl.inter
      (SchemePoints.isLocallyConstructible_of_isClosed hZ) |> fun h ↦ by rwa [compl_compl] at h
  refine ⟨fun q ↦ ?_⟩
  by_contra hq
  have hne : ((range Δ)ᶜ).Nonempty := ⟨q, hq⟩
  obtain ⟨r, hr, hrc⟩ := IsLocallyConstructible.nonempty_inter_closedPoints hlc.compl hne
  obtain ⟨ρ, hρ⟩ := SchemePoints.exists_pt_eq hrc
  let h := SchemePoints.pullbackHomeomorph (K := ℂ) f f
  have hΔo' : Δ.IsOver (Spec (.of ℂ)) := SchemePoints.isOver_diagonal f
  have hΔ : ∀ p : SchemePoints ℂ X, (h (SchemePoints.map Δ p)).1 = (p, p) := fun p ↦ by
    refine Prod.ext (SchemePoints.ext ?_) (SchemePoints.ext ?_)
    · change (p.1 ≫ pullback.diagonal f) ≫ pullback.fst _ _ = p.1
      rw [Category.assoc, pullback.diagonal_fst, Category.comp_id]
    · change (p.1 ≫ pullback.diagonal f) ≫ pullback.snd _ _ = p.1
      rw [Category.assoc, pullback.diagonal_snd, Category.comp_id]
  have heq : (h ρ).1.1 = (h ρ).1.2 := hinj (h ρ).2
  have h₁ : h (SchemePoints.map Δ (h ρ).1.1) = h ρ := Subtype.ext ((hΔ _).trans (Prod.ext rfl heq))
  have h₂ : SchemePoints.map Δ (h ρ).1.1 = ρ := h.injective h₁
  refine hr ⟨((h ρ).1.1).pt, ?_⟩
  rw [← SchemePoints.pt_map, h₂]
  exact hρ

/-- If `f^an` is injective, `f` is universally injective. -/
theorem universallyInjective_of_injective_map (h : Function.Injective (map f).base) :
    UniversallyInjective f :=
  (UniversallyInjective.iff_diagonal f).2
    (surjective_diagonal_of_injective f ((injective_schemePointsMap_iff f).2 h))

/-- XII.3.1 (vii), one direction: if `f` is injective, so is `f^an`. -/
theorem injective_map_of_injective (h : Function.Injective f) : Function.Injective (map f).base := by
  intro a b hab
  apply injective_toScheme_base X
  apply h
  rw [← toScheme_base_map, ← toScheme_base_map, hab]

/-- **XII.3.1 (vii)**: `f` is injective if and only if `f^an` is injective. -/
theorem injective_iff_injective_map : Function.Injective f ↔ Function.Injective (map f).base :=
  ⟨injective_map_of_injective f, fun h ↦
    have := universallyInjective_of_injective_map f h
    f.injective⟩

/-- **XII.3.1 (viii)**: `f` is separated if and only if `f^an` is a separated map. -/
theorem isSeparated_iff_isSeparatedMap_map : IsSeparated f ↔ IsSeparatedMap (map f).base :=
  (SchemePoints.isSeparated_iff_isSeparatedMap' f).trans (isSeparatedMap_schemePointsMap_iff f)

end Injective

section Isomorphism

/-- **XII.3.1 (xi)**: `f` is an open immersion if and only if `f^an` is an open immersion. -/
theorem isOpenImmersion_iff_map :
    IsOpenImmersion f ↔ LocallyRingedSpace.IsOpenImmersion (map f) := by
  refine ⟨fun _ ↦ isOpenImmersion_map f, fun h ↦ ?_⟩
  have : Etale f := by
    refine (etale_iff f).mpr fun x ↦ ?_
    have hbij : Function.Bijective ((map f).stalkMap x).hom :=
      ConcreteCategory.bijective_of_isIso ((map f).stalkMap x)
    exact ⟨RingHom.Flat.of_bijective hbij, IsLocalRing.map_maximalIdeal_of_surjective _ hbij.2⟩
  have : UniversallyInjective f := universallyInjective_of_injective_map f h.base_open.injective
  exact ExposeI.isOpenImmersion_of_etale_of_universallyInjective f

/-- XII.3.1 (ix), one direction. -/
instance isIso_map [IsIso f] : IsIso (map f) := by
  have : (inv f).IsOver (Spec (.of ℂ)) := ⟨by rw [IsIso.inv_comp_eq, CategoryTheory.comp_over]⟩
  have key {Z : Scheme.{0}} [Z.Over (Spec (.of ℂ))] [LocallyOfFiniteType (Z ↘ Spec (.of ℂ))]
      (h : Z ⟶ Z) [h.IsOver (Spec (.of ℂ))] (hh : h = 𝟙 Z) : map h = 𝟙 (space Z) := by
    subst hh
    exact map_id
  refine ⟨map (inv f), ?_, ?_⟩
  · rw [← map_comp]
    exact key _ (IsIso.hom_inv_id f)
  · rw [← map_comp]
    exact key _ (IsIso.inv_hom_id f)

/-- **XII.3.1 (ix)**: `f` is an isomorphism if and only if `f^an` is an isomorphism. -/
theorem isIso_iff_map : IsIso f ↔ IsIso (map f) := by
  refine ⟨fun _ ↦ inferInstance, fun h ↦ ?_⟩
  have hopen : IsOpenImmersion f := (isOpenImmersion_iff_map f).mpr inferInstance
  have : IsIso (map f).base :=
    inferInstanceAs (IsIso (LocallyRingedSpace.forgetToTop.map (map f)))
  have hsurj : Function.Surjective (map f).base :=
    (ConcreteCategory.bijective_of_isIso (map f).base).2
  have hJ : JacobsonSpace Y := LocallyOfFiniteType.jacobsonSpace (Y ↘ Spec (.of ℂ))
  have hrange : range f = univ := by
    by_contra hne
    have hcl : IsClosed (range f)ᶜ := f.isOpenEmbedding.isOpen_range.isClosed_compl
    obtain ⟨y, hy, hyc⟩ := nonempty_inter_closedPoints (Z := (range f)ᶜ) (nonempty_compl.2 hne)
      hcl.isLocallyClosed
    rw [← range_toScheme_base] at hyc
    obtain ⟨z, rfl⟩ := hyc
    have h3 : z ∈ range (map f).base := hsurj z
    rw [range_map_base] at h3
    exact hy h3
  have : Surjective f := ⟨range_eq_univ.1 hrange⟩
  exact (isIso_iff_isOpenImmersion_and_surjective f).mpr ⟨hopen, this⟩

end Isomorphism

section Unramified

/-- The identification of the two models of `f^an`, if `X` and `Y` are separated. -/
lemma isoAnalyticSpace_naturality [IsSeparated (X ↘ Spec (.of ℂ))] [IsSeparated (Y ↘ Spec (.of ℂ))] :
    map f = (isoAnalyticSpace X).hom ≫ AnalyticGluing.analyticMap f ≫ (isoAnalyticSpace Y).inv := by
  symm
  refine eq_map f ?_
  have h1 : (isoAnalyticSpace Y).inv ≫ toScheme Y = AnalyticGluing.toScheme Y := by
    rw [Iso.inv_comp_eq, isoAnalyticSpace_hom_toScheme]
  rw [Category.assoc, Category.assoc, h1, AnalyticGluing.analyticMap_toScheme, ← Category.assoc,
    isoAnalyticSpace_hom_toScheme]

/-- If `f` is a closed immersion between separated schemes, `f^an` is surjective on local rings. -/
lemma surjective_stalkMap_map_of_isClosedImmersion [IsSeparated (X ↘ Spec (.of ℂ))]
    [IsSeparated (Y ↘ Spec (.of ℂ))] [IsClosedImmersion f] (x : space X) :
    Function.Surjective ((map f).stalkMap x).hom := by
  rw [isoAnalyticSpace_naturality f]
  refine AnalyticGluing.surjective_stalkMap_comp _ _ x ?_ ?_
  · exact (ConcreteCategory.bijective_of_isIso ((isoAnalyticSpace X).hom.stalkMap x)).2
  · refine AnalyticGluing.surjective_stalkMap_comp _ _ _ ?_ ?_
    · exact AnalyticGluing.surjective_stalkMap_analyticMap_of_isClosedImmersion f _
    · exact (ConcreteCategory.bijective_of_isIso ((isoAnalyticSpace Y).inv.stalkMap _)).2

/-- If `f` is unramified, the maps `𝒪_{Y^an, f^an(x)} → 𝒪_{X^an, x}` are surjective. -/
theorem surjective_stalkMap_map_of_formallyUnramified [FormallyUnramified f] (x : space X) :
    Function.Surjective ((map f).stalkMap x).hom := by
  have := AnalyticGluing.locallyOfFiniteType_of_isOver f
  obtain ⟨U, W, j, i, e, hj, hi, he, hx, h⟩ :=
    exists_closedImmersion_etale_factorization f ((toScheme X).base x)
  let : (Spec U).Over (Spec (.of ℂ)) := ⟨j ≫ X ↘ Spec (.of ℂ)⟩
  let : (Spec W).Over (Spec (.of ℂ)) := ⟨e ≫ Y ↘ Spec (.of ℂ)⟩
  have : j.IsOver (Spec (.of ℂ)) := ⟨rfl⟩
  have : e.IsOver (Spec (.of ℂ)) := ⟨rfl⟩
  have : i.IsOver (Spec (.of ℂ)) := ⟨by
    change i ≫ e ≫ Y ↘ Spec (.of ℂ) = j ≫ X ↘ Spec (.of ℂ)
    rw [← Category.assoc, ← h, Category.assoc, comp_over]⟩
  have : LocallyOfFiniteType (Spec U ↘ Spec (.of ℂ)) :=
    inferInstanceAs (LocallyOfFiniteType (j ≫ X ↘ Spec (.of ℂ)))
  have : LocallyOfFiniteType (Spec W ↘ Spec (.of ℂ)) :=
    inferInstanceAs (LocallyOfFiniteType (e ≫ Y ↘ Spec (.of ℂ)))
  have : IsSeparated (Spec U ↘ Spec (.of ℂ)) := inferInstance
  have : IsSeparated (Spec W ↘ Spec (.of ℂ)) := inferInstance
  -- `x` comes from `U^an`
  obtain ⟨p, hp⟩ := SchemePoints.exists_map_eq (K := ℂ) j (pointsHomeomorph X x)
    (by rw [pt_pointsHomeomorph]; exact hx)
  obtain ⟨u, rfl⟩ := (pointsHomeomorph (Spec U)).surjective p
  rw [← pointsHomeomorph_map] at hp
  obtain rfl := (pointsHomeomorph X).injective hp
  have := isOpenImmersion_map j
  refine AnalyticGluing.surjective_stalkMap_of_isOpenImmersion_comp (map j) (map f) u ?_
  have key : map j ≫ map f = map i ≫ map e := by
    have h1 : map (j ≫ f) = map i ≫ map e := by
      symm
      refine eq_map (j ≫ f) ?_
      rw [Category.assoc, map_toScheme, ← Category.assoc, map_toScheme, Category.assoc]
      congr 1
      exact (congrArg Scheme.Hom.toLRSHom h).symm
    rw [← map_comp, h1]
  rw [key]
  have hloc := (etale_iff_isLocalIsomorphism e).1 inferInstance
  have := LocallyRingedSpace.isIso_stalkMap_of_isLocalIsomorphism hloc ((map i).base u)
  exact AnalyticGluing.surjective_stalkMap_comp _ _ u (surjective_stalkMap_map_of_isClosedImmersion i u)
    (ConcreteCategory.bijective_of_isIso ((map e).stalkMap _)).2

end Unramified

section Monomorphism

/-- If `f` is a monomorphism, `f^an` is one, in the category of locally ringed spaces. -/
theorem mono_map [Mono f] : Mono (map f) := by
  have : IsIso (pullback.diagonal f) := (pullback.isIso_diagonal_iff f).mpr inferInstance
  have : FormallyUnramified f := inferInstance
  exact LocallyRingedSpace.mono_of_injective_of_surjective_stalkMap _
    (injective_map_of_injective f f.injective) (surjective_stalkMap_map_of_formallyUnramified f)

omit [Y.Over (Spec (.of ℂ))] [LocallyOfFiniteType (Y ↘ Spec (.of ℂ))] in
/-- Two morphisms `g, h : X → Y` with `g ∘ φ = h ∘ φ` (`φ : X^an → X`) are equal. -/
theorem eq_of_toScheme_comp_eq {g h : X ⟶ Y}
    (hφ : toScheme X ≫ g.toLRSHom = toScheme X ≫ h.toLRSHom) : g = h := by
  refine (X.openCoverOfIsOpenCover (fun U : X.affineOpens ↦ U.1) (iSup_affineOpens_eq_top X)).hom_ext _ _ fun U ↦ ?_
  change U.1.ι ≫ g = U.1.ι ≫ h
  let : U.1.toScheme.Over (Spec (.of ℂ)) := ⟨U.1.ι ≫ X ↘ Spec (.of ℂ)⟩
  have : U.1.ι.IsOver (Spec (.of ℂ)) := ⟨rfl⟩
  have : LocallyOfFiniteType (U.1.toScheme ↘ Spec (.of ℂ)) :=
    inferInstanceAs (LocallyOfFiniteType (U.1.ι ≫ X ↘ Spec (.of ℂ)))
  have : IsAffine U.1.toScheme := U.2
  have : IsSeparated (U.1.toScheme ↘ Spec (.of ℂ)) := inferInstance
  refine AnalyticGluing.eq_of_toScheme_comp_eq ?_
  have h1 : AnalyticGluing.toScheme U.1.toScheme =
      (isoAnalyticSpace U.1.toScheme).inv ≫ toScheme U.1.toScheme := by
    rw [Iso.eq_inv_comp, isoAnalyticSpace_hom_toScheme]
  have h2 : toScheme U.1.toScheme ≫ U.1.ι.toLRSHom = map U.1.ι ≫ toScheme X := (map_toScheme _).symm
  have h3 (k : X ⟶ Y) : AnalyticGluing.toScheme U.1.toScheme ≫ (U.1.ι ≫ k).toLRSHom =
      (isoAnalyticSpace U.1.toScheme).inv ≫ map U.1.ι ≫ toScheme X ≫ k.toLRSHom := by
    rw [h1, Category.assoc]
    congr 1
    change toScheme U.1.toScheme ≫ U.1.ι.toLRSHom ≫ k.toLRSHom = _
    rw [← Category.assoc, h2, Category.assoc]
  rw [h3, h3, hφ]

/-- **XII.3.1 (x)**: the following are equivalent: `f` is a monomorphism; `f^an` is a monomorphism of
locally ringed spaces; `f^an` can be cancelled after the maps `a^an, b^an : Z^an → X^an`, for `Z` locally
of finite type over `ℂ`. So being a monomorphism in the category of analytic spaces, which lies between
the last two conditions, is equivalent to them. -/
theorem mono_tfae : List.TFAE [Mono f, Mono (map f),
    ∀ (Z : Scheme.{0}) [Z.Over (Spec (.of ℂ))] [LocallyOfFiniteType (Z ↘ Spec (.of ℂ))]
      (a b : Z ⟶ X) [a.IsOver (Spec (.of ℂ))] [b.IsOver (Spec (.of ℂ))],
      map a ≫ map f = map b ≫ map f → map a = map b] := by
  tfae_have 1 → 2 := fun _ ↦ mono_map f
  tfae_have 2 → 3 := fun _ Z _ _ a b _ _ h ↦ (cancel_mono (map f)).mp h
  tfae_have 3 → 1 := by
    intro h
    have := AnalyticGluing.locallyOfFiniteType_of_isOver f
    let Z := pullback f f
    let : Z.Over (Spec (.of ℂ)) := SchemePoints.pullbackOver f f
    have : LocallyOfFiniteType (Z ↘ Spec (.of ℂ)) :=
      show LocallyOfFiniteType (pullback.fst f f ≫ X ↘ Spec (.of ℂ)) from inferInstance
    have h1 : (pullback.fst f f).IsOver (Spec (.of ℂ)) := ⟨rfl⟩
    have h2 : (pullback.snd f f).IsOver (Spec (.of ℂ)) := ⟨by
      change pullback.snd f f ≫ X ↘ Spec (.of ℂ) = pullback.fst f f ≫ X ↘ Spec (.of ℂ)
      rw [← comp_over f (Spec (.of ℂ)), ← Category.assoc, ← Category.assoc, pullback.condition]⟩
    have hmap : map (pullback.fst f f) ≫ map f = map (pullback.snd f f) ≫ map f := by
      rw [← map_comp]
      symm
      refine eq_map (pullback.fst f f ≫ f) ?_
      rw [Category.assoc, map_toScheme, ← Category.assoc, map_toScheme, Category.assoc]
      congr 1
      exact (congrArg Scheme.Hom.toLRSHom (pullback.condition (f := f) (g := f))).symm
    have h3 := h Z (pullback.fst f f) (pullback.snd f f) hmap
    have key : pullback.fst f f = pullback.snd f f := by
      refine eq_of_toScheme_comp_eq ?_
      rw [← map_toScheme, ← map_toScheme, h3]
    refine ⟨fun {T} a b hab ↦ ?_⟩
    rw [← pullback.lift_fst a b hab, key, pullback.lift_snd]
  tfae_finish

end Monomorphism

section FiniteType

/-- **XII.3.2 (v)**: for `f` of finite type, `f` is proper if and only if `f^an` is proper, that is, a
proper map that is separated. -/
theorem isProper_iff_map [QuasiCompact f] :
    IsProper f ↔ IsProperMap (map f).base ∧ IsSeparatedMap (map f).base := by
  rw [SchemePoints.isProper_iff f, isProperMap_schemePointsMap_iff, isSeparatedMap_schemePointsMap_iff]

/-- **XII.3.2 (vi)**: for `f` of finite type, `f` is finite if and only if `f^an` is finite, that is,
proper with finite fibres. -/
theorem isFinite_iff_map [QuasiCompact f] :
    IsFinite f ↔ (IsProperMap (map f).base ∧ IsSeparatedMap (map f).base) ∧
      ∀ y, ((map f).base ⁻¹' {y}).Finite := by
  rw [IsFinite.iff_isProper_and_locallyQuasiFinite, isProper_iff_map]
  refine and_congr_right fun _ ↦ ⟨fun h y ↦ ?_, fun hfin ↦ ?_⟩
  · have hq : (f ⁻¹' {(toScheme Y).base y}).Finite := f.finite_preimage_singleton _
    refine Set.Finite.of_finite_image (f := (toScheme X).base) (hq.subset ?_)
      (injective_toScheme_base X).injOn
    rintro _ ⟨x, hx, rfl⟩
    change f ((toScheme X).base x) = _
    rw [← toScheme_base_map, show (map f).base x = y from hx]
  · have := AnalyticGluing.locallyOfFiniteType_of_isOver f
    have : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace (X ↘ Spec (.of ℂ))
    rw [← Scheme.Hom.quasiFiniteLocus_eq_top_iff]
    refine eq_top_iff.mpr fun q _ ↦ ?_
    by_contra hq
    obtain ⟨p, hpc, hpq⟩ := nonempty_inter_closedPoints (Z := ((f.quasiFiniteLocus : Set X)ᶜ))
      ⟨q, hq⟩ f.quasiFiniteLocus.2.isClosed_compl.isLocallyClosed
    have hp : p ∉ f.quasiFiniteLocus := hpc
    have hpq' : p ∈ closedPoints X := hpq
    rw [← range_toScheme_base] at hpq'
    obtain ⟨z₀, rfl⟩ := hpq'
    refine hp ?_
    rw [Scheme.Hom.mem_quasiFiniteLocus, Scheme.Hom.quasiFiniteAt_iff_isOpen_singleton_asFiber]
    set y := f ((toScheme X).base z₀) with hy
    have hycl : y ∈ closedPoints Y := by
      rw [← range_toScheme_base, hy, ← toScheme_base_map]
      exact ⟨_, rfl⟩
    have hScl : IsClosed (f ⁻¹' {y}) := IsClosed.preimage f.continuous hycl
    have hj : IsClosedEmbedding (Subtype.val : (f ⁻¹' {y} : Set X) → X) :=
      hScl.isClosedEmbedding_subtypeVal
    have hJ : JacobsonSpace (f ⁻¹' {y} : Set X) := JacobsonSpace.of_isClosedEmbedding hj
    have hfinS : (closedPoints (f ⁻¹' {y} : Set X)).Finite := by
      refine Set.Finite.of_finite_image (f := Subtype.val) (((hfin ((map f).base z₀)).image
        (toScheme X).base).subset ?_) Subtype.val_injective.injOn
      rintro _ ⟨s, hs, rfl⟩
      have hs' : (s : X) ∈ closedPoints X := by
        have h₁ := hj.isClosedMap _ (show IsClosed {s} from hs)
        rw [image_singleton] at h₁
        exact h₁
      rw [← range_toScheme_base] at hs'
      obtain ⟨z, hz⟩ := hs'
      refine ⟨z, injective_toScheme_base Y ?_, hz⟩
      rw [toScheme_base_map, toScheme_base_map, hz]
      exact s.2
    have hdisc := discreteTopology_of_finite_closedPoints hfinS
    have hdisc' : DiscreteTopology (f.fiber y) := (f.fiberHomeo y).isEmbedding.discreteTopology
    exact isOpen_discrete _

/-- **XII.3.2 (iii)**: for `f` of finite type, `f` is a closed immersion if and only if `f^an` is one, that
is, a closed embedding of spaces that is surjective on local rings. -/
theorem isClosedImmersion_iff_map [QuasiCompact f] :
    IsClosedImmersion f ↔ IsClosedEmbedding (map f).base ∧
      ∀ z, Function.Surjective ((map f).stalkMap z).hom := by
  constructor
  · intro _
    have : IsIso (pullback.diagonal f) := (pullback.isIso_diagonal_iff f).mpr inferInstance
    have : FormallyUnramified f := inferInstance
    refine ⟨?_, surjective_stalkMap_map_of_formallyUnramified f⟩
    exact .of_continuous_injective_isClosedMap (map f).base.hom.continuous
      (injective_map_of_injective f f.injective) ((isProper_iff_map f).1 inferInstance).1.isClosedMap
  · rintro ⟨hf, hs⟩
    have hproper : IsProper f := (isProper_iff_map f).mpr ⟨hf.isProperMap, hf.injective.isSeparatedMap⟩
    have hunr : FormallyUnramified f := (formallyUnramified_iff f).mpr fun z ↦
      IsLocalRing.map_maximalIdeal_of_surjective _ (hs z)
    have hsurj := surjective_diagonal_of_injective f
      ((injective_schemePointsMap_iff f).2 hf.injective)
    have hopen : IsOpenImmersion (pullback.diagonal f) := inferInstance
    have : IsIso (pullback.diagonal f) :=
      (isIso_iff_isOpenImmersion_and_surjective _).mpr ⟨hopen, hsurj⟩
    have hmono : Mono f := (pullback.isIso_diagonal_iff f).mp this
    exact (IsClosedImmersion.iff_isProper_and_mono f).mpr ⟨hproper, hmono⟩

/-- XII.3.2 (iv), direct implication. -/
theorem isEmbedding_map_of_isImmersion [IsImmersion f] :
    IsEmbedding (map f).base ∧ IsLocallyClosed (range (map f).base) ∧
      ∀ z, Function.Surjective ((map f).stalkMap z).hom := by
  refine ⟨?_, ?_, ?_⟩
  · rw [map_base_eq f]
    exact (pointsHomeomorph Y).symm.isEmbedding.comp
      ((SchemePoints.isEmbedding_map f).comp (pointsHomeomorph X).isEmbedding)
  · rw [range_map_base]
    exact (IsImmersion.isLocallyClosed_range (f := f)).preimage (toScheme Y).base.hom.continuous
  · have : IsIso (pullback.diagonal f) := (pullback.isIso_diagonal_iff f).mpr inferInstance
    have : FormallyUnramified f := inferInstance
    exact surjective_stalkMap_map_of_formallyUnramified f

/-- XII.3.2 (iv), converse. -/
theorem isImmersion_of_map [QuasiCompact f] (h₁ : IsEmbedding (map f).base)
    (h₂ : IsLocallyClosed (range (map f).base))
    (h₃ : ∀ z, Function.Surjective ((map f).stalkMap z).hom) : IsImmersion f := by
  have := AnalyticGluing.locallyOfFiniteType_of_isOver f
  have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian (Y ↘ Spec (.of ℂ))
  -- `T = f(X)` is locally closed
  let T : Set Y := range f
  have hT : IsLocallyConstructible T := by
    have := f.isLocallyConstructible_image (s := univ) IsLocallyConstructible.univ
    rwa [image_univ] at this
  let C : Set Y := closure T \ T
  have hC : IsLocallyConstructible C :=
    (SchemePoints.isLocallyConstructible_of_isClosed isClosed_closure).inter
      (IsLocallyConstructible.compl hT)
  have hTpt : IsLocallyClosed (SchemePoints.pt ⁻¹' T : Set (SchemePoints ℂ Y)) := by
    have : (SchemePoints.pt ⁻¹' T : Set (SchemePoints ℂ Y)) =
        (pointsHomeomorph Y).symm ⁻¹' range (map f).base := by
      ext p
      obtain ⟨y, rfl⟩ := (pointsHomeomorph Y).surjective p
      rw [mem_preimage, mem_preimage, Homeomorph.symm_apply_apply, range_map_base,
        pt_pointsHomeomorph]
      rfl
    rw [this]
    exact h₂.preimage (pointsHomeomorph Y).symm.continuous
  have hCcl : IsClosed C := by
    rw [SchemePoints.isClosed_iff hC]
    have e : (SchemePoints.pt ⁻¹' C : Set (SchemePoints ℂ Y)) =
        closure (SchemePoints.pt ⁻¹' T) \ (SchemePoints.pt ⁻¹' T) := by
      rw [SchemePoints.closure_preimage_pt_eq hT]
      rfl
    rw [e]
    have := hTpt.isOpen_coborder
    rwa [coborder, isOpen_compl_iff] at this
  -- `f` factors through the open set `U`, in which `T` is closed
  let U : Y.Opens := ⟨Cᶜ, hCcl.isOpen_compl⟩
  have hTU : T ⊆ U := fun y hy hyC ↦ hyC.2 hy
  let : U.toScheme.Over (Spec (.of ℂ)) := ⟨U.ι ≫ Y ↘ Spec (.of ℂ)⟩
  have : U.ι.IsOver (Spec (.of ℂ)) := ⟨rfl⟩
  have : LocallyOfFiniteType (U.toScheme ↘ Spec (.of ℂ)) :=
    inferInstanceAs (LocallyOfFiniteType (U.ι ≫ Y ↘ Spec (.of ℂ)))
  let g : X ⟶ U := IsOpenImmersion.lift U.ι f (by rwa [Scheme.Opens.range_ι])
  have hg : g ≫ U.ι = f := IsOpenImmersion.lift_fac _ _ _
  have : g.IsOver (Spec (.of ℂ)) := ⟨by
    change g ≫ U.ι ≫ Y ↘ Spec (.of ℂ) = X ↘ Spec (.of ℂ)
    rw [← Category.assoc, hg, comp_over]⟩
  have hgan : map f = map g ≫ map U.ι := by
    symm
    refine eq_map f ?_
    rw [Category.assoc, map_toScheme, ← Category.assoc, map_toScheme, Category.assoc]
    congr 1
    exact congrArg Scheme.Hom.toLRSHom hg
  have hgb : ⇑(map f).base = (map U.ι).base ∘ (map g).base := by
    rw [hgan]
    rfl
  have : QuasiCompact g := by
    have : QuasiCompact (g ≫ U.ι) := by rw [hg]; infer_instance
    exact QuasiCompact.of_comp g U.ι
  have hclosed : IsClosedImmersion g := by
    refine (isClosedImmersion_iff_map g).2 ⟨⟨?_, ?_⟩, fun z ↦ ?_⟩
    · rw [hgb] at h₁
      exact IsEmbedding.of_comp (map g).base.hom.continuous (map U.ι).base.hom.continuous h₁
    · rw [range_map_base]
      have hcl : IsClosed (range g) := by
        have e : range g = U.ι ⁻¹' closure T := by
          ext u
          constructor
          · rintro ⟨x, rfl⟩
            refine subset_closure ⟨x, ?_⟩
            rw [← Scheme.Hom.comp_apply, hg]
          · intro hu
            have hu' : U.ι u ∈ T := by
              by_contra hn
              exact u.2 ⟨hu, hn⟩
            obtain ⟨x, hx⟩ := hu'
            refine ⟨x, U.ι.isOpenEmbedding.injective ?_⟩
            rw [← Scheme.Hom.comp_apply, hg]
            exact hx
        rw [e]
        exact isClosed_closure.preimage U.ι.continuous
      exact hcl.preimage (toScheme U.toScheme).base.hom.continuous
    · exact AnalyticGluing.surjective_stalkMap_of_comp (map g) (map U.ι) z (hgan ▸ h₃ z)
  rw [← hg]
  infer_instance

/-- **XII.3.2 (iv)**: for `f` of finite type, `f` is an immersion if and only if `f^an` is one, that is, an
embedding with locally closed image that is surjective on local rings. -/
theorem isImmersion_iff_map [QuasiCompact f] :
    IsImmersion f ↔ IsEmbedding (map f).base ∧ IsLocallyClosed (range (map f).base) ∧
      ∀ z, Function.Surjective ((map f).stalkMap z).hom :=
  ⟨fun _ ↦ isEmbedding_map_of_isImmersion f, fun ⟨h₁, h₂, h₃⟩ ↦ isImmersion_of_map f h₁ h₂ h₃⟩

end FiniteType

end SGA.SGA1.ExposeXII.AnalyticOf
