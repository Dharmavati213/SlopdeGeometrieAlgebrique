/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeXI.HomSchemeBase

/-!
# SGA 3, Exposé XI, 5.1, 5.3 and 5.5: the quotient by a centralizer

Let `Y` be a scheme that represents `Hom(H, G)`, with `H` of multiplicative type and `G` smooth, and let `u : H ⟶ G` be a homomorphism.

* `smooth_orbitMap`: the map `G ⟶ Y` with values `g ↦ int(g) ∘ u` is smooth (5.1 for the part over `u`).
* `exists_centralizer_quotient`: 5.3, second part. The image of this map is an open subscheme `U` of `Y`, and `U` is the quotient of `G` by the
  centralizer of `u`.
* `mem_orbit_iff`: 5.5. A homomorphism over `T` is a point of `U` iff it is conjugate to `u` locally for the étale topology.
* `exists_centralizer_quotient_of_split`: the second part of 5.3 for a diagonalizable group `H` of finite type over a locally noetherian base.
-/

set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open MonObj SGA.SGA3.ExposeVIII SGA.SGA3.ExposeIX SGA.SGA3.ExposeX GroupScheme

namespace SGA.SGA3.ExposeXI

variable {S : Scheme.{u}} {H G : Grp (Over S)} {Y : Over S} (y : HomSections H G Y)
  (hy : ∀ (T : Over S) (φ : HomSections H G T), ∃! f : T ⟶ Y, y.res f = φ) (u : H ⟶ G)

/-- The map `G ⟶ Y` with values `g ↦ int(g) ∘ u`. -/
noncomputable def orbitMap : G.X ⟶ Y := (hy G.X (conjSections (𝟙 G.X) (constSections u G.X))).choose

lemma res_orbitMap : y.res (orbitMap y hy u) = conjSections (𝟙 G.X) (constSections u G.X) :=
  (hy G.X (conjSections (𝟙 G.X) (constSections u G.X))).choose_spec.1

lemma res_comp_orbitMap {T : Over S} (g : T ⟶ G.X) : y.res (g ≫ orbitMap y hy u) = conjSections g (constSections u T) := by
  rw [res_comp, res_orbitMap, res_conjSections, Category.comp_id, res_constSections]

/-- Two points of `G` have the same image iff they differ by a point of the centralizer. -/
lemma comp_orbitMap_eq_iff {T : Over S} (g g' : T ⟶ G.X) :
    g ≫ orbitMap y hy u = g' ≫ orbitMap y hy u ↔ g⁻¹ * g' ∈ (centralizerFunctor u).obj (op T) := by
  have h1 : g ≫ orbitMap y hy u = g' ≫ orbitMap y hy u ↔ conjSections g (constSections u T) = conjSections g' (constSections u T) := by
    rw [← res_comp_orbitMap y hy, ← res_comp_orbitMap y hy]
    exact ⟨fun h ↦ by rw [h], fun h ↦ (hy T _).unique h rfl⟩
  rw [h1]
  change _ ↔ conjSections (g⁻¹ * g') (constSections u T) = constSections u T
  rw [conjSections_mul]
  constructor
  · intro h
    rw [← h, ← conjSections_mul, inv_mul_cancel, conjSections_one]
  · intro h
    have h2 := congrArg (conjSections g) h
    rw [← conjSections_mul, mul_inv_cancel, conjSections_one] at h2
    exact h2.symm

variable (hH : IsMultiplicativeType H) [Smooth G.X.hom] [LocallyOfFinitePresentation Y.hom]

include hH in
/-- XI 5.1, for the fibre over `u`: the map `g ↦ int(g) ∘ u` is smooth. -/
theorem smooth_orbitMap : Smooth (orbitMap y hy u).left := by
  have hfp : LocallyOfFinitePresentation (orbitMap y hy u).left := by
    have : LocallyOfFinitePresentation ((orbitMap y hy u).left ≫ Y.hom) := by
      rw [Over.w]
      infer_instance
    exact LocallyOfFinitePresentation.of_comp _ Y.hom
  refine (smooth_iff_isFormallySmooth (orbitMap y hy u).left).mpr fun A _ J hJ t x₀ ↦ ?_
  let t' : Spec (.of A) ⟶ S := t ≫ Y.hom
  let a : Over.mk t' ⟶ Y := Over.homMk t rfl
  let x₁ : nilOver t J ⟶ Over.mk (orbitMap y hy u).left := x₀
  have hx₁ : x₁.left ≫ (orbitMap y hy u).left = Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J)) ≫ t := Over.w x₁
  let g₀ : nilOver t' J ⟶ G.X := Over.homMk x₁.left (by
    change x₁.left ≫ G.X.hom = Spec.map _ ≫ t ≫ Y.hom
    rw [← Over.w (orbitMap y hy u), ← Category.assoc, hx₁, Category.assoc])
  have hg₀ : g₀ ≫ orbitMap y hy u = nilIncl t' J ≫ a := Over.OverMorphism.ext hx₁
  obtain ⟨g, hg, hgψ⟩ := exists_conjSections_lift t' hH hJ (constSections u (Over.mk t')) (y.res a) g₀ (by
    rw [← res_comp, ← hg₀, res_comp_orbitMap, res_constSections])
  have hga : g ≫ orbitMap y hy u = a := (hy _ _).unique (y₁ := g ≫ orbitMap y hy u) (y₂ := a) (by rw [res_comp_orbitMap, hgψ]) rfl
  let g' : Over.mk t ⟶ Over.mk (orbitMap y hy u).left := Over.homMk g.left (congrArg CommaMorphism.left hga)
  refine ⟨g', ?_⟩
  change nilIncl t J ≫ g' = x₁
  have e := congrArg CommaMorphism.left hg
  exact Over.OverMorphism.ext e

include hH in
/-- XI 5.3, second part: the image of the map `g ↦ int(g) ∘ u` is an open subscheme `U` of the scheme `Y` which represents `Hom(H, G)`. The map
`π : G ⟶ U` is smooth and surjective, and two points of `G` have the same image iff they differ by a point of the centralizer of `u`. So `U` is the
quotient of `G` by the centralizer. -/
theorem exists_centralizer_quotient : ∃ (U : Y.left.Opens) (π : G.X ⟶ Over.mk (U.ι ≫ Y.hom)), π ≫ openIncl U = orbitMap y hy u ∧
    Smooth π.left ∧ Surjective π.left ∧
    ∀ ⦃T : Over S⦄ (g g' : T ⟶ G.X), g ≫ π = g' ≫ π ↔ g⁻¹ * g' ∈ (centralizerFunctor u).obj (op T) := by
  have hs := smooth_orbitMap y hy u hH
  let U : Y.left.Opens := ⟨Set.range (orbitMap y hy u).left, (orbitMap y hy u).left.isOpenMap.isOpen_range⟩
  have hr : Set.range (orbitMap y hy u).left ⊆ Set.range U.ι := by
    rw [Scheme.Opens.range_ι]
    exact subset_rfl
  let p : G.X.left ⟶ (U : Scheme.{u}) := IsOpenImmersion.lift U.ι (orbitMap y hy u).left hr
  have hp : p ≫ U.ι = (orbitMap y hy u).left := IsOpenImmersion.lift_fac _ _ _
  let π : G.X ⟶ Over.mk (U.ι ≫ Y.hom) := Over.homMk p (by
    change p ≫ U.ι ≫ Y.hom = _
    rw [← Category.assoc, hp, Over.w])
  have hπ : π ≫ openIncl U = orbitMap y hy u := Over.OverMorphism.ext hp
  refine ⟨U, π, hπ, ?_, ⟨fun z ↦ ?_⟩, fun T g g' ↦ ?_⟩
  · have h1 : IsPullback (𝟙 _) p (p ≫ U.ι) U.ι :=
      ⟨⟨by simp⟩, ⟨PullbackCone.IsLimit.mk _ (fun c ↦ c.fst) (fun c ↦ by simp)
        (fun c ↦ (cancel_mono U.ι).mp (by simpa using c.condition)) fun c k hk _ ↦ by simpa using hk⟩⟩
    have h2 : Smooth (p ≫ U.ι) := by
      rw [hp]
      exact hs
    exact MorphismProperty.of_isPullback (P := @Smooth) h1 h2
  · let z' : (U : Scheme.{u}) := z
    obtain ⟨x, hx⟩ : U.ι z' ∈ Set.range (orbitMap y hy u).left := z'.2
    refine ⟨x, U.ι.isOpenEmbedding.injective ?_⟩
    change U.ι (p x) = U.ι z'
    rw [← Scheme.Hom.comp_apply, hp, hx]
  · have hm : Mono (openIncl U) := (Over.forget S).mono_of_mono_map (inferInstanceAs (Mono U.ι))
    refine Iff.trans ?_ (comp_orbitMap_eq_iff y hy u g g')
    rw [← hπ, ← Category.assoc, ← Category.assoc]
    exact (cancel_mono (openIncl U)).symm

include hH in
/-- XI 5.5: let `φ` be a homomorphism over `T`, and `f : T ⟶ Y` the corresponding map. The image of `f` is contained in the image of `G` iff `φ` is
conjugate to `u` locally for the étale topology: every point of `T` is in the image of an étale morphism `V ⟶ T` over which `φ` is a conjugate of
`u`. -/
theorem mem_orbit_iff {T : Over S} (f : T ⟶ Y) : Set.range f.left ⊆ Set.range (orbitMap y hy u).left ↔
    ∀ t : T.left, ∃ (V : Over S) (k : V ⟶ T) (g : V ⟶ G.X), Etale k.left ∧ t ∈ Set.range k.left ∧
      (y.res f).res k = conjSections g (constSections u V) := by
  have hs := smooth_orbitMap y hy u hH
  constructor
  · intro h t
    let p : pullback f (orbitMap y hy u) ⟶ T := pullback.fst _ _
    have hsq := IsPullback.of_hasPullback f (orbitMap y hy u)
    have hsql : IsPullback (pullback.fst f (orbitMap y hy u)).left (pullback.snd f (orbitMap y hy u)).left f.left (orbitMap y hy u).left :=
      hsq.map (Over.forget S)
    have hps : Smooth p.left := MorphismProperty.of_isPullback (P := @Smooth) hsql.flip hs
    obtain ⟨x, hx⟩ := h ⟨t, rfl⟩
    obtain ⟨z, hz, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := f.left) (g := (orbitMap y hy u).left) t x hx.symm
    have ht : t ∈ Set.range p.left := by
      refine ⟨hsql.isoPullback.inv z, ?_⟩
      rw [← Scheme.Hom.comp_apply]
      have e : hsql.isoPullback.inv ≫ p.left = pullback.fst _ _ := hsql.isoPullback_inv_fst
      rw [e]
      exact hz
    obtain ⟨W, g, hg⟩ := exists_etaleNeighborhood_lift_of_smooth p.left t ht
    have := W.etale_toBase
    let V : Over S := Over.mk (W.toBase ≫ T.hom)
    let k : V ⟶ T := Over.homMk W.toBase rfl
    let l : V ⟶ pullback f (orbitMap y hy u) := Over.homMk g (by
      rw [← Over.w p, ← Category.assoc, hg]
      rfl)
    have hl : l ≫ p = k := Over.OverMorphism.ext hg
    refine ⟨V, k, l ≫ pullback.snd _ _, this, ⟨W.point, W.map_point⟩, ?_⟩
    rw [← res_comp, ← res_comp_orbitMap y hy, Category.assoc, ← pullback.condition, ← hl, Category.assoc]
  · rintro h _ ⟨t, rfl⟩
    obtain ⟨V, k, g, -, ⟨v, rfl⟩, hg⟩ := h t
    have e : k ≫ f = g ≫ orbitMap y hy u := (hy V _).unique (y₁ := k ≫ f) (y₂ := g ≫ orbitMap y hy u) (by rw [res_comp, hg]) (by
      rw [res_comp_orbitMap])
    refine ⟨g.left v, ?_⟩
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply]
    exact congrArg (fun q : V ⟶ Y ↦ q.left v) e.symm

/-- XI 5.3, second part, for a diagonalizable group `H` of finite type over a locally noetherian base, and a smooth affine group `G`: the quotient of
`G` by the centralizer of `u : H ⟶ G` is an open subscheme of the scheme of homomorphisms `H ⟶ G`. (SGA: `H` is any group of multiplicative type and
of finite type, over any base.) -/
theorem exists_centralizer_quotient_of_split {M : Type u} [CommGroup M] [Group.FG M] [IsLocallyNoetherian S] {H G : Grp (Over S)}
    (hH : IsSplitBy H M) [Smooth G.X.hom] [IsAffineHom G.X.hom] (u : H ⟶ G) : ∃ (Y : Over S) (y : HomSections H G Y)
      (_ : ∀ (T : Over S) (φ : HomSections H G T), ∃! f : T ⟶ Y, y.res f = φ) (U : Y.left.Opens) (π : G.X ⟶ Over.mk (U.ι ≫ Y.hom)),
      Smooth Y.hom ∧ IsSeparated Y.hom ∧ y.res (π ≫ openIncl U) = conjSections (𝟙 G.X) (constSections u G.X) ∧ Smooth π.left ∧ Surjective π.left ∧
      ∀ ⦃T : Over S⦄ (g g' : T ⟶ G.X), g ≫ π = g' ≫ π ↔ g⁻¹ * g' ∈ (centralizerFunctor u).obj (op T) := by
  obtain ⟨Y, y, hs, hsep, hy⟩ := exists_homScheme (G := G) hH
  obtain ⟨U, π, h1, h2, h3, h4⟩ := exists_centralizer_quotient y hy u (isMultiplicativeType_of_isDiagonalizable hH.isDiagonalizable)
  exact ⟨Y, y, hy, U, π, hs, hsep, by rw [h1, res_orbitMap], h2, h3, h4⟩

end SGA.SGA3.ExposeXI
