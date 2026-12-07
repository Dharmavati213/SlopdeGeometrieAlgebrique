/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeXI.CentralizerQuotient
import SGA.SGA3.ExposeXI.HomSchemeGeneral

/-!
# SGA 3, Exposé XI, 5.1, 5.3 and 5.5 for all groups of multiplicative type

Let `H` be a group of multiplicative type and of finite type over a scheme `S`, and `G` a smooth affine group. Let `Y` be the scheme which represents
`Hom(H, G)` (4.2).

* `smooth_conjPairMap`: 5.1. The map `G × Y ⟶ Y × Y`, `(g, u) ↦ (int(g) ∘ u, u)` is smooth.
* `exists_centralizer_quotient_of_isMultiplicativeType`: 5.3, second part. The quotient of `G` by the centralizer of `u : H ⟶ G` is an open subscheme
  of `Y`.
* `exists_conjugates_representable`: 5.5. This open subscheme represents the homomorphisms which are conjugate to `u` locally for the étale topology.
-/

set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open MonObj SGA.SGA3.ExposeVIII SGA.SGA3.ExposeIX SGA.SGA3.ExposeX GroupScheme

namespace SGA.SGA3.ExposeXI

variable {S : Scheme.{u}} {H G : Grp (Over S)}

section Conj

variable {Y : Over S} (y : HomSections H G Y) (hy : ∀ (T : Over S) (φ : HomSections H G T), ∃! f : T ⟶ Y, y.res f = φ)

/-- The map `G × Y ⟶ Y × Y` with values `(g, u) ↦ (int(g) ∘ u, u)`. -/
noncomputable def conjPairMap : G.X ⊗ Y ⟶ Y ⊗ Y :=
  lift (hy (G.X ⊗ Y) (conjSections (fst G.X Y) (y.res (snd G.X Y)))).choose (snd G.X Y)

lemma res_comp_conjPairMap {T : Over S} (a : T ⟶ G.X ⊗ Y) :
    y.res (a ≫ conjPairMap y hy ≫ fst Y Y) = conjSections (a ≫ fst G.X Y) (y.res (a ≫ snd G.X Y)) := by
  rw [conjPairMap, lift_fst, res_comp, (hy (G.X ⊗ Y) (conjSections (fst G.X Y) (y.res (snd G.X Y)))).choose_spec.1, res_conjSections, ← res_comp]

/-- XI 5.1: the map `G × Y ⟶ Y × Y` with values `(g, u) ↦ (int(g) ∘ u, u)` is smooth, if `Y` represents `Hom(H, G)`. -/
theorem smooth_conjPairMap (hH : IsMultiplicativeType H) [Smooth G.X.hom] [LocallyOfFinitePresentation Y.hom] : Smooth (conjPairMap y hy).left := by
  have h1 : LocallyOfFinitePresentation (Y ⊗ Y).hom := inferInstanceAs (LocallyOfFinitePresentation (pullback.fst Y.hom Y.hom ≫ Y.hom))
  have h2 : LocallyOfFinitePresentation (G.X ⊗ Y).hom := inferInstanceAs (LocallyOfFinitePresentation (pullback.fst G.X.hom Y.hom ≫ G.X.hom))
  have hfp : LocallyOfFinitePresentation (conjPairMap y hy).left := by
    have : LocallyOfFinitePresentation ((conjPairMap y hy).left ≫ (Y ⊗ Y).hom) := by
      rw [Over.w]
      infer_instance
    exact LocallyOfFinitePresentation.of_comp _ (Y ⊗ Y).hom
  refine (smooth_iff_isFormallySmooth (conjPairMap y hy).left).mpr fun A _ J hJ t x₀ ↦ ?_
  let t' : Spec (.of A) ⟶ S := t ≫ (Y ⊗ Y).hom
  let a : Over.mk t' ⟶ Y ⊗ Y := Over.homMk t rfl
  let x₁ : nilOver t J ⟶ Over.mk (conjPairMap y hy).left := x₀
  have hx₁ : x₁.left ≫ (conjPairMap y hy).left = Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J)) ≫ t := Over.w x₁
  let b₀ : nilOver t' J ⟶ G.X ⊗ Y := Over.homMk x₁.left (by
    change x₁.left ≫ (G.X ⊗ Y).hom = Spec.map _ ≫ t ≫ (Y ⊗ Y).hom
    rw [← Over.w (conjPairMap y hy), ← Category.assoc, hx₁, Category.assoc])
  have hb₀ : b₀ ≫ conjPairMap y hy = nilIncl t' J ≫ a := Over.OverMorphism.ext hx₁
  have hb₁ : b₀ ≫ snd G.X Y = nilIncl t' J ≫ a ≫ snd Y Y := by
    rw [← Category.assoc, ← hb₀, Category.assoc, conjPairMap, lift_snd]
  have hb₂ : b₀ ≫ conjPairMap y hy ≫ fst Y Y = nilIncl t' J ≫ a ≫ fst Y Y := by
    rw [← Category.assoc, hb₀, Category.assoc]
  obtain ⟨g, hg, hgψ⟩ := exists_conjSections_lift t' hH hJ (y.res (a ≫ snd Y Y)) (y.res (a ≫ fst Y Y)) (b₀ ≫ fst G.X Y) (by
    rw [← res_comp, ← res_comp, ← hb₂, ← hb₁, res_comp_conjPairMap])
  let b : Over.mk t' ⟶ G.X ⊗ Y := lift g (a ≫ snd Y Y)
  have hba : b ≫ conjPairMap y hy = a := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · refine (hy _ _).unique (y₁ := (b ≫ conjPairMap y hy) ≫ fst Y Y) (y₂ := a ≫ fst Y Y) ?_ rfl
      rw [Category.assoc, res_comp_conjPairMap, lift_fst, lift_snd, hgψ]
    · rw [Category.assoc, conjPairMap, lift_snd, lift_snd]
  have hbb : nilIncl t' J ≫ b = b₀ := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, lift_fst, hg]
    · rw [Category.assoc, lift_snd, hb₁]
  let b' : Over.mk t ⟶ Over.mk (conjPairMap y hy).left := Over.homMk b.left (congrArg CommaMorphism.left hba)
  refine ⟨b', ?_⟩
  change nilIncl t J ≫ b' = x₁
  have e := congrArg CommaMorphism.left hbb
  exact Over.OverMorphism.ext e

end Conj

variable (hH : IsMultiplicativeType H) [LocallyOfFiniteType H.X.hom] [Smooth G.X.hom] [IsAffineHom G.X.hom]

include hH in
/-- XI 5.3, second part: let `H` be a group of multiplicative type and of finite type over `S`, `G` a smooth affine group, and `u : H ⟶ G` a
homomorphism. The quotient of `G` by the centralizer of `u` is an open subscheme of the scheme of homomorphisms `H ⟶ G`. -/
theorem exists_centralizer_quotient_of_isMultiplicativeType (u : H ⟶ G) : ∃ (Y : Over S) (y : HomSections H G Y)
      (_ : ∀ (T : Over S) (φ : HomSections H G T), ∃! f : T ⟶ Y, y.res f = φ) (U : Y.left.Opens) (π : G.X ⟶ Over.mk (U.ι ≫ Y.hom)),
      Smooth Y.hom ∧ IsSeparated Y.hom ∧ y.res (π ≫ openIncl U) = conjSections (𝟙 G.X) (constSections u G.X) ∧ Smooth π.left ∧ Surjective π.left ∧
      ∀ ⦃T : Over S⦄ (g g' : T ⟶ G.X), g ≫ π = g' ≫ π ↔ g⁻¹ * g' ∈ (centralizerFunctor u).obj (op T) := by
  obtain ⟨Y, y, hs, hsep, hy⟩ := exists_homScheme_of_isMultiplicativeType (G := G) hH
  obtain ⟨U, π, h1, h2, h3, h4⟩ := exists_centralizer_quotient y hy u hH
  exact ⟨Y, y, hy, U, π, hs, hsep, by rw [h1, res_orbitMap], h2, h3, h4⟩

include hH in
/-- XI 5.5: let `u : H ⟶ G` be a homomorphism, with `H` and `G` as in 4.2. There is a smooth separated scheme `U` with the following property. A
homomorphism over `T` is conjugate to `u` locally for the étale topology (every point of `T` is in the image of an étale morphism `V ⟶ T` over which
the homomorphism is a conjugate of `u`) iff it comes from a map `T ⟶ U`, and this map is then unique. (`U` is the open subscheme of 5.3.) -/
theorem exists_conjugates_representable (u : H ⟶ G) : ∃ (U : Over S) (w : HomSections H G U), Smooth U.hom ∧ IsSeparated U.hom ∧
    ∀ (T : Over S) (φ : HomSections H G T), (∃! f : T ⟶ U, w.res f = φ) ↔
      ∀ t : T.left, ∃ (V : Over S) (k : V ⟶ T) (g : V ⟶ G.X), Etale k.left ∧ t ∈ Set.range k.left ∧
        φ.res k = conjSections g (constSections u V) := by
  obtain ⟨Y, y, hs, hsep, hy⟩ := exists_homScheme_of_isMultiplicativeType (G := G) hH
  have hsm := smooth_orbitMap y hy u hH
  let W : Y.left.Opens := ⟨Set.range (orbitMap y hy u).left, (orbitMap y hy u).left.isOpenMap.isOpen_range⟩
  have hm : Mono (openIncl W) := (Over.forget S).mono_of_mono_map (inferInstanceAs (Mono W.ι))
  refine ⟨Over.mk (W.ι ≫ Y.hom), y.res (openIncl W), inferInstanceAs (Smooth (W.ι ≫ Y.hom)), inferInstanceAs (IsSeparated (W.ι ≫ Y.hom)),
    fun T φ ↦ ?_⟩
  obtain ⟨f, hf, hf'⟩ := hy T φ
  have hf : y.res f = φ := hf
  rw [← hf, ← mem_orbit_iff y hy u hH f]
  constructor
  · rintro ⟨g, hg, -⟩
    have hg : (y.res (openIncl W)).res g = y.res f := hg
    have hgf : g ≫ openIncl W = f := hf' _ (by
      dsimp only
      rw [res_comp, hg, hf])
    rintro _ ⟨t, rfl⟩
    rw [← hgf]
    exact (g.left t).2
  · intro h
    have hr : Set.range f.left ⊆ Set.range W.ι := by
      rw [Scheme.Opens.range_ι]
      exact h
    let g : T ⟶ Over.mk (W.ι ≫ Y.hom) := Over.homMk (IsOpenImmersion.lift W.ι f.left hr) (by
      change IsOpenImmersion.lift W.ι f.left hr ≫ W.ι ≫ Y.hom = T.hom
      rw [IsOpenImmersion.lift_fac_assoc, Over.w])
    have hg : g ≫ openIncl W = f := Over.OverMorphism.ext (IsOpenImmersion.lift_fac _ _ _)
    refine ⟨g, by dsimp only; rw [← res_comp, hg], fun g' hg' ↦ ?_⟩
    have hg' : (y.res (openIncl W)).res g' = y.res f := hg'
    rw [← cancel_mono (openIncl W), hg]
    exact hf' _ (by
      dsimp only
      rw [res_comp, hg', hf])

end SGA.SGA3.ExposeXI
