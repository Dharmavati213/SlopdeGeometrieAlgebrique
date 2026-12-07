/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.GroupScheme.LimitModel
import SGA.Foundations.Limits.PropertiesLimitFinite
import SGA.Foundations.Limits.SpreadingOutNoetherian
import SGA.SGA3.ExposeXI.HomSchemeBase

/-!
# SGA 3, Exposé XI, 4.2 for diagonalizable groups, over any base

* `existsUnique_pushSections`: if a scheme represents `Hom(H, G)`, its base changes represent `Hom` of the base changes.
* `exists_noetherian_model`: a smooth affine group scheme over `Spec A` comes from a smooth affine group scheme over a noetherian ring
  (VI_B 10.3 with the limits of EGA IV 8).
* `exists_homScheme_of_split`: 4.2 for a diagonalizable group `H` of finite type over any base: if `G` is smooth and affine, `Hom(H, G)` is
  represented by a smooth separated scheme.
* `exists_etale_lift_hom_of_split`: 5.8 b) for such an `H`, over any base.
-/

set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open MonObj SGA.SGA3.ExposeVIII SGA.SGA3.ExposeIX SGA.SGA3.ExposeX GroupScheme

namespace SGA.SGA3.ExposeXI

section BaseChange

variable {S S' : Scheme.{u}} (q : S' ⟶ S) {H G : Grp (Over S)} {Y : Over S} (y : HomSections H G Y)

/-- The projection of the base change of `Y`. -/
noncomputable abbrev counitMap (q : S' ⟶ S) (Y : Over S) : (Over.map q).obj ((Over.pullback q).obj Y) ⟶ Y :=
  Over.homMk (pullback.fst Y.hom q) pullback.condition

/-- If `Y` represents `Hom(H, G)`, its base change represents `Hom` of the base changes of `H` and `G`. -/
theorem existsUnique_pushSections (hy : ∀ (T : Over S) (φ : HomSections H G T), ∃! f : T ⟶ Y, y.res f = φ) (T : Over S')
    (φ : HomSections ((GroupScheme.baseChange q).obj H) ((GroupScheme.baseChange q).obj G) T) :
    ∃! f : T ⟶ (Over.pullback q).obj Y, (pushSections q (counitMap q Y) y).res f = φ := by
  obtain ⟨f₀, hf₀, huniq⟩ := hy ((Over.map q).obj T) (pullSections q φ)
  have hfac (f : T ⟶ (Over.pullback q).obj Y) : pullSections q ((pushSections q (counitMap q Y) y).res f) =
      y.res ((Over.map q).map f ≫ counitMap q Y) := by
    rw [← res_pullSections, pullSections_pushSections, ← res_comp]
  let f : T ⟶ (Over.pullback q).obj Y := Over.homMk (pullback.lift f₀.left T.hom (Over.w f₀)) (pullback.lift_snd _ _ _)
  have hf : (Over.map q).map f ≫ counitMap q Y = f₀ := Over.OverMorphism.ext (pullback.lift_fst _ _ _)
  refine ⟨f, pullSections_injective q ?_, fun g hg ↦ ?_⟩
  · rw [hfac, hf, hf₀]
  · have h1 : (Over.map q).map g ≫ counitMap q Y = f₀ := huniq _ (by
      dsimp only at hg ⊢
      rw [← hfac, hg])
    refine Over.OverMorphism.ext (pullback.hom_ext ?_ ?_)
    · have h2 : g.left ≫ pullback.fst Y.hom q = f₀.left := congrArg (·.left) h1
      exact h2.trans (pullback.lift_fst f₀.left T.hom (Over.w f₀)).symm
    · have h2 : g.left ≫ pullback.snd Y.hom q = T.hom := Over.w g
      exact h2.trans (pullback.lift_snd f₀.left T.hom (Over.w f₀)).symm

end BaseChange

section Model

/-- VI_B 10.3 with EGA IV 8.10.5 and 17.7.8: a smooth affine group scheme over `Spec A` is the base change of a smooth affine group scheme over
a noetherian scheme. -/
theorem exists_noetherian_model (A : CommRingCat.{u}) (G : Grp (Over (Spec A))) [Smooth G.X.hom] [IsAffineHom G.X.hom] :
    ∃ (S₀ : Scheme.{u}) (π : Spec A ⟶ S₀) (G₀ : Grp (Over S₀)), IsNoetherian S₀ ∧ IsAffine S₀ ∧ Smooth G₀.X.hom ∧ IsAffineHom G₀.X.hom ∧
      Nonempty (G ≅ (GroupScheme.baseChange π).obj G₀) := by
  let E := Algebra.FGSubalgebra.schemeDiagram ℤ A
  let c : Cone E := Algebra.FGSubalgebra.specCone ℤ A
  have hc : IsLimit c := Algebra.FGSubalgebra.isLimitSpecCone ℤ A
  obtain ⟨i, G', h1, h2, h3, ⟨e⟩⟩ := exists_grp_model (E := E) (c := c) hc G
  have he : IsPullback (e.hom.hom.hom.left ≫ pullback.fst G'.X.hom (c.π.app i)) G.X.hom G'.X.hom (c.π.app i) := by
    have hi : IsIso e.hom.hom.hom.left := inferInstanceAs (IsIso ((Over.forget _).mapIso ((Grp.forget _).mapIso e)).hom)
    refine IsPullback.of_iso (IsPullback.of_hasPullback G'.X.hom (c.π.app i)) (asIso e.hom.hom.hom.left).symm (Iso.refl _) (Iso.refl _)
      (Iso.refl _) ?_ ?_ ?_ ?_
    · simp
    · rw [Iso.refl_hom, Category.comp_id, Iso.symm_hom, Iso.eq_inv_comp]
      exact Over.w e.hom.hom.hom
    · simp
    · simp
  obtain ⟨k₁, g₁, hk₁⟩ := Scheme.limitDescends_smooth E c hc G'.X.hom _ G.X.hom he inferInstance
  obtain ⟨k₂, g₂, hk₂⟩ := Scheme.limitDescends_isAffineHom E c hc G'.X.hom _ G.X.hom he inferInstance
  obtain ⟨k, a₁, a₂, ha⟩ := IsCofiltered.cospan g₁ g₂
  let g : k ⟶ i := a₁ ≫ g₁
  have hg2 : g = a₂ ≫ g₂ := ha
  have hprop (P : MorphismProperty Scheme.{u}) [P.IsStableUnderBaseChange] {k' : (Algebra.FGSubalgebra ℤ A)ᵒᵖ} (b : k ⟶ k') (g' : k' ⟶ i)
      (hb : g = b ≫ g') (hP : P (pullback.snd G'.X.hom (E.map g'))) : P (pullback.snd G'.X.hom (E.map g)) := by
    have hsq : IsPullback (pullback.fst G'.X.hom (E.map g)) (pullback.snd G'.X.hom (E.map g)) G'.X.hom (E.map b ≫ E.map g') := by
      rw [← E.map_comp, ← hb]
      exact IsPullback.of_hasPullback _ _
    exact MorphismProperty.of_isPullback (IsPullback.of_right' hsq (IsPullback.of_hasPullback G'.X.hom (E.map g'))) hP
  refine ⟨E.obj k, c.π.app k, (GroupScheme.baseChange (E.map g)).obj G', inferInstance, inferInstance,
    hprop @Smooth a₁ g₁ rfl hk₁, hprop @IsAffineHom a₂ g₂ hg2 hk₂, ⟨e ≪≫ ?_⟩⟩
  exact eqToIso (by rw [c.w g]) ≪≫ GroupScheme.baseChangeComp (E.map g) (c.π.app k) G'

end Model

section Main

variable {M : Type u} [CommGroup M]

/-- 4.2 for a group isomorphic to `D(M)`, over an affine base. -/
lemma exists_homScheme_spec_of_split (A : CommRingCat.{u}) [Group.FG M] {H G : Grp (Over (Spec A))} (hH : IsSplitBy H M)
    [Smooth G.X.hom] [IsAffineHom G.X.hom] : ∃ (Y : Over (Spec A)) (y : HomSections H G Y), Smooth Y.hom ∧
      ∀ (T : Over (Spec A)) (φ : HomSections H G T), ∃! f : T ⟶ Y, y.res f = φ := by
  obtain ⟨S₀, π, G₀, h1, h2, h3, h4, ⟨eG⟩⟩ := exists_noetherian_model A G
  let H₀ : Grp (Over S₀) := Grp.mk (diagonalizableGroup S₀ M)
  obtain ⟨Y₀, y₀, hs, -, hy⟩ := exists_homScheme (G := G₀) (isSplitBy_diagonalizableGroup S₀ M)
  obtain ⟨eH⟩ := hH
  have eH' : H ≅ (GroupScheme.baseChange π).obj H₀ := eH ≪≫ (baseChangeDiagonalizableGroupIso π).symm
  exact ⟨(Over.pullback π).obj Y₀, _, inferInstanceAs (Smooth (pullback.snd Y₀.hom π)),
    existsUnique_transSections eH' eG _ (existsUnique_pushSections π y₀ hy)⟩

variable {S : Scheme.{u}} {H G : Grp (Over S)}

/-- XI 4.2 for a diagonalizable group `H` of finite type (`H` isomorphic to `D(M)`, with `M` finitely generated), over any base `S`: if `G` is a
smooth affine group over `S`, the functor `Hom(H, G)` is represented by a scheme which is smooth and separated over `S`. (SGA: `H` is any group
of multiplicative type and of finite type.) -/
theorem exists_homScheme_of_split [Group.FG M] (hH : IsSplitBy H M) [Smooth G.X.hom] [IsAffineHom G.X.hom] :
    ∃ (Y : Over S) (y : HomSections H G Y), Smooth Y.hom ∧ IsSeparated Y.hom ∧
      ∀ (T : Over S) (φ : HomSections H G T), ∃! f : T ⟶ Y, y.res f = φ := by
  have hmult : IsMultiplicativeType H := isMultiplicativeType_of_isDiagonalizable hH.isDiagonalizable
  let R (V : S.affineOpens) : CommRingCat.{u} := Γ(S, V.1)
  let q (V : S.affineOpens) : Spec (R V) ⟶ S := V.2.fromSpec
  have hSm (V : S.affineOpens) : Smooth ((GroupScheme.baseChange (q V)).obj G).X.hom := inferInstanceAs (Smooth (pullback.snd G.X.hom (q V)))
  have hAf (V : S.affineOpens) : IsAffineHom ((GroupScheme.baseChange (q V)).obj G).X.hom :=
    inferInstanceAs (IsAffineHom (pullback.snd G.X.hom (q V)))
  choose Y y hY hy using fun V : S.affineOpens ↦ exists_homScheme_spec_of_split (R V) (hH.baseChange (q V))
    (G := (GroupScheme.baseChange (q V)).obj G)
  have hsmall (T : (Over S)ᵒᵖ) : Small.{u} ((homFunctor H G).obj T) := small_homFunctor T
  have hchart (V : S.affineOpens) : IsOpenChart (F := homFunctor H G) (pullSections (q V) (y V)) := isOpenChart_pullSections (q V) (y V) (hy V)
  obtain ⟨Z, z, hz, hopen, hcov⟩ := exists_representing_of_charts (F := homFunctor H G) isSheaf_homFunctor
    (fun V : S.affineOpens ↦ (Over.map (q V)).obj (Y V)) (fun V ↦ pullSections (q V) (y V)) hchart fun T φ t ↦ by
      obtain ⟨_, ⟨V, hV, rfl⟩, htV, -⟩ := S.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (T.hom t)) isOpen_univ
      let V' : S.affineOpens := ⟨V, hV⟩
      have hr : Set.range (T.left.fromSpecResidueField t ≫ T.hom) ⊆ Set.range (q V') := by
        rw [show Set.range (q V') = V from V'.2.range_fromSpec]
        rintro _ ⟨w, rfl⟩
        rw [Scheme.Hom.comp_apply, T.left.fromSpecResidueField_apply]
        exact htV
      let W : Over (Spec (R V')) := Over.mk (IsOpenImmersion.lift (q V') (T.left.fromSpecResidueField t ≫ T.hom) hr)
      have hW : W.hom ≫ q V' = T.left.fromSpecResidueField t ≫ T.hom := IsOpenImmersion.lift_fac _ _ _
      let d : (Over.map (q V')).obj W ⟶ T := Over.homMk (T.left.fromSpecResidueField t) hW.symm
      let c : Over.mk (T.left.fromSpecResidueField t ≫ T.hom) ⟶ (Over.map (q V')).obj W := Over.homMk (𝟙 _) ((Category.id_comp _).trans hW)
      have hcd : c ≫ d = residuePoint t := Over.OverMorphism.ext (Category.id_comp _)
      obtain ⟨g, hg, -⟩ := hy V' W (pushSections (q V') d φ)
      refine ⟨V', c ≫ (Over.map (q V')).map g, ?_⟩
      change (pullSections (q V') (y V')).res (c ≫ (Over.map (q V')).map g) = HomSections.res (residuePoint t) φ
      rw [res_comp, res_pullSections, hg, pullSections_pushSections, ← res_comp, hcd]
  have hz' (T : Over S) (φ : HomSections H G T) : ∃! f : T ⟶ Z, HomSections.res f z = φ := by
    obtain ⟨f, hf⟩ := (hz T).2 φ
    exact ⟨f, hf, fun g hg ↦ (hz T).1 (hg.trans hf.symm)⟩
  -- `Z` is locally of finite presentation, since the charts are
  have hfp : LocallyOfFinitePresentation Z.hom := by
    choose j g x hx hg using hcov
    have hgo (p : Z.left) : IsOpenImmersion (g p).left := by
      obtain ⟨g', hg', h'⟩ := hopen (j p)
      have : g p = g' := (hz _).1 ((hg p).trans h'.symm)
      rw [this]
      exact hg'
    refine (IsZariskiLocalAtSource.iff_of_iSup_eq_top (P := @LocallyOfFinitePresentation) (fun p : Z.left ↦ (g p).left.opensRange)
      (top_unique fun p _ ↦ TopologicalSpace.Opens.mem_iSup.mpr ⟨p, x p, hx p⟩)).mpr fun p ↦ ?_
    have h1 : (g p).left.opensRange.ι ≫ Z.hom = (g p).left.isoOpensRange.inv ≫ ((Over.map (q (j p))).obj (Y (j p))).hom := by
      rw [← Over.w (g p), ← Category.assoc, Scheme.Hom.isoOpensRange_inv_comp]
    rw [h1]
    have := hY (j p)
    have h2 : LocallyOfFinitePresentation ((Over.map (q (j p))).obj (Y (j p))).hom :=
      inferInstanceAs (LocallyOfFinitePresentation ((Y (j p)).hom ≫ q (j p)))
    infer_instance
  have : IsSeparated G.X.hom := inferInstance
  exact ⟨Z, z, smooth_of_universal hmult z hz', isSeparated_of_universal hmult z hz', hz'⟩

/-- XI 5.8 b) for a diagonalizable group `H` of finite type, over any base `S`: a homomorphism from `H` to a smooth affine group `G` over the
residue field of a point `s` extends to an étale neighbourhood `U` of `s`. Here `c` is a point of `U` over `s` with the same residue field, and
the homomorphism `φ` over `U` has the given value at `c`. (SGA: `H` is any group of multiplicative type and of finite type.) -/
theorem exists_etale_lift_hom_of_split [Group.FG M] (hH : IsSplitBy H M) [Smooth G.X.hom] [IsAffineHom G.X.hom] (s : S)
    (φ₀ : HomSections H G (Over.mk (S.fromSpecResidueField s))) : ∃ (U : Scheme.{u}) (f : U ⟶ S) (c : Over.mk (S.fromSpecResidueField s) ⟶ Over.mk f)
      (φ : HomSections H G (Over.mk f)), Etale f ∧ φ.res c = φ₀ := by
  obtain ⟨Y, y, hs, hsep, hy⟩ := exists_homScheme_of_split (G := G) hH
  obtain ⟨x, hx, -⟩ := hy _ φ₀
  obtain ⟨U, i, c, het, hc⟩ := exists_etale_of_rational_point Y.hom s x.left (Over.w x)
  let i' : Over.mk (i ≫ Y.hom) ⟶ Y := Over.homMk i rfl
  let c' : Over.mk (S.fromSpecResidueField s) ⟶ Over.mk (i ≫ Y.hom) := Over.homMk c (by
    change c ≫ i ≫ Y.hom = S.fromSpecResidueField s
    rw [← Category.assoc, hc]
    exact Over.w x)
  have hci : c' ≫ i' = x := Over.OverMorphism.ext hc
  exact ⟨U, i ≫ Y.hom, c', y.res i', het, by rw [← res_comp, hci, hx]⟩

end Main

end SGA.SGA3.ExposeXI
