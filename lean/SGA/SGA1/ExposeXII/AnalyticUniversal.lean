/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Analytic.Representing
import SGA.SGA1.ExposeXII.AnalyticGluingPoints
import SGA.SGA1.ExposeXII.GAGACartanSerre

/-!
# SGA 1, Exposé XII, 1.1 and 1.2: the analytic space of any scheme

Let `X` be a scheme locally of finite type over `ℂ`. SGA defines `X^an` as the analytic space that
represents the functor `T ↦ Hom_ℂ(T, X)` on analytic spaces. `AnalyticGluing.lean` has `X^an` for
separated `X`, and the universal property only for affine `X` and local models `T`. This file proves
XII.1.1 and 1.2 as SGA states them.

* `representsAnalytic_affineToSpec`: `Spec(A)^an` represents `Hom(-, Spec A)`.
* `representsAnalytic_chartToScheme`: the same for an affine open of `X`.
* `representsAnalytic_toScheme`: `AnalyticGluing.analyticSpace X` represents `Hom(-, X)`, `X`
  separated.
* `exists_representsAnalytic`: XII.1.1 for every `X`. `AnalyticOf.space X` is the space and
  `AnalyticOf.toScheme X` the morphism `φ : X^an → X`.
* `isComparison_toScheme`, `injective_toScheme_base`, `range_toScheme_base`,
  `bijective_completionHom_toScheme`, `pointsHomeomorph`: the second part of XII.1.1.
* `AnalyticOf.map`: XII.1.2, `f^an`. `AnalyticOf.existsUnique_lift_pullback`: `X ↦ X^an` commutes
  with fibre products.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AnalyticGeometry TopologicalSpace

namespace AnalyticGeometry

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]

/-- The factorizations can be checked on local models: for `a : Z ⟶ X` with `Z` analytic, if every
morphism from a local model factors through `a` in one way, so does every morphism from an analytic
space. -/
theorem representsAnalytic_top_of_localModel {X Z : LocallyRingedSpace.{0}} {s : X ⟶ specField 𝕜}
    {a : Z ⟶ X} (ha : IsAnalyticSpaceOver 𝕜 Z (a ≫ s))
    (H : ∀ (n : ℕ) (D : LocalModelData 𝕜 (Fin n → 𝕜)) (g : D.toLocallyRingedSpace ⟶ X),
      g ≫ s = D.toSpecField → ∃! f : D.toLocallyRingedSpace ⟶ Z, f ≫ a = g) :
    RepresentsAnalytic s ⊤ a where
  isAnalyticSpaceOver := ha
  base_mem _ := trivial
  existsUnique {T} g hT _ := by
    have huniq {W : LocallyRingedSpace.{0}} (f f' : W ⟶ Z) {k : W ⟶ X}
        (hW : IsAnalyticSpaceOver 𝕜 W (k ≫ s)) (hf : f ≫ a = k) (hf' : f' ≫ a = k) : f = f' := by
      choose n D ι hι hx hs using fun x : W ↦ hW.exists_isOpenImmersion x
      refine LocallyRingedSpace.GlueData.hom_ext_of_openCover ι hι (fun x ↦ ⟨x, hx x⟩) _ _
        fun x ↦ ?_
      refine (H _ _ (ι x ≫ k) ((Category.assoc _ _ _).trans (hs x))).unique ?_ ?_
      · exact (Category.assoc _ _ _).trans (congrArg _ hf)
      · exact (Category.assoc _ _ _).trans (congrArg _ hf')
    choose n D ι hι hx hs using fun x : T ↦ hT.exists_isOpenImmersion x
    choose k hk _ using fun x : T ↦ H _ _ (ι x ≫ g) ((Category.assoc _ _ _).trans (hs x))
    have hcov : ∀ y : T, ∃ x z, (ι x).base z = y := fun x ↦ ⟨x, hx x⟩
    obtain ⟨f, hf, -⟩ := LocallyRingedSpace.GlueData.existsUnique_hom_of_openCover ι hcov k
      fun x y ↦ by
      refine huniq _ _ (k := (pullback.fst (ι x) (ι y) ≫ ι x) ≫ g) ?_ ?_ ?_
      · rw [Category.assoc]
        exact hT.of_isOpenImmersion _
      · rw [Category.assoc, hk, Category.assoc]
      · rw [Category.assoc, hk, pullback.condition, Category.assoc]
    have hfa : f ≫ a = g := LocallyRingedSpace.GlueData.hom_ext_of_openCover ι hι hcov _ _
        fun x ↦ by
      rw [← Category.assoc, hf, hk]
    exact ⟨f, hfa, fun f' hf' ↦ huniq _ _ hT hf' hfa⟩

end AnalyticGeometry

namespace SGA.SGA1.ExposeXII

namespace AffineAnalytification

/-- Every morphism to `Spec A` is defined by a homomorphism from `A` to the global sections. -/
lemma exists_eq_toΓSpec_comp {T : LocallyRingedSpace.{0}} {A : Type} [CommRing A]
    (g : T ⟶ Spec.locallyRingedSpaceObj (CommRingCat.of A)) :
    ∃ ψ : CommRingCat.of A ⟶ LocallyRingedSpace.Γ.obj (Opposite.op T),
      g = T.toΓSpec ≫ Spec.locallyRingedSpaceMap ψ := by
  obtain ⟨φ, hφ⟩ := (ΓSpec.locallyRingedSpaceAdjunction.homEquiv T
    (Opposite.op (CommRingCat.of A))).surjective g
  exact ⟨φ.unop, hφ.symm⟩

variable (𝕜 : Type) [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] (A : Type) [CommRing A]
  [Algebra 𝕜 A] [Algebra.FinitePresentation 𝕜 A]

/-- XII.1.1 for affine `X = Spec A`, `A` finitely presented over `𝕜`: `Spec(A)^an` represents the
functor `T ↦ Hom_𝕜(T, Spec A)` on analytic spaces. -/
theorem representsAnalytic_affineToSpec :
    RepresentsAnalytic (Spec.locallyRingedSpaceMap (CommRingCat.ofHom (algebraMap 𝕜 A))) ⊤
      (affineToSpec 𝕜 A) := by
  refine representsAnalytic_top_of_localModel ?_ fun n D g hg ↦ ?_
  · rw [affineToSpec_comp_algebraMap]
    exact isAnalyticSpaceOver_of_forall_exists_isOpenImmersion fun x ↦
      ⟨_, polynomialModel (presentationPolys 𝕜 A), 𝟙 _, inferInstance, ⟨x, rfl⟩, Category.id_comp _⟩
  · obtain ⟨ψ, rfl⟩ := exists_eq_toΓSpec_comp g
    have hψ : CommRingCat.ofHom (algebraMap 𝕜 A) ≫ ψ = D.constHom := by
      have e : D.toLocallyRingedSpace.toΓSpec ≫ Spec.locallyRingedSpaceMap
          (CommRingCat.ofHom (algebraMap 𝕜 A) ≫ ψ) = D.toSpecField :=
        ((congrArg (D.toLocallyRingedSpace.toΓSpec ≫ ·)
          (Spec.locallyRingedSpaceMap_comp _ _)).trans (Category.assoc _ _ _).symm).trans hg
      exact AnalyticGeometry.LocalModelData.toΓSpec_comp_injective e
    let φ : A →+* D.presheaf.obj (Opposite.op ⊤) := ψ.hom
    have hφ : φ.comp (algebraMap 𝕜 A) = D.constSectionHom ⊤ := congrArg CommRingCat.Hom.hom hψ
    obtain ⟨f, ⟨-, hf⟩, huniq⟩ := existsUnique_comp_affineToSpec 𝕜 A D φ hφ
    refine ⟨f, hf, fun f' hf' ↦ huniq f' ⟨?_, hf'⟩⟩
    rw [LocalModelData.isKLinear_iff_comp_toSpecField, ← affineToSpec_comp_algebraMap, ← hg, ← hf']
    exact (Category.assoc _ _ _).symm

end AffineAnalytification

namespace AnalyticGluing

open AffineAnalytification SchemePoints

attribute [local instance] sectionsAlgebra finitePresentation_sections

variable {X : Scheme.{0}} [X.Over (Spec (.of ℂ))] [LocallyOfFiniteType (X ↘ Spec (.of ℂ))]

variable (X) in
/-- The structure morphism of `X`, as a morphism of locally ringed spaces. -/
abbrev overLRS : X.toLocallyRingedSpace ⟶ specField ℂ := (X ↘ Spec (.of ℂ)).toLRSHom

/-- XII.1.1 for an affine open `U` of `X`: `U^an` represents the functor of the morphisms `T ⟶ X`
with values in `U`. -/
theorem representsAnalytic_chartToScheme (U : X.affineOpens) :
    RepresentsAnalytic (overLRS X) U.1 (chartToScheme U) := by
  have h := representsAnalytic_affineToSpec ℂ Γ(X, U)
  have hs : fromSpecLRS U ≫ overLRS X =
      Spec.locallyRingedSpaceMap (CommRingCat.ofHom (algebraMap ℂ Γ(X, U))) :=
    congrArg Scheme.Hom.toLRSHom (fromSpec_over (K := ℂ) (isAffineOpen U))
  refine ⟨?_, chartToScheme_base_mem U, fun {T} g hT hg ↦ ?_⟩
  · rw [chartToScheme, Category.assoc, hs]
    exact h.isAnalyticSpaceOver
  · have hr : Set.range g.base ⊆ Set.range (fromSpecLRS U).base := by
      rintro _ ⟨x, rfl⟩
      have := (isAffineOpen U).range_fromSpec
      exact this.ge (hg x)
    let g' := LocallyRingedSpace.IsOpenImmersion.lift (fromSpecLRS U) g hr
    have hg' : g' ≫ fromSpecLRS U = g := LocallyRingedSpace.IsOpenImmersion.lift_fac _ _ hr
    obtain ⟨f, hf, huniq⟩ := h.existsUnique g' (by rwa [← hs, ← Category.assoc, hg'])
      fun _ ↦ trivial
    refine ⟨f, ?_, fun f' hf' ↦ huniq f' ?_⟩
    · dsimp only
      rw [chartToScheme, ← Category.assoc, hf, hg']
    · dsimp only at hf' ⊢
      rw [← cancel_mono (fromSpecLRS U), hg', ← hf', chartToScheme, Category.assoc]

/-- The affine opens cover `X`. -/
lemma iSup_affineOpens_eq (X : Scheme.{0}) : ⨆ U : X.affineOpens, (U : X.Opens) = ⊤ :=
  iSup_affineOpens_eq_top X

variable (X) in
/-- XII.1.1, existence: every scheme `X` locally of finite type over `ℂ` has an analytic space, that
is, an analytic space `Z` with `a : Z ⟶ X` such that every `ℂ`-morphism from an analytic space to
`X` factors through `a` in exactly one way. -/
theorem exists_representsAnalytic :
    ∃ (Z : LocallyRingedSpace.{0}) (a : Z ⟶ X.toLocallyRingedSpace),
      RepresentsAnalytic (overLRS X) ⊤ a := by
  have h := exists_representsAnalytic_iSup (s := overLRS X) (O := fun U : X.affineOpens ↦ U.1)
    fun U ↦ ⟨_, _, representsAnalytic_chartToScheme U⟩
  rwa [iSup_affineOpens_eq] at h

section Properties

open LocallyRingedSpaceComparison

variable {Z : LocallyRingedSpace.{0}} {a : Z ⟶ X.toLocallyRingedSpace}
  (h : RepresentsAnalytic (overLRS X) ⊤ a)

/-- The open immersion of `U^an` into the analytic space of `X`. -/
def chartOf (U : X.affineOpens) : chart X U ⟶ Z :=
  h.lift (chartToScheme U) (representsAnalytic_chartToScheme U).isAnalyticSpaceOver fun _ ↦ trivial

@[reassoc]
lemma chartOf_comp (U : X.affineOpens) : chartOf h U ≫ a = chartToScheme U :=
  h.lift_comp _ _ _

/-- `U^an` is the part over `U` of the analytic space of `X`. -/
def chartIso (U : X.affineOpens) :
    chart X U ≅ Z.restrict (RepresentsAnalytic.preimage a U.1).isOpenEmbedding :=
  (representsAnalytic_chartToScheme U).iso (h.restrict (le_top : U.1 ≤ ⊤))

lemma chartOf_eq (U : X.affineOpens) :
    chartOf h U = (chartIso h U).hom ≫ RepresentsAnalytic.preimageι a U.1 :=
  h.hom_ext (representsAnalytic_chartToScheme U).isAnalyticSpaceOver (chartOf_comp h U)
    ((Category.assoc _ _ _).trans (RepresentsAnalytic.iso_hom_comp _ _))

instance (U : X.affineOpens) : LocallyRingedSpace.IsOpenImmersion (chartOf h U) := by
  rw [chartOf_eq]
  infer_instance

/-- The image of `U^an` is the part over `U`. -/
lemma mem_range_chartOf (U : X.affineOpens) (z : Z) :
    z ∈ Set.range (chartOf h U).base ↔ a.base z ∈ U.1 := by
  rw [RepresentsAnalytic.base_mem_iff_mem_range_preimageι, chartOf_eq]
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨(chartIso h U).hom.base y, rfl⟩
  · rintro ⟨y, rfl⟩
    refine ⟨(chartIso h U).inv.base y, ?_⟩
    have e : (chartIso h U).inv ≫ (chartIso h U).hom ≫ RepresentsAnalytic.preimageι a U.1 =
        RepresentsAnalytic.preimageι a U.1 := by rw [Iso.inv_hom_id_assoc]
    exact congrArg (fun m : _ ⟶ Z ↦ m.base y) e

lemma chartOf_jointly_surjective (z : Z) :
    ∃ (U : X.affineOpens) (y : chart X U), (chartOf h U).base y = z := by
  obtain ⟨U, hU⟩ := Opens.mem_iSup.mp ((iSup_affineOpens_eq X).ge (Set.mem_univ (a.base z)))
  exact ⟨U, (mem_range_chartOf h U z).mpr hU⟩

include h in
/-- XII.1.1, the local rings: `a` is a comparison morphism. -/
theorem isComparison_of_representsAnalytic : IsComparison a :=
  IsComparison.of_cover (chartOf h) (chartOf_jointly_surjective h) fun U ↦ by
    rw [chartOf_comp]
    exact isComparison_chartToScheme U

include h in
/-- XII.1.1: `φ` is injective on points. -/
theorem injective_base_of_representsAnalytic : Function.Injective a.base := by
  intro x y hxy
  obtain ⟨U, x, rfl⟩ := chartOf_jointly_surjective h x
  obtain ⟨y, rfl⟩ : y ∈ Set.range (chartOf h U).base := by
    rw [mem_range_chartOf, ← hxy, ← mem_range_chartOf h]
    exact ⟨x, rfl⟩
  rw [← comp_base_apply', ← comp_base_apply', chartOf_comp] at hxy
  rw [injective_chartToScheme_base U hxy]

include h in
/-- XII.1.1: the image of `φ` is the set of closed points. -/
theorem range_base_of_representsAnalytic : Set.range a.base = closedPoints X := by
  refine le_antisymm ?_ fun x hx ↦ ?_
  · rintro _ ⟨z, rfl⟩
    obtain ⟨U, y, rfl⟩ := chartOf_jointly_surjective h z
    rw [← comp_base_apply', chartOf_comp]
    exact range_chartToScheme_base_subset U ⟨y, rfl⟩
  · obtain ⟨U, hU⟩ := Opens.mem_iSup.mp ((iSup_affineOpens_eq X).ge (Set.mem_univ x))
    obtain ⟨y, hy⟩ := closedPoints_inter_subset_range_chartToScheme_base U ⟨hx, hU⟩
    refine ⟨(chartOf h U).base y, ?_⟩
    rw [← comp_base_apply', chartOf_comp, hy]

/-- A morphism that looks like `U^an ⟶ U` over every affine open `U` represents `Hom(-, X)`. -/
theorem representsAnalytic_of_charts {Z : LocallyRingedSpace.{0}} (a : Z ⟶ X.toLocallyRingedSpace)
    (j : ∀ U : X.affineOpens, chart X U ⟶ Z) [∀ U, LocallyRingedSpace.IsOpenImmersion (j U)]
    (hj : ∀ U, j U ≫ a = chartToScheme U)
    (hr : ∀ (U : X.affineOpens) (z : Z), a.base z ∈ U.1 → z ∈ Set.range (j U).base) :
    RepresentsAnalytic (overLRS X) ⊤ a := by
  refine RepresentsAnalytic.of_iSup (iSup_affineOpens_eq X) (fun _ ↦ trivial) fun U ↦ ?_
  have hmem (z : Z) : a.base z ∈ U.1 ↔ z ∈ Set.range (j U).base := by
    refine ⟨hr U z, ?_⟩
    rintro ⟨y, rfl⟩
    rw [← comp_base_apply', hj]
    exact chartToScheme_base_mem U y
  have hrange : Set.range (RepresentsAnalytic.preimageι a U.1).base = Set.range (j U).base :=
    Set.ext fun z ↦
      (RepresentsAnalytic.base_mem_iff_mem_range_preimageι a U.1 z).symm.trans (hmem z)
  let e := LocallyRingedSpace.IsOpenImmersion.lift (j U) (RepresentsAnalytic.preimageι a U.1)
    hrange.le
  let e' := LocallyRingedSpace.IsOpenImmersion.lift (RepresentsAnalytic.preimageι a U.1) (j U)
    hrange.ge
  have he : e ≫ j U = RepresentsAnalytic.preimageι a U.1 :=
    LocallyRingedSpace.IsOpenImmersion.lift_fac _ _ hrange.le
  have he' : e' ≫ RepresentsAnalytic.preimageι a U.1 = j U :=
    LocallyRingedSpace.IsOpenImmersion.lift_fac _ _ hrange.ge
  have hee' : e' ≫ e = 𝟙 _ := by
    rw [← cancel_mono (j U), Category.assoc, he, he', Category.id_comp]
  have hopen : LocallyRingedSpace.IsOpenImmersion e :=
    LocallyRingedSpace.IsOpenImmersion.isOpenImmersion_lift _ _ _
  have hea : RepresentsAnalytic.preimageι a U.1 ≫ a = e ≫ chartToScheme U := by
    rw [← he, Category.assoc, hj]
  rw [hea]
  exact (representsAnalytic_chartToScheme U).of_isOpenImmersion e le_rfl fun z ↦
    iff_of_true (chartToScheme_base_mem U z)
      ⟨e'.base z, congrArg (fun m : chart X U ⟶ chart X U ↦ m.base z) hee'⟩

end Properties

/-- XII.1.1 for separated `X`: the glued space `AnalyticGluing.analyticSpace X` represents the
functor `T ↦ Hom_ℂ(T, X)` on analytic spaces. -/
theorem representsAnalytic_toScheme [IsSeparated (X ↘ Spec (.of ℂ))] :
    RepresentsAnalytic (overLRS X) ⊤ (toScheme X) := by
  refine representsAnalytic_of_charts (toScheme X) ι ι_toScheme fun U z hz ↦ ?_
  have hz' : (toScheme X).base z ∈ closedPoints X := by
    rw [← range_toScheme_base (X := X)]
    exact ⟨z, rfl⟩
  obtain ⟨y, hy⟩ := closedPoints_inter_subset_range_chartToScheme_base U ⟨hz', hz⟩
  refine ⟨y, injective_toScheme_base ?_⟩
  rw [← comp_base_apply', ι_toScheme, hy]

end AnalyticGluing

/-! ### The analytic space of any scheme -/

namespace AnalyticOf

open AnalyticGluing AffineAnalytification SchemePoints LocallyRingedSpaceComparison

attribute [local instance] sectionsAlgebra finitePresentation_sections

section Space

variable (X : Scheme.{0}) [X.Over (Spec (.of ℂ))] [LocallyOfFiniteType (X ↘ Spec (.of ℂ))]

/-- XII.1.1: the analytic space `X^an` of a scheme `X` locally of finite type over `ℂ`. -/
def space : LocallyRingedSpace.{0} := (exists_representsAnalytic X).choose

/-- XII.1.1: the canonical morphism `φ : X^an ⟶ X`. -/
def toScheme : space X ⟶ X.toLocallyRingedSpace := (exists_representsAnalytic X).choose_spec.choose

/-- XII.1.1: `X^an` represents the functor `T ↦ Hom_ℂ(T, X)` on analytic spaces. -/
theorem representsAnalytic_toScheme : RepresentsAnalytic (overLRS X) ⊤ (toScheme X) :=
  (exists_representsAnalytic X).choose_spec.choose_spec

/-- The `ℂ`-structure of `X^an`. -/
abbrev structureMorphism : space X ⟶ specField ℂ := toScheme X ≫ overLRS X

/-- `X^an` is an analytic space. -/
theorem isAnalyticSpaceOver_space : IsAnalyticSpaceOver ℂ (space X) (structureMorphism X) :=
  (representsAnalytic_toScheme X).isAnalyticSpaceOver

/-- XII.1.1, the universal property in SGA's words: for every analytic space `T` over `ℂ` and every
`ℂ`-morphism `g : T ⟶ X` there is exactly one `ℂ`-morphism `f : T ⟶ X^an` with `φ ∘ f = g`. -/
theorem existsUnique_comp_toScheme {T : LocallyRingedSpace.{0}} (t : T ⟶ specField ℂ)
    (hT : IsAnalyticSpaceOver ℂ T t) (g : T ⟶ X.toLocallyRingedSpace) (hg : g ≫ overLRS X = t) :
    ∃! f : T ⟶ space X, f ≫ structureMorphism X = t ∧ f ≫ toScheme X = g := by
  obtain ⟨f, hf, huniq⟩ := (representsAnalytic_toScheme X).existsUnique g (hg ▸ hT) fun _ ↦ trivial
  refine ⟨f, ⟨?_, hf⟩, fun f' hf' ↦ huniq f' hf'.2⟩
  rw [structureMorphism, ← Category.assoc, hf, hg]

/-- XII.1.1: `φ` is flat with the same residue fields and `𝔪_{φ(x)} 𝒪_x = 𝔪_x`, and the local rings
are noetherian. -/
theorem isComparison_toScheme : IsComparison (toScheme X) :=
  isComparison_of_representsAnalytic (representsAnalytic_toScheme X)

/-- XII.1.1: `φ` induces isomorphisms of the completions of the local rings. -/
theorem bijective_completionHom_toScheme (x : space X) :
    Function.Bijective (completionHom ((toScheme X).stalkMap x).hom) :=
  have := (isComparison_toScheme X).isNoetherianRing_stalk x
  have := (isComparison_toScheme X).isNoetherianRing_stalk_base x
  ((isComparison_toScheme X).isComparisonHom x).bijective_completionHom

/-- XII.1.1: `φ` is flat. -/
theorem flat_stalkMap_toScheme (x : space X) : ((toScheme X).stalkMap x).hom.Flat :=
  ((isComparison_toScheme X).isComparisonHom x).flat

/-- XII.1.1: `φ` is injective on points. -/
theorem injective_toScheme_base : Function.Injective (toScheme X).base :=
  injective_base_of_representsAnalytic (representsAnalytic_toScheme X)

/-- XII.1.1: the image of `φ` is the set of closed points of `X`. -/
theorem range_toScheme_base : Set.range (toScheme X).base = closedPoints X :=
  range_base_of_representsAnalytic (representsAnalytic_toScheme X)

/-- For separated `X`, `X^an` is the glued space of `AnalyticGluing.lean`. -/
def isoAnalyticSpace [IsSeparated (X ↘ Spec (.of ℂ))] : space X ≅ analyticSpace X :=
  (representsAnalytic_toScheme X).iso AnalyticGluing.representsAnalytic_toScheme

@[reassoc]
lemma isoAnalyticSpace_hom_toScheme [IsSeparated (X ↘ Spec (.of ℂ))] :
    (isoAnalyticSpace X).hom ≫ AnalyticGluing.toScheme X = toScheme X :=
  RepresentsAnalytic.iso_hom_comp _ _

end Space

section Points

variable (X : Scheme.{0}) [X.Over (Spec (.of ℂ))] [LocallyOfFiniteType (X ↘ Spec (.of ℂ))]

/-- The `ℂ`-point of `X` at the closed point `φ(x)`, for `x ∈ X^an`. -/
def toPoints (x : space X) : SchemePoints ℂ X :=
  equivClosedPoints.symm ⟨(toScheme X).base x, (range_toScheme_base X) ▸ ⟨x, rfl⟩⟩

@[simp]
lemma pt_toPoints (x : space X) : (toPoints X x).pt = (toScheme X).base x := by
  rw [← coe_equivClosedPoints, toPoints, Equiv.apply_symm_apply]

lemma bijective_toPoints : Function.Bijective (toPoints X) := by
  refine ⟨fun x y h ↦ injective_toScheme_base X ?_, fun p ↦ ?_⟩
  · rw [← pt_toPoints, ← pt_toPoints, h]
  · have hp : p.pt ∈ Set.range (toScheme X).base := by
      rw [range_toScheme_base, ← coe_equivClosedPoints]
      exact (equivClosedPoints p).2
    obtain ⟨x, hx⟩ := hp
    exact ⟨x, pt_injective (by rw [pt_toPoints, hx])⟩

variable {X} in
/-- The chart `U^an ⟶ X^an` of an affine open. -/
abbrev ι (U : X.affineOpens) : chart X U ⟶ space X := chartOf (representsAnalytic_toScheme X) U

variable {X} in
lemma toPoints_ι (U : X.affineOpens) (p : Points ℂ Γ(X, U)) :
    toPoints X ((ι U).base (affinePointsHomeomorph ℂ Γ(X, U) p)) =
      SchemePoints.chart (isAffineOpen U) p := by
  apply pt_injective
  rw [pt_toPoints, ← comp_base_apply', chartOf_comp, pt_chart_eq]
  change (fromSpecLRS U).base ((affineToSpec ℂ Γ(X, U)).base _) = _
  rw [affineToSpec_base_affinePointsHomeomorph]
  rfl

variable {X} in
lemma toPoints_comp_ι (U : X.affineOpens) :
    toPoints X ∘ (ι U).base =
      SchemePoints.chart (isAffineOpen U) ∘ (affinePointsHomeomorph ℂ Γ(X, U)).symm := by
  funext y
  obtain ⟨p, rfl⟩ := (affinePointsHomeomorph ℂ Γ(X, U)).surjective y
  simp only [Function.comp_apply, Homeomorph.symm_apply_apply]
  exact toPoints_ι U p

variable {X} in
lemma isOpenEmbedding_ι_base (U : X.affineOpens) : Topology.IsOpenEmbedding (ι U).base :=
  (inferInstance : LocallyRingedSpace.IsOpenImmersion (ι U)).base_open

lemma continuous_toPoints : Continuous (toPoints X) := by
  refine continuous_iff_continuousAt.mpr fun x ↦ ?_
  obtain ⟨U, y, rfl⟩ := chartOf_jointly_surjective (representsAnalytic_toScheme X) x
  rw [← (isOpenEmbedding_ι_base U).continuousAt_iff, toPoints_comp_ι]
  exact ((SchemePoints.isOpenEmbedding_chart (isAffineOpen U)).continuous.comp
    (affinePointsHomeomorph ℂ Γ(X, U)).symm.continuous).continuousAt

lemma isOpenMap_toPoints : IsOpenMap (toPoints X) := by
  refine isOpenMap_iff_nhds_le.mpr fun x ↦ ?_
  obtain ⟨U, y, rfl⟩ := chartOf_jointly_surjective (representsAnalytic_toScheme X) x
  obtain ⟨p, rfl⟩ := (affinePointsHomeomorph ℂ Γ(X, U)).surjective y
  have e₁ : Filter.map ((ι U).base ∘ affinePointsHomeomorph ℂ Γ(X, U)) (nhds p) =
      nhds ((ι U).base (affinePointsHomeomorph ℂ Γ(X, U) p)) :=
    ((isOpenEmbedding_ι_base U).comp
      (affinePointsHomeomorph ℂ Γ(X, U)).isOpenEmbedding).map_nhds_eq p
  have e₂ := (SchemePoints.isOpenEmbedding_chart (isAffineOpen U)).map_nhds_eq p
  have hc : toPoints X ∘ ((ι U).base ∘ affinePointsHomeomorph ℂ Γ(X, U)) =
      SchemePoints.chart (isAffineOpen U) := by
    rw [← Function.comp_assoc, toPoints_comp_ι, Function.comp_assoc,
      Homeomorph.symm_comp_self, Function.comp_id]
  rw [← e₁, Filter.map_map, hc, e₂, toPoints_ι]

/-- XII.1.1: the underlying space of `X^an` is the space `X(ℂ)` of `ℂ`-points of `X`. -/
def pointsHomeomorph : space X ≃ₜ SchemePoints ℂ X :=
  (Equiv.ofBijective _ (bijective_toPoints X)).toHomeomorphOfContinuousOpen (continuous_toPoints X)
    (isOpenMap_toPoints X)

/-- XII.1.1: the point of `X(ℂ)` attached to `x ∈ X^an` lies over `φ(x)`. -/
lemma pt_pointsHomeomorph (x : space X) : (pointsHomeomorph X x).pt = (toScheme X).base x :=
  pt_toPoints X x

end Points

section Map

variable {X Y Z : Scheme.{0}} [X.Over (Spec (.of ℂ))] [LocallyOfFiniteType (X ↘ Spec (.of ℂ))]
  [Y.Over (Spec (.of ℂ))] [LocallyOfFiniteType (Y ↘ Spec (.of ℂ))]
  [Z.Over (Spec (.of ℂ))] [LocallyOfFiniteType (Z ↘ Spec (.of ℂ))]
  (f : X ⟶ Y) [f.IsOver (Spec (.of ℂ))] (g : Y ⟶ Z) [g.IsOver (Spec (.of ℂ))]

omit [LocallyOfFiniteType (X ↘ Spec (.of ℂ))] [LocallyOfFiniteType (Y ↘ Spec (.of ℂ))] in
@[reassoc]
lemma toLRSHom_overLRS : f.toLRSHom ≫ overLRS Y = overLRS X :=
  congrArg Scheme.Hom.toLRSHom (comp_over f (Spec (.of ℂ)))

omit [LocallyOfFiniteType (Y ↘ Spec (.of ℂ))] in
lemma isAnalyticSpaceOver_comp :
    IsAnalyticSpaceOver ℂ (space X) ((toScheme X ≫ f.toLRSHom) ≫ overLRS Y) := by
  rw [Category.assoc, toLRSHom_overLRS]
  exact isAnalyticSpaceOver_space X

/-- XII.1.2: the morphism `f^an : X^an ⟶ Y^an` of a `ℂ`-morphism `f : X ⟶ Y`. -/
def map : space X ⟶ space Y :=
  (representsAnalytic_toScheme Y).lift (toScheme X ≫ f.toLRSHom) (isAnalyticSpaceOver_comp f)
    fun _ ↦ trivial

/-- XII.1.2: `φ_Y ∘ f^an = f ∘ φ_X`. -/
@[reassoc]
theorem map_toScheme : map f ≫ toScheme Y = toScheme X ≫ f.toLRSHom :=
  (representsAnalytic_toScheme Y).lift_comp _ _ _

/-- XII.1.2: `f^an` is the only morphism with `φ_Y ∘ f^an = f ∘ φ_X`. -/
theorem eq_map {h : space X ⟶ space Y} (hh : h ≫ toScheme Y = toScheme X ≫ f.toLRSHom) :
    h = map f :=
  (representsAnalytic_toScheme Y).hom_ext (isAnalyticSpaceOver_comp f) hh (map_toScheme f)

/-- XII.1.2: `(𝟙 X)^an = 𝟙`. -/
theorem map_id : map (𝟙 X) = 𝟙 (space X) :=
  (eq_map (𝟙 X) ((Category.id_comp _).trans (Category.comp_id _).symm)).symm

/-- XII.1.2: `(f ≫ g)^an = f^an ≫ g^an`. -/
theorem map_comp : map (f ≫ g) = map f ≫ map g := by
  refine (eq_map (f ≫ g) ?_).symm
  rw [Category.assoc, map_toScheme, map_toScheme_assoc]
  rfl

/-- XII.1.2: under `X^an ≃ₜ X(ℂ)`, `f^an` is the map `f(ℂ) : X(ℂ) → Y(ℂ)`. -/
theorem pointsHomeomorph_map (x : space X) :
    pointsHomeomorph Y ((map f).base x) = SchemePoints.map f (pointsHomeomorph X x) := by
  apply pt_injective
  rw [pt_pointsHomeomorph, pt_map, pt_pointsHomeomorph, ← comp_base_apply', map_toScheme]
  rfl

end Map

section Pullback

variable {X Y S : Scheme.{0}} [X.Over (Spec (.of ℂ))] [LocallyOfFiniteType (X ↘ Spec (.of ℂ))]
  [Y.Over (Spec (.of ℂ))] [LocallyOfFiniteType (Y ↘ Spec (.of ℂ))]
  [S.Over (Spec (.of ℂ))] [LocallyOfFiniteType (S ↘ Spec (.of ℂ))]
  (f : X ⟶ S) [f.IsOver (Spec (.of ℂ))] (g : Y ⟶ S) [g.IsOver (Spec (.of ℂ))]
  [(pullback f g).Over (Spec (.of ℂ))] [LocallyOfFiniteType (pullback f g ↘ Spec (.of ℂ))]
  [(pullback.fst f g).IsOver (Spec (.of ℂ))] [(pullback.snd f g).IsOver (Spec (.of ℂ))]

/-- XII.1.1 b), XII.1.2, "`Φ` commutes with finite projective limits": `(X ×_S Y)^an` is the fibre
product of `X^an` and `Y^an` over `S^an` in the category of analytic spaces. For an analytic space
`T`, two `ℂ`-morphisms `T ⟶ X^an`, `T ⟶ Y^an` that agree in `S^an` come from exactly one morphism `T
⟶ (X ×_S Y)^an`. For `S = Spec ℂ` this is the product. -/
theorem existsUnique_lift_pullback {T : LocallyRingedSpace.{0}} (t : T ⟶ specField ℂ)
    (hT : IsAnalyticSpaceOver ℂ T t) (u : T ⟶ space X) (v : T ⟶ space Y)
    (hu : u ≫ structureMorphism X = t) (huv : u ≫ map f = v ≫ map g) :
    ∃! w : T ⟶ space (pullback f g),
      w ≫ map (pullback.fst f g) = u ∧ w ≫ map (pullback.snd f g) = v := by
  have hX : RepresentsAnalytic (f.toLRSHom ≫ overLRS S) ⊤ (toScheme X) := by
    rw [toLRSHom_overLRS]
    exact representsAnalytic_toScheme X
  have hY : RepresentsAnalytic (g.toLRSHom ≫ overLRS S) ⊤ (toScheme Y) := by
    rw [toLRSHom_overLRS]
    exact representsAnalytic_toScheme Y
  have hP : RepresentsAnalytic ((pullback.fst f g).toLRSHom ≫ f.toLRSHom ≫ overLRS S) ⊤
      (toScheme (pullback f g)) := by
    rw [toLRSHom_overLRS, toLRSHom_overLRS]
    exact representsAnalytic_toScheme _
  exact existsUnique_lift_of_scheme f g (overLRS S) hX hY hP (map_toScheme f) (map_toScheme g)
    (map_toScheme _) (map_toScheme _) t hT u v (by rw [toLRSHom_overLRS]; exact hu) huv

end Pullback

end AnalyticOf

end SGA.SGA1.ExposeXII
