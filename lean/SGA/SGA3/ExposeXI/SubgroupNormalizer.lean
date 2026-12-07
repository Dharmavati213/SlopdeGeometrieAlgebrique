/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeXI.SubgroupConjugation
import SGA.SGA3.ExposeXI.SubgroupSchemeMain

/-!
# SGA 3, Exposé XI, 5.1 bis – 5.4 bis: transporters and normalizers of subgroups of multiplicative type

Let `G` be a smooth affine group over `S`, and `Y` the scheme of the subgroups of multiplicative type of `G` (4.1).

* `smooth_conjSubgroupPair`: 5.1 bis. The map `G × Y ⟶ Y × Y` with values `(g, K) ↦ (int(g)(K), K)` is smooth.
* `exists_subgroupTransporter`: 5.2 bis. The transporter of two subgroups of multiplicative type is closed in `G`, and smooth over `S`.
* `exists_subgroupNormalizer`: 5.3 bis, first part. The normalizer of a subgroup of multiplicative type is a closed smooth subgroup of `G`.
* `exists_subgroupNormalizer_quotient`: 5.3 bis, second part. The quotient of `G` by the normalizer is an open subscheme of `Y`.
* `subgroupConjugate_tfae`, `isInSubgroupTransporter_iff_of_mem`: 5.4 bis.
-/

set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory IsLocalRing
open MonObj SGA.SGA3.ExposeVIII SGA.SGA3.ExposeIX SGA.SGA3.ExposeX GroupScheme

namespace SGA.SGA3.ExposeXI

variable {S : Scheme.{u}} {G : Grp (Over S)}

section Pair

variable [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] {Y : Over S} (y : (multSubgroupFunctor G).obj (op Y))
  (hy : ∀ T : Over S, Function.Bijective fun f : T ⟶ Y ↦ (multSubgroupFunctor G).map f.op y)

omit [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] in
include hy in
/-- A subgroup of multiplicative type comes from exactly one map to the scheme of these subgroups. -/
lemma existsUnique_toSubgroupScheme {T : Over S} {K : SubgroupSections G T} (hK : IsMultSubgroup K) : ∃! f : T ⟶ Y, y.1.res f = K := by
  obtain ⟨f, hf⟩ := (hy T).2 ⟨K, hK⟩
  have hf' : y.1.res f = K := congrArg Subtype.val hf
  refine ⟨f, hf', fun g hg ↦ (hy T).1 (Subtype.ext ?_)⟩
  exact (show y.1.res g = K from hg).trans hf'.symm

/-- The map `G × Y ⟶ Y × Y` with values `(g, K) ↦ (int(g)(K), K)`. -/
noncomputable def conjSubgroupPair : G.X ⊗ Y ⟶ Y ⊗ Y :=
  lift (existsUnique_toSubgroupScheme y hy ((y.2.res (snd G.X Y)).conj (fst G.X Y))).choose (snd G.X Y)

lemma res_comp_conjSubgroupPair {T : Over S} (a : T ⟶ G.X ⊗ Y) :
    y.1.res (a ≫ conjSubgroupPair y hy ≫ fst Y Y) = conjSubgroup (a ≫ fst G.X Y) (y.1.res (a ≫ snd G.X Y)) := by
  have h1 : y.1.res (existsUnique_toSubgroupScheme y hy ((y.2.res (snd G.X Y)).conj (fst G.X Y))).choose =
      conjSubgroup (fst G.X Y) (y.1.res (snd G.X Y)) :=
    (existsUnique_toSubgroupScheme y hy ((y.2.res (snd G.X Y)).conj (fst G.X Y))).choose_spec.1
  rw [conjSubgroupPair, lift_fst, SubgroupSections.res_comp, h1, res_conjSubgroup, ← SubgroupSections.res_comp]

/-- XI 5.1 bis: the map `G × Y ⟶ Y × Y` with values `(g, K) ↦ (int(g)(K), K)` is smooth, if `Y` represents the functor of the subgroups of multiplicative
type of `G`. -/
theorem smooth_conjSubgroupPair [Smooth G.X.hom] [LocallyOfFinitePresentation Y.hom] : Smooth (conjSubgroupPair y hy).left := by
  have h1 : LocallyOfFinitePresentation (Y ⊗ Y).hom := inferInstanceAs (LocallyOfFinitePresentation (pullback.fst Y.hom Y.hom ≫ Y.hom))
  have h2 : LocallyOfFinitePresentation (G.X ⊗ Y).hom := inferInstanceAs (LocallyOfFinitePresentation (pullback.fst G.X.hom Y.hom ≫ G.X.hom))
  have hfp : LocallyOfFinitePresentation (conjSubgroupPair y hy).left := by
    have : LocallyOfFinitePresentation ((conjSubgroupPair y hy).left ≫ (Y ⊗ Y).hom) := by
      rw [Over.w]
      infer_instance
    exact LocallyOfFinitePresentation.of_comp _ (Y ⊗ Y).hom
  refine (smooth_iff_isFormallySmooth (conjSubgroupPair y hy).left).mpr fun A _ J hJ t x₀ ↦ ?_
  let t' : Spec (.of A) ⟶ S := t ≫ (Y ⊗ Y).hom
  let a : Over.mk t' ⟶ Y ⊗ Y := Over.homMk t rfl
  let x₁ : nilOver t J ⟶ Over.mk (conjSubgroupPair y hy).left := x₀
  have hx₁ : x₁.left ≫ (conjSubgroupPair y hy).left = Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J)) ≫ t := Over.w x₁
  let b₀ : nilOver t' J ⟶ G.X ⊗ Y := Over.homMk x₁.left (by
    change x₁.left ≫ (G.X ⊗ Y).hom = Spec.map _ ≫ t ≫ (Y ⊗ Y).hom
    rw [← Over.w (conjSubgroupPair y hy), ← Category.assoc, hx₁, Category.assoc])
  have hb₀ : b₀ ≫ conjSubgroupPair y hy = nilIncl t' J ≫ a := Over.OverMorphism.ext hx₁
  have hb₁ : b₀ ≫ snd G.X Y = nilIncl t' J ≫ a ≫ snd Y Y := by
    rw [← Category.assoc, ← hb₀, Category.assoc, conjSubgroupPair, lift_snd]
  have hb₂ : b₀ ≫ conjSubgroupPair y hy ≫ fst Y Y = nilIncl t' J ≫ a ≫ fst Y Y := by
    rw [← Category.assoc, hb₀, Category.assoc]
  obtain ⟨g, hg, hgψ⟩ := exists_conjSubgroup_lift t' hJ (y.2.res (a ≫ fst Y Y)) (y.2.res (a ≫ snd Y Y)) (b₀ ≫ fst G.X Y) (by
    rw [← SubgroupSections.res_comp, ← SubgroupSections.res_comp, ← hb₂, ← hb₁, res_comp_conjSubgroupPair])
  let b : Over.mk t' ⟶ G.X ⊗ Y := lift g (a ≫ snd Y Y)
  have hba : b ≫ conjSubgroupPair y hy = a := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · refine (existsUnique_toSubgroupScheme y hy (y.2.res (a ≫ fst Y Y))).unique ?_ rfl
      rw [Category.assoc, res_comp_conjSubgroupPair, lift_fst, lift_snd, hgψ]
    · rw [Category.assoc, conjSubgroupPair, lift_snd, lift_snd]
  have hbb : nilIncl t' J ≫ b = b₀ := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, lift_fst, hg]
    · rw [Category.assoc, lift_snd, hb₁]
  let b' : Over.mk t ⟶ Over.mk (conjSubgroupPair y hy).left := Over.homMk b.left (congrArg CommaMorphism.left hba)
  refine ⟨b', ?_⟩
  change nilIncl t J ≫ b' = x₁
  have e := congrArg CommaMorphism.left hbb
  exact Over.OverMorphism.ext e

end Pair

section Orbit

variable [IsAffineHom G.X.hom] [Smooth G.X.hom] {Y : Over S} (y : (multSubgroupFunctor G).obj (op Y))
  (hy : ∀ T : Over S, Function.Bijective fun f : T ⟶ Y ↦ (multSubgroupFunctor G).map f.op y)
  {K K' : SubgroupSections G (𝟙_ (Over S))} (hK : IsMultSubgroup K) (hK' : IsMultSubgroup K')

/-- The map `G ⟶ Y` with values `g ↦ int(g)(K)`, for a subgroup `K` of multiplicative type of `G`. -/
noncomputable def subgroupOrbitMap : G.X ⟶ Y :=
  (existsUnique_toSubgroupScheme y hy ((hK.res (toUnit G.X)).conj (𝟙 G.X))).choose

lemma res_comp_subgroupOrbitMap {T : Over S} (g : T ⟶ G.X) : y.1.res (g ≫ subgroupOrbitMap y hy hK) = conjSubgroup g (K.res (toUnit T)) := by
  have h1 : y.1.res (subgroupOrbitMap y hy hK) = conjSubgroup (𝟙 G.X) (K.res (toUnit G.X)) :=
    (existsUnique_toSubgroupScheme y hy ((hK.res (toUnit G.X)).conj (𝟙 G.X))).choose_spec.1
  rw [SubgroupSections.res_comp, h1, res_conjSubgroup, Category.comp_id, ← SubgroupSections.res_comp, toUnit_unique (g ≫ toUnit G.X) (toUnit T)]

/-- Two points of `G` have the same image iff they differ by a point of the normalizer. -/
lemma comp_subgroupOrbitMap_eq_iff {T : Over S} (g g' : T ⟶ G.X) : g ≫ subgroupOrbitMap y hy hK = g' ≫ subgroupOrbitMap y hy hK ↔
    conjSubgroup (g⁻¹ * g') (K.res (toUnit T)) = K.res (toUnit T) := by
  have h1 : g ≫ subgroupOrbitMap y hy hK = g' ≫ subgroupOrbitMap y hy hK ↔ conjSubgroup g (K.res (toUnit T)) = conjSubgroup g' (K.res (toUnit T)) := by
    rw [← res_comp_subgroupOrbitMap y hy hK, ← res_comp_subgroupOrbitMap y hy hK]
    exact ⟨fun h ↦ by rw [h], fun h ↦ (hy T).1 (Subtype.ext h)⟩
  rw [h1, conjSubgroup_mul]
  constructor
  · intro h
    rw [← h, ← conjSubgroup_mul, inv_mul_cancel, conjSubgroup_one]
  · intro h
    conv_lhs => rw [← h]
    rw [← conjSubgroup_mul, mul_inv_cancel, conjSubgroup_one]

/-- The map `g ↦ int(g)(K)` is smooth. -/
lemma smooth_subgroupOrbitMap [LocallyOfFinitePresentation Y.hom] : Smooth (subgroupOrbitMap y hy hK).left := by
  have hs := smooth_conjSubgroupPair y hy
  obtain ⟨s, hs', -⟩ := existsUnique_toSubgroupScheme y hy hK
  have hs' : y.1.res s = K := hs'
  -- the map is a base change of the map of 5.1 bis
  let a : G.X ⟶ G.X ⊗ Y := lift (𝟙 _) (toUnit _ ≫ s)
  let b : Y ⟶ Y ⊗ Y := lift (𝟙 _) (toUnit _ ≫ s)
  have hres {T : Over S} : y.1.res (toUnit T ≫ s) = K.res (toUnit T) := by rw [SubgroupSections.res_comp, hs']
  have hunit {T T' : Over S} (f : T ⟶ T') : f ≫ toUnit T' ≫ s = toUnit T ≫ s := by
    rw [← Category.assoc, toUnit_unique (f ≫ toUnit T') (toUnit T)]
  have hsnd {T : Over S} (f : T ⟶ G.X ⊗ Y) (f' : T ⟶ Y) (h : f ≫ conjSubgroupPair y hy = f' ≫ b) : f ≫ snd _ _ = toUnit _ ≫ s := by
    have h3 := congrArg (· ≫ snd Y Y) h
    simp only [Category.assoc, conjSubgroupPair, lift_snd, b] at h3
    rw [h3, hunit]
  have hfst {T : Over S} (f : T ⟶ G.X ⊗ Y) (f' : T ⟶ Y) (h : f ≫ conjSubgroupPair y hy = f' ≫ b) : f' = f ≫ conjSubgroupPair y hy ≫ fst Y Y := by
    have h3 := congrArg (· ≫ fst Y Y) h
    simp only [Category.assoc, lift_fst, b, Category.comp_id] at h3
    exact h3.symm
  have hsq : IsPullback a (subgroupOrbitMap y hy hK) (conjSubgroupPair y hy) b := by
    refine ⟨⟨?_⟩, ⟨PullbackCone.IsLimit.mk _ (fun c ↦ c.fst ≫ fst _ _) (fun c ↦ ?_) (fun c ↦ ?_) (fun c m h₁ _ ↦ ?_)⟩⟩
    · refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · refine (hy _).1 (Subtype.ext ?_)
        change y.1.res ((a ≫ conjSubgroupPair y hy) ≫ fst Y Y) = y.1.res ((subgroupOrbitMap y hy hK ≫ b) ≫ fst Y Y)
        rw [Category.assoc, res_comp_conjSubgroupPair, lift_fst, lift_snd, hres, Category.assoc, lift_fst, Category.comp_id]
        have h1 := res_comp_subgroupOrbitMap y hy hK (𝟙 G.X)
        rw [Category.id_comp] at h1
        exact h1.symm
      · rw [Category.assoc, conjSubgroupPair, lift_snd, lift_snd, Category.assoc, lift_snd, hunit]
    · refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · rw [Category.assoc, lift_fst, Category.comp_id]
      · rw [Category.assoc, lift_snd, hsnd _ _ c.condition, hunit]
    · refine (hy _).1 (Subtype.ext ?_)
      change y.1.res ((c.fst ≫ fst _ _) ≫ subgroupOrbitMap y hy hK) = y.1.res c.snd
      rw [res_comp_subgroupOrbitMap, hfst _ _ c.condition, res_comp_conjSubgroupPair, hsnd _ _ c.condition, hres]
    · rw [← h₁, Category.assoc, lift_fst, Category.comp_id]
  exact MorphismProperty.of_isPullback (P := @Smooth) (hsq.map (Over.forget S)) hs

variable (K K') in
/-- The points `g` of `G` such that `int(g)(K) = K'`. -/
def IsInSubgroupTransporter {T : Over S} (g : T ⟶ G.X) : Prop := conjSubgroup g (K.res (toUnit T)) = K'.res (toUnit T)

omit [IsAffineHom G.X.hom] [Smooth G.X.hom] in
lemma IsInSubgroupTransporter.comp {T T' : Over S} {g : T ⟶ G.X} (h : IsInSubgroupTransporter K K' g) (f : T' ⟶ T) :
    IsInSubgroupTransporter K K' (f ≫ g) := by
  have h1 : (conjSubgroup g (K.res (toUnit T))).res f = (K'.res (toUnit T)).res f := congrArg (SubgroupSections.res f) h
  rw [res_conjSubgroup, ← SubgroupSections.res_comp, ← SubgroupSections.res_comp, toUnit_unique (f ≫ toUnit T) (toUnit T')] at h1
  exact h1

include hK hK' in
/-- XI 5.2 bis: let `K, K'` be two subgroups of multiplicative type of a smooth affine group `G`. The points `g` of `G` such that `int(g)(K) = K'` are the
points of a closed subscheme of `G`, smooth over `S`. -/
theorem exists_subgroupTransporter : ∃ (C : Over S) (c : C ⟶ G.X), IsClosedImmersion c.left ∧ Smooth C.hom ∧
    ∀ ⦃T : Over S⦄ (g : T ⟶ G.X), IsInSubgroupTransporter K K' g ↔ ∃ l : T ⟶ C, l ≫ c = g := by
  obtain ⟨Y, y, hs, hsep, hy⟩ := exists_subgroupScheme G
  obtain ⟨s, hs', -⟩ := existsUnique_toSubgroupScheme y hy hK'
  have hs' : y.1.res s = K' := hs'
  have ho := smooth_subgroupOrbitMap y hy hK
  let o := subgroupOrbitMap y hy hK
  have hsc : IsClosedImmersion s.left := by
    have : IsClosedImmersion (s.left ≫ Y.hom) := by
      rw [Over.w]
      exact inferInstanceAs (IsClosedImmersion (𝟙 S))
    exact IsClosedImmersion.of_comp s.left Y.hom
  let C : Over S := Over.mk (pullback.fst o.left s.left ≫ G.X.hom)
  let c : C ⟶ G.X := Over.homMk (pullback.fst o.left s.left) rfl
  let d : C ⟶ 𝟙_ (Over S) := Over.homMk (pullback.snd o.left s.left) (by
    change pullback.snd o.left s.left ≫ (𝟙_ (Over S)).hom = pullback.fst o.left s.left ≫ G.X.hom
    rw [← Over.w s, ← Over.w o, pullback.condition_assoc])
  have hcd : c ≫ o = d ≫ s := Over.OverMorphism.ext pullback.condition
  have hmem ⦃T : Over S⦄ (g : T ⟶ G.X) : IsInSubgroupTransporter K K' g ↔ g ≫ o = toUnit T ≫ s := by
    change conjSubgroup g (K.res (toUnit T)) = K'.res (toUnit T) ↔ _
    rw [← res_comp_subgroupOrbitMap y hy hK, ← hs', ← SubgroupSections.res_comp]
    exact ⟨fun h ↦ (hy T).1 (Subtype.ext h), fun h ↦ congrArg (fun k ↦ y.1.res k) h⟩
  refine ⟨C, c, inferInstanceAs (IsClosedImmersion (pullback.fst o.left s.left)), ?_, fun T g ↦ ?_⟩
  · have h1 : C.hom = pullback.snd o.left s.left := by
      have h2 : pullback.snd o.left s.left ≫ 𝟙 S = C.hom := Over.w d
      exact h2.symm.trans (Category.comp_id _)
    rw [h1]
    infer_instance
  · rw [hmem]
    constructor
    · intro h
      refine ⟨Over.homMk (pullback.lift g.left (toUnit T).left (congrArg CommaMorphism.left h)) ?_, Over.OverMorphism.ext (pullback.lift_fst _ _ _)⟩
      change pullback.lift _ _ _ ≫ pullback.fst _ _ ≫ G.X.hom = T.hom
      rw [pullback.lift_fst_assoc, Over.w]
    · rintro ⟨l, rfl⟩
      rw [Category.assoc, hcd, ← Category.assoc, toUnit_unique (l ≫ d) (toUnit T)]

omit [IsAffineHom G.X.hom] [Smooth G.X.hom] in
lemma IsInSubgroupTransporter.mul {T : Over S} {a b : T ⟶ G.X} (ha : IsInSubgroupTransporter K K a) (hb : IsInSubgroupTransporter K K b) :
    IsInSubgroupTransporter K K (a * b) := by
  have ha' : conjSubgroup a (K.res (toUnit T)) = K.res (toUnit T) := ha
  have hb' : conjSubgroup b (K.res (toUnit T)) = K.res (toUnit T) := hb
  change conjSubgroup (a * b) (K.res (toUnit T)) = K.res (toUnit T)
  rw [conjSubgroup_mul, hb', ha']

omit [IsAffineHom G.X.hom] [Smooth G.X.hom] in
lemma IsInSubgroupTransporter.inv {T : Over S} {a : T ⟶ G.X} (ha : IsInSubgroupTransporter K K a) : IsInSubgroupTransporter K K a⁻¹ := by
  have ha' : conjSubgroup a (K.res (toUnit T)) = K.res (toUnit T) := ha
  change conjSubgroup a⁻¹ (K.res (toUnit T)) = K.res (toUnit T)
  conv_lhs => rw [← ha']
  rw [← conjSubgroup_mul, inv_mul_cancel, conjSubgroup_one]

variable (K) in
/-- The normalizer of a subgroup functor `K` of `G`: the points `g` with `int(g)(K) = K`. -/
noncomputable def subgroupNormalizer : SubgroupFunctor (yonedaGrpObj G.X) where
  obj T :=
    { carrier := {g : T.unop ⟶ G.X | IsInSubgroupTransporter K K g}
      mul_mem' := fun ha hb ↦ IsInSubgroupTransporter.mul ha hb
      one_mem' := conjSubgroup_one _
      inv_mem' := fun ha ↦ IsInSubgroupTransporter.inv ha }
  map_mem f _ hx := IsInSubgroupTransporter.comp hx f.unop

include hK in
/-- XI 5.3 bis, first part: the normalizer of a subgroup of multiplicative type of a smooth affine group `G` is a closed subgroup scheme of `G`, smooth over
`S`. -/
theorem exists_subgroupNormalizer : ∃ (C : Over S) (c : C ⟶ G.X) (_ : GrpObj C) (_ : IsMonHom c), IsClosedImmersion c.left ∧ Smooth C.hom ∧
    rangeFunctor c = subgroupNormalizer K := by
  obtain ⟨C, c, hc, hs, h⟩ := exists_subgroupTransporter hK hK
  obtain ⟨grp, hmon, e⟩ := exists_closedSubgroup_of_mem_iff (subgroupNormalizer K) c fun T g ↦ h g
  exact ⟨C, c, grp, hmon, hc, hs, e⟩

include hK in
/-- XI 5.3 bis, second part: let `K` be a subgroup of multiplicative type of a smooth affine group `G`. The quotient of `G` by the normalizer of `K` is an
open subscheme of the scheme `Y` of the subgroups of multiplicative type of `G`. -/
theorem exists_subgroupNormalizer_quotient : ∃ (Y : Over S) (y : (multSubgroupFunctor G).obj (op Y))
    (_ : ∀ T : Over S, Function.Bijective fun f : T ⟶ Y ↦ (multSubgroupFunctor G).map f.op y) (U : Y.left.Opens) (π : G.X ⟶ Over.mk (U.ι ≫ Y.hom)),
    Smooth Y.hom ∧ IsSeparated Y.hom ∧ y.1.res (π ≫ openIncl U) = conjSubgroup (𝟙 G.X) (K.res (toUnit G.X)) ∧ Smooth π.left ∧ Surjective π.left ∧
      ∀ ⦃T : Over S⦄ (g g' : T ⟶ G.X), g ≫ π = g' ≫ π ↔ g⁻¹ * g' ∈ (subgroupNormalizer K).obj (op T) := by
  obtain ⟨Y, y, hs, hsep, hy⟩ := exists_subgroupScheme G
  have ho := smooth_subgroupOrbitMap y hy hK
  let o := subgroupOrbitMap y hy hK
  let U : Y.left.Opens := ⟨Set.range o.left, o.left.isOpenMap.isOpen_range⟩
  obtain ⟨π, hπ⟩ := exists_lift_openIncl o U fun x ↦ ⟨x, rfl⟩
  have hm : Mono (openIncl U) := (Over.forget S).mono_of_mono_map (inferInstanceAs (Mono U.ι))
  have hπl : π.left ≫ U.ι = o.left := congrArg CommaMorphism.left hπ
  refine ⟨Y, y, hy, U, π, hs, hsep, ?_, ?_, ⟨fun z ↦ ?_⟩, fun T g g' ↦ ?_⟩
  · rw [hπ]
    have h1 := res_comp_subgroupOrbitMap y hy hK (𝟙 G.X)
    rwa [Category.id_comp] at h1
  · refine MorphismProperty.of_postcomp @Smooth (W' := @IsOpenImmersion) π.left U.ι inferInstance ?_
    rw [hπl]
    exact ho
  · let z' : (U : Scheme.{u}) := z
    obtain ⟨x, hx⟩ : U.ι z' ∈ Set.range o.left := z'.2
    refine ⟨x, U.ι.isOpenEmbedding.injective ?_⟩
    rw [← Scheme.Hom.comp_apply, hπl, hx]
  · refine Iff.trans ?_ (comp_subgroupOrbitMap_eq_iff y hy hK g g')
    change _ ↔ g ≫ o = g' ≫ o
    rw [← hπ, ← Category.assoc, ← Category.assoc]
    exact (cancel_mono (openIncl U)).symm

/-- The subgroups `K` and `K'` are conjugate over the `S`-scheme `T`. -/
def SubgroupsConjugateOver (K K' : SubgroupSections G (𝟙_ (Over S))) (T : Over S) : Prop := ∃ g : T ⟶ G.X, IsInSubgroupTransporter K K' g

omit [IsAffineHom G.X.hom] [Smooth G.X.hom] in
lemma SubgroupsConjugateOver.of_hom {T T' : Over S} (h : SubgroupsConjugateOver K K' T) (f : T' ⟶ T) : SubgroupsConjugateOver K K' T' := by
  obtain ⟨g, hg⟩ := h
  exact ⟨f ≫ g, hg.comp f⟩

include hK hK' in
/-- XI 5.4 bis: let `K, K'` be two subgroups of multiplicative type of a smooth affine group `G`. The following conditions are equivalent:
(i) `K` and `K'` are conjugate locally for the étale topology: every point `s` of `S` is in the image of an étale morphism `U ⟶ S` such that they are
conjugate over `U`;
(i bis) every point `s` of `S` is in the image of a morphism `T ⟶ S` such that they are conjugate over `T` (SGA: they are conjugate locally for the
topology fpqc; this is between (i) and our condition);
(ii) for every `s`, they are conjugate over an algebraic closure of the residue field of `s`.
(SGA has two more conditions. (ii bis) says that the transporter is surjective over `S`; with the scheme of 5.2 bis this is our (i bis). For (iii), see
`isInSubgroupTransporter_iff_of_mem`.) -/
theorem subgroupConjugate_tfae : List.TFAE [∀ s : S, ∃ (U : Scheme.{u}) (f : U ⟶ S), Etale f ∧ s ∈ Set.range f ∧ SubgroupsConjugateOver K K' (Over.mk f),
      ∀ s : S, ∃ (T : Scheme.{u}) (f : T ⟶ S), s ∈ Set.range f ∧ SubgroupsConjugateOver K K' (Over.mk f),
      ∀ s : S, SubgroupsConjugateOver K K' (Over.mk (Spec.map (CommRingCat.ofHom
        (algebraMap (S.residueField s) (AlgebraicClosure (S.residueField s)))) ≫ S.fromSpecResidueField s))] := by
  obtain ⟨C, c, hc, hs, h⟩ := exists_subgroupTransporter hK hK'
  tfae_have 1 → 2 := fun h s ↦ by
    obtain ⟨U, f, -, hs, hU⟩ := h s
    exact ⟨U, f, hs, hU⟩
  tfae_have 2 → 1 := fun h2 s ↦ by
    obtain ⟨T, f, ⟨z, rfl⟩, g, hg⟩ := h2 s
    obtain ⟨x, -⟩ := (h g).mp hg
    have hx : C.hom (x.left z) = f z := by
      rw [← Scheme.Hom.comp_apply, Over.w x]
      rfl
    obtain ⟨W, g, hg⟩ := exists_etaleNeighborhood_lift_of_smooth C.hom (f z) ⟨_, hx⟩
    have := W.etale_toBase
    exact ⟨W.scheme, W.toBase, this, ⟨W.point, W.map_point⟩, (Over.homMk g hg : Over.mk W.toBase ⟶ C) ≫ c, (h _).mpr ⟨_, rfl⟩⟩
  tfae_have 3 → 2 := fun h s ↦ by
    refine ⟨_, _, ?_, h s⟩
    refine ⟨IsLocalRing.closedPoint _, ?_⟩
    rw [Scheme.Hom.comp_apply]
    exact S.fromSpecResidueField_apply s _
  tfae_have 1 → 3 := fun h s ↦ by
    obtain ⟨U, f, hf, ⟨z, rfl⟩, hU⟩ := h s
    let := (f.residueFieldMap z).hom.toAlgebra
    have hsep : Algebra.IsSeparable (S.residueField (f z)) (U.residueField z) := inferInstance
    have halg : Algebra.IsAlgebraic (S.residueField (f z)) (U.residueField z) := inferInstance
    let ψ : U.residueField z →ₐ[S.residueField (f z)] AlgebraicClosure (S.residueField (f z)) := IsAlgClosed.lift
    refine hU.of_hom (Over.homMk (Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ U.fromSpecResidueField z) ?_)
    change (Spec.map _ ≫ _) ≫ f = Spec.map _ ≫ _
    rw [Category.assoc, ← f.SpecMap_residueFieldMap_fromSpecResidueField z, ← Category.assoc, ← Spec.map_comp]
    congr 2
    ext x
    exact ψ.commutes x
  tfae_finish

omit [IsAffineHom G.X.hom] [Smooth G.X.hom] in
/-- XI 5.4 bis (iii): the points of the transporter form a principal homogeneous set under the points of the normalizer, if there are any. -/
lemma isInSubgroupTransporter_iff_of_mem {T : Over S} {g : T ⟶ G.X} (hg : IsInSubgroupTransporter K K' g) (g' : T ⟶ G.X) :
    IsInSubgroupTransporter K K' g' ↔ g⁻¹ * g' ∈ (subgroupNormalizer K).obj (op T) := by
  have h : conjSubgroup g (K.res (toUnit T)) = K'.res (toUnit T) := hg
  change conjSubgroup g' (K.res (toUnit T)) = K'.res (toUnit T) ↔ conjSubgroup (g⁻¹ * g') (K.res (toUnit T)) = K.res (toUnit T)
  rw [conjSubgroup_mul, ← h]
  constructor
  · intro h'
    rw [h', ← conjSubgroup_mul, inv_mul_cancel, conjSubgroup_one]
  · intro h'
    conv_rhs => rw [← h']
    rw [← conjSubgroup_mul, mul_inv_cancel, conjSubgroup_one]

end Orbit

end SGA.SGA3.ExposeXI
