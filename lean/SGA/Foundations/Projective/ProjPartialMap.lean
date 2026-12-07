/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor

/-!
# The morphism of `Proj` given by a graded map, where it is defined

Let `φ : A → B` be a homomorphism of graded rings, and `sᵢ` homogeneous elements of `A` of positive
degree. Mathlib's `Proj.map φ` needs `B₊ ⊆ √(φ(A₊) B)`. Without this condition, `φ` still defines a
morphism on the open set `⋃ D₊(φ(sᵢ))` of `Proj B`: on `D₊(φ(sᵢ))` it is
`Spec B_(φ sᵢ) ⟶ Spec A_(sᵢ) ⟶ Proj A`, and these maps glue.

For example, the inclusion `S ⊆ S[t]` gives the projection from the vertex of the projecting cone
`Proj S[t]` to `Proj S`, outside the vertex.

* `AlgebraicGeometry.Proj.supBasicOpen φ s`: the open set `⋃ D₊(φ(sᵢ))` of `Proj B`.
* `AlgebraicGeometry.Proj.awayιLift`: the chart `Spec B_(φ sᵢ) ⟶ ⋃ D₊(φ(sⱼ))`.
* `AlgebraicGeometry.Proj.mapOfFamily φ s`: the morphism `⋃ D₊(φ(sᵢ)) ⟶ Proj A`.
* `AlgebraicGeometry.Proj.awayιLift_mapOfFamily`: its value on the chart `D₊(φ(sᵢ))`.
-/

universe u

open CategoryTheory Limits HomogeneousLocalization

namespace AlgebraicGeometry.Proj

variable {A B σ τ : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
  [CommRing B] [SetLike τ B] [AddSubgroupClass τ B]
  {𝒜 : ℕ → σ} {ℬ : ℕ → τ} [GradedRing 𝒜] [GradedRing ℬ] (φ : 𝒜 →+*ᵍ ℬ)

/-- `A_(f) ⟶ B_(φ f) ⟶ B_(φ(f g))` is `A_(f) ⟶ A_(f g) ⟶ B_(φ(f g))`. -/
lemma awayMap_comp_awayMapGraded {f g x : A} {d e : ℕ} (hf : f ∈ 𝒜 d) (hg : g ∈ 𝒜 e)
    (hx : x = f * g) (h : φ x = φ f * φ g) :
    (awayMap ℬ (φ.map_mem hg) h).comp (Away.map φ f) = (Away.map φ x).comp (awayMap 𝒜 hg hx) := by
  ext z
  obtain ⟨n, a, ha, rfl⟩ := Away.mk_surjective 𝒜 hf z
  simp only [RingHom.comp_apply, Away.map_mk, awayMap_mk]
  simp only [Away.val_mk, map_mul, map_pow]
  rfl

variable {ι : Type*} (s : ι → A) {m : ι → ℕ} (hs : ∀ i, s i ∈ 𝒜 (m i)) (hm : ∀ i, 0 < m i)

/-- The open set `⋃ D₊(φ(sᵢ))` of `Proj B`. -/
noncomputable def supBasicOpen : (Proj ℬ).Opens := ⨆ i, basicOpen ℬ (φ (s i))

omit [AddSubgroupClass σ A] [GradedRing 𝒜] in
lemma basicOpen_le_supBasicOpen (i : ι) : basicOpen ℬ (φ (s i)) ≤ supBasicOpen φ s :=
  le_iSup (fun i ↦ basicOpen ℬ (φ (s i))) i

omit [AddSubgroupClass σ A] [GradedRing 𝒜] in
lemma mem_supBasicOpen_iff {y : Proj ℬ} : y ∈ supBasicOpen φ s ↔ ∃ i, y ∈ basicOpen ℬ (φ (s i)) :=
  TopologicalSpace.Opens.mem_iSup

/-- The chart `Spec B_(φ sᵢ) ⟶ ⋃ D₊(φ(sⱼ))`. -/
noncomputable def awayιLift (i : ι) :
    Spec (.of (Away ℬ (φ (s i)))) ⟶ (supBasicOpen φ s).toScheme :=
  IsOpenImmersion.lift (supBasicOpen φ s).ι (awayι ℬ (φ (s i)) (φ.map_mem (hs i)) (hm i)) (by
    rw [Scheme.Opens.range_ι, ← Scheme.Hom.coe_opensRange, opensRange_awayι]
    exact basicOpen_le_supBasicOpen φ s i)

omit [AddSubgroupClass σ A] [GradedRing 𝒜] in
@[reassoc (attr := simp)]
lemma awayιLift_ι (i : ι) : awayιLift φ s hs hm i ≫ (supBasicOpen φ s).ι =
    awayι ℬ (φ (s i)) (φ.map_mem (hs i)) (hm i) :=
  IsOpenImmersion.lift_fac _ _ _

instance (i : ι) : IsOpenImmersion (awayιLift φ s hs hm i) := by
  have : IsOpenImmersion (awayιLift φ s hs hm i ≫ (supBasicOpen φ s).ι) := by
    rw [awayιLift_ι]
    infer_instance
  exact IsOpenImmersion.of_comp _ (supBasicOpen φ s).ι

/-- The cover of `⋃ D₊(φ(sᵢ))` by the `D₊(φ(sᵢ))`. -/
noncomputable def supBasicOpenCover : (supBasicOpen φ s).toScheme.AffineOpenCover where
  I₀ := ι
  X i := .of (Away ℬ (φ (s i)))
  f i := awayιLift φ s hs hm i
  idx y := ((mem_supBasicOpen_iff φ s).mp y.2).choose
  covers y := by
    obtain ⟨z, hz⟩ : y.1 ∈ Set.range (awayι ℬ (φ (s ((mem_supBasicOpen_iff φ s).mp
        y.2).choose)) (φ.map_mem (hs _)) (hm _)) := by
      rw [← Scheme.Hom.coe_opensRange, opensRange_awayι]
      exact ((mem_supBasicOpen_iff φ s).mp y.2).choose_spec
    refine ⟨z, (supBasicOpen φ s).ι.isOpenEmbedding.injective ?_⟩
    rw [← Scheme.Hom.comp_apply, awayιLift_ι, hz]
    rfl

/-- The map on the chart `D₊(φ(sᵢ))`: `Spec B_(φ sᵢ) ⟶ Spec A_(sᵢ) ⟶ Proj A`. -/
noncomputable def chartMap (i : ι) : Spec (.of (Away ℬ (φ (s i)))) ⟶ Proj 𝒜 :=
  Spec.map (CommRingCat.ofHom (Away.map φ (s i))) ≫ awayι 𝒜 (s i) (hs i) (hm i)

lemma SpecMap_awayMap_chartMap (a b : ι) {y : A} (hy : y = s a * s b)
    (h : φ y = φ (s a) * φ (s b)) :
    Spec.map (CommRingCat.ofHom (awayMap ℬ (φ.map_mem (hs b)) h)) ≫ chartMap φ s hs hm a =
      Spec.map (CommRingCat.ofHom (Away.map φ y)) ≫
        awayι 𝒜 y (hy ▸ SetLike.mul_mem_graded (hs a) (hs b))
          ((hm a).trans_le (Nat.le_add_right _ _)) := by
  rw [chartMap, ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
    awayMap_comp_awayMapGraded φ (hs a) (hs b) hy h, CommRingCat.ofHom_comp, Spec.map_comp,
    Category.assoc, SpecMap_awayMap_awayι]

lemma chartMap_compat (i j : ι) :
    pullback.fst (awayιLift φ s hs hm i) (awayιLift φ s hs hm j) ≫ chartMap φ s hs hm i =
      pullback.snd (awayιLift φ s hs hm i) (awayιLift φ s hs hm j) ≫ chartMap φ s hs hm j := by
  have hx : φ (s i * s j) = φ (s i) * φ (s j) := map_mul φ _ _
  obtain ⟨e, h₁, h₂⟩ : ∃ e : pullback (awayιLift φ s hs hm i) (awayιLift φ s hs hm j) ⟶
      Spec (.of (Away ℬ (φ (s i * s j)))),
      pullback.fst (awayιLift φ s hs hm i) (awayιLift φ s hs hm j) =
        e ≫ Spec.map (CommRingCat.ofHom (awayMap ℬ (φ.map_mem (hs j)) hx)) ∧
      pullback.snd (awayιLift φ s hs hm i) (awayιLift φ s hs hm j) =
        e ≫ Spec.map (CommRingCat.ofHom
          (awayMap ℬ (φ.map_mem (hs i)) (hx.trans (mul_comm _ _)))) := by
    refine ⟨pullback.map (awayιLift φ s hs hm i) (awayιLift φ s hs hm j)
      (awayι ℬ (φ (s i)) (φ.map_mem (hs i)) (hm i)) (awayι ℬ (φ (s j)) (φ.map_mem (hs j)) (hm j))
      (𝟙 _) (𝟙 _) (supBasicOpen φ s).ι (by simp) (by simp) ≫
      (pullbackAwayιIso ℬ (φ.map_mem (hs i)) (hm i) (φ.map_mem (hs j)) (hm j) hx).hom, ?_, ?_⟩
    · simp only [Category.assoc, pullbackAwayιIso_hom_SpecMap_awayMap_left]
      exact ((pullback.lift_fst _ _ _).trans (Category.comp_id _)).symm
    · simp only [Category.assoc, pullbackAwayιIso_hom_SpecMap_awayMap_right]
      exact ((pullback.lift_snd _ _ _).trans (Category.comp_id _)).symm
  rw [h₁, h₂, Category.assoc, Category.assoc, SpecMap_awayMap_chartMap φ s hs hm i j rfl,
    SpecMap_awayMap_chartMap φ s hs hm j i (mul_comm _ _)]
  rfl

/-- The morphism `⋃ D₊(φ(sᵢ)) ⟶ Proj A` given by `φ`. -/
noncomputable def mapOfFamily : (supBasicOpen φ s).toScheme ⟶ Proj 𝒜 :=
  (supBasicOpenCover φ s hs hm).openCover.glueMorphisms (chartMap φ s hs hm)
    (chartMap_compat φ s hs hm)

@[reassoc (attr := simp)]
lemma awayιLift_mapOfFamily (i : ι) :
    awayιLift φ s hs hm i ≫ mapOfFamily φ s hs hm = chartMap φ s hs hm i :=
  (supBasicOpenCover φ s hs hm).openCover.ι_glueMorphisms _ _ i

omit [AddSubgroupClass σ A] [GradedRing 𝒜] in
/-- Two morphisms from `⋃ D₊(φ(sᵢ))` are equal if they agree on every chart. -/
lemma supBasicOpen_hom_ext {Z : Scheme.{u}} {a b : (supBasicOpen φ s).toScheme ⟶ Z}
    (h : ∀ i, awayιLift φ s hs hm i ≫ a = awayιLift φ s hs hm i ≫ b) : a = b :=
  (supBasicOpenCover φ s hs hm).openCover.hom_ext _ _ h

end AlgebraicGeometry.Proj
