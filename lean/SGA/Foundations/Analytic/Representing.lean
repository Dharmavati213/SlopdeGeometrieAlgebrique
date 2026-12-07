/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Analytic.LocalHomeomorphSpace
import StacksFrontier.AlgebraicGeometry.Limits.LocallyRingedSpaceFibreProduct

/-!
# Analytic spaces that represent a functor

Let `s : X ⟶ Spec 𝕜` be a locally ringed space over a complete field `𝕜`, and `O` an open subset of
`X`. A morphism `a : Z ⟶ X` *represents* `O` (`RepresentsAnalytic s O a`) if `Z` is an analytic
space, `a` has values in `O`, and every morphism `T ⟶ X` with values in `O`, `T` an analytic space,
factors through `a` in exactly one way. All morphisms and spaces are over `𝕜`.

For a scheme `X` and `O = X` this is the definition of the analytic space of `X` (SGA 1 XII.1.1).

* `RepresentsAnalytic.iso`: two such `Z` are isomorphic over `X`, in one way only.
* `RepresentsAnalytic.restrict`: the part of `Z` over a smaller open `O'` represents `O'`.
* `exists_representsAnalytic_iSup`: if `O` is a union of represented opens, then `O` is represented.
* `RepresentsAnalytic.of_iSup`: whether `a` represents `O` can be checked over an open cover of `O`.
* `RepresentsAnalytic.isPullback_of_scheme`: fibre products of schemes go to fibre products.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace AlgebraicGeometry

namespace AnalyticGeometry

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]

/-- An open immersion is a local isomorphism. -/
lemma isLocalIsomorphism_of_isOpenImmersion {X Y : LocallyRingedSpace.{0}} (f : X ⟶ Y)
    [LocallyRingedSpace.IsOpenImmersion f] : IsLocalIsomorphism f :=
  fun _ ↦ ⟨⊤, trivial, inferInstance⟩

/-- An open subspace of an analytic space is an analytic space. -/
lemma IsAnalyticSpaceOver.of_isOpenImmersion {X Y : LocallyRingedSpace.{0}}
    {s : X ⟶ specField 𝕜} (h : IsAnalyticSpaceOver 𝕜 X s) (f : Y ⟶ X)
    [LocallyRingedSpace.IsOpenImmersion f] : IsAnalyticSpaceOver 𝕜 Y (f ≫ s) :=
  h.of_isLocalIsomorphism (isLocalIsomorphism_of_isOpenImmersion f)

/-- A space covered by open analytic subspaces is an analytic space. -/
lemma isAnalyticSpaceOver_of_openCover {X : LocallyRingedSpace.{0}} {s : X ⟶ specField 𝕜}
    (h : ∀ x : X, ∃ (Y : LocallyRingedSpace.{0}) (f : Y ⟶ X),
      LocallyRingedSpace.IsOpenImmersion f ∧ x ∈ Set.range f.base ∧
        IsAnalyticSpaceOver 𝕜 Y (f ≫ s)) : IsAnalyticSpaceOver 𝕜 X s := by
  refine isAnalyticSpaceOver_of_forall_exists_isOpenImmersion fun x ↦ ?_
  obtain ⟨Y, f, hf, ⟨y, rfl⟩, hY⟩ := h x
  obtain ⟨n, D, ι, hι, ⟨d, rfl⟩, hs⟩ := hY.exists_isOpenImmersion y
  exact ⟨n, D, ι ≫ f, inferInstance, ⟨d, rfl⟩, (Category.assoc _ _ _).trans hs⟩

/-- `a : Z ⟶ X` represents the open `O` of `X`: `Z` is an analytic space, `a` has values in `O`, and
every morphism from an analytic space to `X` with values in `O` factors through `a` in one way. -/
structure RepresentsAnalytic {X Z : LocallyRingedSpace.{0}} (s : X ⟶ specField 𝕜)
    (O : Opens X) (a : Z ⟶ X) : Prop where
  isAnalyticSpaceOver : IsAnalyticSpaceOver 𝕜 Z (a ≫ s)
  base_mem (z : Z) : a.base z ∈ O
  existsUnique {T : LocallyRingedSpace.{0}} (g : T ⟶ X)
    (hT : IsAnalyticSpaceOver 𝕜 T (g ≫ s)) (hg : ∀ x : T, g.base x ∈ O) :
    ∃! f : T ⟶ Z, f ≫ a = g

namespace RepresentsAnalytic

variable {X Z : LocallyRingedSpace.{0}} {s : X ⟶ specField 𝕜} {O : Opens X} {a : Z ⟶ X}
  (h : RepresentsAnalytic s O a)

/-- The factorization of a morphism through `a`. -/
def lift {T : LocallyRingedSpace.{0}} (g : T ⟶ X) (hT : IsAnalyticSpaceOver 𝕜 T (g ≫ s))
    (hg : ∀ x : T, g.base x ∈ O) : T ⟶ Z :=
  (h.existsUnique g hT hg).choose

@[reassoc (attr := simp)]
lemma lift_comp {T : LocallyRingedSpace.{0}} (g : T ⟶ X) (hT : IsAnalyticSpaceOver 𝕜 T (g ≫ s))
    (hg : ∀ x : T, g.base x ∈ O) : h.lift g hT hg ≫ a = g :=
  (h.existsUnique g hT hg).choose_spec.1

include h in
/-- Two morphisms to `Z` are equal if they are equal in `X`. -/
lemma hom_ext {T : LocallyRingedSpace.{0}} {f f' : T ⟶ Z} {g : T ⟶ X}
    (hT : IsAnalyticSpaceOver 𝕜 T (g ≫ s)) (hf : f ≫ a = g) (hf' : f' ≫ a = g) : f = f' := by
  subst hf
  exact (h.existsUnique (f ≫ a) hT fun x ↦ h.base_mem (f.base x)).unique rfl hf'

/-- Two spaces that represent the same open are isomorphic. -/
def iso {Z' : LocallyRingedSpace.{0}} {a' : Z' ⟶ X} (h' : RepresentsAnalytic s O a') : Z ≅ Z' where
  hom := h'.lift a h.isAnalyticSpaceOver h.base_mem
  inv := h.lift a' h'.isAnalyticSpaceOver h'.base_mem
  hom_inv_id := h.hom_ext h.isAnalyticSpaceOver (by simp) (by simp)
  inv_hom_id := h'.hom_ext h'.isAnalyticSpaceOver (by simp) (by simp)

@[reassoc (attr := simp)]
lemma iso_hom_comp {Z' : LocallyRingedSpace.{0}} {a' : Z' ⟶ X}
    (h' : RepresentsAnalytic s O a') : (h.iso h').hom ≫ a' = a :=
  h'.lift_comp a h.isAnalyticSpaceOver h.base_mem

@[reassoc (attr := simp)]
lemma iso_inv_comp {Z' : LocallyRingedSpace.{0}} {a' : Z' ⟶ X}
    (h' : RepresentsAnalytic s O a') : (h.iso h').inv ≫ a = a' :=
  h.lift_comp a' h'.isAnalyticSpaceOver h'.base_mem

include h in
/-- An open subspace `j : Z' ⟶ Z` whose image is the part of `Z` over a smaller open `O'` represents
`O'`. -/
theorem of_isOpenImmersion {Z' : LocallyRingedSpace.{0}} (j : Z' ⟶ Z)
    [LocallyRingedSpace.IsOpenImmersion j] {O' : Opens X} (hO : O' ≤ O)
    (hj : ∀ z, a.base z ∈ O' ↔ z ∈ Set.range j.base) : RepresentsAnalytic s O' (j ≫ a) where
  isAnalyticSpaceOver := by
    rw [Category.assoc]
    exact h.isAnalyticSpaceOver.of_isOpenImmersion j
  base_mem z := (hj _).mpr ⟨z, rfl⟩
  existsUnique {T} g hT hg := by
    have hr : Set.range (h.lift g hT fun x ↦ hO (hg x)).base ⊆ Set.range j.base := by
      rintro _ ⟨x, rfl⟩
      rw [← hj]
      have e : a.base ((h.lift g hT fun x ↦ hO (hg x)).base x) = g.base x :=
        congrArg (fun k : T ⟶ X ↦ k.base x) (h.lift_comp g hT fun x ↦ hO (hg x))
      rw [e]
      exact hg x
    refine ⟨LocallyRingedSpace.IsOpenImmersion.lift j _ hr, ?_, fun f hf ↦ ?_⟩
    · dsimp only
      rw [← Category.assoc, LocallyRingedSpace.IsOpenImmersion.lift_fac, lift_comp]
    · rw [← cancel_mono j, LocallyRingedSpace.IsOpenImmersion.lift_fac]
      exact h.hom_ext hT ((Category.assoc _ _ _).trans hf) (h.lift_comp _ _ _)

/-- The part of `Z` over an open `O'` of `X`. -/
abbrev preimage (a : Z ⟶ X) (O' : Opens X) : Opens Z := (Opens.map a.base).obj O'

/-- The open immersion of the part of `Z` over `O'`. -/
abbrev preimageι (a : Z ⟶ X) (O' : Opens X) :
    Z.restrict (preimage a O').isOpenEmbedding ⟶ Z :=
  Z.ofRestrict (preimage a O').isOpenEmbedding

lemma base_mem_iff_mem_range_preimageι (a : Z ⟶ X) (O' : Opens X) (z : Z) :
    a.base z ∈ O' ↔ z ∈ Set.range (preimageι a O').base :=
  ⟨fun h ↦ ⟨⟨z, h⟩, rfl⟩, by rintro ⟨y, rfl⟩; exact y.2⟩

include h in
/-- The part of `Z` over a smaller open `O'` represents `O'`. -/
theorem restrict {O' : Opens X} (hO : O' ≤ O) :
    RepresentsAnalytic s O' (preimageι a O' ≫ a) :=
  h.of_isOpenImmersion _ hO (base_mem_iff_mem_range_preimageι a O')

/-- Let `W ⟶ Z ⟶ X` have values in `V`, and let the part of `Z` over `V` represent `V`. Then a
morphism `W ⟶ Z` is determined by its composite with `Z ⟶ X`. -/
lemma eq_of_preimage {V : Opens X} (H : RepresentsAnalytic s V (preimageι a V ≫ a))
    {W : LocallyRingedSpace.{0}} {f f' : W ⟶ Z} {g : W ⟶ X}
    (hW : IsAnalyticSpaceOver 𝕜 W (g ≫ s)) (hg : ∀ x : W, g.base x ∈ V) (hf : f ≫ a = g)
    (hf' : f' ≫ a = g) : f = f' := by
  have hr {k : W ⟶ Z} (hk : k ≫ a = g) : Set.range k.base ⊆ Set.range (preimageι a V).base := by
    rintro _ ⟨x, rfl⟩
    rw [← base_mem_iff_mem_range_preimageι]
    have e : a.base (k.base x) = g.base x := congrArg (fun k : W ⟶ X ↦ k.base x) hk
    rw [e]
    exact hg x
  rw [← LocallyRingedSpace.IsOpenImmersion.lift_fac (preimageι a V) f (hr hf),
    ← LocallyRingedSpace.IsOpenImmersion.lift_fac (preimageι a V) f' (hr hf')]
  congr 1
  refine H.hom_ext hW ?_ ?_
  · rw [← Category.assoc, LocallyRingedSpace.IsOpenImmersion.lift_fac, hf]
  · rw [← Category.assoc, LocallyRingedSpace.IsOpenImmersion.lift_fac, hf']

/-- It is enough to have the factorizations over the members of an open cover of `O`. -/
theorem of_iSup {ι : Type} {V : ι → Opens X} (hV : ⨆ i, V i = O) (ha : ∀ z, a.base z ∈ O)
    (H : ∀ i, RepresentsAnalytic s (V i) (preimageι a (V i) ≫ a)) : RepresentsAnalytic s O a where
  isAnalyticSpaceOver := isAnalyticSpaceOver_of_openCover fun x ↦ by
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (hV.ge (ha x))
    refine ⟨_, preimageι a (V i), inferInstance, ?_, ?_⟩
    · rwa [← base_mem_iff_mem_range_preimageι]
    · rw [← Category.assoc]
      exact (H i).isAnalyticSpaceOver
  base_mem := ha
  existsUnique {T} g hT hg := by
    have hcov : ∀ x : T, ∃ (i : ι) (y : T.restrict (preimage g (V i)).isOpenEmbedding),
        (preimageι g (V i)).base y = x := fun x ↦ by
      obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (hV.ge (hg x))
      exact ⟨i, ⟨x, hi⟩, rfl⟩
    have hTi (i : ι) : IsAnalyticSpaceOver 𝕜 _ ((preimageι g (V i) ≫ g) ≫ s) := by
      rw [Category.assoc]
      exact hT.of_isOpenImmersion _
    let k (i : ι) : T.restrict (preimage g (V i)).isOpenEmbedding ⟶ Z :=
      (H i).lift (preimageι g (V i) ≫ g) (hTi i) (fun x ↦ x.2) ≫ preimageι a (V i)
    have hk (i : ι) : k i ≫ a = preimageι g (V i) ≫ g :=
      (Category.assoc _ _ _).trans ((H i).lift_comp _ _ _)
    obtain ⟨f, hf, -⟩ := LocallyRingedSpace.GlueData.existsUnique_hom_of_openCover
      (fun i ↦ preimageι g (V i)) hcov k fun i j ↦ by
        refine eq_of_preimage (H i) (g := pullback.fst _ _ ≫ preimageι g (V i) ≫ g) ?_ ?_ ?_ ?_
        · rw [← Category.assoc, Category.assoc]
          exact hT.of_isOpenImmersion _
        · exact fun x ↦ ((pullback.fst (preimageι g (V i)) (preimageι g (V j))).base x).2
        · rw [Category.assoc, hk]
        · rw [Category.assoc, hk, pullback.condition_assoc]
    have hfa : f ≫ a = g :=
      LocallyRingedSpace.GlueData.hom_ext_of_openCover (fun i ↦ preimageι g (V i))
        (fun i ↦ inferInstance) hcov _ _ fun i ↦ by rw [← Category.assoc, hf, hk]
    refine ⟨f, hfa, fun f' hf' ↦ ?_⟩
    exact LocallyRingedSpace.GlueData.hom_ext_of_openCover (fun i ↦ preimageι g (V i))
      (fun i ↦ inferInstance) hcov _ _ fun i ↦ eq_of_preimage (H i) (hTi i) (fun x ↦ x.2)
        ((Category.assoc _ _ _).trans (congrArg _ hf'))
        ((Category.assoc _ _ _).trans (congrArg _ hfa))

end RepresentsAnalytic

section Glue

variable {X : LocallyRingedSpace.{0}} {s : X ⟶ specField 𝕜} {ι : Type} {O : ι → Opens X}
  {Z : ι → LocallyRingedSpace.{0}} {a : ∀ i, Z i ⟶ X} (H : ∀ i, RepresentsAnalytic s (O i) (a i))

open RepresentsAnalytic

/-- The part of `Zᵢ` over `Oⱼ`. -/
abbrev overlap (a : ∀ i, Z i ⟶ X) (O : ι → Opens X) (i j : ι) : LocallyRingedSpace.{0} :=
  (Z i).restrict (preimage (a i) (O j)).isOpenEmbedding

/-- The inclusion of the part of `Zᵢ` over `Oⱼ`. -/
abbrev overlapι (a : ∀ i, Z i ⟶ X) (O : ι → Opens X) (i j : ι) : overlap a O i j ⟶ Z i :=
  preimageι (a i) (O j)

include H in
/-- The part of `Zᵢ` over `Oⱼ` represents `Oᵢ ∩ Oⱼ`. -/
lemma representsAnalytic_overlap (i j : ι) :
    RepresentsAnalytic s (O i ⊓ O j) (overlapι a O i j ≫ a i) :=
  (H i).of_isOpenImmersion _ inf_le_left fun z ↦
    (and_iff_right ((H i).base_mem z)).trans (base_mem_iff_mem_range_preimageι (a i) (O j) z)

/-- The transition maps of the gluing data. -/
def overlapT (i j : ι) : overlap a O i j ⟶ overlap a O j i :=
  (representsAnalytic_overlap H j i).lift (overlapι a O i j ≫ a i)
    (representsAnalytic_overlap H i j).isAnalyticSpaceOver
    fun x ↦ ((representsAnalytic_overlap H i j).base_mem x).symm

@[reassoc]
lemma overlapT_comp (i j : ι) :
    overlapT H i j ≫ overlapι a O j i ≫ a j = overlapι a O i j ≫ a i :=
  (representsAnalytic_overlap H j i).lift_comp _ _ _

/-- The structure map of a triple overlap. -/
abbrev tripleMap (a : ∀ i, Z i ⟶ X) (O : ι → Opens X) (i j k : ι) :
    pullback (overlapι a O i j) (overlapι a O i k) ⟶ X :=
  pullback.fst _ _ ≫ overlapι a O i j ≫ a i

include H in
lemma isAnalyticSpaceOver_triple (i j k : ι) :
    IsAnalyticSpaceOver 𝕜 _ (tripleMap a O i j k ≫ s) := by
  rw [Category.assoc, Category.assoc, ← Category.assoc, ← Category.assoc]
  have := (H i).isAnalyticSpaceOver.of_isOpenImmersion
    (pullback.fst (overlapι a O i j) (overlapι a O i k) ≫ overlapι a O i j)
  simpa only [Category.assoc] using this

include H in
lemma tripleMap_mem (i j k : ι) (x : ↑(pullback (overlapι a O i j) (overlapι a O i k))) :
    (tripleMap a O i j k).base x ∈ O i ∧ (tripleMap a O i j k).base x ∈ O j ∧
      (tripleMap a O i j k).base x ∈ O k := by
  refine ⟨(H i).base_mem _, ((pullback.fst (overlapι a O i j) (overlapι a O i k)).base x).2, ?_⟩
  have e : tripleMap a O i j k = pullback.snd _ _ ≫ overlapι a O i k ≫ a i :=
    pullback.condition_assoc _
  rw [e]
  exact ((pullback.snd (overlapι a O i j) (overlapι a O i k)).base x).2

/-- The transition maps of the gluing data on triple overlaps. -/
def overlapT' (i j k : ι) : pullback (overlapι a O i j) (overlapι a O i k) ⟶
    pullback (overlapι a O j k) (overlapι a O j i) :=
  pullback.lift
    ((representsAnalytic_overlap H j k).lift (tripleMap a O i j k)
      (isAnalyticSpaceOver_triple H i j k)
      fun x ↦ ⟨(tripleMap_mem H i j k x).2.1, (tripleMap_mem H i j k x).2.2⟩)
    ((representsAnalytic_overlap H j i).lift (tripleMap a O i j k)
      (isAnalyticSpaceOver_triple H i j k)
      fun x ↦ ⟨(tripleMap_mem H i j k x).2.1, (tripleMap_mem H i j k x).1⟩)
    ((H j).hom_ext (isAnalyticSpaceOver_triple H i j k)
      ((Category.assoc _ _ _).trans (lift_comp _ _ _ _))
      ((Category.assoc _ _ _).trans (lift_comp _ _ _ _)))

@[reassoc]
lemma overlapT'_tripleMap (i j k : ι) :
    overlapT' H i j k ≫ tripleMap a O j k i = tripleMap a O i j k := by
  rw [overlapT', pullback.lift_fst_assoc]
  exact lift_comp _ _ _ _

/-- The gluing data of the spaces `Zᵢ` that represent the members of an open cover. -/
def representingGlueData : LocallyRingedSpace.GlueData where
  J := ι
  U := Z
  V ij := overlap a O ij.1 ij.2
  f i j := overlapι a O i j
  f_id i := by
    have hr : Set.range (show Z i ⟶ Z i from 𝟙 (Z i)).base ⊆ Set.range (overlapι a O i i).base := by
      rintro _ ⟨x, rfl⟩
      rw [← base_mem_iff_mem_range_preimageι]
      exact (H i).base_mem x
    refine ⟨LocallyRingedSpace.IsOpenImmersion.lift (overlapι a O i i) (𝟙 _) hr, ?_,
      LocallyRingedSpace.IsOpenImmersion.lift_fac _ _ _⟩
    rw [← cancel_mono (overlapι a O i i), Category.assoc,
      LocallyRingedSpace.IsOpenImmersion.lift_fac, Category.comp_id, Category.id_comp]
  f_open i j := inferInstance
  t i j := overlapT H i j
  t_id i := (representsAnalytic_overlap H i i).hom_ext
    (representsAnalytic_overlap H i i).isAnalyticSpaceOver (overlapT_comp H i i)
    (Category.id_comp _)
  t' i j k := overlapT' H i j k
  t_fac i j k := by
    refine (representsAnalytic_overlap H j i).hom_ext (isAnalyticSpaceOver_triple H i j k) ?_ ?_
    · rw [overlapT', pullback.lift_snd]
      exact lift_comp _ _ _ _
    · rw [Category.assoc, overlapT_comp]
  cocycle i j k := by
    rw [← cancel_mono (pullback.fst (overlapι a O i j) (overlapι a O i k)),
      ← cancel_mono (overlapι a O i j)]
    refine (H i).hom_ext (isAnalyticSpaceOver_triple H i j k) ?_ ?_
    · simp only [Category.assoc]
      exact (congrArg (fun z ↦ overlapT' H i j k ≫ overlapT' H j k i ≫ z)
        (overlapT'_tripleMap H k i j)).trans ((congrArg (fun z ↦ overlapT' H i j k ≫ z)
          (overlapT'_tripleMap H j k i)).trans (overlapT'_tripleMap H i j k))
    · simp only [Category.assoc, Category.id_comp]

/-- The canonical morphism from the glued space. -/
def representingGlued : (representingGlueData H).glued ⟶ X :=
  Multicoequalizer.desc _ _ a (by
    rintro ⟨i, j⟩
    exact (overlapT_comp H i j).symm.trans (Category.assoc _ _ _).symm)

@[reassoc]
lemma ι_representingGlued (i : ι) :
    (representingGlueData H).ι i ≫ representingGlued H = a i :=
  Multicoequalizer.π_desc (representingGlueData H).toGlueData.diagram _ _ _ i

/-- If the members `Oᵢ` of an open cover are represented by `Zᵢ`, the union is represented by the
space glued from the `Zᵢ`. -/
theorem representsAnalytic_representingGlued :
    RepresentsAnalytic s (⨆ i, O i) (representingGlued H) := by
  refine RepresentsAnalytic.of_iSup rfl ?_ fun i ↦ ?_
  · intro z
    obtain ⟨i, y, rfl⟩ := (representingGlueData H).ι_jointly_surjective z
    have e := congrArg (fun k : Z i ⟶ X ↦ k.base y) (ι_representingGlued H i)
    exact Opens.mem_iSup.mpr ⟨i, (congrArg (· ∈ O i) e).mpr ((H i).base_mem y)⟩
  · -- the part over `Oᵢ` is `Zᵢ`
    let j : Z i ⟶ (representingGlueData H).glued := (representingGlueData H).ι i
    have hj : LocallyRingedSpace.IsOpenImmersion j :=
      (representingGlueData H).ι_isOpenImmersion i
    have hja : j ≫ representingGlued H = a i := ι_representingGlued H i
    have hrange : Set.range (preimageι (representingGlued H) (O i)).base = Set.range j.base := by
      ext z
      rw [← base_mem_iff_mem_range_preimageι]
      constructor
      · intro hz
        obtain ⟨k, y, rfl⟩ := (representingGlueData H).ι_jointly_surjective z
        have e := congrArg (fun m : Z k ⟶ X ↦ m.base y) (ι_representingGlued H k)
        have hy : (a k).base y ∈ O i := (congrArg (· ∈ O i) e).mp hz
        refine ⟨((overlapT H k i) ≫ overlapι a O i k).base ⟨y, hy⟩, ?_⟩
        have e' := (representingGlueData H).glue_condition k i
        exact congrArg (fun m : overlap a O k i ⟶ _ ↦ m.base ⟨y, hy⟩)
          ((Category.assoc _ _ _).trans e')
      · rintro ⟨y, rfl⟩
        have e := congrArg (fun m : Z i ⟶ X ↦ m.base y) hja
        exact (congrArg (· ∈ O i) e).mpr ((H i).base_mem y)
    let e := LocallyRingedSpace.IsOpenImmersion.lift j (preimageι (representingGlued H) (O i))
      hrange.le
    let e' := LocallyRingedSpace.IsOpenImmersion.lift (preimageι (representingGlued H) (O i)) j
      hrange.ge
    have he : e ≫ j = preimageι (representingGlued H) (O i) :=
      LocallyRingedSpace.IsOpenImmersion.lift_fac _ _ hrange.le
    have he' : e' ≫ preimageι (representingGlued H) (O i) = j :=
      LocallyRingedSpace.IsOpenImmersion.lift_fac _ _ hrange.ge
    have hee' : e' ≫ e = 𝟙 _ := by
      rw [← cancel_mono j, Category.assoc, he, he', Category.id_comp]
    have hopen : LocallyRingedSpace.IsOpenImmersion e :=
      LocallyRingedSpace.IsOpenImmersion.isOpenImmersion_lift _ _ _
    have hea : preimageι (representingGlued H) (O i) ≫ representingGlued H = e ≫ a i := by
      rw [← he, Category.assoc, hja]
    rw [hea]
    exact (H i).of_isOpenImmersion e le_rfl fun z ↦ iff_of_true ((H i).base_mem z)
      ⟨e'.base z, congrArg (fun m : Z i ⟶ Z i ↦ m.base z) hee'⟩

/-- A union of represented opens is represented. -/
theorem exists_representsAnalytic_iSup
    (hO : ∀ i, ∃ (Z : LocallyRingedSpace.{0}) (a : Z ⟶ X), RepresentsAnalytic s (O i) a) :
    ∃ (Z : LocallyRingedSpace.{0}) (a : Z ⟶ X), RepresentsAnalytic s (⨆ i, O i) a := by
  choose Z a H using hO
  exact ⟨_, _, representsAnalytic_representingGlued H⟩

end Glue

section Pullback

/-- Let `X`, `Y`, `S` be schemes over `𝕜` with analytic spaces `X'`, `Y'`, `S'`. The analytic space
of `X ×_S Y` is the fibre product of `X'` and `Y'` over `S'`: for analytic spaces `T`, two morphisms
`T ⟶ X'`, `T ⟶ Y'` that agree in `S'` come from a unique morphism to it. -/
theorem existsUnique_lift_of_scheme {X Y S : Scheme.{0}} (f : X ⟶ S) (g : Y ⟶ S)
    (s : S.toLocallyRingedSpace ⟶ specField 𝕜) {X' Y' S' P' : LocallyRingedSpace.{0}}
    {φX : X' ⟶ X.toLocallyRingedSpace} {φY : Y' ⟶ Y.toLocallyRingedSpace}
    {φS : S' ⟶ S.toLocallyRingedSpace} {φP : P' ⟶ (pullback f g).toLocallyRingedSpace}
    (hX : RepresentsAnalytic (f.toLRSHom ≫ s) ⊤ φX) (hY : RepresentsAnalytic (g.toLRSHom ≫ s) ⊤ φY)
    (hP : RepresentsAnalytic ((pullback.fst f g).toLRSHom ≫ f.toLRSHom ≫ s) ⊤ φP)
    {f' : X' ⟶ S'} {g' : Y' ⟶ S'} (hf' : f' ≫ φS = φX ≫ f.toLRSHom)
    (hg' : g' ≫ φS = φY ≫ g.toLRSHom) {p : P' ⟶ X'} {q : P' ⟶ Y'}
    (hp : p ≫ φX = φP ≫ (pullback.fst f g).toLRSHom)
    (hq : q ≫ φY = φP ≫ (pullback.snd f g).toLRSHom)
    {T : LocallyRingedSpace.{0}} (t : T ⟶ specField 𝕜) (hT : IsAnalyticSpaceOver 𝕜 T t)
    (u : T ⟶ X') (v : T ⟶ Y') (hu : u ≫ φX ≫ f.toLRSHom ≫ s = t) (huv : u ≫ f' = v ≫ g') :
    ∃! w : T ⟶ P', w ≫ p = u ∧ w ≫ q = v := by
  have sq := Scheme.isPullback_toLRSHom f g
  have e : (u ≫ φX) ≫ f.toLRSHom = (v ≫ φY) ≫ g.toLRSHom := by
    rw [Category.assoc, Category.assoc, ← hf', ← hg', ← Category.assoc, huv, Category.assoc]
  let k := sq.lift (u ≫ φX) (v ≫ φY) e
  have hk₁ : k ≫ (pullback.fst f g).toLRSHom = u ≫ φX := sq.lift_fst _ _ _
  have hk₂ : k ≫ (pullback.snd f g).toLRSHom = v ≫ φY := sq.lift_snd _ _ _
  have hkt : k ≫ (pullback.fst f g).toLRSHom ≫ f.toLRSHom ≫ s = t := by
    rw [← Category.assoc, hk₁, Category.assoc, hu]
  have hkT : IsAnalyticSpaceOver 𝕜 T (k ≫ (pullback.fst f g).toLRSHom ≫ f.toLRSHom ≫ s) :=
    hkt ▸ hT
  have huT : IsAnalyticSpaceOver 𝕜 T ((u ≫ φX) ≫ f.toLRSHom ≫ s) := by
    rw [Category.assoc, hu]
    exact hT
  have hvT : IsAnalyticSpaceOver 𝕜 T ((v ≫ φY) ≫ g.toLRSHom ≫ s) := by
    rw [← Category.assoc, ← e, Category.assoc]
    exact huT
  refine ⟨hP.lift k hkT fun _ ↦ trivial, ⟨?_, ?_⟩, ?_⟩
  · refine hX.hom_ext huT ?_ rfl
    rw [Category.assoc, hp]
    exact (hP.lift_comp_assoc _ _ _ _).trans hk₁
  · refine hY.hom_ext hvT ?_ rfl
    rw [Category.assoc, hq]
    exact (hP.lift_comp_assoc _ _ _ _).trans hk₂
  · rintro w ⟨hw₁, hw₂⟩
    refine hP.hom_ext hkT (sq.hom_ext ?_ ?_) (hP.lift_comp _ _ _)
    · rw [hk₁, Category.assoc, ← hp, ← Category.assoc, hw₁]
    · rw [hk₂, Category.assoc, ← hq, ← Category.assoc, hw₂]

end Pullback

end AnalyticGeometry
