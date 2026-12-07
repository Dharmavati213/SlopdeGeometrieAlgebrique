/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXII.NormalExtensionLocal

/-!
# SGA 1, XII.5.4: a larger closed subset

Let `X` be an analytic space over `ℂ`, and `Y ⊆ Y'` closed analytic subsets without interior points. Let `U'` be a normal finite covering
of `X ∖ Y`. If the part of `U'` over `X ∖ Y'` extends to a normal finite covering of `X`, then so does `U'`
(`nonempty_normalExtension_of_larger`). So in XII.5.4 one may assume that `U'` is étale over `X ∖ Y`, as SGA says.

* `ExtendsOver.exists_iso`: two universal extensions over the same open subset are isomorphic.
* `exists_restrict_etale`: the part of `U'` over the open subset where it is étale.
* `grauertRemmertStatement_of_etale`: XII.5.4 for étale coverings implies XII.5.4.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace AlgebraicGeometry Topology Filter AnalyticGeometry
  LocallyRingedSpace

namespace SGA.SGA1.ExposeXII

section Iso

variable {X U' : LocallyRingedSpace.{0}} {s : X ⟶ specField ℂ} {r : U' ⟶ X} {Y : Set X} {hY : IsClosed Y} {W : Opens X}
  {Z Z' : LocallyRingedSpace.{0}} {a : Z ⟶ X} {a' : Z' ⟶ X} {τ : Z.restrict (partOver a hY).isOpenEmbedding ⟶ U'}
  {τ' : Z'.restrict (partOver a' hY).isOpenEmbedding ⟶ U'}

/-- Two universal extensions over the same open subset are isomorphic over `X`. -/
theorem ExtendsOver.exists_iso (H : ExtendsOver s r hY W a τ) (H' : ExtendsOver s r hY W a' τ') :
    ∃ e : Z ≅ Z', e.hom ≫ a' = a := by
  let f := H'.lift H.isDenseNormal H.base_mem τ H.comp
  let f' := H.lift H'.isDenseNormal H'.base_mem τ' H'.comp
  have hf : f ≫ a' = a := H'.lift_comp _ _ _ _
  have hf' : f' ≫ a = a' := H.lift_comp _ _ _ _
  have hfτ : partMap hY f a' a hf ≫ τ' = τ := H'.lift_part _ _ _ _
  have hfτ' : partMap hY f' a a' hf' ≫ τ = τ' := H.lift_part _ _ _ _
  refine ⟨⟨f, f', ?_, ?_⟩, hf⟩
  · refine H.hom_ext H.isDenseNormal (by rw [Category.assoc, hf', hf]) (Category.id_comp a) ?_
    rw [← partMap_comp hY f f' a a' a hf hf', Category.assoc, hfτ', hfτ, partMap_id, Category.id_comp]
  · refine H'.hom_ext H'.isDenseNormal (by rw [Category.assoc, hf, hf']) (Category.id_comp a') ?_
    rw [← partMap_comp hY f' f a' a a' hf' hf, Category.assoc, hfτ, hfτ', partMap_id, Category.id_comp]

end Iso

section Larger

variable {X U' : LocallyRingedSpace.{0}} {s : X ⟶ specField ℂ} {Y Y' : Set X}

/-- XII.5.4: **it is enough to extend the part of `U'` over a smaller open subset.** Let `Y ⊆ Y'` be closed analytic subsets of `X`
without interior points, and `U'` a normal finite covering of `X ∖ Y`. If the part of `U'` over `X ∖ Y'` extends to a normal finite
covering of `X`, then so does `U'`. (The inclusion `Y ⊆ Y'` follows from the other hypotheses, so it is not asked for.) -/
theorem nonempty_normalExtension_of_larger (hX : IsAnalyticSpaceOver ℂ X s) (hY : IsAnalyticSubset Y) (hY' : IsAnalyticSubset Y')
    (hint : interior Y' = ∅) [T2Space U'.toPresheafedSpace]
    (r₀ : U' ⟶ X.restrict (partOver (𝟙 X) hY.isClosed).isOpenEmbedding)
    (hU' : IsAnalyticSpaceOver ℂ U' ((r₀ ≫ partOverι (𝟙 X) hY.isClosed) ≫ s)) (hn : IsNormalSpace U') (hr₀ : IsFiniteCovering r₀)
    (hE : Nonempty (NormalExtension s (partOverι (r₀ ≫ partOverι (𝟙 X) hY.isClosed) hY'.isClosed ≫
      r₀ ≫ partOverι (𝟙 X) hY.isClosed) hY'.isClosed)) :
    Nonempty (NormalExtension s (r₀ ≫ partOverι (𝟙 X) hY.isClosed) hY.isClosed) := by
  obtain ⟨E⟩ := hE
  let ω₀ := partOverι (𝟙 X) hY.isClosed
  let r := r₀ ≫ ω₀
  let j := partOverι r hY'.isClosed
  have hω₀ : Set.range ω₀.base = Yᶜ := range_partOverι hY.isClosed (𝟙 X)
  let W : Opens X := ⟨Yᶜ, hY.isClosed.isOpen_compl⟩
  -- `U'` is an extension over the complement of `Y`
  have hY₁ : IsClosed (ω₀.base ⁻¹' Y') := hY'.isClosed.preimage ω₀.base.hom.continuous
  let i := partIso ω₀ hY'.isClosed hY₁ r₀
  have hi : i.inv ≫ j = partOverι r₀ hY₁ := partIso_inv_ι ω₀ hY'.isClosed hY₁ r₀
  let E₀ : NormalExtension (ω₀ ≫ s) (j ≫ r₀) hY₁ :=
    { X' := U'
      p := r₀
      t2 := inferInstance
      isAnalytic := by rw [← Category.assoc]; exact hU'
      isNormal := hn
      isFiniteCovering := hr₀
      e := i.symm
      e_comp := by rw [Iso.symm_hom, ← Category.assoc, hi] }
  have hjr : (j ≫ r₀) ≫ ω₀ = 𝟙 _ ≫ j ≫ r := by rw [Category.id_comp, Category.assoc]
  have hrange : Set.range (𝟙 (U'.restrict (partOver r hY'.isClosed).isOpenEmbedding) :
      U'.restrict (partOver r hY'.isClosed).isOpenEmbedding ⟶ _).base = (j ≫ r).base ⁻¹' Set.range ω₀.base := by
    ext z
    refine iff_of_true ⟨z, rfl⟩ ?_
    exact ⟨(j ≫ r₀).base z, rfl⟩
  have H₀ := extendsOver_of_normalExtension (r := j ≫ r) hX hY' hint ω₀ (𝟙 _) (j ≫ r₀) hjr hrange hY₁ E₀ (W := W) hω₀.symm
  -- so is the part of the extension over the complement of `Y`
  have hY₂ : IsClosed ((𝟙 X : X ⟶ X).base ⁻¹' Y') := hY'.isClosed
  obtain ⟨k, hk⟩ := exists_iso_of_range_eq (partOverι E.p hY₂) (partOverι E.p hY'.isClosed) (by
    rw [range_partOverι, range_partOverι]
    rfl)
  let E₂ : NormalExtension (𝟙 X ≫ s) (j ≫ r) hY₂ :=
    { X' := E.X'
      p := E.p
      t2 := E.t2
      isAnalytic := by rw [Category.id_comp]; exact E.isAnalytic
      isNormal := E.isNormal
      isFiniteCovering := E.isFiniteCovering
      e := k ≪≫ E.e
      e_comp := by rw [Iso.trans_hom, Category.assoc, E.e_comp, reassoc_of% hk] }
  have hrange₂ : Set.range (𝟙 (U'.restrict (partOver r hY'.isClosed).isOpenEmbedding) :
      U'.restrict (partOver r hY'.isClosed).isOpenEmbedding ⟶ _).base = (j ≫ r).base ⁻¹' Set.range (𝟙 X : X ⟶ X).base := by
    ext z
    exact iff_of_true ⟨z, rfl⟩ ⟨_, rfl⟩
  have H₂ := extendsOver_of_normalExtension (r := j ≫ r) hX hY' hint (𝟙 X) (𝟙 _) (j ≫ r)
    ((Category.comp_id _).trans (Category.id_comp _).symm) hrange₂ hY₂ E₂ (W := ⊤) (by
      ext z
      exact iff_of_true trivial ⟨z, rfl⟩)
  have hp : E.p ≫ 𝟙 X = E.p := Category.comp_id _
  have H₃ := H₂.of_isOpenImmersion (partOverι E.p hY.isClosed) (W' := W) le_top (fun z ↦ by
    rw [range_partOverι]
    rfl)
  obtain ⟨e, he⟩ := H₃.exists_iso H₀
  refine ⟨
    { X' := E.X'
      p := E.p
      t2 := E.t2
      isAnalytic := E.isAnalytic
      isNormal := E.isNormal
      isFiniteCovering := E.isFiniteCovering
      e := e
      e_comp := ?_ }⟩
  exact he.trans (congrArg _ hp)

end Larger

section Etale

/-- The base change of a finite map to an open subspace. -/
lemma isFiniteMap_of_cartesian {A B A₁ B₁ : LocallyRingedSpace.{0}} {p : A ⟶ B} (hp : IsFiniteMap p) (ω : B₁ ⟶ B)
    [hω : LocallyRingedSpace.IsOpenImmersion ω] (u : A₁ ⟶ A) [hu' : LocallyRingedSpace.IsOpenImmersion u] (p₁ : A₁ ⟶ B₁)
    (h : p₁ ≫ ω = u ≫ p) (hu : Set.range u.base = p.base ⁻¹' Set.range ω.base) : IsFiniteMap p₁ := by
  have hsq (z : A₁) : ω.base (p₁.base z) = p.base (u.base z) := base_congr h z
  have hωinj : Function.Injective ω.base := hω.base_open.injective
  have huinj : Function.Injective u.base := hu'.base_open.injective
  have huind : IsInducing u.base := hu'.base_open.isInducing
  refine isFiniteMap_of_isClosedMap _ (fun C hC ↦ ?_) fun x ↦ ?_
  · obtain ⟨D, hD, rfl⟩ := huind.isClosed_iff.mp hC
    have h1 : p₁.base '' (u.base ⁻¹' D) = ω.base ⁻¹' (p.base '' D) := by
      ext x
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact ⟨u.base z, hz, (hsq z).symm⟩
      · rintro ⟨y, hy, hyx⟩
        have hy' : y ∈ p.base ⁻¹' Set.range ω.base := ⟨x, hyx.symm⟩
        rw [← hu] at hy'
        obtain ⟨z, rfl⟩ := hy'
        refine ⟨z, hy, hωinj ?_⟩
        rw [hsq, hyx]
    rw [h1]
    exact (hp.1.isClosedMap D hD).preimage ω.base.hom.continuous
  · refine Set.Finite.subset ((hp.2 (ω.base x)).preimage huinj.injOn) ?_
    intro z hz
    have hz' : p₁.base z = x := hz
    change p.base (u.base z) = ω.base x
    rw [← hsq, hz']

/-- An open subspace of a Hausdorff space is Hausdorff. -/
lemma t2Space_restrict {A : LocallyRingedSpace.{0}} [T2Space A.toPresheafedSpace] (W : Opens A) :
    T2Space (A.restrict W.isOpenEmbedding).toPresheafedSpace :=
  T2Space.of_injective_continuous (f := (A.ofRestrict W.isOpenEmbedding).base)
    (fun _ _ h ↦ Subtype.ext h) (A.ofRestrict W.isOpenEmbedding).base.hom.continuous

/-- The union of two analytic subsets is analytic. -/
lemma isAnalyticSubset_union {X : LocallyRingedSpace.{0}} {Y Y' : Set X} (hY : IsAnalyticSubset Y) (hY' : IsAnalyticSubset Y') :
    IsAnalyticSubset (Y ∪ Y') := by
  intro x
  obtain ⟨W, hxW, k, a, ha⟩ := hY x
  obtain ⟨W', hxW', k', a', ha'⟩ := hY' x
  let e := finProdFinEquiv (m := k) (n := k')
  let b : Fin (k * k') → X.presheaf.obj (op (W ⊓ W')) := fun i ↦
    X.presheaf.map (homOfLE (inf_le_left : W ⊓ W' ≤ W)).op (a (e.symm i).1) *
      X.presheaf.map (homOfLE (inf_le_right : W ⊓ W' ≤ W')).op (a' (e.symm i).2)
  refine ⟨W ⊓ W', ⟨hxW, hxW'⟩, k * k', b, fun y hy ↦ ?_⟩
  have hb (i : Fin k) (i' : Fin k') : IsUnit (X.presheaf.germ (W ⊓ W') y hy (b (e (i, i')))) ↔
      IsUnit (X.presheaf.germ W y hy.1 (a i)) ∧ IsUnit (X.presheaf.germ W' y hy.2 (a' i')) := by
    simp only [b, Equiv.symm_apply_apply]
    rw [map_mul, TopCat.Presheaf.germ_res_apply, TopCat.Presheaf.germ_res_apply, IsUnit.mul_iff]
  constructor
  · rintro (h | h) i hu
    · obtain ⟨⟨i₁, i₂⟩, rfl⟩ := e.surjective i
      exact (ha y hy.1).mp h i₁ ((hb _ _).mp hu).1
    · obtain ⟨⟨i₁, i₂⟩, rfl⟩ := e.surjective i
      exact (ha' y hy.2).mp h i₂ ((hb _ _).mp hu).2
  · intro h
    by_contra hcon
    rw [Set.mem_union, not_or] at hcon
    have h1 := (ha y hy.1).not.mp hcon.1
    have h2 := (ha' y hy.2).not.mp hcon.2
    push Not at h1 h2
    obtain ⟨i₁, hi₁⟩ := h1
    obtain ⟨i₂, hi₂⟩ := h2
    exact h _ ((hb i₁ i₂).mpr ⟨hi₁, hi₂⟩)

variable {X U' : LocallyRingedSpace.{0}} {Y Y' : Set X}

/-- The part of a finite covering `U'` of `X ∖ Y` over `X ∖ Y'`, if `U'` is étale there. -/
lemma exists_restrict_etale (hY : IsClosed Y) (hY' : IsClosed Y') (r₀ : U' ⟶ X.restrict (partOver (𝟙 X) hY).isOpenEmbedding)
    (hr₀ : IsFiniteMap r₀) (hle : Y ⊆ Y')
    (het : ∀ z : U', (r₀ ≫ partOverι (𝟙 X) hY).base z ∉ Y' → ∃ (W : Opens U') (_ : z ∈ W),
      LocallyRingedSpace.IsOpenImmersion (U'.ofRestrict W.isOpenEmbedding ≫ r₀)) :
    ∃ r₁ : U'.restrict (partOver (r₀ ≫ partOverι (𝟙 X) hY) hY').isOpenEmbedding ⟶
      X.restrict (partOver (𝟙 X) hY').isOpenEmbedding,
      r₁ ≫ partOverι (𝟙 X) hY' = partOverι (r₀ ≫ partOverι (𝟙 X) hY) hY' ≫ r₀ ≫ partOverι (𝟙 X) hY ∧
        IsFiniteMap r₁ ∧ IsLocalIsomorphism r₁ := by
  let ω := partOverι (𝟙 X) hY'
  let ω₀ := partOverι (𝟙 X) hY
  let j := partOverι (r₀ ≫ ω₀) hY'
  have hω : Set.range ω.base = Y'ᶜ := range_partOverι hY' (𝟙 X)
  have hω₀ : Set.range ω₀.base = Yᶜ := range_partOverι hY (𝟙 X)
  have hj : Set.range j.base = (r₀ ≫ ω₀).base ⁻¹' Y'ᶜ := range_partOverι hY' _
  have hr : Set.range (j ≫ r₀ ≫ ω₀).base ⊆ Set.range ω.base := by
    rw [hω]
    rintro _ ⟨z, rfl⟩
    have h1 : j.base z ∈ Set.range j.base := ⟨z, rfl⟩
    rw [hj] at h1
    exact h1
  let r₁ := LocallyRingedSpace.IsOpenImmersion.lift ω (j ≫ r₀ ≫ ω₀) hr
  have hr₁ : r₁ ≫ ω = j ≫ r₀ ≫ ω₀ := LocallyRingedSpace.IsOpenImmersion.lift_fac _ _ _
  refine ⟨r₁, hr₁, ?_, ?_⟩
  · -- the open subspace `X ∖ Y'` of `X ∖ Y`
    have hωr : Set.range ω.base ⊆ Set.range ω₀.base := by
      rw [hω, hω₀]
      exact Set.compl_subset_compl.mpr hle
    let m := LocallyRingedSpace.IsOpenImmersion.lift ω₀ ω hωr
    have hm : m ≫ ω₀ = ω := LocallyRingedSpace.IsOpenImmersion.lift_fac _ _ _
    have hmo : LocallyRingedSpace.IsOpenImmersion m := LocallyRingedSpace.IsOpenImmersion.isOpenImmersion_lift _ _ _
    refine isFiniteMap_of_cartesian hr₀ m j r₁ ?_ ?_
    · rw [← cancel_mono ω₀, Category.assoc, hm, hr₁, Category.assoc]
    · rw [hj]
      ext z
      constructor
      · intro hz
        have h1 : ω₀.base (r₀.base z) ∈ Set.range ω.base := by
          rw [hω]
          exact hz
        obtain ⟨x, hx⟩ := h1
        refine ⟨x, (inferInstance : LocallyRingedSpace.IsOpenImmersion ω₀).base_open.injective ?_⟩
        exact (base_congr hm x).trans hx
      · rintro ⟨x, hx⟩
        have h1 : ω.base x ∈ Y'ᶜ := by
          rw [← hω]
          exact ⟨x, rfl⟩
        rw [← base_congr hm x, base_comp_apply, hx] at h1
        exact h1
  · intro z
    have hz : (r₀ ≫ ω₀).base (j.base z) ∉ Y' := by
      have h1 : j.base z ∈ Set.range j.base := ⟨z, rfl⟩
      rw [hj] at h1
      exact h1
    obtain ⟨W, hzW, hWo⟩ := het _ hz
    let W₁ : Opens (U'.restrict (partOver (r₀ ≫ ω₀) hY').isOpenEmbedding) := (Opens.map j.base).obj W
    refine ⟨W₁, hzW, ?_⟩
    let k := (U'.restrict (partOver (r₀ ≫ ω₀) hY').isOpenEmbedding).ofRestrict W₁.isOpenEmbedding
    have hkr : Set.range (k ≫ j).base ⊆ Set.range (U'.ofRestrict W.isOpenEmbedding).base := by
      have h0 : Set.range (U'.ofRestrict W.isOpenEmbedding).base = (W : Set U') :=
        TopologicalSpace.Opens.set_range_inclusion' W
      rw [h0]
      rintro _ ⟨x, rfl⟩
      exact x.2
    let l := LocallyRingedSpace.IsOpenImmersion.lift (U'.ofRestrict W.isOpenEmbedding) (k ≫ j) hkr
    have hl : l ≫ U'.ofRestrict W.isOpenEmbedding = k ≫ j := LocallyRingedSpace.IsOpenImmersion.lift_fac _ _ _
    have hlo : LocallyRingedSpace.IsOpenImmersion l := LocallyRingedSpace.IsOpenImmersion.isOpenImmersion_lift _ _ _
    have h1 : (k ≫ r₁) ≫ ω = l ≫ (U'.ofRestrict W.isOpenEmbedding ≫ r₀) ≫ ω₀ := by
      rw [Category.assoc, hr₁, Category.assoc, reassoc_of% hl]
    have h2 : LocallyRingedSpace.IsOpenImmersion (l ≫ (U'.ofRestrict W.isOpenEmbedding ≫ r₀) ≫ ω₀) := inferInstance
    have h3 : Set.range (l ≫ (U'.ofRestrict W.isOpenEmbedding ≫ r₀) ≫ ω₀).base ⊆ Set.range ω.base := by
      rw [← h1]
      rintro _ ⟨x, rfl⟩
      exact ⟨_, rfl⟩
    have h4 : k ≫ r₁ = LocallyRingedSpace.IsOpenImmersion.lift ω (l ≫ (U'.ofRestrict W.isOpenEmbedding ≫ r₀) ≫ ω₀) h3 :=
      LocallyRingedSpace.IsOpenImmersion.lift_uniq ω _ h3 _ h1
    change LocallyRingedSpace.IsOpenImmersion (k ≫ r₁)
    rw [h4]
    exact LocallyRingedSpace.IsOpenImmersion.isOpenImmersion_lift _ _ _

/-- XII.5.4 for étale coverings (statement only): let `X` be a normal analytic space over `ℂ`, `Y` a closed analytic subset with dense
complement `U`, and `U'` a finite étale covering of `U`. Then `U'` extends to a normal finite covering of `X`. -/
def GrauertRemmertEtaleStatement : Prop :=
  ∀ (X : LocallyRingedSpace.{0}) (s : X ⟶ specField ℂ), IsAnalyticSpaceOver ℂ X s → T2Space X.toPresheafedSpace →
    IsNormalSpace X → ∀ (Y : Set X) (hY : IsAnalyticSubset Y), Dense Yᶜ →
      ∀ (U' : LocallyRingedSpace.{0}) (r : U' ⟶ X.restrict (partOver (𝟙 X) hY.isClosed).isOpenEmbedding),
        T2Space U'.toPresheafedSpace → IsFiniteMap r → IsLocalIsomorphism r →
          Nonempty (NormalExtension s (r ≫ partOverι (𝟙 X) hY.isClosed) hY.isClosed)

/-- XII.5.4: **it is enough to treat étale coverings.** -/
theorem grauertRemmertStatement_of_etale (h : GrauertRemmertEtaleStatement) : GrauertRemmertStatement := by
  intro X s hX hT2 hn Y hY hdense U' r₀ hU'T2 hU' hU'n hr₀ S hS hSint het
  have hYS : IsAnalyticSubset (Y ∪ S) := isAnalyticSubset_union hY hS
  have hint : interior (Y ∪ S) = ∅ := by
    rw [interior_union_isClosed_of_interior_empty hY.isClosed hSint]
    exact interior_eq_empty_iff_dense_compl.mpr hdense
  obtain ⟨r₁, hr₁, hfin, hl⟩ := exists_restrict_etale hY.isClosed hYS.isClosed r₀ hr₀.isFiniteMap Set.subset_union_left
    fun z hz ↦ het z fun hzS ↦ hz (Or.inr hzS)
  have hT2' := t2Space_restrict (partOver (r₀ ≫ partOverι (𝟙 X) hY.isClosed) hYS.isClosed)
  have hE := h X s hX hT2 hn (Y ∪ S) hYS (interior_eq_empty_iff_dense_compl.mp hint) _ r₁ hT2' hfin hl
  rw [hr₁] at hE
  exact nonempty_normalExtension_of_larger hX hY hYS hint r₀ hU' hU'n hr₀ hE

end Etale

end SGA.SGA1.ExposeXII
