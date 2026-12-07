/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeIX.PinchingRationalCurve
import SGA.SGA1.ExposeXI.UnirationalVarieties

/-!
# Two simply connected subschemes that meet in one or two points (for SGA 1, X.2.5)

Let `X` be a scheme that is the union of two simply connected closed subschemes `Z₁` and `Z₂`.

* `isSimplyConnected_of_union`: if `Z₁` and `Z₂` meet in exactly one point, then `X` is simply connected.
* `nonempty_freeProfiniteGroup_equiv_of_union`: if `X` is of finite type over an algebraically closed
  field, `Z₁` and `Z₂` are proper, and they meet in exactly two points, then the fundamental group of `X`
  is the free profinite group on one generator, i.e. `ẑ`.

X.2.5 uses this when `Z₁` and `Z₂` are rational curves.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry PreGaloisCategory

namespace SGA.SGA1.ExposeXI

open ExposeV (FEt)
open ExposeIX (centre centre_comp)

section OnePoint

variable {X Z₁ Z₂ : Scheme.{u}}

/-- Let `ℓ` be a lift of a closed immersion `j : Z ⟶ X` to an étale covering `Y` of `X`. The part of `Y`
over `Z` that is not in the image of `ℓ` is closed. -/
lemma isClosed_preimage_diff_range {Y : Scheme.{u}} (f : Y ⟶ X) [IsFinite f] [Etale f] {Z : Scheme.{u}}
    (j : Z ⟶ X) [IsClosedImmersion j] (ℓ : Z ⟶ Y) (h : ℓ ≫ f = j) :
    IsClosed ((f ⁻¹' Set.range j) \ Set.range ℓ) := by
  let σ : Z ⟶ pullback f j := pullback.lift ℓ (𝟙 Z) (by rw [h, Category.id_comp])
  have hσ : σ ≫ pullback.snd f j = 𝟙 Z := pullback.lift_snd _ _ _
  have hσ' : σ ≫ pullback.fst f j = ℓ := pullback.lift_fst _ _ _
  have het : Etale σ := by
    have : Etale (σ ≫ pullback.snd f j) := by rw [hσ]; infer_instance
    exact Etale.of_comp σ (pullback.snd f j)
  have ho : IsOpen (Set.range σ) := σ.isOpenMap.isOpen_range
  have hinj : Function.Injective (pullback.fst f j) :=
    (pullback.fst f j).isClosedEmbedding.injective
  have he : (f ⁻¹' Set.range j) \ Set.range ℓ = pullback.fst f j '' (Set.range σ)ᶜ := by
    rw [Set.image_compl_eq_range_sdiff_image hinj, ← Set.range_comp, Scheme.Pullback.range_fst]
    congr 1
    rw [← hσ']
    rfl
  rw [he]
  exact (pullback.fst f j).isClosedEmbedding.isClosedMap _ ho.isClosed_compl

/-- Let `X` be the union of two simply connected closed subschemes that meet in exactly one point. Then `X`
is simply connected. -/
theorem isSimplyConnected_of_union (j₁ : Z₁ ⟶ X) (j₂ : Z₂ ⟶ X) [IsClosedImmersion j₁]
    [IsClosedImmersion j₂] (h₁ : IsSimplyConnected Z₁) (h₂ : IsSimplyConnected Z₂)
    (hcov : Set.range j₁ ∪ Set.range j₂ = Set.univ) (s : X) (hs : Set.range j₁ ∩ Set.range j₂ = {s}) :
    IsSimplyConnected X := by
  have c₁ := h₁.1
  have c₂ := h₂.1
  have hs' : s ∈ Set.range j₁ ∩ Set.range j₂ := by rw [hs]; rfl
  obtain ⟨⟨z₁, hz₁⟩, z₂, hz₂⟩ := hs'
  have hcX : ConnectedSpace X := by
    rw [connectedSpace_iff_univ, ← hcov]
    exact (isConnected_range j₁.continuous).union ⟨s, ⟨z₁, hz₁⟩, z₂, hz₂⟩
      (isConnected_range j₂.continuous)
  -- a geometric point at `s`, and its lifts to the two subschemes
  let Ω := AlgebraicClosure (X.residueField s)
  let t : Spec (.of Ω) ⟶ X := ExposeV.geometricPointAt X s
  have ht : centre t = s := ExposeIX.ComponentPoints.centre_geometricPointAt X s
  obtain ⟨u₁, hu₁, hc₁⟩ := ExposeIX.exists_geometricPoint j₁ t z₁ (hz₁.trans ht.symm)
  obtain ⟨u₂, hu₂, hc₂⟩ := ExposeIX.exists_geometricPoint j₂ t z₂ (hz₂.trans ht.symm)
  rw [isSimplyConnected_iff_subsingleton Ω t]
  let F := FEt.fiber Ω t
  have key (Y : FEt X) (hY : IsConnected Y) : Subsingleton (F.obj Y) := by
    have hYc : ConnectedSpace Y.left := FEt.connectedSpace_of_isConnected Y
    have : IsFinite (Y.hom : Y.left ⟶ X) := Y.prop.1
    have : Etale (Y.hom : Y.left ⟶ X) := Y.prop.2
    -- two lifts through the same geometric point
    have lift₁ (y : F.obj Y) : ∃ ℓ : Z₁ ⟶ Y.left, ℓ ≫ Y.hom = j₁ ∧ FEt.fiberPoint Ω y = u₁ ≫ ℓ := by
      obtain ⟨ℓ, h1, h2⟩ := exists_lift_of_isSimplyConnected h₁ j₁ Y Ω u₁
        ((FEt.fiberCongr Ω hu₁.symm).hom.app Y y)
      exact ⟨ℓ, h1, (FEt.fiberPoint_fiberCongr Ω hu₁.symm Y y).symm.trans h2⟩
    have lift₂ (y : F.obj Y) : ∃ ℓ : Z₂ ⟶ Y.left, ℓ ≫ Y.hom = j₂ ∧ FEt.fiberPoint Ω y = u₂ ≫ ℓ := by
      obtain ⟨ℓ, h1, h2⟩ := exists_lift_of_isSimplyConnected h₂ j₂ Y Ω u₂
        ((FEt.fiberCongr Ω hu₂.symm).hom.app Y y)
      exact ⟨ℓ, h1, (FEt.fiberPoint_fiberCongr Ω hu₂.symm Y y).symm.trans h2⟩
    obtain ⟨y⟩ := nonempty_fiber_of_isConnected F Y
    obtain ⟨ℓ₁, e₁, p₁⟩ := lift₁ y
    obtain ⟨ℓ₂, e₂, p₂⟩ := lift₂ y
    have hp : u₁ ≫ ℓ₁ = u₂ ≫ ℓ₂ := p₁.symm.trans p₂
    have hpt : ℓ₁ z₁ = ℓ₂ z₂ := by rw [← hc₁, ← hc₂, ← centre_comp, ← centre_comp, hp]
    have hℓ₁ : IsClosedImmersion ℓ₁ := by
      have : IsClosedImmersion (ℓ₁ ≫ Y.hom) := by rw [e₁]; infer_instance
      exact IsClosedImmersion.of_comp ℓ₁ (Y.hom : Y.left ⟶ X)
    have hℓ₂ : IsClosedImmersion ℓ₂ := by
      have : IsClosedImmersion (ℓ₂ ≫ Y.hom) := by rw [e₂]; infer_instance
      exact IsClosedImmersion.of_comp ℓ₂ (Y.hom : Y.left ⟶ X)
    have app₁ (z : Z₁) : Y.hom (ℓ₁ z) = j₁ z := by
      rw [← Scheme.Hom.comp_apply, e₁]
    have app₂ (z : Z₂) : Y.hom (ℓ₂ z) = j₂ z := by
      rw [← Scheme.Hom.comp_apply, e₂]
    -- the union of the two lifts is open and closed
    have hcl : IsClosed (Set.range ℓ₁ ∪ Set.range ℓ₂) :=
      ℓ₁.isClosedEmbedding.isClosed_range.union ℓ₂.isClosedEmbedding.isClosed_range
    have hcompl : (Set.range ℓ₁ ∪ Set.range ℓ₂)ᶜ =
        ((Y.hom ⁻¹' Set.range j₁) \ Set.range ℓ₁) ∪ ((Y.hom ⁻¹' Set.range j₂) \ Set.range ℓ₂) := by
      ext x
      constructor
      · intro hx
        rw [Set.mem_compl_iff, Set.mem_union, not_or] at hx
        rcases (hcov.symm ▸ Set.mem_univ (Y.hom x) : Y.hom x ∈ Set.range j₁ ∪ Set.range j₂) with h | h
        · exact Or.inl ⟨h, hx.1⟩
        · exact Or.inr ⟨h, hx.2⟩
      · have honly : ∀ x : Y.left, Y.hom x ∈ Set.range j₁ → Y.hom x ∈ Set.range j₂ → Y.hom x = s :=
          fun x a b ↦ hs.subset ⟨a, b⟩
        rintro (⟨hx, hx'⟩ | ⟨hx, hx'⟩) (h | h)
        · exact hx' h
        · obtain ⟨z, rfl⟩ := h
          have h1 := honly _ hx ⟨z, (app₂ z).symm⟩
          rw [app₂, ← hz₂] at h1
          obtain rfl := j₂.isClosedEmbedding.injective h1
          exact hx' ⟨z₁, hpt⟩
        · obtain ⟨z, rfl⟩ := h
          have h1 := honly _ ⟨z, (app₁ z).symm⟩ hx
          rw [app₁, ← hz₁] at h1
          obtain rfl := j₁.isClosedEmbedding.injective h1
          exact hx' ⟨z₂, hpt.symm⟩
        · exact hx' h
    have hop : IsOpen (Set.range ℓ₁ ∪ Set.range ℓ₂) := by
      rw [← isClosed_compl_iff, hcompl]
      exact (isClosed_preimage_diff_range (Y.hom : Y.left ⟶ X) j₁ ℓ₁ e₁).union
        (isClosed_preimage_diff_range (Y.hom : Y.left ⟶ X) j₂ ℓ₂ e₂)
    have huniv : Set.range ℓ₁ ∪ Set.range ℓ₂ = Set.univ :=
      IsClopen.eq_univ ⟨hcl, hop⟩ ⟨ℓ₁ z₁, Or.inl ⟨z₁, rfl⟩⟩
    -- every geometric point over `t` is the one we started with
    have hall (y' : F.obj Y) : y' = y := by
      refine FEt.fiber_ext_point Ω ?_
      have hy' : FEt.fiberPoint Ω y' ≫ Y.hom = t := FEt.fiberPoint_comp Ω y'
      rcases (huniv.symm ▸ Set.mem_univ (centre (FEt.fiberPoint Ω y')) :
        centre (FEt.fiberPoint Ω y') ∈ Set.range ℓ₁ ∪ Set.range ℓ₂) with ⟨z, hz⟩ | ⟨z, hz⟩
      · obtain ⟨w, hw, -⟩ := ExposeIX.exists_geometricPoint ℓ₁ _ z hz
        have : w = u₁ := by
          rw [← cancel_mono j₁, hu₁, ← hy', ← hw, Category.assoc, e₁]
        rw [← hw, this, p₁]
      · obtain ⟨w, hw, -⟩ := ExposeIX.exists_geometricPoint ℓ₂ _ z hz
        have : w = u₂ := by
          rw [← cancel_mono j₂, hu₂, ← hy', ← hw, Category.assoc, e₂]
        rw [← hw, this, p₂]
    exact ⟨fun a b ↦ (hall a).trans (hall b).symm⟩
  exact ⟨fun σ τ ↦ by
    rw [ExposeV.aut_eq_one_of_forall_isConnected F key σ,
      ExposeV.aut_eq_one_of_forall_isConnected F key τ]⟩

end OnePoint

section TwoPoints

/-- The image of the disjoint union of two closed subschemes of `T`: a closed subscheme `S'` of `T` with
closed immersions from both, which are jointly surjective. -/
lemma exists_union {T Z₁ Z₂ : Scheme.{u}} (a : Z₁ ⟶ T) (b : Z₂ ⟶ T) [IsClosedImmersion a]
    [IsClosedImmersion b] : ∃ (S' : Scheme.{u}) (i : S' ⟶ T) (a' : Z₁ ⟶ S') (b' : Z₂ ⟶ S'),
      IsClosedImmersion i ∧ IsClosedImmersion a' ∧ IsClosedImmersion b' ∧ a' ≫ i = a ∧ b' ≫ i = b ∧
        Set.range a' ∪ Set.range b' = Set.univ := by
  let c : Z₁ ⨿ Z₂ ⟶ T := coprod.desc a b
  have hi : IsClosedImmersion c.imageι := inferInstance
  have hc : c.toImage ≫ c.imageι = c := c.toImage_imageι
  have ha : (coprod.inl ≫ c.toImage) ≫ c.imageι = a := by
    rw [Category.assoc, hc, coprod.inl_desc]
  have hb : (coprod.inr ≫ c.toImage) ≫ c.imageι = b := by
    rw [Category.assoc, hc, coprod.inr_desc]
  have ha' : IsClosedImmersion (coprod.inl ≫ c.toImage) := by
    have : IsClosedImmersion ((coprod.inl ≫ c.toImage) ≫ c.imageι) := by rw [ha]; infer_instance
    exact IsClosedImmersion.of_comp _ c.imageι
  have hb' : IsClosedImmersion (coprod.inr ≫ c.toImage) := by
    have : IsClosedImmersion ((coprod.inr ≫ c.toImage) ≫ c.imageι) := by rw [hb]; infer_instance
    exact IsClosedImmersion.of_comp _ c.imageι
  refine ⟨c.image, c.imageι, coprod.inl ≫ c.toImage, coprod.inr ≫ c.toImage, hi, ha', hb', ha, hb, ?_⟩
  have hun : Set.range (coprod.inl : Z₁ ⟶ Z₁ ⨿ Z₂) ∪ Set.range (coprod.inr : Z₂ ⟶ Z₁ ⨿ Z₂) = Set.univ :=
    (isCompl_range_inl_inr Z₁ Z₂).sup_eq_top
  have hcl : IsClosed (Set.range (coprod.inl ≫ c.toImage) ∪ Set.range (coprod.inr ≫ c.toImage)) :=
    (coprod.inl ≫ c.toImage).isClosedEmbedding.isClosed_range.union
      (coprod.inr ≫ c.toImage).isClosedEmbedding.isClosed_range
  have hr : Set.range (coprod.inl ≫ c.toImage) ∪ Set.range (coprod.inr ≫ c.toImage) =
      Set.range c.toImage := by
    rw [← Set.image_univ (f := c.toImage), ← hun, Set.image_union, ← Set.range_comp, ← Set.range_comp]
    rfl
  rw [hr] at hcl ⊢
  have hqc : QuasiCompact c := inferInstance
  have hd : DenseRange c.toImage := c.toImage.denseRange
  rw [← hcl.closure_eq, hd.closure_range]

/-- Let `a'` and `b'` be jointly surjective, and let their composites with `g` be closed immersions. If `g`
is proper, it is finite. -/
lemma isFinite_of_union {S' X Z₁ Z₂ : Scheme.{u}} (g : S' ⟶ X) [IsProper g] (a' : Z₁ ⟶ S')
    (b' : Z₂ ⟶ S') (hun : Set.range a' ∪ Set.range b' = Set.univ) [IsClosedImmersion (a' ≫ g)]
    [IsClosedImmersion (b' ≫ g)] : IsFinite g := by
  have : LocallyQuasiFinite g := by
    rw [locallyQuasiFinite_iff_finite_preimage_singleton]
    intro x
    have hfin : ∀ {Z : Scheme.{u}} (c : Z ⟶ S') [IsClosedImmersion (c ≫ g)],
        (c '' ((c ≫ g) ⁻¹' {x})).Finite := fun c _ ↦
      (Set.Subsingleton.finite fun p hp q hq ↦
        (c ≫ g).isClosedEmbedding.injective (hp.trans hq.symm)).image _
    refine ((hfin a').union (hfin b')).subset fun p hp ↦ ?_
    rcases (hun.symm ▸ Set.mem_univ p : p ∈ Set.range a' ∪ Set.range b') with ⟨z, rfl⟩ | ⟨z, rfl⟩
    · exact Or.inl ⟨z, by rwa [Set.mem_preimage, Scheme.Hom.comp_apply], rfl⟩
    · exact Or.inr ⟨z, by rwa [Set.mem_preimage, Scheme.Hom.comp_apply], rfl⟩
  exact IsFinite.of_isProper_of_locallyQuasiFinite g

variable {k : Type u} [Field k] [IsAlgClosed k] {X Z₁ Z₂ : Scheme.{u}} (τ : X ⟶ Spec (.of k))
  [LocallyOfFiniteType τ]

/-- **X.2.5, two curves that meet in two points.** Let `X` be locally of finite type over an algebraically
closed field, and the union of two simply connected closed subschemes `Z₁` and `Z₂` that meet in exactly
two points, both closed. Suppose that `Z₁` is proper. Then the fundamental group of `X` is the free
profinite group on one generator, i.e. `ẑ`.

The proof separates one of the two points: in `X × Z₁` we take the union `S'` of the graph of the inclusion
of `Z₁` and of `Z₂ × {s₀}`. The two parts of `S'` meet in one point, so `S'` is simply connected, and `X`
is obtained from `S'` by identifying two points (IX.5.4). -/
theorem nonempty_freeProfiniteGroup_equiv_of_union (j₁ : Z₁ ⟶ X) (j₂ : Z₂ ⟶ X) [IsClosedImmersion j₁]
    [IsClosedImmersion j₂] [IsProper (j₁ ≫ τ)] (h₁ : IsSimplyConnected Z₁) (h₂ : IsSimplyConnected Z₂)
    (hcov : Set.range j₁ ∪ Set.range j₂ = Set.univ) (s₀ s₁ : X) (hne : s₀ ≠ s₁)
    (hs : Set.range j₁ ∩ Set.range j₂ = {s₀, s₁}) (c₀ : IsClosed ({s₀} : Set X))
    (c₁ : IsClosed ({s₁} : Set X)) (Ω : Type u) [Field Ω] [IsSepClosed Ω] (t : Spec (.of Ω) ⟶ X) :
    Nonempty (ExposeIX.FreeProfiniteGroup (ULift.{u} (Fin 1)) ≃ₜ*
      ExposeV.etaleFundamentalGroup Ω t) := by
  have hN : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian τ
  obtain ⟨⟨z₀, hz₀⟩, w₀, hw₀⟩ : s₀ ∈ Set.range j₁ ∩ Set.range j₂ := by rw [hs]; simp
  obtain ⟨⟨z₁, hz₁⟩, w₁, hw₁⟩ : s₁ ∈ Set.range j₁ ∩ Set.range j₂ := by rw [hs]; simp
  -- the point `s₀` as a point of `Z₁` with values in `k`
  have cz : IsClosed ({z₀} : Set Z₁) := by
    have : ({z₀} : Set Z₁) = j₁ ⁻¹' {s₀} := by
      ext z
      rw [Set.mem_singleton_iff, Set.mem_preimage, Set.mem_singleton_iff, ← hz₀]
      exact j₁.isClosedEmbedding.injective.eq_iff.symm
    rw [this]
    exact c₀.preimage j₁.continuous
  let σ : Spec (.of k) ⟶ Z₁ := pointOfClosedPoint (j₁ ≫ τ) z₀ cz
  have hσ : σ ≫ j₁ ≫ τ = 𝟙 _ := pointOfClosedPoint_comp _ _ _
  have hσ₀ (x) : σ x = z₀ := pointOfClosedPoint_apply _ _ _ x
  have hσi : IsClosedImmersion σ := by
    have : IsClosedImmersion (σ ≫ j₁ ≫ τ) := by rw [hσ]; infer_instance
    exact IsClosedImmersion.of_comp σ (j₁ ≫ τ)
  -- the two closed subschemes of `X × Z₁`
  let q := pullback.fst τ (j₁ ≫ τ)
  let a : Z₁ ⟶ pullback τ (j₁ ≫ τ) := pullback.lift j₁ (𝟙 _) (by rw [Category.id_comp])
  let b : Z₂ ⟶ pullback τ (j₁ ≫ τ) := pullback.lift j₂ ((j₂ ≫ τ) ≫ σ) (by
    rw [Category.assoc (j₂ ≫ τ), hσ, Category.comp_id])
  have ha₁ : a ≫ q = j₁ := pullback.lift_fst _ _ _
  have ha₂ : a ≫ pullback.snd τ (j₁ ≫ τ) = 𝟙 _ := pullback.lift_snd _ _ _
  have hb₁ : b ≫ q = j₂ := pullback.lift_fst _ _ _
  have hb₂ : b ≫ pullback.snd τ (j₁ ≫ τ) = (j₂ ≫ τ) ≫ σ := pullback.lift_snd _ _ _
  have ha : IsClosedImmersion a := by
    have : IsClosedImmersion (a ≫ q) := by rw [ha₁]; infer_instance
    exact IsClosedImmersion.of_comp a q
  have hb : IsClosedImmersion b := by
    have : IsClosedImmersion (b ≫ q) := by rw [hb₁]; infer_instance
    exact IsClosedImmersion.of_comp b q
  obtain ⟨S', i, a', b', hi, ha', hb', ea, eb, hun⟩ := exists_union a b
  let g : S' ⟶ X := i ≫ q
  let r : S' ⟶ Z₁ := i ≫ pullback.snd τ (j₁ ≫ τ)
  have ga : a' ≫ g = j₁ := by rw [← ha₁, ← ea, Category.assoc]
  have gb : b' ≫ g = j₂ := by rw [← hb₁, ← eb, Category.assoc]
  have ra : a' ≫ r = 𝟙 _ := by rw [← ha₂, ← ea, Category.assoc]
  have rb : b' ≫ r = (j₂ ≫ τ) ≫ σ := by rw [← hb₂, ← eb, Category.assoc]
  have hext {W : Scheme.{u}} {u v : W ⟶ S'} (h1 : u ≫ g = v ≫ g) (h2 : u ≫ r = v ≫ r) : u = v := by
    rw [← cancel_mono i]
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, Category.assoc]; exact h1
    · rw [Category.assoc, Category.assoc]; exact h2
  -- `S'` is simply connected
  have hrb (w : Z₂) : r (b' w) = z₀ := by
    rw [← Scheme.Hom.comp_apply, rb, Scheme.Hom.comp_apply, hσ₀]
  have hra (z : Z₁) : r (a' z) = z := by
    rw [← Scheme.Hom.comp_apply, ra]
    rfl
  obtain ⟨ρ, hρ, hρc⟩ := ExposeIX.exists_geometricPoint j₂ (σ ≫ j₁) w₀ (by
    rw [hw₀, centre_comp]
    exact ((congrArg j₁ (hσ₀ _)).trans hz₀).symm)
  have hmeet : Set.range a' ∩ Set.range b' = {a' z₀} := by
    refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨⟨z, rfl⟩, w, hw⟩
      have h1 := hrb w
      rw [hw, hra] at h1
      rw [h1]
      rfl
    · rintro _ rfl
      have h1 : ρ ≫ b' = σ ≫ a' := by
        refine hext ?_ ?_
        · rw [Category.assoc, Category.assoc, ga, gb, hρ]
        · rw [Category.assoc, Category.assoc, ra, rb, Category.comp_id, ← Category.assoc,
            ← Category.assoc, hρ, Category.assoc σ, hσ, Category.id_comp]
      refine ⟨⟨z₀, rfl⟩, centre ρ, ?_⟩
      rw [← centre_comp, h1, centre_comp]
      exact congrArg a' (hσ₀ _)
  have hS' : IsSimplyConnected S' := isSimplyConnected_of_union a' b' h₁ h₂ hun (a' z₀) hmeet
  have : ConnectedSpace S' := hS'.1
  have hgp : IsProper g := inferInstance
  have : IsClosedImmersion (a' ≫ g) := by rw [ga]; infer_instance
  have : IsClosedImmersion (b' ≫ g) := by rw [gb]; infer_instance
  have hgf : IsFinite g := isFinite_of_union g a' b' hun
  have hgs : Surjective g := ⟨fun x ↦ by
    rcases (hcov.symm ▸ Set.mem_univ x : x ∈ Set.range j₁ ∪ Set.range j₂) with ⟨z, rfl⟩ | ⟨z, rfl⟩
    · exact ⟨a' z, by rw [← Scheme.Hom.comp_apply, ga]⟩
    · exact ⟨b' z, by rw [← Scheme.Hom.comp_apply, gb]⟩⟩
  -- every geometric point of `S'` lies in one of the two parts
  have hsplit {L : Type u} [Field L] [IsAlgClosed L] (p : Spec (.of L) ⟶ S') :
      (∃ u : Spec (.of L) ⟶ Z₁, u ≫ a' = p) ∨ ∃ u : Spec (.of L) ⟶ Z₂, u ≫ b' = p := by
    rcases (hun.symm ▸ Set.mem_univ (centre p) : centre p ∈ Set.range a' ∪ Set.range b') with
      ⟨z, hz⟩ | ⟨z, hz⟩
    · obtain ⟨u, hu, -⟩ := ExposeIX.exists_geometricPoint a' p z hz
      exact Or.inl ⟨u, hu⟩
    · obtain ⟨u, hu, -⟩ := ExposeIX.exists_geometricPoint b' p z hz
      exact Or.inr ⟨u, hu⟩
  have hsep : IsSepClosed (X.residueField s₁) := by
    have e := (residueFieldIsoBase τ s₁ c₁).commRingCatIsoToRingEquiv
    have : IsAlgClosed (X.residueField s₁) := IsAlgClosed.of_ringEquiv k _ e.symm
    infer_instance
  -- a geometric point of `X` at `s₀` is a multiple of the rational point `s₀`
  have hpt {L : Type u} [Field L] [IsAlgClosed L] (p : Spec (.of L) ⟶ X) (hp : centre p = s₀) :
      p = (p ≫ τ) ≫ σ ≫ j₁ := by
    have : IsClosedImmersion (σ ≫ j₁) := inferInstance
    obtain ⟨v, hv, -⟩ := ExposeIX.exists_geometricPoint (σ ≫ j₁) p default (by
      rw [hp, Scheme.Hom.comp_apply, hσ₀, hz₀])
    have : v = p ≫ τ := by
      rw [← hv, Category.assoc, Category.assoc, hσ, Category.comp_id]
    rw [← this, hv]
  -- the number of geometric points over a point
  have hcard : ∀ s ≠ s₁, ExposeIX.geometricFibreCard g s = 1 := by
    intro s hs₁
    have ht : centre (ExposeV.geometricPointAt X s) = s :=
      ExposeIX.ComponentPoints.centre_geometricPointAt X s
    obtain ⟨y, hy⟩ := hgs.surj s
    obtain ⟨x, hx, -⟩ := ExposeIX.exists_geometricPoint g (ExposeV.geometricPointAt X s) y
      (hy.trans ht.symm)
    have hmix (u : Spec (.of (AlgebraicClosure (X.residueField s))) ⟶ Z₁)
        (v : Spec (.of (AlgebraicClosure (X.residueField s))) ⟶ Z₂)
        (hu : u ≫ j₁ = ExposeV.geometricPointAt X s) (hv : v ≫ j₂ = ExposeV.geometricPointAt X s) :
        u ≫ a' = v ≫ b' := by
      have h1 : s ∈ Set.range j₁ ∩ Set.range j₂ :=
        ⟨⟨centre u, by rw [← centre_comp, hu, ht]⟩, centre v, by rw [← centre_comp, hv, ht]⟩
      rw [hs] at h1
      have h2 : s = s₀ := h1.resolve_right hs₁
      refine hext ?_ ?_
      · rw [Category.assoc, Category.assoc, ga, gb, hu, hv]
      · rw [Category.assoc, Category.assoc, ra, rb, Category.comp_id, ← cancel_mono j₁, hu,
          ← Category.assoc v, ← Category.assoc v, hv, Category.assoc _ σ]
        exact hpt _ (ht.trans h2)
    have hone : ∀ x₁ x₂ : {x : Spec (.of (AlgebraicClosure (X.residueField s))) ⟶ S' //
        x ≫ g = ExposeV.geometricPointAt X s}, x₁ = x₂ := by
      rintro ⟨x₁, e₁⟩ ⟨x₂, e₂⟩
      refine Subtype.ext ?_
      rcases hsplit x₁ with ⟨u, rfl⟩ | ⟨u, rfl⟩ <;> rcases hsplit x₂ with ⟨v, rfl⟩ | ⟨v, rfl⟩ <;>
        simp only [Category.assoc, ga, gb] at e₁ e₂
      · exact congrArg (· ≫ a') ((cancel_mono j₁).mp (e₁.trans e₂.symm))
      · exact hmix u v e₁ e₂
      · exact (hmix v u e₂ e₁).symm
      · exact congrArg (· ≫ b') ((cancel_mono j₂).mp (e₁.trans e₂.symm))
    exact Nat.card_eq_one_iff_unique.mpr ⟨⟨hone⟩, ⟨x, hx⟩⟩
  have hcard₁ : ExposeIX.geometricFibreCard g s₁ = 2 := by
    have ht : centre (ExposeV.geometricPointAt X s₁) = s₁ :=
      ExposeIX.ComponentPoints.centre_geometricPointAt X s₁
    obtain ⟨u, hu, hu'⟩ := ExposeIX.exists_geometricPoint j₁ (ExposeV.geometricPointAt X s₁) z₁
      (hz₁.trans ht.symm)
    obtain ⟨v, hv, -⟩ := ExposeIX.exists_geometricPoint j₂ (ExposeV.geometricPointAt X s₁) w₁
      (hw₁.trans ht.symm)
    refine Nat.card_eq_two_iff.mpr ⟨⟨u ≫ a', by rw [Category.assoc, ga, hu]⟩,
      ⟨v ≫ b', by rw [Category.assoc, gb, hv]⟩, fun h ↦ hne ?_, ?_⟩
    · have h1 : r (centre (u ≫ a')) = r (centre (v ≫ b')) :=
        congrArg (fun w ↦ r (centre w)) (congrArg Subtype.val h)
      rw [centre_comp, centre_comp, hra, hrb, hu'] at h1
      rw [← hz₀, ← hz₁, h1]
    · refine Set.eq_univ_of_forall ?_
      rintro ⟨x, hx⟩
      rcases hsplit x with ⟨w, rfl⟩ | ⟨w, rfl⟩ <;> simp only [Category.assoc, ga, gb] at hx
      · exact Or.inl (Subtype.ext (congrArg (· ≫ a') ((cancel_mono j₁).mp (hx.trans hu.symm))))
      · exact Or.inr (Subtype.ext (congrArg (· ≫ b') ((cancel_mono j₂).mp (hx.trans hv.symm))))
  have hfp : LocallyOfFinitePresentation g := inferInstance
  have h := ExposeIX.nonempty_freeProfiniteGroup_equiv g
    (fun Ω _ _ a ↦ (isSimplyConnected_iff_subsingleton Ω a).mp hS') s₁ c₁ hsep hcard Ω t
  rwa [hcard₁] at h

end TwoPoints

end SGA.SGA1.ExposeXI
