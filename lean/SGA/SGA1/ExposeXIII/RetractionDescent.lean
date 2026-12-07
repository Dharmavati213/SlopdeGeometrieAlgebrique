/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeIX.ProperDescentRigidity
import SGA.SGA1.ExposeIX.EtaleMorphismDescent
import Mathlib.AlgebraicGeometry.Geometrically.Connected
import Mathlib.AlgebraicGeometry.Morphisms.FlatMono

/-!
# Coverings that are constant along the fibres, and descent (for SGA 1, XIII 4.6)

Let `q : P ⟶ X` have geometrically connected fibres and a section `ι`. Let `e : E ⟶ P` be an étale covering, and `A = ι^* E`. We ask if `E` is the inverse
image of `A` by `q`. This is so if there is a map `r : E ⟶ A` over `X` which is the identity on `A`. We call it a retraction.

* `IsRetractionOver.unique`: there is at most one retraction, also after a change of base.
* `exists_isRetractionOver_of_universallySubmersive`: if there is a retraction after a universally submersive change of base `X' ⟶ X`, there is one over `X`.
* `exists_isRetractionOver_of_family`: the same for a finite or infinite family of morphisms `X_i ⟶ X` whose sum is universally submersive.
* `exists_isRetractionOver_of_isPullback`: if `E` is the inverse image of some covering, there is a retraction.
* `isPullback_of_isRetractionOver`: if there is a retraction, `E` is the inverse image of `ι^* E`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry

namespace SGA.SGA1.ExposeXIII

variable {P X E : Scheme.{u}} {q : P ⟶ X} {ι : X ⟶ P} {e : E ⟶ P}

/-- Let `h : X' ⟶ X`, and `W` the inverse image of `E` over `X'`. A retraction over `X'` is a map `r : W ⟶ ι^* E` over `X` which is the identity on the points
of `ι^* E`. -/
structure IsRetractionOver (e : E ⟶ P) (ι : X ⟶ P) {X' W : Scheme.{u}} (h : X' ⟶ X) (w₁ : W ⟶ E) (w₂ : W ⟶ X') (r : W ⟶ pullback e ι) : Prop where
  comp_snd : r ≫ pullback.snd e ι = w₂ ≫ h
  retract : ∀ {V : Scheme.{u}} (v : V ⟶ W) (a : V ⟶ pullback e ι), v ≫ w₁ = a ≫ pullback.fst e ι → v ≫ r = a

section Unique

variable {X' W : Scheme.{u}} {h : X' ⟶ X} {w₁ : W ⟶ E} {w₂ : W ⟶ X'}

/-- The inverse image of a retraction. -/
lemma IsRetractionOver.comp {r : W ⟶ pullback e ι} (hr : IsRetractionOver e ι h w₁ w₂ r) {X₁ W₁ : Scheme.{u}} (g : W₁ ⟶ W) {h₁ : X₁ ⟶ X} {w : W₁ ⟶ X₁}
    (hw : w ≫ h₁ = g ≫ w₂ ≫ h) : IsRetractionOver e ι h₁ (g ≫ w₁) w (g ≫ r) where
  comp_snd := by rw [Category.assoc, hr.comp_snd, hw]
  retract v a hva := by
    rw [← Category.assoc]
    exact hr.retract (v ≫ g) a (by rw [Category.assoc, hva])

/-- There is at most one retraction. -/
theorem IsRetractionOver.unique [GeometricallyConnected q] [IsFinite e] [Etale e] (hι : ι ≫ q = 𝟙 X) (hW : IsPullback w₁ w₂ (e ≫ q) h)
    {r r' : W ⟶ pullback e ι} (hr : IsRetractionOver e ι h w₁ w₂ r) (hr' : IsRetractionOver e ι h w₁ w₂ r') : r = r' := by
  have hrr : r ≫ pullback.snd e ι = r' ≫ pullback.snd e ι := hr.comp_snd.trans hr'.comp_snd.symm
  refine ExposeIX.eq_of_surjective_equalizer (pullback.snd e ι) hrr fun w ↦ ?_
  by_contra hw
  -- the set where the two maps agree is open and closed
  let j := pullback.snd (pullback.diagonal (pullback.snd e ι)) (pullback.lift r r' hrr)
  have hj₁ : IsOpenImmersion j := MorphismProperty.pullback_snd _ _ inferInstance
  have hj₂ : IsClosedImmersion j := inferInstance
  let C : Set W := (Set.range j)ᶜ
  have hC : IsClopen C := by
    have h₁ : IsOpen (Set.range j) := j.isOpenEmbedding.isOpen_range
    have h₂ : IsClosed (Set.range j) := j.isClosedEmbedding.isClosed_range
    exact ⟨h₁.isClosed_compl, h₂.isOpen_compl⟩
  have hwC : w ∈ C := hw
  -- `W` is an étale covering of `P ×_X X'`
  let q' : pullback q h ⟶ X' := pullback.snd q h
  let c : W ⟶ pullback q h := pullback.lift (w₁ ≫ e) w₂ (by rw [Category.assoc, hW.w])
  have hc₁ : c ≫ pullback.fst q h = w₁ ≫ e := pullback.lift_fst _ _ _
  have hc₂ : c ≫ q' = w₂ := pullback.lift_snd _ _ _
  have hcE : IsPullback w₁ c e (pullback.fst q h) := by
    have h₁ : IsPullback w₁ (c ≫ q') (e ≫ q) h := by rwa [hc₂]
    exact IsPullback.of_bot h₁ hc₁.symm (IsPullback.of_hasPullback q h)
  have hcf : IsFinite c := MorphismProperty.of_isPullback hcE ‹_›
  have hce : Etale c := MorphismProperty.of_isPullback hcE ‹_›
  let T : Set ↥(pullback q h) := c '' C
  have hT : IsClopen T := ⟨c.isClosedMap _ hC.1, c.isOpenMap _ hC.2⟩
  -- the fibre of `c w` contains a point of the section
  let ι' : X' ⟶ pullback q h := pullback.lift (h ≫ ι) (𝟙 X') (by rw [Category.assoc, hι, Category.comp_id, Category.id_comp])
  have hι₁ : ι' ≫ pullback.fst q h = h ≫ ι := pullback.lift_fst _ _ _
  have hι₂ : ι' ≫ q' = 𝟙 X' := pullback.lift_snd _ _ _
  let x₀ : X' := q' (c w)
  let Φ := q'.fiber x₀
  let φ : Φ ⟶ pullback q h := q'.fiberι x₀
  have hφ : Set.range φ = q' ⁻¹' {x₀} := q'.range_fiberι x₀
  have hΦ : ConnectedSpace Φ := inferInstance
  obtain ⟨z₁, hz₁⟩ : c w ∈ Set.range φ := by
    rw [hφ]
    rfl
  obtain ⟨z₂, hz₂⟩ : ι' x₀ ∈ Set.range φ := by
    rw [hφ]
    change q' (ι' x₀) = x₀
    rw [← Scheme.Hom.comp_apply, hι₂]
    rfl
  have hTΦ : φ ⁻¹' T = Set.univ := (hT.preimage φ.continuous).eq_univ ⟨z₁, by
    change φ z₁ ∈ T
    rw [hz₁]
    exact ⟨w, hwC, rfl⟩⟩
  have hmem : ι' x₀ ∈ T := by
    rw [← hz₂]
    have h₁ : z₂ ∈ φ ⁻¹' T := hTΦ ▸ Set.mem_univ z₂
    exact h₁
  obtain ⟨w', hw'C, hw'⟩ := hmem
  -- at this point the two maps agree
  obtain ⟨v₀, hv₀⟩ : w' ∈ Set.range (pullback.fst c ι') := by
    rw [Scheme.Pullback.range_fst]
    exact ⟨x₀, hw'.symm⟩
  let a : pullback c ι' ⟶ pullback e ι := pullback.lift (pullback.fst c ι' ≫ w₁) (pullback.snd c ι' ≫ h) (by
    rw [Category.assoc, Category.assoc, ← hc₁, ← hι₁, pullback.condition_assoc])
  have ha : pullback.fst c ι' ≫ w₁ = a ≫ pullback.fst e ι := (pullback.lift_fst _ _ _).symm
  have hag : pullback.fst c ι' ≫ r = pullback.fst c ι' ≫ r' := (hr.retract _ a ha).trans (hr'.retract _ a ha).symm
  have h₂ := ExposeIX.mem_range_equalizer (pullback.snd e ι) hrr (pullback.fst c ι') hag v₀
  rw [hv₀] at h₂
  exact hw'C h₂

/-- If `E` is the inverse image of a scheme `A'` over `X'`, there is a retraction over `X'`. -/
theorem exists_isRetractionOver_of_isPullback (hι : ι ≫ q = 𝟙 X) {P' A' : Scheme.{u}} {k : P' ⟶ P} {q' : P' ⟶ X'} (hP' : IsPullback k q' q h)
    {c : W ⟶ P'} (hc₁ : w₁ ≫ e = c ≫ k) (hc₂ : c ≫ q' = w₂) {α : A' ⟶ X'} {ρ : W ⟶ A'} (hρ : IsPullback ρ c α q') :
    ∃ r, IsRetractionOver e ι h w₁ w₂ r := by
  let ι' : X' ⟶ P' := hP'.lift (h ≫ ι) (𝟙 X') (by rw [Category.assoc, hι, Category.comp_id, Category.id_comp])
  have hι₁ : ι' ≫ k = h ≫ ι := hP'.lift_fst _ _ _
  have hι₂ : ι' ≫ q' = 𝟙 X' := hP'.lift_snd _ _ _
  let t : A' ⟶ W := hρ.lift (𝟙 A') (α ≫ ι') (by rw [Category.id_comp, Category.assoc, hι₂, Category.comp_id])
  have ht₁ : t ≫ ρ = 𝟙 A' := hρ.lift_fst _ _ _
  have ht₂ : t ≫ c = α ≫ ι' := hρ.lift_snd _ _ _
  let θ : A' ⟶ pullback e ι := pullback.lift (t ≫ w₁) (α ≫ h) (by
    rw [Category.assoc, hc₁, reassoc_of% ht₂, hι₁, Category.assoc])
  have hθ₁ : θ ≫ pullback.fst e ι = t ≫ w₁ := pullback.lift_fst _ _ _
  have hθ₂ : θ ≫ pullback.snd e ι = α ≫ h := pullback.lift_snd _ _ _
  have hρw : ρ ≫ α = w₂ := by rw [hρ.w, hc₂]
  refine ⟨ρ ≫ θ, ⟨by rw [Category.assoc, hθ₂, reassoc_of% hρw], fun {V} v a hva ↦ ?_⟩⟩
  have hsnd : a ≫ pullback.snd e ι = v ≫ w₂ ≫ h := by
    have h₁ : a ≫ pullback.snd e ι = (a ≫ pullback.fst e ι) ≫ e ≫ q := by
      rw [Category.assoc, pullback.condition_assoc, hι, Category.comp_id]
    rw [h₁, ← hva, Category.assoc, reassoc_of% hc₁, ← hP'.w.symm, reassoc_of% hc₂]
  have hv : v ≫ ρ ≫ t = v := by
    refine hρ.hom_ext ?_ ?_
    · rw [Category.assoc, Category.assoc, ht₁, Category.comp_id]
    · rw [Category.assoc, Category.assoc, ht₂, reassoc_of% hρw]
      refine hP'.hom_ext ?_ ?_
      · rw [Category.assoc, Category.assoc, hι₁, Category.assoc, ← hc₁, reassoc_of% hva, pullback.condition, reassoc_of% hsnd]
      · rw [Category.assoc, Category.assoc, hι₂, Category.comp_id, Category.assoc, hc₂]
  refine pullback.hom_ext ?_ ?_
  · rw [Category.assoc, Category.assoc, hθ₁, reassoc_of% hv, hva]
  · rw [Category.assoc, Category.assoc, hθ₂, reassoc_of% hρw, hsnd]

end Unique

section Descent

/-- If there is a retraction after a universally submersive change of base, there is a retraction. -/
theorem exists_isRetractionOver_of_universallySubmersive [GeometricallyConnected q] [IsFinite e] [Etale e] (hι : ι ≫ q = 𝟙 X) {X' : Scheme.{u}} (p : X' ⟶ X)
    [ExposeIX.UniversallySubmersive p] {r : pullback (e ≫ q) p ⟶ pullback e ι}
    (hr : IsRetractionOver e ι p (pullback.fst (e ≫ q) p) (pullback.snd (e ≫ q) p) r) : ∃ r₀, IsRetractionOver e ι (𝟙 X) (𝟙 E) (e ≫ q) r₀ := by
  let W := pullback (e ≫ q) p
  let w₁ : W ⟶ E := pullback.fst (e ≫ q) p
  let w₂ : W ⟶ X' := pullback.snd (e ≫ q) p
  have hW : IsPullback w₁ w₂ (e ≫ q) p := IsPullback.of_hasPullback _ _
  let K := pullback w₁ w₁
  let k₁ : K ⟶ W := pullback.fst w₁ w₁
  let k₂ : K ⟶ W := pullback.snd w₁ w₁
  have hk : k₁ ≫ w₁ = k₂ ≫ w₁ := pullback.condition
  let l : K ⟶ pullback p p := pullback.lift (k₁ ≫ w₂) (k₂ ≫ w₂) (by rw [Category.assoc, Category.assoc, ← hW.w, reassoc_of% hk])
  have hl₁ : l ≫ pullback.fst p p = k₁ ≫ w₂ := pullback.lift_fst _ _ _
  have hl₂ : l ≫ pullback.snd p p = k₂ ≫ w₂ := pullback.lift_snd _ _ _
  have hK : IsPullback (k₁ ≫ w₁) l (e ≫ q) (pullback.fst p p ≫ p) := by
    refine IsPullback.paste_horiz (h₁₁ := k₁) (v₁₁ := l) (v₁₂ := w₂) (h₂₁ := pullback.fst p p) ?_ hW
    have h₁ : IsPullback k₁ (l ≫ pullback.snd p p) (w₂ ≫ p) p := by
      rw [hl₂, ← hW.w]
      exact (IsPullback.of_hasPullback w₁ w₁).paste_vert hW
    exact IsPullback.of_bot h₁ hl₁.symm (IsPullback.of_hasPullback p p).flip.flip
  have hker : k₁ ≫ r = k₂ ≫ r := by
    have h₁ : IsRetractionOver e ι (pullback.fst p p ≫ p) (k₁ ≫ w₁) l (k₁ ≫ r) := hr.comp k₁ (by rw [reassoc_of% hl₁])
    have h₂ : IsRetractionOver e ι (pullback.fst p p ≫ p) (k₂ ≫ w₁) l (k₂ ≫ r) :=
      hr.comp k₂ (by rw [pullback.condition, reassoc_of% hl₂])
    rw [← hk] at h₂
    exact h₁.unique hι hK h₂
  obtain ⟨r₀, ⟨hr₁, hr₂⟩, -⟩ := ExposeIX.existsUnique_hom_of_universallySubmersive p (e ≫ q) (pullback.snd e ι) r
    (hr.comp_snd.trans hW.w.symm) hker
  refine ⟨r₀, ⟨by rw [hr₁, Category.comp_id], fun {V} v a hva ↦ ?_⟩⟩
  rw [Category.comp_id] at hva
  -- check after the change of base
  let V' := pullback (v ≫ e ≫ q) p
  let g : V' ⟶ V := pullback.fst _ _
  have hg : ExposeIX.UniversallySubmersive g := inferInstance
  have hg' : Surjective g := inferInstance
  have hvq : v ≫ e ≫ q = a ≫ pullback.snd e ι := by
    rw [hva, Category.assoc, pullback.condition_assoc, hι, Category.comp_id]
  let v' : V' ⟶ W := pullback.lift (g ≫ v) (pullback.snd _ _) (by rw [Category.assoc]; exact pullback.condition)
  have hv' : v' ≫ w₁ = g ≫ v := pullback.lift_fst _ _ _
  have h₁ : v' ≫ r = g ≫ a := hr.retract v' (g ≫ a) (by
    change v' ≫ w₁ = _
    rw [hv', hva, Category.assoc])
  refine ExposeIX.eq_of_forall_exists_mem_range (pullback.snd e ι) (by rw [Category.assoc, hr₁, hvq]) fun x ↦ ?_
  refine ⟨V', g, hg'.surj x, ?_⟩
  rw [← reassoc_of% hv', hr₂]
  exact h₁

/-- Two retractions over two parts of a change of base agree on the intersection. -/
lemma IsRetractionOver.eq_on_intersection [GeometricallyConnected q] [IsFinite e] [Etale e] (hι : ι ≫ q = 𝟙 X) {X' T U V A B : Scheme.{u}} {p' : X' ⟶ X}
    {t₁ : T ⟶ E} {t₂ : T ⟶ X'} (hT : IsPullback t₁ t₂ (e ≫ q) p') {f : U ⟶ T} {a : U ⟶ A} {s : A ⟶ X'} (hU : IsPullback f a t₂ s) {f' : V ⟶ T} {b : V ⟶ B}
    {s' : B ⟶ X'} (hV : IsPullback f' b t₂ s') {r : U ⟶ pullback e ι} (hr : IsRetractionOver e ι p' (f ≫ t₁) (f ≫ t₂) r) {r' : V ⟶ pullback e ι}
    (hr' : IsRetractionOver e ι p' (f' ≫ t₁) (f' ≫ t₂) r') : pullback.fst f f' ≫ r = pullback.snd f f' ≫ r' := by
  let m : pullback f f' ⟶ T := pullback.fst f f' ≫ f
  have hm : m = pullback.snd f f' ≫ f' := pullback.condition
  let g : pullback f f' ⟶ pullback s s' := pullback.lift (pullback.fst f f' ≫ a) (pullback.snd f f' ≫ b) (by
    rw [Category.assoc, Category.assoc, ← hU.w, ← hV.w, pullback.condition_assoc])
  have hg₁ : g ≫ pullback.fst s s' = pullback.fst f f' ≫ a := pullback.lift_fst _ _ _
  have hg₂ : g ≫ pullback.snd s s' = pullback.snd f f' ≫ b := pullback.lift_snd _ _ _
  let n : pullback s s' ⟶ X' := pullback.fst s s' ≫ s
  have hgn : m ≫ t₂ = g ≫ n := by simp only [m, n, Category.assoc, hU.w, reassoc_of% hg₁]
  have hgsq : IsPullback m g t₂ n := by
    refine IsPullback.paste_horiz (h₁₁ := pullback.fst f f') (v₁₂ := a) (h₂₁ := pullback.fst s s') ?_ hU
    have h₁ : IsPullback (pullback.fst f f') (g ≫ pullback.snd s s') (a ≫ s) s' := by
      rw [hg₂, ← hU.w]
      exact (IsPullback.of_hasPullback f f').paste_vert hV
    exact IsPullback.of_bot h₁ hg₁.symm (IsPullback.of_hasPullback s s')
  have hbig : IsPullback (m ≫ t₁) g (e ≫ q) (n ≫ p') := hgsq.paste_horiz hT
  have h₁ : IsRetractionOver e ι (n ≫ p') (pullback.fst f f' ≫ f ≫ t₁) g (pullback.fst f f' ≫ r) := hr.comp (pullback.fst f f') (by
    rw [← reassoc_of% hgn, Category.assoc]
    simp only [Category.assoc])
  have h₂ : IsRetractionOver e ι (n ≫ p') (pullback.snd f f' ≫ f' ≫ t₁) g (pullback.snd f f' ≫ r') := hr'.comp (pullback.snd f f') (by
    rw [← reassoc_of% hgn, Category.assoc, pullback.condition_assoc, Category.assoc])
  have e₁ : pullback.fst f f' ≫ f ≫ t₁ = m ≫ t₁ := (Category.assoc _ _ _).symm
  have e₂ : pullback.snd f f' ≫ f' ≫ t₁ = m ≫ t₁ := by rw [hm, Category.assoc]
  rw [e₁] at h₁
  rw [e₂] at h₂
  exact h₁.unique hι hbig h₂

/-- If there are retractions over the members of a family of morphisms to `X`, and the sum of the family is universally submersive, there is a retraction. -/
theorem exists_isRetractionOver_of_family [GeometricallyConnected q] [IsFinite e] [Etale e] (hι : ι ≫ q = 𝟙 X) {I : Type u} {Xi : I → Scheme.{u}}
    (p : ∀ i, Xi i ⟶ X) [ExposeIX.UniversallySubmersive (Sigma.desc p)] {W : I → Scheme.{u}} {w₁ : ∀ i, W i ⟶ E} {w₂ : ∀ i, W i ⟶ Xi i}
    (hW : ∀ i, IsPullback (w₁ i) (w₂ i) (e ≫ q) (p i)) {r : ∀ i, W i ⟶ pullback e ι} (hr : ∀ i, IsRetractionOver e ι (p i) (w₁ i) (w₂ i) (r i)) :
    ∃ r₀, IsRetractionOver e ι (𝟙 X) (𝟙 E) (e ≫ q) r₀ := by
  let p' : (∐ Xi) ⟶ X := Sigma.desc p
  let T := pullback (e ≫ q) p'
  let t₂ : T ⟶ ∐ Xi := pullback.snd (e ≫ q) p'
  let t₁ : T ⟶ E := pullback.fst (e ≫ q) p'
  have hT : IsPullback t₁ t₂ (e ≫ q) p' := IsPullback.of_hasPullback _ _
  -- the covering of `E ×_X (∐ X_i)` by the `W i`
  have hsq (i : I) : Sigma.ι Xi i ≫ p' = p i := Sigma.ι_desc _ _
  let 𝒰 : T.OpenCover := (sigmaOpenCover Xi).pullback₁ t₂
  let f (i : I) : pullback t₂ (Sigma.ι Xi i) ⟶ T := pullback.fst t₂ (Sigma.ι Xi i)
  have hf (i : I) : IsPullback (f i) (pullback.snd t₂ (Sigma.ι Xi i)) t₂ (Sigma.ι Xi i) := IsPullback.of_hasPullback _ _
  let d (i : I) : pullback t₂ (Sigma.ι Xi i) ⟶ W i := (hW i).lift (f i ≫ t₁) (pullback.snd _ _) (by
    rw [Category.assoc, hT.w, (hf i).w_assoc, hsq i])
  have hd₁ (i : I) : d i ≫ w₁ i = f i ≫ t₁ := (hW i).lift_fst _ _ _
  have hd₂ (i : I) : d i ≫ w₂ i = pullback.snd _ _ := (hW i).lift_snd _ _ _
  have hri (i : I) : IsRetractionOver e ι p' (f i ≫ t₁) (f i ≫ t₂) (d i ≫ r i) := by
    rw [← hd₁ i]
    refine (hr i).comp (d i) ?_
    rw [reassoc_of% hd₂ i, (hf i).w, Category.assoc, hsq]
  obtain ⟨ρ, hρ⟩ : ∃ ρ : T ⟶ pullback e ι, ∀ i, f i ≫ ρ = d i ≫ r i :=
    ⟨𝒰.glueMorphisms (fun i ↦ d i ≫ r i) fun i j ↦ (hri i).eq_on_intersection hι hT (hf i) (hf j) (hri j), fun i ↦ 𝒰.ι_glueMorphisms _ _ i⟩
  have hρr : IsRetractionOver e ι p' t₁ t₂ ρ := by
    refine ⟨𝒰.hom_ext _ _ fun i ↦ ?_, fun {V} v a hva ↦ ?_⟩
    · have h₁ := (hri i).comp_snd
      rw [← hρ i, Category.assoc, Category.assoc] at h₁
      exact h₁
    · let 𝒱 : V.OpenCover := 𝒰.pullback₁ v
      refine 𝒱.hom_ext _ _ fun i ↦ ?_
      change pullback.fst v (f i) ≫ v ≫ ρ = pullback.fst v (f i) ≫ a
      rw [pullback.condition_assoc, hρ i]
      refine (hri i).retract _ _ ?_
      rw [← pullback.condition_assoc, hva, Category.assoc]
  exact exists_isRetractionOver_of_universallySubmersive hι p' hρr

end Descent

section IsPullback

/-- An open and closed subset of `P` contains the point of the section in each fibre that it meets. -/
lemma section_mem_of_isClopen {P X : Scheme.{u}} {q : P ⟶ X} {ι : X ⟶ P} [GeometricallyConnected q] (hι : ι ≫ q = 𝟙 X) {T : Set P} (hT : IsClopen T) {p : P}
    (hp : p ∈ T) : ι (q p) ∈ T := by
  let φ : q.fiber (q p) ⟶ P := q.fiberι (q p)
  have hφ : Set.range φ = q ⁻¹' {q p} := q.range_fiberι (q p)
  have hΦ : ConnectedSpace ↥(q.fiber (q p)) := inferInstance
  obtain ⟨z₁, hz₁⟩ : p ∈ Set.range φ := by
    rw [hφ]
    rfl
  obtain ⟨z₂, hz₂⟩ : ι (q p) ∈ Set.range φ := by
    rw [hφ]
    change q (ι (q p)) = q p
    rw [← Scheme.Hom.comp_apply, hι]
    rfl
  have hTΦ : φ ⁻¹' T = Set.univ := (hT.preimage φ.continuous).eq_univ ⟨z₁, by
    change φ z₁ ∈ T
    rwa [hz₁]⟩
  rw [← hz₂]
  have h₁ : z₂ ∈ φ ⁻¹' T := hTΦ ▸ Set.mem_univ z₂
  exact h₁

/-- If there is a retraction, `E` is the inverse image of `ι^* E` by `q`. -/
theorem isPullback_of_isRetractionOver [GeometricallyConnected q] [IsFinite e] [Etale e] (hι : ι ≫ q = 𝟙 X) {r : E ⟶ pullback e ι}
    (hr : IsRetractionOver e ι (𝟙 X) (𝟙 E) (e ≫ q) r) : IsPullback r e (pullback.snd e ι) q := by
  have hrq : r ≫ pullback.snd e ι = e ≫ q := by rw [hr.comp_snd, Category.comp_id]
  let a : pullback e ι ⟶ X := pullback.snd e ι
  let m : E ⟶ pullback a q := pullback.lift r e hrq
  have hm₁ : m ≫ pullback.fst a q = r := pullback.lift_fst _ _ _
  have hm₂ : m ≫ pullback.snd a q = e := pullback.lift_snd _ _ _
  have hmf : IsFinite m := by
    have : IsFinite (m ≫ pullback.snd a q) := by rwa [hm₂]
    exact IsFinite.of_comp m (pullback.snd a q)
  have hme : Etale m := by
    have : Etale (m ≫ pullback.snd a q) := by rwa [hm₂]
    exact Etale.of_comp m (pullback.snd a q)
  let q' : pullback a q ⟶ pullback e ι := pullback.fst a q
  let ι' : pullback e ι ⟶ pullback a q := pullback.lift (𝟙 _) (a ≫ ι) (by rw [Category.assoc, hι, Category.comp_id, Category.id_comp])
  have hι'₁ : ι' ≫ q' = 𝟙 _ := pullback.lift_fst _ _ _
  have hι'₂ : ι' ≫ pullback.snd a q = a ≫ ι := pullback.lift_snd _ _ _
  -- the points of `E` over the section
  have key {V : Scheme.{u}} (v : V ⟶ E) (b : V ⟶ pullback e ι) (h : v ≫ m = b ≫ ι') : v = b ≫ pullback.fst e ι := by
    have h₁ : v ≫ e = (b ≫ a) ≫ ι := by
      have h₂ := congrArg (· ≫ pullback.snd a q) h
      simpa only [Category.assoc, hm₂, hι'₂] using h₂
    have h₂ : v ≫ r = b := by
      have h₃ := congrArg (· ≫ q') h
      simp only [Category.assoc, hι'₁, Category.comp_id] at h₃
      rw [← h₃]
      exact congrArg (v ≫ ·) hm₁.symm
    have h₃ : v ≫ r = pullback.lift v (b ≫ a) h₁ := hr.retract v _ (by rw [Category.comp_id, pullback.lift_fst])
    rw [← h₂, h₃, pullback.lift_fst]
  have hsec : pullback.fst e ι ≫ m = ι' := by
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, hm₁]
      refine (hr.retract _ (𝟙 _) (by rw [Category.comp_id, Category.id_comp])).trans ?_
      exact (pullback.lift_fst _ _ _).symm
    · rw [Category.assoc, hm₂, hι'₂]
      exact pullback.condition
  -- `m` is surjective
  have hsurj : Surjective m := ⟨fun p ↦ by
    have hT : IsClopen (Set.range m)ᶜ :=
      ⟨(m.isOpenMap.isOpen_range).isClosed_compl, (m.isClosedMap.isClosed_range).isOpen_compl⟩
    by_contra hp
    refine section_mem_of_isClopen hι'₁ hT (p := p) hp ⟨pullback.fst e ι (q' p), ?_⟩
    rw [← Scheme.Hom.comp_apply, hsec]⟩
  -- `m` is a monomorphism
  have hmono : Mono m := by
    let Δ := pullback.diagonal m
    have hΔ₁ : IsOpenImmersion Δ := inferInstance
    have hΔ₂ : IsClosedImmersion Δ := inferInstance
    let c : pullback m m ⟶ pullback a q := pullback.fst m m ≫ m
    have hD : IsClopen (Set.range Δ)ᶜ := ⟨(Δ.isOpenEmbedding.isOpen_range).isClosed_compl, (Δ.isClosedEmbedding.isClosed_range).isOpen_compl⟩
    have hΔs : Surjective Δ := ⟨fun d ↦ by
      by_contra hd
      have hT : IsClopen (c '' (Set.range Δ)ᶜ) := ⟨c.isClosedMap _ hD.1, c.isOpenMap _ hD.2⟩
      obtain ⟨d', hd', hcd'⟩ := section_mem_of_isClopen hι'₁ hT (p := c d) ⟨d, hd, rfl⟩
      obtain ⟨v₀, hv₀⟩ : d' ∈ Set.range (pullback.fst c ι') := by
        rw [Scheme.Pullback.range_fst]
        exact ⟨_, hcd'.symm⟩
      have h₁ : (pullback.fst c ι' ≫ pullback.fst m m) ≫ m = pullback.snd c ι' ≫ ι' := by
        rw [Category.assoc]
        exact pullback.condition
      have h₂ : (pullback.fst c ι' ≫ pullback.snd m m) ≫ m = pullback.snd c ι' ≫ ι' := by
        rw [Category.assoc, ← pullback.condition (f := m) (g := m), ← Category.assoc]
        exact h₁
      have h₃ : pullback.fst c ι' = (pullback.fst c ι' ≫ pullback.fst m m) ≫ Δ := by
        refine pullback.hom_ext ?_ ?_
        · rw [Category.assoc, pullback.diagonal_fst, Category.comp_id]
        · rw [Category.assoc, pullback.diagonal_snd, Category.comp_id]
          exact (key _ _ h₂).trans (key _ _ h₁).symm
      refine hd' ⟨(pullback.fst c ι' ≫ pullback.fst m m) v₀, ?_⟩
      rw [← Scheme.Hom.comp_apply, ← h₃, hv₀]⟩
    have hΔi : IsIso Δ := (isIso_iff_isOpenImmersion_and_surjective _).mpr ⟨hΔ₁, hΔs⟩
    exact (pullback.isIso_diagonal_iff m).1 hΔi
  have : IsOpenImmersion m := IsOpenImmersion.of_flat_of_mono m
  have hiso : IsIso m := (isIso_iff_isOpenImmersion_and_surjective _).mpr ⟨inferInstance, hsurj⟩
  exact IsPullback.of_iso_pullback ⟨hrq⟩ (asIso m) hm₁ hm₂

end IsPullback

end SGA.SGA1.ExposeXIII
