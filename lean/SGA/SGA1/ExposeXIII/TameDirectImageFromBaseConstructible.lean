/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.TameDirectImageFromBase
import SGA.SGA1.ExposeXIII.TameFundamentalGroup
import StacksFrontier.AlgebraicGeometry.Morphisms.Smooth.EtaleLocalSection

/-!
# SGA 1, Exposé XIII, 2.4 2), case a), for sheaves of sets

* `exists_mem_complement_of_isStrictNormalCrossings`: a fibre which meets the divisor also meets its complement.
* `isEtaleLocallyConstructible_pushforward_of_base`: XIII 2.4 2), case a), for sheaves of sets. Only `F` is constructible, not the sheaves on the base.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite
open AlgebraicGeometry.Scheme (etalePullback etalePushforward IsConstructibleSheaf)

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA1.ExposeXIII

variable {X S : Scheme.{u}} {p : X ⟶ S}

/-- If a fibre of `p` meets a divisor with strictly normal crossings, then it meets its complement. -/
lemma exists_mem_complement_of_isStrictNormalCrossings {ι : Type} [Finite ι] {f : ι → Γ(X, ⊤)} (hf : IsStrictNormalCrossings p f) (x : X)
    (hx : x ∈ ⋃ i, X.zeroLocus {f i}) : ∃ u : X, u ∉ ⋃ i, X.zeroLocus {f i} ∧ p u = p x := by
  -- the geometric fibre
  let s : Spec (.of (AlgebraicClosure (S.residueField (p x)))) ⟶ S := S.fromSpecAlgClosure (p x)
  let pt : Spec (.of (AlgebraicClosure (S.residueField (p x)))) := IsLocalRing.closedPoint _
  have hs (z : Spec (.of (AlgebraicClosure (S.residueField (p x))))) : s z = p x :=
    (congrArg s (Subsingleton.elim (α := ↥(Spec (.of (AlgebraicClosure (S.residueField (p x)))))) z _)).trans (Scheme.fromSpecAlgClosure_apply _ _)
  obtain ⟨x', hx', -⟩ := Scheme.Pullback.exists_preimage_pullback (f := p) (g := s) x pt (hs pt).symm
  let h := pullback.fst p s
  have hf' := hf.of_isPullback (IsPullback.of_hasPullback p s)
  let ξ := (pullback p s).fromSpecAlgClosure x'
  have hξx : ξ.imagePoint = x' := by
    obtain ⟨z, hz⟩ : ∃ z, ξ z = x' := ⟨_, Scheme.fromSpecAlgClosure_apply _ _⟩
    exact (Scheme.Hom.apply_eq_imagePoint ξ z).symm.trans hz
  have hmem (y : ↥(pullback p s)) : y ∈ ⋃ i, (pullback p s).zeroLocus {h.appTop (f i)} ↔ h y ∈ ⋃ i, X.zeroLocus {f i} := by
    rw [Set.mem_iUnion, Set.mem_iUnion]
    exact exists_congr fun i ↦ mem_zeroLocus_appTop_iff (f i) y
  have hξ : ξ.imagePoint ∈ ⋃ i, (pullback p s).zeroLocus {h.appTop (f i)} := by
    rw [hξx, hmem]
    have h₁ : h x' = x := hx'
    rw [h₁]
    exact hx
  have hconn := connectedSpace_complementOpens ξ hf' hξ
  obtain ⟨z⟩ : Nonempty (complementOpens ξ fun i ↦ h.appTop (f i) : Scheme.{u}) := inferInstance
  have hz : ξ.fromSpecStrictLocalization z.1 ∉ ⋃ i, (pullback p s).zeroLocus {h.appTop (f i)} := fun hc ↦ by
    have h₁ : z.1 ∈ ((complementOpens ξ fun i ↦ h.appTop (f i) : Set (Spec ξ.strictLocalization)))ᶜ := by
      rw [coe_complementOpens_compl ξ]
      exact hc
    exact h₁ z.2
  refine ⟨h (ξ.fromSpecStrictLocalization z.1), fun hc ↦ hz ((hmem _).2 hc), ?_⟩
  rw [← Scheme.Hom.comp_apply, pullback.condition, Scheme.Hom.comp_apply]
  exact hs _

variable (p) in
/-- Condition a) of XIII 2.4 for a sheaf of sets `F` on `U`: locally for the étale topology on `X` and on `S`, `F` is the inverse image of a sheaf of sets on `S`. -/
def IsLocallyInverseImageOfBase (U : X.Opens) (F : Sheaf (U : Scheme.{u}).smallEtaleTopology (Type u)) : Prop :=
  ∃ (S₁ : Scheme.{u}) (t : S₁ ⟶ S) (_ : Etale t) (_ : Surjective t) (X₂ : Scheme.{u}) (q : X₂ ⟶ pullback p t) (_ : Etale q) (_ : Surjective q)
    (G : Sheaf S₁.smallEtaleTopology (Type u)),
    Nonempty ((etalePullback (pullback.fst U.ι (q ≫ pullback.fst p t))).obj F ≅
      (etalePullback (pullback.snd U.ι (q ≫ pullback.fst p t) ≫ q ≫ pullback.snd p t)).obj G)

/-- The direct image by an open immersion is constructible at the points of the open subset. -/
lemma exists_isConstructibleSheaf_pushforward_of_mem {U : X.Opens} {F : Sheaf (U : Scheme.{u}).smallEtaleTopology (Type u)}
    (hF : IsEtaleLocallyConstructible F) (x : X) (hx : x ∈ U) :
    ∃ (W : Scheme.{u}) (e : W ⟶ X) (_ : Etale e), x ∈ Set.range e ∧ IsConstructibleSheaf ((etalePullback e).obj ((etalePushforward U.ι).obj F)) := by
  obtain ⟨W, e, he, ⟨w, hw⟩, hc⟩ := hF ⟨x, hx⟩
  obtain ⟨i⟩ := nonempty_etalePullback_pushforward_iso U.ι F
  refine ⟨W, e ≫ U.ι, inferInstance, ⟨w, ?_⟩, hc.of_iso ((etalePullback e).mapIso i.symm ≪≫ (Scheme.etalePullbackComp e U.ι).app _)⟩
  rw [Scheme.Hom.comp_apply, hw]
  rfl

/-- **XIII 2.4 2), for sheaves of sets, case a)**: let `Y` be the support of a divisor of `X` with normal crossings relative to `S`, `U = X - Y`, and `F` a constructible
sheaf of sets on `U` which is, locally for the étale topology on `X` and on `S`, the inverse image of a sheaf of sets on `S`. Then `i_* F` is constructible. `S` is any
scheme. (Constructible means here, for `F` and for `i_* F`: constructible locally for the étale topology, for a finite partition into constructible parts. The sheaves on
`S` are not supposed to be constructible.) -/
theorem isEtaleLocallyConstructible_pushforward_of_base {Y : Set X} {U : X.Opens} (hU : (U : Set X) = Yᶜ) (hY : IsNormalCrossingsSupport p Y)
    {F : Sheaf (U : Scheme.{u}).smallEtaleTopology (Type u)} (hFc : IsEtaleLocallyConstructible F) (hF : IsLocallyInverseImageOfBase p U F) :
    IsEtaleLocallyConstructible ((etalePushforward U.ι).obj F) := fun x ↦ by
  by_cases hxU : x ∈ U
  · exact exists_isConstructibleSheaf_pushforward_of_mem hFc x hxU
  have hxY : x ∈ Y := by
    by_contra hc
    exact hxU (show x ∈ (U : Set X) by rw [hU]; exact hc)
  obtain ⟨W₀, e₀, he₀, -, ι, hι, f, ⟨w₀, hw₀⟩, hf, hYe⟩ := hY.exists_affine_chart x
  obtain ⟨S₁, t, ht, hts, X₂, q, hq, hqs, G, ⟨φ⟩⟩ := hF
  let r : X₂ ⟶ X := q ≫ pullback.fst p t
  have hr : Etale r := inferInstance
  have hrs : Surjective r := inferInstance
  obtain ⟨x₂, hx₂⟩ := hrs.surj x
  obtain ⟨w₂, hw₂, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := e₀) (g := r) w₀ x₂ (hw₀.trans hx₂.symm)
  -- the part of the chart where the map to the base is smooth
  let a₂ : pullback e₀ r ⟶ W₀ := pullback.fst e₀ r
  let b₂ : pullback e₀ r ⟶ X₂ := pullback.snd e₀ r
  let p₂ : pullback e₀ r ⟶ S₁ := b₂ ≫ q ≫ pullback.snd p t
  have hp₂ : p₂ ≫ t = (a₂ ≫ e₀) ≫ p := by
    have h₁ : a₂ ≫ e₀ = b₂ ≫ r := pullback.condition
    rw [h₁]
    simp only [p₂, r, Category.assoc, pullback.condition]
  have hf₂ : IsStrictNormalCrossings p₂ (pullbackFunctions a₂ f) := by
    refine IsStrictNormalCrossings.of_comp_etale t ?_
    rw [hp₂]
    have h₁ := hf.comp_etale a₂
    rwa [← Category.assoc] at h₁
  have hw₂Y : w₂ ∈ ⋃ j, (pullback e₀ r).zeroLocus {pullbackFunctions a₂ f j} := by
    have h₁ : w₀ ∈ ⋃ j, W₀.zeroLocus {f j} := by
      rw [← hYe]
      change e₀ w₀ ∈ Y
      rw [hw₀]
      exact hxY
    rw [Set.mem_iUnion] at h₁ ⊢
    refine h₁.imp fun j hj ↦ (mem_zeroLocus_appTop_iff (f j) w₂).2 ?_
    rw [hw₂]
    exact hj
  obtain ⟨n, -, ⟨V, hVw, hVs⟩, -⟩ := hf₂ w₂ hw₂Y
  let w₁ : (V : Scheme.{u}) := ⟨w₂, hVw⟩
  let a : (V : Scheme.{u}) ⟶ W₀ := V.ι ≫ a₂
  let b : (V : Scheme.{u}) ⟶ X₂ := V.ι ≫ b₂
  let e : (V : Scheme.{u}) ⟶ X := a ≫ e₀
  have hab : e = b ≫ r := by
    simp only [e, a, b, Category.assoc]
    exact congrArg (V.ι ≫ ·) pullback.condition
  let p₁ : (V : Scheme.{u}) ⟶ S₁ := V.ι ≫ p₂
  have hp₁s : Smooth p₁ := SmoothOfRelativeDimension.smooth n (V.ι ≫ p₂)
  have hp₁ : p₁ ≫ t = e ≫ p := by
    simp only [p₁, e, a, Category.assoc]
    rw [hp₂]
    simp only [Category.assoc]
  have hf₁ : IsStrictNormalCrossings p₁ (pullbackFunctions a f) := by
    refine IsStrictNormalCrossings.of_comp_etale t ?_
    rw [hp₁]
    have h₁ := hf.comp_etale a
    rwa [← Category.assoc] at h₁
  have hzero (z : (V : Scheme.{u})) : z ∈ (⋃ j, (V : Scheme.{u}).zeroLocus {pullbackFunctions a f j}) ↔ e z ∈ Y := by
    change _ ↔ (a ≫ e₀) z ∈ Y
    rw [Scheme.Hom.comp_apply, Set.mem_iUnion]
    have h₁ : e₀ (a z) ∈ Y ↔ a z ∈ ⋃ j, W₀.zeroLocus {f j} := by
      rw [← hYe]
      rfl
    rw [h₁, Set.mem_iUnion]
    exact exists_congr fun j ↦ mem_zeroLocus_appTop_iff (f j) z
  have hYW : e ⁻¹' Y = ⋃ j, (V : Scheme.{u}).zeroLocus {pullbackFunctions a f j} := Set.ext fun z ↦ (hzero z).symm
  have hew₁ : e w₁ = x := by
    change (a ≫ e₀) w₁ = x
    rw [Scheme.Hom.comp_apply]
    change e₀ (a₂ w₂) = x
    rw [hw₂, hw₀]
  let i : pullback e U.ι ⟶ V := pullback.fst e U.ι
  let h : pullback e U.ι ⟶ U := pullback.snd e U.ι
  have hi := range_pullback_fst_of_chart hU e hYW
  -- the sheaf on the chart
  let m : pullback e U.ι ⟶ pullback U.ι r := pullback.lift h (i ≫ b) (by rw [Category.assoc, ← hab]; exact pullback.condition.symm)
  have hm₁ : m ≫ pullback.fst U.ι r = h := pullback.lift_fst _ _ _
  have hm₂ : m ≫ pullback.snd U.ι r ≫ q ≫ pullback.snd p t = i ≫ p₁ := by
    rw [pullback.lift_snd_assoc, Category.assoc]
    simp only [p₁, p₂, b, Category.assoc]
  have hiso₁ : Nonempty ((etalePullback h).obj F ≅ (etalePullback i).obj ((etalePullback p₁).obj G)) := by
    have k₁ := (Scheme.etalePullbackComp m (pullback.fst U.ι r)).app F
    have k₂ := (Scheme.etalePullbackComp m (pullback.snd U.ι r ≫ q ≫ pullback.snd p t)).app G
    have k₃ := (Scheme.etalePullbackComp i p₁).app G
    rw [hm₁] at k₁
    rw [hm₂] at k₂
    exact ⟨k₁.symm ≪≫ (etalePullback m).mapIso φ ≪≫ k₂ ≪≫ k₃.symm⟩
  obtain ⟨ψ⟩ := hiso₁
  obtain ⟨θ⟩ := nonempty_pushforward_iso_of_fromBase hf₁ i hi G
  have hsq : IsPullback h i U.ι e := (IsPullback.of_hasPullback e U.ι).flip
  have he : Etale e := inferInstance
  have hiso := Scheme.isIso_etaleBaseChangeMap_of_etale e hsq F
  -- the sheaf on the base is constructible near the point
  obtain ⟨u, huY, hup⟩ := exists_mem_complement_of_isStrictNormalCrossings hf₁ w₁ ((hzero w₁).2 (by rw [hew₁]; exact hxY))
  obtain ⟨u', hu'⟩ : ∃ u' : ↥(pullback e U.ι), i u' = u := by
    have h₁ : e u ∈ U := by
      change e u ∈ (U : Set X)
      rw [hU]
      exact fun hc ↦ huY ((hzero u).2 hc)
    obtain ⟨u', hu', -⟩ := Scheme.Pullback.exists_preimage_pullback (f := e) (g := U.ι) u ⟨e u, h₁⟩ rfl
    exact ⟨u', hu'⟩
  obtain ⟨U₁, e₁, he₁, ⟨y, hy⟩, hFe₁⟩ := hFc (h u')
  -- a smooth map to the base, from a scheme over which `F` is constructible
  let N := pullback h e₁
  obtain ⟨v, hv, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := h) (g := e₁) u' y hy.symm
  let π : N ⟶ S₁ := pullback.fst h e₁ ≫ i ≫ p₁
  have hπ : Smooth π := inferInstance
  have hπv : π v = p₁ w₁ := by
    change (pullback.fst h e₁ ≫ i ≫ p₁) v = p₁ w₁
    rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, hv, hu', hup]
  obtain ⟨E, g, hg⟩ := exists_etaleNeighborhood_lift_of_smooth π (p₁ w₁) ⟨v, hπv⟩
  have hE : Etale E.toBase := E.etale_toBase
  have hGc : IsConstructibleSheaf ((etalePullback E.toBase).obj G) := by
    have k₁ := (Scheme.etalePullbackComp g (pullback.snd h e₁)).app ((etalePullback e₁).obj F)
    have k₂ := (Scheme.etalePullbackComp (g ≫ pullback.snd h e₁) e₁).app F
    have k₃ := (Scheme.etalePullbackComp (g ≫ pullback.fst h e₁) h).app F
    have k₄ := (Scheme.etalePullbackComp i p₁).app G
    have k₅ := (Scheme.etalePullbackComp (g ≫ pullback.fst h e₁) (i ≫ p₁)).app G
    have e₂ : (g ≫ pullback.snd h e₁) ≫ e₁ = (g ≫ pullback.fst h e₁) ≫ h := by rw [Category.assoc, Category.assoc, pullback.condition]
    have e₃ : (g ≫ pullback.fst h e₁) ≫ i ≫ p₁ = E.toBase := by rw [Category.assoc, ← hg]
    rw [e₂] at k₂
    rw [e₃] at k₅
    have h₁ := isConstructibleSheaf_etalePullback (g ≫ pullback.snd h e₁) hFe₁
    exact h₁.of_iso (k₂ ≪≫ k₃.symm ≪≫ (etalePullback (g ≫ pullback.fst h e₁)).mapIso (ψ ≪≫ k₄) ≪≫ k₅)
  -- the neighbourhood of `x`
  obtain ⟨z, hz, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := p₁) (g := E.toBase) w₁ E.point E.map_point.symm
  let d : pullback p₁ E.toBase ⟶ V := pullback.fst p₁ E.toBase
  have hGd : IsConstructibleSheaf ((etalePullback d).obj ((etalePullback p₁).obj G)) := by
    have k₁ := (Scheme.etalePullbackComp d p₁).app G
    have k₂ := (Scheme.etalePullbackComp (pullback.snd p₁ E.toBase) E.toBase).app G
    have e₂ : d ≫ p₁ = pullback.snd p₁ E.toBase ≫ E.toBase := pullback.condition
    rw [e₂] at k₁
    exact (isConstructibleSheaf_etalePullback (pullback.snd p₁ E.toBase) hGc).of_iso (k₂ ≪≫ k₁.symm)
  refine ⟨pullback p₁ E.toBase, d ≫ e, inferInstance, ⟨z, ?_⟩, hGd.of_iso ((etalePullback d).mapIso
    (θ.symm ≪≫ (etalePushforward i).mapIso ψ.symm ≪≫ (asIso ((Scheme.etaleBaseChangeMap hsq.w).app F)).symm) ≪≫ (Scheme.etalePullbackComp d e).app _)⟩
  rw [Scheme.Hom.comp_apply]
  exact (congrArg e hz).trans hew₁

end SGA.SGA1.ExposeXIII
