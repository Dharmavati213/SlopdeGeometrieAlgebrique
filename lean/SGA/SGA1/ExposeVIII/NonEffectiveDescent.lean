/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeV.QuotientDescent
import SGA.SGA1.ExposeVIII.DescentDatumOfAction
import SGA.SGA1.ExposeVIII.HironakaConjugatePoints

/-!
# SGA 1, Exposé VIII.7.10 (i): a descent datum that is not effective

Let `k'` be a quadratic Galois extension of a field `k`. There is a proper and smooth scheme over `k'`, with a descent datum
relative to `Spec k' ⟶ Spec k`, which is not effective (`exists_not_isEffective_of_finrank_eq_two`).

The example: let `V` be Hironaka's threefold over `k`, with its symmetry `s`. The scheme is `V ⊗ k'`. The nontrivial element
of the Galois group acts by `s` on `V` and by itself on `k'`.

The proof is SGA's. Let `a` be a rational point of the special line in `V`. If the descent datum is effective, an affine open
subset of `V ⊗ k'` contains the points over `a` and `s(a)`. So an affine open subset of `V` contains `a` and `s(a)`
(`exists_isAffineOpen_of_galois`). This is impossible.
-/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Stacks.Examples.HironakaThreefold

namespace SGA.SGA1.ExposeVIII

open SGA.SGA1.ExposeV (IsRightAction specMap specAction specAction_comp_specMap isRightAction_specAction sumCopiesToBase)

section Galois

variable (k k' : Type u) [Field k] [Field k'] [Algebra k k'] [FiniteDimensional k k'] [IsGalois k k']

/-- The spectrum of a Galois extension is a principal covering. -/
theorem isIso_actionGraph_galois : IsIso (actionGraph (g := specMap (.of k') (.of k)) (T := specAction (.of k') Gal(k'/k))
    specAction_comp_specMap) := by
  have hinv : Algebra.IsInvariant k k' Gal(k'/k) := ⟨fun x hx ↦ by
    obtain ⟨y, hy⟩ := IntermediateField.mem_bot.1 ((IsGalois.mem_bot_iff_fixed x).2 hx)
    exact ⟨y, hy⟩⟩
  have hfin : IsFinite (specMap (.of k') (.of k)) :=
    (IsFinite.SpecMap_iff _).2 (RingHom.finite_algebraMap.2 ‹_›)
  have hinj : Function.Injective (algebraMap k k') := (algebraMap k k').injective
  have hin : ∀ (x : Spec (.of k')) (γ : Gal(k'/k)), γ ∈ ExposeV.inertiaGroup (specAction (.of k') Gal(k'/k)) x → γ = 1 := by
    intro x γ hγ
    have h₁ : (Spec (.of k')).fromSpecResidueField x ≫ specAction (.of k') Gal(k'/k) γ =
      (Spec (.of k')).fromSpecResidueField x := hγ
    obtain ⟨r, hr⟩ := Spec.map_surjective ((Spec (.of k')).fromSpecResidueField x)
    rw [← hr, specAction, ← Spec.map_comp] at h₁
    have h₂ := Spec.map_injective h₁
    refine AlgEquiv.ext fun a ↦ ?_
    have h₃ : r.hom (γ a) = r.hom a := congr($h₂ a)
    exact r.hom.injective h₃
  have h := (ExposeV.principalCovering_tfae (isRightAction_specAction (A := .of k') (G := Gal(k'/k)))
    (specAction_comp_specMap (A := .of k') (B := .of k) (G := Gal(k'/k)))).out 1 4
  exact (h.1 ⟨hfin, ExposeV.sectionsAreInvariant_specMap (A := .of k') (B := .of k) (G := Gal(k'/k)) hinj, hin⟩).2.2.2

end Galois

section Twist

variable {k k' : Type u} [Field k] [Field k'] [Algebra k k'] [FiniteDimensional k k'] [IsGalois k k'] {V : Scheme.{u}}
  (p : V ⟶ Spec (.of k))

/-- The action of the Galois group on `V ⊗ k'` given by a map `w : V ⟶ V` over `k` for each element of the group. -/
noncomputable def twistedAct (w : Gal(k'/k) → (V ⟶ V)) (hw : ∀ γ, w γ ≫ p = p) (γ : Gal(k'/k)) :
    pullback p (specMap (.of k') (.of k)) ⟶ pullback p (specMap (.of k') (.of k)) :=
  pullback.lift (pullback.fst _ _ ≫ w γ) (pullback.snd _ _ ≫ specAction (.of k') Gal(k'/k) γ) (by
    rw [Category.assoc, Category.assoc, hw, specAction_comp_specMap, pullback.condition])

variable {p} {w : Gal(k'/k) → (V ⟶ V)} (hw : ∀ γ, w γ ≫ p = p)

omit [FiniteDimensional k k'] [IsGalois k k'] in
lemma twistedAct_fst (γ : Gal(k'/k)) : twistedAct p w hw γ ≫ pullback.fst _ _ = pullback.fst _ _ ≫ w γ := pullback.lift_fst _ _ _

omit [FiniteDimensional k k'] [IsGalois k k'] in
lemma twistedAct_snd (γ : Gal(k'/k)) : twistedAct p w hw γ ≫ pullback.snd _ _ =
    pullback.snd _ _ ≫ specAction (.of k') Gal(k'/k) γ := pullback.lift_snd _ _ _

omit [FiniteDimensional k k'] [IsGalois k k'] in
lemma isRightAction_twistedAct (h1 : w 1 = 𝟙 V) (hmul : ∀ γ δ, w (γ * δ) = w γ ≫ w δ) :
    IsRightAction (twistedAct p w hw) where
  map_one := by
    apply pullback.hom_ext
    · rw [twistedAct_fst, h1, Category.comp_id, Category.id_comp]
    · rw [twistedAct_snd, isRightAction_specAction.map_one, Category.comp_id, Category.id_comp]
  map_mul γ δ := by
    apply pullback.hom_ext
    · rw [twistedAct_fst, Category.assoc, twistedAct_fst, ← Category.assoc, twistedAct_fst, Category.assoc, hmul]
    · rw [twistedAct_snd, Category.assoc, twistedAct_snd, ← Category.assoc, twistedAct_snd, Category.assoc,
        isRightAction_specAction.map_mul]

/-- The rational points of `V` and the points of `V ⊗ k'` over them. -/
lemma isPullback_point (v : Spec (.of k) ⟶ V) (hv : v ≫ p = 𝟙 _) :
    IsPullback (pullback.lift (specMap (.of k') (.of k) ≫ v) (𝟙 _) (by rw [Category.assoc, hv]; simp))
      (specMap (.of k') (.of k)) (pullback.fst p (specMap (.of k') (.of k))) v := by
  refine IsPullback.of_right (h₁₂ := pullback.snd p (specMap (.of k') (.of k))) (h₂₂ := p) (v₁₃ := specMap (.of k') (.of k))
    ?_ (pullback.lift_fst _ _ _) (IsPullback.of_hasPullback p (specMap (.of k') (.of k))).flip
  rw [pullback.lift_snd, hv]
  exact IsPullback.of_horiz_isIso ⟨by simp⟩

/-- Let `k'` be a quadratic Galois extension of `k`, and `V` a separated scheme over `k`. If an affine open subset of `V ⊗ k'`
contains the points over two rational points of `V`, then an affine open subset of `V` contains the two rational points. -/
theorem exists_isAffineOpen_of_galois [IsSeparated p] {γ : Gal(k'/k)} (hγ : ∀ δ : Gal(k'/k), δ = 1 ∨ δ = γ)
    (U : (pullback p (specMap (.of k') (.of k))).Opens) (hU : IsAffineOpen U) {ι : Type*} (v : ι → (Spec (.of k) ⟶ V))
    (hv : ∀ i, v i ≫ p = 𝟙 _) (hvU : ∀ (i : ι) (y : ↥(pullback p (specMap (.of k') (.of k)))),
      pullback.fst p (specMap (.of k') (.of k)) y = v i (IsLocalRing.closedPoint k) → y ∈ U) :
    ∃ W : V.Opens, IsAffineOpen W ∧ ∀ i, v i (IsLocalRing.closedPoint k) ∈ W := by
  let g : Spec (.of k') ⟶ Spec (.of k) := specMap (.of k') (.of k)
  let Y := pullback p g
  let q : Y ⟶ V := pullback.fst p g
  have hfin : IsFinite g := (IsFinite.SpecMap_iff _).2 (RingHom.finite_algebraMap.2 ‹_›)
  have hflat : Flat g := inferInstance
  have hsurj : Surjective g := inferInstance
  have hw1 : ∀ δ : Gal(k'/k), (fun _ ↦ 𝟙 V) δ ≫ p = p := fun _ ↦ Category.id_comp p
  let c : Gal(k'/k) → (Y ⟶ Y) := twistedAct p (fun _ ↦ 𝟙 V) hw1
  have hc : IsRightAction c := isRightAction_twistedAct hw1 rfl fun _ _ ↦ (Category.id_comp _).symm
  have hcq (δ : Gal(k'/k)) : c δ ≫ q = q := (twistedAct_fst hw1 δ).trans (Category.comp_id _)
  have hciso (δ : Gal(k'/k)) : IsIso (c δ) := ⟨c δ⁻¹, act_comp_act_inv hc δ, by
    have h := act_comp_act_inv hc δ⁻¹
    rwa [inv_inv] at h⟩
  -- two points of `V ⊗ k'` over the same point of `V` are conjugate
  have hconj (y z : Y) (hyz : q y = q z) : ∃ δ, c δ y = z := by
    have := isIso_actionGraph_galois k k'
    let D := DescentDatum.ofAction (g := g) (T := specAction (.of k') Gal(k'/k)) specAction_comp_specMap
      (fun δ ↦ twistedAct_snd hw1 δ) isRightAction_specAction hc
    have hpb : IsPullback D.q₁ D.q₂ q q := D.isPullback_q₁_q₂ (f := p) (h := q) (IsPullback.of_hasPullback p g) (by
      refine Sigma.hom_ext _ _ fun δ ↦ ?_
      have h₁ : Sigma.ι (fun _ : Gal(k'/k) ↦ Y) δ ≫ sumCopiesToBase Y Gal(k'/k) = 𝟙 Y := Sigma.ι_desc _ _
      have h₂ : Sigma.ι (fun _ : Gal(k'/k) ↦ Y) δ ≫ actionMap c = c δ := ι_actionMap δ
      change Sigma.ι (fun _ : Gal(k'/k) ↦ Y) δ ≫ sumCopiesToBase Y Gal(k'/k) ≫ q =
        Sigma.ι (fun _ : Gal(k'/k) ↦ Y) δ ≫ actionMap c ≫ q
      rw [← Category.assoc, h₁, Category.id_comp, ← Category.assoc, h₂, hcq])
    obtain ⟨r, hr₁, hr₂⟩ := Scheme.exists_preimage_of_isPullback hpb y z hyz
    obtain ⟨δ, y', hy'⟩ := ExposeV.exists_sigmaι_eq (Y := Y) (E := Gal(k'/k)) r
    have h₁ : Sigma.ι (fun _ : Gal(k'/k) ↦ Y) δ ≫ sumCopiesToBase Y Gal(k'/k) = 𝟙 Y := Sigma.ι_desc _ _
    have e₁ : y' = y := by
      rw [← hr₁, ← hy']
      exact (congr($h₁ y')).symm
    refine ⟨δ, ?_⟩
    rw [← hr₂, ← hy', ← e₁]
    exact (congr($(ι_actionMap (t := c) δ) y')).symm
  -- a stable affine open subset
  have hsepY : IsAffineHom (pullback.diagonal (terminal.from Y)) := by
    have : IsSeparated (terminal.from Y) := by
      rw [← terminal.comp_from (pullback.snd p g)]
      infer_instance
    infer_instance
  let U' : Y.Opens := U ⊓ c γ ⁻¹ᵁ U
  have hU' : IsAffineOpen U' := hU.inf (hU.preimage_of_isIso (c γ))
  have hγγ : γ * γ = 1 := by
    rcases hγ (γ * γ) with h | h
    · exact h
    · have : γ = 1 := by simpa using h
      rw [this, one_mul]
  have hst (δ : Gal(k'/k)) (y : Y) (hy : y ∈ U') : c δ y ∈ U' := by
    rcases hγ δ with rfl | rfl
    · rw [hc.map_one]
      exact hy
    · refine ⟨hy.2, ?_⟩
      have h : c δ ≫ c δ = 𝟙 Y := by rw [← hc.map_mul, hγγ, hc.map_one]
      have h' : c δ (c δ y) = y := congr($h y)
      change c δ (c δ y) ∈ U
      rw [h']
      exact hy.1
  have hqfin : IsFinite q := inferInstanceAs (IsFinite (pullback.fst p g))
  -- its image in `V`
  let W : V.Opens := ⟨(q '' (U' : Set Y)ᶜ)ᶜ, (q.isClosedMap _ U'.2.isClosed_compl).isOpen_compl⟩
  have hW : q ⁻¹ᵁ W = U' := by
    ext y
    constructor
    · intro hy
      by_contra h
      exact hy ⟨y, h, rfl⟩
    · rintro hy ⟨z, hz, hzy⟩
      obtain ⟨δ, hδ⟩ := hconj y z hzy.symm
      exact hz (hδ ▸ hst δ y hy)
  refine ⟨W, ?_, fun i ↦ ?_⟩
  · -- `W` is affine, because it is affine after the extension of the field
    have h₁ : IsPullback (q ⁻¹ᵁ W).ι (q ∣_ W) q W.ι := (isPullback_morphismRestrict q W).flip
    have h₂ : IsPullback ((q ⁻¹ᵁ W).ι ≫ pullback.snd p g) (q ∣_ W) g (W.ι ≫ p) :=
      h₁.paste_horiz (IsPullback.of_hasPullback p g).flip |>.flip.flip
    have h₃ : IsAffine (q ⁻¹ᵁ W).toScheme := by rw [hW]; exact hU'
    have h₄ : IsAffineHom ((q ⁻¹ᵁ W).ι ≫ pullback.snd p g) := isAffineHom_of_isAffine _
    have h₅ : IsAffineHom (W.ι ≫ p) :=
      MorphismProperty.of_isPullback_of_descendsAlong (P := @IsAffineHom) (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact) h₂
        ⟨⟨hsurj, hflat⟩, inferInstance⟩ h₄
    exact isAffine_of_isAffineHom (W.ι ≫ p)
  · rintro ⟨z, hz, hzv⟩
    refine hz ⟨hvU i z hzv, ?_⟩
    exact hvU i (c γ z) ((congr($(hcq γ) z)).trans hzv)

end Twist

section Main

variable (k k' : Type u) [Field k] [Field k'] [Algebra k k'] [IsGalois k k']

open scoped Classical in
/-- The map `V ⟶ V` by which an element of a group of order `2` acts: the identity, or the symmetry. -/
noncomputable def swapOfGalois (γ : Gal(k'/k)) : hironakaThreefold k ⟶ hironakaThreefold k :=
  if γ = 1 then 𝟙 _ else swapThreefold k

/-- **VIII.7.10 (i)** (Serre): let `k'` be a quadratic Galois extension of a field `k`. There is a proper and smooth scheme `X'`
over `k'`, with a descent datum relative to `Spec k' ⟶ Spec k`, which is not effective.

Here `X'` is `V ⊗ k'`, where `V` is Hironaka's threefold. SGA says "one can find" an extension: it holds for every quadratic
Galois extension. SGA asks for a free action on `V`; this is not needed, because the action on `V ⊗ k'` is free. SGA also says
that `X'` has dimension `3`. We do not state this; `V` is integral, and isomorphic to the projective space of dimension `3` over
a nonempty open subset (`isIntegral_hironakaThreefold`, `isIso_hironakaMorphism_restrict`). -/
theorem exists_not_isEffective_of_finrank_eq_two (h2 : Module.finrank k k' = 2) :
    ∃ D : DescentDatum (specMap (.of k') (.of k)), IsProper D.a ∧ Smooth D.a ∧ ¬ D.IsEffective := by
  have hfd : FiniteDimensional k k' := Module.finite_of_finrank_pos (by omega)
  have hiso := isIso_actionGraph_galois k k'
  -- the group has two elements
  have hcard : Nat.card Gal(k'/k) = 2 := by rw [IsGalois.card_aut_eq_finrank, h2]
  obtain ⟨γ, hγ1, hγ⟩ : ∃ γ : Gal(k'/k), γ ≠ 1 ∧ ∀ δ : Gal(k'/k), δ = 1 ∨ δ = γ := by
    obtain ⟨γ, hne, huniv⟩ := (Nat.card_eq_two_iff' (1 : Gal(k'/k))).1 hcard
    exact ⟨γ, hne, fun δ ↦ or_iff_not_imp_left.2 fun h ↦ huniv δ h⟩
  have hγγ : γ * γ = 1 := by
    rcases hγ (γ * γ) with h | h
    · exact h
    · exact absurd (by simpa using h) hγ1
  let p : hironakaThreefold k ⟶ Spec (.of k) := hironakaMorphism k ≫ threeSpaceToSpec k
  have hsm : Smooth p := smooth_hironakaThreefold k
  have hprop : IsProper p := by
    have := isProper_hironakaMorphism k
    have : IsProper (threeSpaceToSpec k) := Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff k 3
    infer_instance
  let w : Gal(k'/k) → (hironakaThreefold k ⟶ hironakaThreefold k) := swapOfGalois k k'
  have hw1 : w 1 = 𝟙 _ := if_pos rfl
  have hwγ : w γ = swapThreefold k := if_neg hγ1
  have hw (δ : Gal(k'/k)) : w δ ≫ p = p := by
    rcases hγ δ with rfl | rfl
    · rw [hw1, Category.id_comp]
    · rw [hwγ]
      exact swapThreefold_comp_toSpec k
  have hwmul (δ ε : Gal(k'/k)) : w (δ * ε) = w δ ≫ w ε := by
    rcases hγ δ with rfl | rfl
    · rw [one_mul, hw1, Category.id_comp]
    · rcases hγ ε with rfl | rfl
      · rw [mul_one, hw1, Category.comp_id]
      · rw [hγγ, hw1, hwγ, swapThreefold_comp_swapThreefold]
  have ht : IsRightAction (twistedAct p w hw) := isRightAction_twistedAct hw hw1 hwmul
  let D := DescentDatum.ofAction (g := specMap (.of k') (.of k)) (T := specAction (.of k') Gal(k'/k))
    specAction_comp_specMap (a := pullback.snd p (specMap (.of k') (.of k))) (fun δ ↦ twistedAct_snd hw δ)
    isRightAction_specAction ht
  refine ⟨D, inferInstanceAs (IsProper (pullback.snd p _)), inferInstanceAs (Smooth (pullback.snd p _)), fun heff ↦ ?_⟩
  have hfin : IsFinite (specMap (.of k') (.of k)) := (IsFinite.SpecMap_iff _).2 (RingHom.finite_algebraMap.2 hfd)
  -- a rational point of the special line
  obtain ⟨L, g, e, he, j, s, hs, hj, hnot⟩ := exists_line_not_exists_isAffineOpen k
  let v₁ : Spec (.of k) ⟶ hironakaThreefold k := s ≫ j
  have hv₁ : v₁ ≫ p = 𝟙 _ := by rw [Category.assoc, hj, hs]
  let v₂ : Spec (.of k) ⟶ hironakaThreefold k := v₁ ≫ swapThreefold k
  have hv₂ : v₂ ≫ p = 𝟙 _ := by
    rw [Category.assoc]
    exact (congrArg (v₁ ≫ ·) (swapThreefold_comp_toSpec k)).trans hv₁
  -- the points of `V ⊗ k'` over it
  let y₁ : Spec (.of k') ⟶ pullback p (specMap (.of k') (.of k)) :=
    pullback.lift (specMap (.of k') (.of k) ≫ v₁) (𝟙 _) (by rw [Category.assoc, hv₁]; simp)
  let o : Spec (.of k') := IsLocalRing.closedPoint k'
  obtain ⟨U, hU, hUorb⟩ := D.exists_isAffineOpen_orbit_subset_of_isEffective heff (y₁ o)
  have hcl (x : Spec (.of k)) : x = IsLocalRing.closedPoint k := Subsingleton.elim _ _
  have hfst₁ : pullback.fst p (specMap (.of k') (.of k)) (y₁ o) = v₁ (IsLocalRing.closedPoint k) := by
    have h := congr($(pullback.lift_fst (f := p) (g := specMap (.of k') (.of k)) (specMap (.of k') (.of k) ≫ v₁) (𝟙 _)
      (by rw [Category.assoc, hv₁]; simp)) o)
    refine h.trans ?_
    exact congrArg v₁ (hcl _)
  have huniq (v : Spec (.of k) ⟶ hironakaThreefold k) (hv : v ≫ p = 𝟙 _) (y z : ↥(pullback p (specMap (.of k') (.of k))))
      (hy : pullback.fst p (specMap (.of k') (.of k)) y = v (IsLocalRing.closedPoint k))
      (hz : pullback.fst p (specMap (.of k') (.of k)) z = v (IsLocalRing.closedPoint k)) : y = z := by
    obtain ⟨a, ha, -⟩ := Scheme.exists_preimage_of_isPullback (isPullback_point (k' := k') v hv) y _ hy
    obtain ⟨b, hb, -⟩ := Scheme.exists_preimage_of_isPullback (isPullback_point (k' := k') v hv) z _ hz
    rw [← ha, ← hb, Subsingleton.elim a b]
  have hmem₁ : y₁ o ∈ U := by
    have h := hUorb (act_mem_orbit_ofAction (g := specMap (.of k') (.of k)) (T := specAction (.of k') Gal(k'/k))
      specAction_comp_specMap (a := pullback.snd p (specMap (.of k') (.of k))) (fun δ ↦ twistedAct_snd hw δ)
      isRightAction_specAction ht (y₁ o) 1)
    rw [ht.map_one] at h
    exact h
  have hmem₂ : twistedAct p w hw γ (y₁ o) ∈ U := hUorb (act_mem_orbit_ofAction (g := specMap (.of k') (.of k))
    (T := specAction (.of k') Gal(k'/k)) specAction_comp_specMap (a := pullback.snd p (specMap (.of k') (.of k)))
    (fun δ ↦ twistedAct_snd hw δ) isRightAction_specAction ht (y₁ o) γ)
  have hfst₂ : pullback.fst p (specMap (.of k') (.of k)) (twistedAct p w hw γ (y₁ o)) = v₂ (IsLocalRing.closedPoint k) := by
    refine (congr($(twistedAct_fst hw γ) (y₁ o))).trans ?_
    change w γ (pullback.fst p (specMap (.of k') (.of k)) (y₁ o)) = _
    rw [hfst₁, hwγ]
    rfl
  obtain ⟨W, hW, hWv⟩ := exists_isAffineOpen_of_galois (p := p) hγ U hU (fun b : Bool ↦ if b then v₁ else v₂)
    (fun b ↦ by cases b <;> simp [hv₁, hv₂]) (fun b y hy ↦ by
      cases b
      · rw [huniq v₂ hv₂ y _ hy hfst₂]
        exact hmem₂
      · rw [huniq v₁ hv₁ y _ hy hfst₁]
        exact hmem₁)
  exact hnot (s (IsLocalRing.closedPoint k)) ⟨W, hW, hWv true, hWv false⟩

end Main

end SGA.SGA1.ExposeVIII
