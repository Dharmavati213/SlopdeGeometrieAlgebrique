/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeV.QuotientDescent
import SGA.SGA1.ExposeVIII.DescentDatumOfAction

/-!
# SGA 1, Exposé VIII.7.10: free involutions and their quotients

* `involutionAct`: the action of a group with two elements, given by a map `s` with `s² = 1`.
* `exists_isAffine_free`: let `s` be an involution of an affine scheme, and `P` a closed point that `s` moves. There is a stable
  affine open neighbourhood of `P` with a function `u` such that `s(u) - u` is invertible. So the action is free there.
* `exists_principalCovering`: the quotient of an affine scheme of finite type over a field by a free action of a finite group.
* `isIso_actionGraph_pullbackAction`: the base change of such a quotient along a flat morphism is a principal covering.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry

namespace SGA.SGA1.ExposeVIII

open ExposeV (IsRightAction inertiaGroup SectionsAreInvariant pullbackAction pullbackAction_fst pullbackAction_snd
  isRightAction_pullbackAction)

section Act

variable {G : Type u} [Group G] {W W' : Scheme.{u}}

open scoped Classical in
/-- The map by which an element of a group with two elements acts: the identity, or the involution `s`. -/
noncomputable def involutionAct (s : W ⟶ W) (δ : G) : W ⟶ W := if δ = 1 then 𝟙 W else s

lemma involutionAct_one (s : W ⟶ W) : involutionAct s (1 : G) = 𝟙 W := by simp [involutionAct]

lemma involutionAct_of_ne (s : W ⟶ W) {δ : G} (h : δ ≠ 1) : involutionAct s δ = s := by simp [involutionAct, h]

/-- A group with two elements has one element besides the unit, and its square is the unit. -/
lemma exists_of_card_eq_two (hG : Nat.card G = 2) : ∃ γ : G, γ ≠ 1 ∧ (∀ δ : G, δ = 1 ∨ δ = γ) ∧ γ * γ = 1 := by
  obtain ⟨γ, hne, huniv⟩ := (Nat.card_eq_two_iff' (1 : G)).1 hG
  have hγ (δ : G) : δ = 1 ∨ δ = γ := or_iff_not_imp_left.2 fun h ↦ huniv δ h
  refine ⟨γ, hne, hγ, ?_⟩
  rcases hγ (γ * γ) with h | h
  · exact h
  · exact absurd (by simpa using h) hne

lemma isRightAction_involutionAct (hG : Nat.card G = 2) {s : W ⟶ W} (hs : s ≫ s = 𝟙 W) :
    IsRightAction (involutionAct s : G → (W ⟶ W)) where
  map_one := involutionAct_one s
  map_mul δ ε := by
    obtain ⟨γ, hγ1, hγ, hγγ⟩ := exists_of_card_eq_two hG
    rcases hγ δ with rfl | rfl
    · rw [one_mul, involutionAct_one, Category.id_comp]
    · rcases hγ ε with rfl | rfl
      · rw [mul_one, involutionAct_one, Category.comp_id]
      · rw [hγγ, involutionAct_one, involutionAct_of_ne s hγ1, hs]

lemma involutionAct_comp {s : W ⟶ W} {s' : W' ⟶ W'} {f : W ⟶ W'} (h : s ≫ f = f ≫ s') (δ : G) :
    involutionAct s δ ≫ f = f ≫ involutionAct s' δ := by
  by_cases hδ : δ = 1
  · rw [hδ, involutionAct_one, involutionAct_one, Category.id_comp, Category.comp_id]
  · rw [involutionAct_of_ne s hδ, involutionAct_of_ne s' hδ, h]

lemma involutionAct_comp_eq {s : W ⟶ W} {f : W ⟶ W'} (h : s ≫ f = f) (δ : G) : involutionAct s δ ≫ f = f := by
  by_cases hδ : δ = 1
  · rw [hδ, involutionAct_one, Category.id_comp]
  · rw [involutionAct_of_ne s hδ, h]

end Act

/-- An action is free, if for each `γ ≠ 1` there is a function `u` such that `γ(u) - u` is invertible. -/
lemma eq_one_of_mem_inertiaGroup_of_isUnit {G : Type u} [Group G] {W : Scheme.{u}} {T : G → (W ⟶ W)}
    (h : ∀ γ, γ ≠ 1 → ∃ v : Γ(W, ⊤), IsUnit ((T γ).appTop v - v)) (x : W) (γ : G) (hγ : γ ∈ inertiaGroup T x) : γ = 1 := by
  by_contra hne
  obtain ⟨v, hv⟩ := h γ hne
  have e : W.fromSpecResidueField x ≫ T γ = W.fromSpecResidueField x := hγ
  have e₁ : (W.fromSpecResidueField x).appTop ((T γ).appTop v) = (W.fromSpecResidueField x).appTop v := by
    have h₁ : (W.fromSpecResidueField x ≫ T γ).appTop v = (W.fromSpecResidueField x).appTop v := by rw [e]
    rwa [Scheme.Hom.comp_appTop] at h₁
  have h₂ : IsUnit ((W.fromSpecResidueField x).appTop.hom ((T γ).appTop v - v)) := hv.map _
  rw [map_sub, sub_eq_zero.2 e₁] at h₂
  have h₃ : Nontrivial Γ(Spec (W.residueField x), ⊤) :=
    (Scheme.ΓSpecIso (W.residueField x)).commRingCatIsoToRingEquiv.toEquiv.nontrivial
  exact not_isUnit_zero h₂

/-- Let `s` be an involution of an affine scheme, and `P` a closed point that `s` moves. There is a stable affine open neighbourhood
`W₁` of `P`, and a function `u` on `W₁` such that `s(u) - u` is invertible. -/
theorem exists_isAffine_free {W : Scheme.{u}} [IsAffine W] {s : W ⟶ W} (hs : s ≫ s = 𝟙 W) (P : W) (hP : IsClosed {P})
    (hne : s P ≠ P) : ∃ (W₁ : Scheme.{u}) (j : W₁ ⟶ W) (s₁ : W₁ ⟶ W₁) (x : W₁), IsAffine W₁ ∧ IsOpenImmersion j ∧
      s₁ ≫ j = j ≫ s ∧ s₁ ≫ s₁ = 𝟙 W₁ ∧ j x = P ∧ ∃ v : Γ(W₁, ⊤), IsUnit (s₁.appTop v - v) := by
  -- a function `f` that vanishes at `P` and not at `s(P)`
  obtain ⟨f, hf₁, hf₂⟩ := (isAffineOpen_top W).exists_basicOpen_le (V := ⟨{P}ᶜ, hP.isOpen_compl⟩) ⟨s P, hne⟩ trivial
  have hfP : P ∉ W.basicOpen f := fun h ↦ hf₁ h rfl
  let d : Γ(W, ⊤) := s.appTop f - f
  have hss (a : Γ(W, ⊤)) : s.appTop (s.appTop a) = a := by
    have h : (s ≫ s).appTop a = (𝟙 W : W ⟶ W).appTop a := by rw [hs]
    rwa [Scheme.Hom.comp_appTop, Scheme.Hom.id_appTop] at h
  have hsd : s.appTop d = -d := by
    change s.appTop.hom (s.appTop.hom f - f) = -(s.appTop.hom f - f)
    rw [map_sub, neg_sub]
    exact congrArg (· - s.appTop.hom f) (hss f)
  have hPd : P ∈ W.basicOpen d := by
    have h₁ : P ∈ W.basicOpen (s.appTop f) := by
      rw [← Scheme.preimage_basicOpen_top]
      exact hf₂
    have h₂ : d + f = s.appTop f := sub_add_cancel _ _
    rw [← h₂] at h₁
    rcases W.basicOpen_add_le d f h₁ with h | h
    · exact h
    · exact absurd h hfP
  have hstab : s ⁻¹ᵁ W.basicOpen d = W.basicOpen d := by
    rw [Scheme.preimage_basicOpen_top, hsd]
    refine le_antisymm (fun x hx ↦ ?_) fun x hx ↦ ?_
    · rw [Scheme.mem_basicOpen_top] at hx ⊢
      simpa using hx
    · rw [Scheme.mem_basicOpen_top] at hx ⊢
      simpa using hx
  let W₁ := W.basicOpen d
  have hrange : Set.range (W₁.ι ≫ s) ⊆ Set.range W₁.ι := by
    rintro _ ⟨x, rfl⟩
    rw [Scheme.Opens.range_ι]
    have hx : x.1 ∈ s ⁻¹ᵁ W₁ := by
      rw [hstab]
      exact x.2
    exact hx
  let s₁ : W₁.toScheme ⟶ W₁.toScheme := IsOpenImmersion.lift W₁.ι (W₁.ι ≫ s) hrange
  have hs₁ : s₁ ≫ W₁.ι = W₁.ι ≫ s := IsOpenImmersion.lift_fac _ _ _
  have happ (a : Γ(W, ⊤)) : s₁.appTop (W₁.ι.appTop a) = W₁.ι.appTop (s.appTop a) := by
    have h : (s₁ ≫ W₁.ι).appTop a = (W₁.ι ≫ s).appTop a := by rw [hs₁]
    rwa [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop] at h
  refine ⟨W₁, W₁.ι, s₁, ⟨P, hPd⟩, (isAffineOpen_top W).basicOpen d, inferInstance, hs₁, ?_, rfl, W₁.ι.appTop f, ?_⟩
  · rw [← cancel_mono W₁.ι, Category.assoc, hs₁, ← Category.assoc, hs₁, Category.assoc, hs, Category.comp_id,
      Category.id_comp]
  · rw [happ]
    have h₁ : IsUnit (W₁.ι.appTop.hom d) := by
      have h₂ : W₁.toScheme.basicOpen (W₁.ι.appTop d) = ⊤ := by
        rw [← Scheme.preimage_basicOpen_top]
        exact W₁.ι_preimage_self
      refine W₁.toScheme.toRingedSpace.isUnit_of_isUnit_germ ⊤ _ fun x hx ↦ ?_
      have h₃ : x ∈ W₁.toScheme.basicOpen (W₁.ι.appTop d) := by rw [h₂]; trivial
      exact (W₁.toScheme.mem_basicOpen_top _ x).1 h₃
    rw [map_sub] at h₁
    exact h₁

section Quotient

variable {G : Type u} [Group G] [Finite G] {W : Scheme.{u}} {T : G → (W ⟶ W)}

/-- The quotient of an affine scheme of finite type over a field by a free action of a finite group. -/
theorem exists_principalCovering [IsAffine W] (k : Type u) [Field k] (q : W ⟶ Spec (.of k)) [LocallyOfFiniteType q]
    (hT : IsRightAction T) (hTq : ∀ γ, T γ ≫ q = q) (hin : ∀ x γ, γ ∈ inertiaGroup T x → γ = 1) :
    ∃ (Y : Scheme.{u}) (p : W ⟶ Y) (r : Y ⟶ Spec (.of k)) (hTp : ∀ γ, T γ ≫ p = p), p ≫ r = q ∧ IsAffine Y ∧
      LocallyOfFiniteType r ∧ IsFinite p ∧ Etale p ∧ Surjective p ∧ (∀ U, SectionsAreInvariant T p hTp U) := by
  obtain ⟨Y, p, hTp, hp, hsec⟩ := ExposeV.isAdmissible_of_isAffine hT
  obtain ⟨r, hr, -⟩ := (ExposeV.isQuotient_of_sectionsAreInvariant hT fun U _ ↦ hsec U).existsUnique q hTq
  have hft : LocallyOfFiniteType (p ≫ r) := by rw [hr]; infer_instance
  have het : Etale p := ExposeV.etale_of_inertiaGroup_eq hT hTp hsec hin
  have hsec' : ∀ U, IsAffineOpen U → SectionsAreInvariant T p hTp U := fun U _ ↦ hsec U
  exact ⟨Y, p, r, hTp, hr, (ExposeV.isAffine_iff hT hTp hsec').1 inferInstance,
    ExposeV.locallyOfFiniteType_of_comp hT hTp hsec' r, ExposeV.isFinite_of_locallyOfFiniteType_comp hT hTp hsec' r, het,
    ExposeV.surjective_of_sectionsAreInvariant hT hTp hsec', hsec⟩

/-- Base change of the quotient by a free action along a flat morphism: the result is a principal covering. -/
theorem isIso_actionGraph_pullbackAction {Y Y' : Scheme.{u}} {p : W ⟶ Y} [IsFinite p] {hTp : ∀ γ, T γ ≫ p = p}
    (hT : IsRightAction T) (hsec : ∀ U, SectionsAreInvariant T p hTp U) (c : Y' ⟶ Y) [Flat c]
    (hin : ∀ x γ, γ ∈ inertiaGroup (pullbackAction hTp c) x → γ = 1) :
    IsIso (actionGraph (g := pullback.snd p c) (T := pullbackAction hTp c) (pullbackAction_snd hTp c)) := by
  have hfin : IsFinite (pullback.snd p c) := inferInstance
  have h := (ExposeV.principalCovering_tfae (isRightAction_pullbackAction hTp c hT) (pullbackAction_snd hTp c)).out 1 4
  exact (h.1 ⟨hfin, ExposeV.sectionsAreInvariant_pullback hTp c hT hsec, hin⟩).2.2.2

end Quotient

end SGA.SGA1.ExposeVIII
