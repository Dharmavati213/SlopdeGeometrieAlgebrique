/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Fields.GaloisInvariantClopen
import SGA.SGA1.ExposeIX.TwistedDoubleCover
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.Sites.EtalePoint

/-!
# A covering that does not come from the base field

Let `X` be the union of two affine open sets `U₁`, `U₂`, let `X̄ = X ×_S Spec K`, and let `E` be a
double covering of `X̄` that is trivial over both open sets. Over the intersection, the two
trivializations agree on an open set `N₀` and differ on an open set `N₁`. Suppose that for every
finite subset `F` of `K` there is a point `t` of `X` with values in `K`, and an endomorphism `σ` of
`K` that fixes `F`, such that `(t, 1)` lies in `N₁` and `(t, σ)` lies in `N₀`. Then no component of
the inverse image of a finite covering of `X` maps to `E` (`false_of_hom_twistedCover`).

This is the main point of the counterexample to IX.6.1.
-/

universe u

open CategoryTheory Limits TopologicalSpace AlgebraicGeometry

namespace SGA.SGA1.ExposeIX

variable {X X' S : Scheme.{u}} [IsAffine S] {K : Type u} [Field K]
  {f : X ⟶ S} {p : X' ⟶ X} {q : X' ⟶ Spec (.of K)} {j : Spec (.of K) ⟶ S}

/-- `exists_finset_forall_mem_iff` over an affine open set. -/
lemma exists_finset_forall_mem_iff_of_isAffineOpen (h : IsPullback p q f j) {T : X.Opens}
    (hT : IsAffineOpen T) {C C' : X'.Opens} (hC : C ⊔ C' = p ⁻¹ᵁ T) (hd : Disjoint C C') :
    ∃ F : Finset K, ∀ (y y' : Spec (.of K) ⟶ X') (σ : K →+* K), (∀ c ∈ F, σ c = c) →
      y ≫ p = y' ≫ p → y ≫ q = 𝟙 _ → y' ≫ q = Spec.map (CommRingCat.ofHom σ) →
      ∀ x, y x ∈ p ⁻¹ᵁ T → (y x ∈ C ↔ y' x ∈ C) := by
  have : IsAffine T := hT
  have hP : IsPullback (p ∣_ T) ((p ⁻¹ᵁ T).ι ≫ q) (T.ι ≫ f) j :=
    (isPullback_morphismRestrict p T).flip.flip.paste_vert h |>.flip.flip
  have hcl : IsClopen ((p ⁻¹ᵁ T).ι ⁻¹' (C : Set X')) := by
    refine ⟨?_, C.2.preimage (p ⁻¹ᵁ T).ι.continuous⟩
    have : ((p ⁻¹ᵁ T).ι ⁻¹' (C : Set X'))ᶜ = (p ⁻¹ᵁ T).ι ⁻¹' (C' : Set X') := by
      ext z
      have hz : (p ⁻¹ᵁ T).ι z ∈ C ⊔ C' := by rw [hC]; exact z.2
      constructor
      · intro hz'
        exact hz.resolve_left hz'
      · intro hz' hz''
        exact (hd.le_bot ⟨hz'', hz'⟩ : _ ∈ (⊥ : X'.Opens))
    rw [← isOpen_compl_iff, this]
    exact C'.2.preimage (p ⁻¹ᵁ T).ι.continuous
  obtain ⟨F, hF⟩ := exists_finset_forall_mem_iff hP hcl
  refine ⟨F, fun y y' σ hσ hp hq hq' x hx ↦ ?_⟩
  have hr (y₁ : Spec (.of K) ⟶ X') (hy₁ : y ≫ p = y₁ ≫ p) :
      Set.range y₁ ⊆ Set.range (p ⁻¹ᵁ T).ι := by
    rintro _ ⟨x', rfl⟩
    rw [Scheme.Opens.range_ι]
    obtain rfl : x = x' := Subsingleton.elim _ _
    change p (y₁ x) ∈ T
    rw [← Scheme.Hom.comp_apply, ← hy₁, Scheme.Hom.comp_apply]
    exact hx
  have hl := hF (IsOpenImmersion.lift (p ⁻¹ᵁ T).ι y (hr y rfl))
    (IsOpenImmersion.lift (p ⁻¹ᵁ T).ι y' (hr y' hp)) σ hσ (by
      rw [← cancel_mono T.ι, Category.assoc, Category.assoc, morphismRestrict_ι,
        IsOpenImmersion.lift_fac_assoc, IsOpenImmersion.lift_fac_assoc, hp])
    (by rw [IsOpenImmersion.lift_fac_assoc, hq]) (by rw [IsOpenImmersion.lift_fac_assoc, hq']) x
  simp only [Set.mem_preimage, ← Scheme.Hom.comp_apply, IsOpenImmersion.lift_fac] at hl
  exact hl

variable [IsSepClosed K]

/-- No component `Z` of the inverse image of a finite covering `Y` of `X` maps to the twisted
covering `E` of `X̄ = X ×_S Spec K`, if the twist is not defined over a finite extension. -/
theorem false_of_hom_twistedCover (h : IsPullback p q f j) {U₁ U₂ : X.Opens}
    (hU₁ : IsAffineOpen U₁) (hU₂ : IsAffineOpen U₂) {E : Scheme.{u}} {π : E ⟶ X'}
    {A A' B B' : E.Opens} (hA : A ⊔ A' = π ⁻¹ᵁ p ⁻¹ᵁ U₁) (dA : Disjoint A A')
    (hB : B ⊔ B' = π ⁻¹ᵁ p ⁻¹ᵁ U₂) (dB : Disjoint B B') {N₁ N₀ : X'.Opens}
    (hN₀ : ∀ z : E, π z ∈ N₀ → (z ∈ A ↔ z ∈ B)) (hN₁ : ∀ z : E, π z ∈ N₁ → (z ∈ A ↔ z ∈ B'))
    (hN : N₁ ≤ p ⁻¹ᵁ U₁ ⊓ p ⁻¹ᵁ U₂)
    (hpt : ∀ F : Finset K, ∃ (σ : K →+* K) (x x' : Spec (.of K) ⟶ X'), (∀ c ∈ F, σ c = c) ∧
      x ≫ p = x' ≫ p ∧ x ≫ q = 𝟙 _ ∧ x' ≫ q = Spec.map (CommRingCat.ofHom σ) ∧
      (∀ t, x t ∈ N₁) ∧ ∀ t, x' t ∈ N₀)
    {Y : Scheme.{u}} (b : Y ⟶ X) [IsFinite b] {Y' : Scheme.{u}} {p' : Y' ⟶ Y} {b' : Y' ⟶ X'}
    (hY : IsPullback p' b' b p) {Z : Scheme.{u}} (i : Z ⟶ Y') [IsOpenImmersion i]
    [IsClosedImmersion i] [Etale (i ≫ b')] [Surjective (i ≫ b')] (g : Z ⟶ E)
    (hg : g ≫ π = i ≫ b') : False := by
  classical
  have hPY : IsPullback p' (b' ≫ q) (b ≫ f) j := hY.paste_vert h
  have key {U : X.Opens} (hU : IsAffineOpen U) {D D' : E.Opens} (hD : D ⊔ D' = π ⁻¹ᵁ p ⁻¹ᵁ U)
      (dD : Disjoint D D') : ∃ F : Finset K, ∀ (y y' : Spec (.of K) ⟶ Y') (σ : K →+* K),
      (∀ c ∈ F, σ c = c) → y ≫ p' = y' ≫ p' → y ≫ b' ≫ q = 𝟙 _ →
      y' ≫ b' ≫ q = Spec.map (CommRingCat.ofHom σ) →
      ∀ x, y x ∈ p' ⁻¹ᵁ b ⁻¹ᵁ U → (y x ∈ i ''ᵁ g ⁻¹ᵁ D ↔ y' x ∈ i ''ᵁ g ⁻¹ᵁ D) := by
    let R : Y'.Opens := ⟨(Set.range i)ᶜ, i.isClosedEmbedding.isClosed_range.isOpen_compl⟩
    have hmem (z : Z) : i z ∈ p' ⁻¹ᵁ b ⁻¹ᵁ U ↔ g z ∈ D ⊔ D' := by
      rw [hD]
      change b (p' (i z)) ∈ U ↔ p (π (g z)) ∈ U
      have e₁ : b (p' (i z)) = p (b' (i z)) := by
        rw [← Scheme.Hom.comp_apply, hY.w, Scheme.Hom.comp_apply]
      have e₂ : π (g z) = b' (i z) := by
        rw [← Scheme.Hom.comp_apply, hg, Scheme.Hom.comp_apply]
      rw [e₁, e₂]
    refine exists_finset_forall_mem_iff_of_isAffineOpen hPY (hU.preimage b)
      (C' := i ''ᵁ g ⁻¹ᵁ D' ⊔ (R ⊓ p' ⁻¹ᵁ b ⁻¹ᵁ U)) ?_ ?_
    · ext z
      by_cases hz : z ∈ Set.range i
      · obtain ⟨z, rfl⟩ := hz
        have e (D : E.Opens) : i z ∈ i ''ᵁ g ⁻¹ᵁ D ↔ g z ∈ D :=
          ⟨fun ⟨z', hz', e⟩ ↦ i.isOpenEmbedding.injective e ▸ hz', fun h ↦ ⟨z, h, rfl⟩⟩
        refine Iff.trans ?_ (hmem z).symm
        constructor
        · rintro (hz | hz | hz)
          · exact Or.inl ((e D).mp hz)
          · exact Or.inr ((e D').mp hz)
          · exact absurd ⟨z, rfl⟩ hz.1
        · rintro (hz | hz)
          · exact Or.inl ((e D).mpr hz)
          · exact Or.inr (Or.inl ((e D').mpr hz))
      · constructor
        · rintro (⟨z, -, rfl⟩ | ⟨z, -, rfl⟩ | hz')
          · exact absurd ⟨z, rfl⟩ hz
          · exact absurd ⟨z, rfl⟩ hz
          · exact hz'.2
        · exact fun hz' ↦ Or.inr (Or.inr ⟨hz, hz'⟩)
    · refine disjoint_iff_inf_le.mpr ?_
      rintro _ ⟨⟨z, hz, rfl⟩, ⟨z', hz', e⟩ | hz'⟩
      · obtain rfl := i.isOpenEmbedding.injective e
        exact (dD.le_bot ⟨hz, hz'⟩ : g z' ∈ (⊥ : E.Opens)).elim
      · exact (hz'.1 ⟨z, rfl⟩).elim
  obtain ⟨F₁, hF₁⟩ := key hU₁ hA dA
  obtain ⟨F₂, hF₂⟩ := key hU₂ hB dB
  obtain ⟨F₃, hF₃⟩ := key hU₁ (D := π ⁻¹ᵁ p ⁻¹ᵁ U₁) (D' := ⊥) (by simp) disjoint_bot_right
  obtain ⟨σ, x, x', hσ, hxp, hxq, hxq', hx₁, hx₀⟩ := hpt (F₁ ∪ F₂ ∪ F₃)
  let t : Spec (.of K) := default
  obtain ⟨z₀, hz₀⟩ := (i ≫ b').surjective (x t)
  obtain ⟨z, hz, -⟩ := Scheme.exists_fac_of_etale_of_isSepClosed (i ≫ b') x z₀ hz₀
  let y := z ≫ i
  have hyb : y ≫ b' = x := by rw [Category.assoc, hz]
  let y' : Spec (.of K) ⟶ Y' := hY.lift (y ≫ p') x' (by
    rw [Category.assoc, hY.w, ← Category.assoc, hyb, hxp])
  have hy'p : y ≫ p' = y' ≫ p' := (hY.lift_fst _ _ _).symm
  have hy'b : y' ≫ b' = x' := hY.lift_snd _ _ _
  have hy₁ : y ≫ b' ≫ q = 𝟙 _ := by rw [← Category.assoc, hyb, hxq]
  have hy₂ : y' ≫ b' ≫ q = Spec.map (CommRingCat.ofHom σ) := by rw [← Category.assoc, hy'b, hxq']
  have hyU {U : X.Opens} (hU : p (x t) ∈ U) : y t ∈ p' ⁻¹ᵁ b ⁻¹ᵁ U := by
    have e₁ : b (p' (y t)) = p (b' (y t)) := by
      rw [← Scheme.Hom.comp_apply, hY.w, Scheme.Hom.comp_apply]
    have e₂ : b' (y t) = x t := by rw [← Scheme.Hom.comp_apply, hyb]
    change b (p' (y t)) ∈ U
    rw [e₁, e₂]
    exact hU
  have hxU := hN (hx₁ t)
  have h₁ := hF₁ y y' σ (fun c hc ↦ hσ c (by simp [hc])) hy'p hy₁ hy₂ t (hyU hxU.1)
  have h₂ := hF₂ y y' σ (fun c hc ↦ hσ c (by simp [hc])) hy'p hy₁ hy₂ t (hyU hxU.2)
  have h₃ := hF₃ y y' σ (fun c hc ↦ hσ c (by simp [hc])) hy'p hy₁ hy₂ t (hyU hxU.1)
  have hyt : y t = i (z t) := Scheme.Hom.comp_apply _ _ _
  have hπz : π (g (z t)) = x t := by
    rw [← Scheme.Hom.comp_apply, hg, ← Scheme.Hom.comp_apply, hz]
  obtain ⟨z', hz'⟩ : ∃ z', i z' = y' t := by
   obtain ⟨z', -, hz'⟩ := h₃.mp (by
    rw [hyt]
    exact ⟨z t, by change p (π (g (z t))) ∈ U₁; rw [hπz]; exact hxU.1, rfl⟩)
   exact ⟨z', hz'⟩
  have hπz' : π (g z') = x' t := by
    rw [← Scheme.Hom.comp_apply, hg, Scheme.Hom.comp_apply, hz', ← Scheme.Hom.comp_apply, hy'b]
  have e (D : E.Opens) (z : Z) : i z ∈ i ''ᵁ g ⁻¹ᵁ D ↔ g z ∈ D :=
    ⟨fun ⟨z', hz', e⟩ ↦ i.isOpenEmbedding.injective e ▸ hz', fun h ↦ ⟨z, h, rfl⟩⟩
  rw [hyt, ← hz', e, e] at h₁ h₂
  have e₁ := hN₁ (g (z t)) (hπz ▸ hx₁ t)
  have e₀ := hN₀ (g z') (hπz' ▸ hx₀ t)
  have hBB : g (z t) ∈ B ⊔ B' := by
    rw [hB]
    change p (π (g (z t))) ∈ U₂
    rw [hπz]
    exact hxU.2
  have hnot : ¬ (g (z t) ∈ B ∧ g (z t) ∈ B') := fun h ↦
    (dB.le_bot h : g (z t) ∈ (⊥ : E.Opens))
  have hor : g (z t) ∈ B ∨ g (z t) ∈ B' := hBB
  tauto

end SGA.SGA1.ExposeIX
