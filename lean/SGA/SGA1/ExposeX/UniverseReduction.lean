/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeV.FundamentalGroupUniverse
import SGA.SGA1.ExposeX.CurveCharZero
import SGA.SGA1.ExposeX.CurvePrimeToP
import SGA.SGA1.ExposeX.TopologicallyFiniteCharP

/-!
# SGA 1, Exposé X: 2.6, 2.9, 2.12 and 3.10 in every universe

Several theorems of Exposé X are proved by comparison with the topology of `X(ℂ)`, so first for
fields `k : Type`. Here the universe is removed. A proper scheme `X` over an algebraically closed
field `k` comes from a scheme `X₀` over a countable algebraically closed subfield `k₀` (EGA IV
8.8.2), and `π₁(X) ≅ π₁(X₀)` (X.1.8). As `k₀` is countable, `X₀` has a copy `X₁` in universe `0`,
with the same étale coverings.

* `exists_model_universe_zero`: the scheme `X₁`;
* `topologicallyFiniteStatement_universe`, `isTopologicallyFG_etaleFundamentalGroup_universe`:
  **X.2.9**;
* `finite_principalH1_universe`: **X.2.12** (Lang–Serre);
* `hasSurfaceGenerators_curve_universe`, `exists_topologicalGenerators_curve_universe`,
  `exists_isProLSurfaceGroup_of_charZero_universe`: **X.2.6**;
* `exists_isProLSurfaceGroup_primeToP_universe`: **X.3.10**.
-/

universe u v w w'

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

namespace SGA.SGA1.ExposeX

open ExposeXIII

/-- A field isomorphic to an algebraically closed field, in any universes, is algebraically
closed. -/
private lemma isAlgClosed_of_ringEquiv {k : Type u} {k' : Type v} [Field k] [Field k']
    [IsAlgClosed k] (r : k ≃+* k') : IsAlgClosed k' := by
  refine IsAlgClosed.of_exists_root _ fun p _ hp ↦ ?_
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root (p.map (r.symm : k' →+* k))
    (by rw [Polynomial.degree_map]; exact (Polynomial.degree_pos_of_irreducible hp).ne')
  refine ⟨r x, (r.symm).injective ?_⟩
  have h₁ : p.eval₂ (r.symm : k' →+* k) (r.symm (r x)) = 0 := by
    rw [RingEquiv.symm_apply_apply, ← Polynomial.eval_map]
    exact hx
  rw [map_zero, ← h₁]
  exact (Polynomial.hom_eval₂ p (RingHom.id k') (r.symm : k' →+* k) (r x))

/-- A proper connected scheme over an algebraically closed field has, in universe `0`, a model over
a countable algebraically closed subfield, with the same fundamental group. If it is smooth of
relative dimension `n`, so is the model. -/
theorem exists_model_universe_zero (k : Type u) [Field k] [IsAlgClosed k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [IsProper s] [ConnectedSpace X] :
    ∃ (k₁ : Type) (_ : Field k₁) (_ : IsAlgClosed k₁) (_ : k₁ →+* k) (X₁ : Scheme.{0})
      (q : X₁ ⟶ Spec (.of k₁)),
      IsProper q ∧ ConnectedSpace X₁ ∧
      (∀ n : ℕ, SmoothOfRelativeDimension n s → SmoothOfRelativeDimension n q) ∧
      ∀ (Ω₁ : Type) [Field Ω₁] [IsSepClosed Ω₁] (x₁ : Spec (.of Ω₁) ⟶ X₁)
        (Ω : Type u) [Field Ω] [IsSepClosed Ω] (x : Spec (.of Ω) ⟶ X),
        Nonempty (ExposeV.etaleFundamentalGroup Ω₁ x₁ ≃ₜ* ExposeV.etaleFundamentalGroup Ω x) := by
  obtain ⟨k₀, X₀, q₀, e, hk₀, hc, hq₀, -, -, h⟩ :=
    Scheme.exists_isPullback_of_isAlgClosed_countable k s
  have : IsAlgClosed k₀ := hk₀
  let ρ : Spec (.of k) ⟶ Spec (.of k₀) := Spec.map (CommRingCat.ofHom (algebraMap k₀ k))
  have : Flat ρ := by
    rw [HasRingHomProperty.Spec_iff (P := @Flat), CommRingCat.hom_ofHom,
      RingHom.flat_algebraMap_iff]
    infer_instance
  have : Surjective ρ := ⟨fun _ ↦ ⟨IsLocalRing.closedPoint k, Subsingleton.elim _ _⟩⟩
  have : ExposeIX.UniversallySubmersive ρ := inferInstance
  have h' : IsPullback e s q₀ ρ := h
  have : IsProper q₀ := ExposeIX.isProper_of_isPullback h'.flip ‹_›
  have he : Surjective e := MorphismProperty.of_isPullback h'.flip ‹Surjective ρ›
  have : ConnectedSpace X₀ := he.surj.connectedSpace e.continuous
  have : ConnectedSpace ↥(pullback q₀ ρ) :=
    h'.isoPullback.hom.surjective.connectedSpace h'.isoPullback.hom.continuous
  -- the copy in universe `0`
  have hs : Small.{0} k₀ := inferInstance
  have hsX : Scheme.IsSmall.{0} X₀ :=
    have : Small.{0} (CommRingCat.of k₀) := hs
    Scheme.IsSmall.of_locallyOfFiniteType q₀ (Scheme.isSmall_spec (.of k₀))
  obtain ⟨X₁, ⟨ε⟩⟩ := hsX.exists_universeIso
  let k₁ := Shrink.{0} k₀
  let r : k₁ ≃+* k₀ := Shrink.ringEquiv k₀
  have : IsAlgClosed k₁ := isAlgClosed_of_ringEquiv r.symm
  let η : (Spec (.of k₁)).UniverseIso (Spec (.of k₀)) :=
    Scheme.specUniverseIso (R := .of k₀) (S := .of k₁) r.symm
  let q : X₁ ⟶ Spec (.of k₁) := (ε.homEquiv η).symm q₀
  have hq : ε.homEquiv η q = q₀ := Equiv.apply_symm_apply _ _
  have : IsProper q := Scheme.isProper_of_universeIso.{0, u} ε η hq
  have : ConnectedSpace X₁ := ε.symm.homeo.surjective.connectedSpace ε.symm.homeo.continuous
  refine ⟨k₁, inferInstance, inferInstance, k₀.subtype.comp (r : k₁ →+* k₀), X₁, q, inferInstance,
    inferInstance, fun n hn ↦ ?_, fun Ω₁ _ _ x₁ Ω _ _ x ↦ ?_⟩
  · have hsm : Smooth s := SmoothOfRelativeDimension.smooth n s
    have : Smooth q₀ := MorphismProperty.of_isPullback_of_descendsAlong
      (P := @Smooth) (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact) h'.flip
      ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩ hsm
    have : SmoothOfRelativeDimension n q₀ := smoothOfRelativeDimension_of_isPullback h' n
    exact Scheme.smoothOfRelativeDimension_of_universeIso ε.symm η.symm (f := q₀) (f' := q) n rfl
  · obtain ⟨E⟩ := nonempty_continuousMulEquiv_pullback k₀ k q₀ (x ≫ e) (x ≫ h'.isoPullback.hom)
    obtain ⟨E'⟩ := nonempty_continuousMulEquiv_of_isIso h'.isoPullback.hom x
    obtain ⟨E''⟩ := ExposeV.nonempty_etaleFundamentalGroup_universeIso.{0, u} ε x₁ (x ≫ e)
    exact ⟨E''.trans (E'.trans E).symm⟩

/-! ### X.2.9 and X.2.12 -/

/-- **X.2.9**, for one scheme: the fundamental group of a proper connected scheme over an
algebraically closed field is topologically finitely generated, at every geometric point. Every
characteristic, every universe. -/
theorem isTopologicallyFG_etaleFundamentalGroup_universe (k : Type u) [Field k] [IsAlgClosed k]
    {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) [IsProper s] [ConnectedSpace X] (Ω : Type u) [Field Ω]
    [IsSepClosed Ω] (x : Spec (.of Ω) ⟶ X) :
    IsTopologicallyFG (ExposeV.etaleFundamentalGroup Ω x) := by
  obtain ⟨k₁, _, _, -, X₁, q, _, _, -, hE⟩ := exists_model_universe_zero k s
  obtain ⟨p⟩ : Nonempty X₁ := ConnectedSpace.toNonempty
  let y := ExposeV.geometricPointAt X₁ p
  obtain ⟨E⟩ := hE _ y Ω x
  exact (isTopologicallyFG_congr E).mp (isTopologicallyFG_etaleFundamentalGroup k₁ q _ y)

/-- **X.2.9** in every universe. -/
theorem topologicallyFiniteStatement_universe : TopologicallyFiniteStatement.{u} :=
  topologicallyFiniteStatement_iff.mpr fun k _ _ _ s _ _ Ω _ _ x ↦
    isTopologicallyFG_etaleFundamentalGroup_universe k s Ω x

/-- **X.2.12** (Lang–Serre) in every universe: a proper connected scheme over an algebraically
closed field has, for every finite group `G`, only finitely many principal coverings with group `G`
up to isomorphism. -/
theorem finite_principalH1_universe (k : Type u) [Field k] [IsAlgClosed k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [IsProper s] [ConnectedSpace X] (Ω : Type u) [Field Ω] [IsSepClosed Ω]
    (x : Spec (.of Ω) ⟶ X) (G : Type u) [Group G] [Finite G] [TopologicalSpace G]
    [DiscreteTopology G] : Finite (ExposeXI.PrincipalH1 (ExposeV.FEt.fiber Ω x) G) :=
  finite_principalH1_of_topologicallyFiniteStatement topologicallyFiniteStatement_universe k s Ω x G

/-! ### X.2.6 and X.3.10 -/

/-- The condition of being a pro-`L` surface group does not depend on the universe of the finite
groups used in it. -/
theorem IsProLSurfaceGroup.changeUniverse {Γ : Type v} [Group Γ] [TopologicalSpace Γ] {L : Set ℕ}
    {g n : ℕ} {x y : Fin g → Γ} {σ : Fin n → Γ} (h : IsProLSurfaceGroup.{w} L x y σ) :
    IsProLSurfaceGroup.{w'} L x y σ := by
  refine ⟨h.1, fun G _ _ _ hG ↦ ?_⟩
  have : Finite G := hG.1
  let G' := Shrink.{w} G
  let _ : TopologicalSpace G' := ⊥
  have : DiscreteTopology G' := ⟨rfl⟩
  let ε : G' ≃* G := Shrink.mulEquiv
  have hG' : IsLGroup L G' := by
    refine ⟨Finite.of_equiv G ε.symm.toEquiv, fun p hp hpG ↦ hG.2 p hp ?_⟩
    rwa [Nat.card_congr ε.toEquiv] at hpG
  let α : G →ₜ* G' := ⟨ε.symm.toMonoidHom, continuous_of_discreteTopology⟩
  let β : G' →ₜ* G := ⟨ε.toMonoidHom, continuous_of_discreteTopology⟩
  obtain ⟨h₁, h₂⟩ := h.2 G' hG'
  refine ⟨fun φ ψ hx hy hσ ↦ ?_, fun x' y' σ' hw ↦ ?_⟩
  · have := h₁ (α.comp φ) (α.comp ψ) (by
      funext i; exact congrArg ε.symm (congrFun hx i)) (by
      funext i; exact congrArg ε.symm (congrFun hy i)) (by
      funext i; exact congrArg ε.symm (congrFun hσ i))
    ext z
    exact ε.symm.injective (DFunLike.congr_fun this z)
  · obtain ⟨φ, hφx, hφy, hφσ⟩ := h₂ (ε.symm ∘ x') (ε.symm ∘ y') (ε.symm ∘ σ') (by
      rw [← map_surfaceWord ε.symm, hw, map_one])
    refine ⟨β.comp φ, ?_, ?_, ?_⟩
    · ext i
      exact (congrArg ε (congrFun hφx i)).trans (ε.apply_symm_apply _)
    · ext i
      exact (congrArg ε (congrFun hφy i)).trans (ε.apply_symm_apply _)
    · ext i
      exact (congrArg ε (congrFun hφσ i)).trans (ε.apply_symm_apply _)

/-- X.2.6 and X.3.10 together, in every universe: let `X` be a smooth proper connected curve over an
algebraically closed field `k` of characteristic exponent `p`, and `g = dim H¹(X, 𝒪_X)` its genus.
At every geometric point, `π₁(X)` is topologically generated by `2g` elements `sᵢ, tᵢ` with
`∏ sᵢ tᵢ sᵢ⁻¹ tᵢ⁻¹ = 1`, and its largest quotient prime to `p` is that of the profinite group with
these generators and this relation (`HasSurfaceGenerators`). -/
theorem hasSurfaceGenerators_curve_universe (k : Type u) [Field k] [IsAlgClosed k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 f] [IsProper f] [ConnectedSpace X]
    (Ω : Type u) [Field Ω] [IsSepClosed Ω] (x : Spec (.of Ω) ⟶ X) :
    HasSurfaceGenerators (ExposeV.etaleFundamentalGroup Ω x) (AlgebraicGeometry.genus f)
      (ringExpChar k) := by
  obtain ⟨k₁, _, _, ι, X₁, q, _, _, hsm, hE⟩ := exists_model_universe_zero k f
  have := hsm 1 inferInstance
  obtain ⟨p⟩ : Nonempty X₁ := ConnectedSpace.toNonempty
  let y := ExposeV.geometricPointAt X₁ p
  have hchar : ringExpChar k₁ = ringExpChar k := by
    have : ExpChar k (ringExpChar k₁) := expChar_of_injective_ringHom ι.injective _
    exact (ringExpChar.eq k _).symm
  have h₁ := hasSurfaceGenerators_curve k₁ q _ y
  rw [hchar] at h₁
  -- the genus
  obtain ⟨z⟩ : Nonempty X := ConnectedSpace.toNonempty
  let y' : Spec (.of (AlgebraicClosure (X.residueField z))) ⟶ X :=
    Spec.map (CommRingCat.ofHom (algebraMap (X.residueField z)
      (AlgebraicClosure (X.residueField z)))) ≫ X.fromSpecResidueField z
  obtain ⟨E'⟩ := hE _ y _ y'
  obtain ⟨s, t, -, -, h₃⟩ := h₁.of_equiv E'
  have hℓ : ∃ ℓ : ℕ, ℓ.Prime ∧ ℓ ≠ ringExpChar k ∧ (ℓ : k) ≠ 0 := by
    obtain ⟨p, hp⟩ := CharP.exists k
    have hprime := CharP.char_is_prime_or_zero k p
    obtain ⟨ℓ, hle, hℓ⟩ := Nat.exists_infinite_primes (p + ringExpChar k + 1)
    refine ⟨ℓ, hℓ, by omega, fun h0 ↦ ?_⟩
    have hdvd := (CharP.cast_eq_zero_iff k p ℓ).1 h0
    rcases (Nat.dvd_prime hℓ).1 hdvd with h1 | h1
    · rcases hprime with hpr | h0'
      · exact hpr.one_lt.ne' h1
      · omega
    · omega
  obtain ⟨ℓ, hℓ, hℓp, hℓk⟩ := hℓ
  have hg : AlgebraicGeometry.genus q = AlgebraicGeometry.genus f :=
    genus_eq_of_isProLSurfaceGroup f (L := {ℓ : ℕ | ℓ ≠ ringExpChar k}) hℓ hℓp hℓk
      (IsProLSurfaceGroup.changeUniverse h₃)
  rw [hg] at h₁
  obtain ⟨E⟩ := hE _ y Ω x
  exact h₁.of_equiv E

/-- X.2.6, first assertion, in every universe: let `X` be a smooth proper connected curve over an
algebraically closed field, and `g = dim H¹(X, 𝒪_X)` its genus. Then `π₁(X)` is topologically
generated by `2g` elements `sᵢ, tᵢ` with `∏ sᵢ tᵢ sᵢ⁻¹ tᵢ⁻¹ = 1`, at every geometric point and in
every characteristic. -/
theorem exists_topologicalGenerators_curve_universe (k : Type u) [Field k] [IsAlgClosed k]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 f] [IsProper f]
    [ConnectedSpace X] (Ω : Type u) [Field Ω] [IsSepClosed Ω] (x : Spec (.of Ω) ⟶ X) :
    ∃ s t : Fin (AlgebraicGeometry.genus f) → ExposeV.etaleFundamentalGroup Ω x,
      (List.ofFn fun i ↦ s i * t i * (s i)⁻¹ * (t i)⁻¹).prod = 1 ∧
      Dense (Subgroup.closure (Set.range s ∪ Set.range t) :
        Set (ExposeV.etaleFundamentalGroup Ω x)) := by
  obtain ⟨s, t, h1, h2, -⟩ := hasSurfaceGenerators_curve_universe k f Ω x
  exact ⟨s, t, h1, h2⟩

/-- **X.3.10** in every universe: let `X` be a smooth proper connected curve of genus
`g = dim H¹(X, 𝒪_X)` over an algebraically closed field of characteristic `p > 0`. The largest
quotient `π₁(X)^(p)` of `π₁(X)` prime to `p` is the one of the profinite group with generators
`sᵢ, tᵢ` (`i < g`) and the only relation `∏ sᵢ tᵢ sᵢ⁻¹ tᵢ⁻¹ = 1`. This is stated with
`IsProLSurfaceGroup` for the set of the prime numbers `≠ p`. The finite groups in this condition are
in universe `0`, which changes nothing (`IsProLSurfaceGroup.changeUniverse`). -/
theorem exists_isProLSurfaceGroup_primeToP_universe (k : Type u) [Field k] [IsAlgClosed k] (p : ℕ)
    [CharP k p] (hp : p.Prime) {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
    [SmoothOfRelativeDimension 1 f] [IsProper f] [ConnectedSpace X] (Ω : Type u) [Field Ω]
    [IsSepClosed Ω] (x : Spec (.of Ω) ⟶ X) :
    ∃ s t : Fin (AlgebraicGeometry.genus f) → ExposeV.etaleFundamentalGroup Ω x,
      IsProLSurfaceGroup.{0} {ℓ : ℕ | ℓ ≠ p} s t (Fin.elim0 : Fin 0 → _) := by
  obtain ⟨s, t, -, -, h3⟩ := hasSurfaceGenerators_curve_universe k f Ω x
  have : ExpChar k p := ExpChar.prime hp
  rw [ringExpChar.eq k p] at h3
  exact ⟨s, t, h3⟩

/-- **X.2.6**, last assertion, in every universe: let `X` be a smooth proper connected curve over an
algebraically closed field of characteristic `0`, and `g = dim H¹(X, 𝒪_X)` its genus. At every
geometric point, `π₁(X)` is the profinite group with generators `sᵢ, tᵢ` (`i < g`) and the only
relation `∏ sᵢ tᵢ sᵢ⁻¹ tᵢ⁻¹ = 1`. The presentation is stated with `IsProLSurfaceGroup` for the set
of all primes. -/
theorem exists_isProLSurfaceGroup_of_charZero_universe (k : Type u) [Field k] [IsAlgClosed k]
    [CharZero k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 f]
    [IsProper f] [ConnectedSpace X] (Ω : Type u) [Field Ω] [IsSepClosed Ω]
    (x : Spec (.of Ω) ⟶ X) :
    ∃ s t : Fin (AlgebraicGeometry.genus f) → ExposeV.etaleFundamentalGroup Ω x,
      IsProLSurfaceGroup.{0} Set.univ s t (Fin.elim0 : Fin 0 → _) := by
  obtain ⟨s, t, h1, -, h3⟩ := hasSurfaceGenerators_curve_universe k f Ω x
  have hL (G : Type) [Group G] (hG : IsLGroup Set.univ G) :
      IsLGroup {ℓ : ℕ | ℓ ≠ ringExpChar k} G := by
    refine ⟨hG.1, fun ℓ hℓ _ ↦ ?_⟩
    change ℓ ≠ ringExpChar k
    rw [show ringExpChar k = 1 from ringExpChar.eq k 1]
    exact hℓ.ne_one
  refine ⟨s, t, ?_, fun G _ _ _ hG ↦ h3.2 G (hL G hG)⟩
  rw [surfaceWord_zero_points, h1]
  exact Subgroup.one_mem _

end SGA.SGA1.ExposeX
