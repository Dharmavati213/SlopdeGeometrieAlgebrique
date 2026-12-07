/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeX.CurveGenus
import SGA.SGA1.ExposeX.TopologicallyFiniteCharZeroDescent
import SGA.SGA1.ExposeXI.AbelianFundamentalGroup

/-!
# SGA 1, X.2.6 in characteristic `0`

X.2.6, last assertion: the fundamental group of a smooth proper connected curve of genus `g` over an
algebraically closed field `k` of characteristic `0` is the profinite group with generators `sᵢ, tᵢ`
(`i < g`) and the only relation `∏ sᵢ tᵢ sᵢ⁻¹ tᵢ⁻¹ = 1` (`exists_isProLSurfaceGroup_of_charZero`).

The case `k = ℂ` is `exists_isProLSurfaceGroup_genus`. In general the curve comes from a countable
algebraically closed subfield `k₀` of `k` (EGA IV 8.8.2), `k₀` embeds in `ℂ`, and the fundamental
group does not change (X.1.8).

* `smoothOfRelativeDimension_of_isPullback`: the relative dimension of a smooth scheme over a field
  can be computed after an extension of the field.
* `nonempty_continuousMulEquiv_pullback`: X.1.8 as an isomorphism of topological groups, at any
  geometric points.

Universe `0`, because the comparison with `X(ℂ)` is in universe `0`.
-/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Cardinal

noncomputable section

namespace SGA.SGA1.ExposeX

open ExposeXIII

set_option backward.isDefEq.respectTransparency.types false in
/-- Smoothness of a given relative dimension is stable under base change. -/
lemma smoothOfRelativeDimension_baseChange {X Y S T : Scheme.{u}} {e : Y ⟶ X} {g : Y ⟶ T}
    {f : X ⟶ S} {ρ : T ⟶ S} (n : ℕ) (h : IsPullback e g f ρ) (hf : SmoothOfRelativeDimension n f) :
    SmoothOfRelativeDimension n g :=
  have := smoothOfRelativeDimension_isStableUnderBaseChange (n := n)
  MorphismProperty.of_isPullback (P := @SmoothOfRelativeDimension n) h hf

/-- A smooth scheme over a field is smooth of relative dimension `n` if it is so after an extension
of the field. -/
theorem smoothOfRelativeDimension_of_isPullback {k K : Type u} [Field k] [Field K]
    {X Y : Scheme.{u}} {e : Y ⟶ X} {g : Y ⟶ Spec (.of K)} {f : X ⟶ Spec (.of k)}
    {ρ : Spec (.of K) ⟶ Spec (.of k)} (h : IsPullback e g f ρ) (n : ℕ) [Smooth f]
    [SmoothOfRelativeDimension n g] [Surjective e] : SmoothOfRelativeDimension n f := by
  choose V d hxV hV hdim using ExposeIII.CurveLift.exists_smoothOfRelativeDimension_nhds f
  refine ExposeIII.CurveLift.smoothOfRelativeDimension_of_forall_specializes f n
    fun x ↦ ⟨x, specializes_rfl, ?_⟩
  suffices hdn : d x = n by rw [hdim x, hdn]
  obtain ⟨y, rfl⟩ := e.surjective x
  -- the base change of `V`
  have hpb : IsPullback (e ∣_ V (e y)) ((e ⁻¹ᵁ V (e y)).ι ≫ g) ((V (e y)).ι ≫ f) ρ :=
    (isPullback_morphismRestrict e (V (e y))).paste_vert h
  have h1 : SmoothOfRelativeDimension (d (e y)) ((e ⁻¹ᵁ V (e y)).ι ≫ g) :=
    smoothOfRelativeDimension_baseChange _ hpb (hV _)
  have h2 : SmoothOfRelativeDimension n ((e ⁻¹ᵁ V (e y)).ι ≫ g) := by
    have : SmoothOfRelativeDimension (0 + n) ((e ⁻¹ᵁ V (e y)).ι ≫ g) := inferInstance
    rwa [zero_add] at this
  have hd := localTopologicalKrullDim_eq_of_smoothOfRelativeDimension (R := .of K)
    (Field.toIsField K) ((e ⁻¹ᵁ V (e y)).ι ≫ g) (d (e y)) ⟨y, hxV (e y)⟩
  have hn := localTopologicalKrullDim_eq_of_smoothOfRelativeDimension (R := .of K)
    (Field.toIsField K) ((e ⁻¹ᵁ V (e y)).ι ≫ g) n ⟨y, hxV (e y)⟩
  rw [hd] at hn
  exact_mod_cast hn

/-- The fundamental group of isomorphic schemes. -/
theorem nonempty_continuousMulEquiv_of_isIso {X Y : Scheme.{u}} [ConnectedSpace X]
    [ConnectedSpace Y] (i : X ⟶ Y) [IsIso i] {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (t : Spec (.of Ω) ⟶ X) :
    Nonempty (ExposeV.etaleFundamentalGroup Ω t ≃ₜ* ExposeV.etaleFundamentalGroup Ω (t ≫ i)) := by
  have h1 := ExposeXI.bijective_map_comp_map_of_comp_eq_id (Ω := Ω) i (inv i)
    (IsIso.hom_inv_id i) t
  have h2 := ExposeXI.bijective_map_comp_map_of_comp_eq_id (Ω := Ω) (inv i) i
    (IsIso.inv_hom_id i) (t ≫ i)
  rw [MonoidHom.coe_comp] at h1 h2
  have h3 : Function.Bijective (ExposeV.etaleFundamentalGroup.map Ω (inv i) (t ≫ i)) :=
    ⟨h2.1.of_comp, h1.2.of_comp⟩
  let φ := ExposeV.etaleFundamentalGroup.map Ω i t
  have hb : Function.Bijective φ := (Function.Bijective.of_comp_iff' h3 _).1 h1
  have hφ : Continuous φ := ExposeV.etaleFundamentalGroup.continuous_map Ω i t
  let e := Equiv.ofBijective φ hb
  exact ⟨{ toMulEquiv := MulEquiv.ofBijective φ hb
           continuous_toFun := hφ
           continuous_invFun := (hφ.homeoOfEquivCompactToT2 (f := e)).symm.continuous }⟩

/-- X.1.8, as an isomorphism of topological groups: the fundamental group of a proper connected scheme
over an algebraically closed field does not change when the field is extended, at any geometric
points. -/
theorem nonempty_continuousMulEquiv_pullback (k K : Type u) [Field k] [IsAlgClosed k] [Field K]
    [IsAlgClosed K] [Algebra k K] {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) [IsProper s]
    [ConnectedSpace X] {Ω₀ : Type u} [Field Ω₀] [IsSepClosed Ω₀] (x : Spec (.of Ω₀) ⟶ X)
    {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (y : Spec (.of Ω) ⟶ pullback s (Spec.map (CommRingCat.ofHom (algebraMap k K)))) :
    Nonempty (ExposeV.etaleFundamentalGroup Ω y ≃ₜ* ExposeV.etaleFundamentalGroup Ω₀ x) := by
  let ρ := Spec.map (CommRingCat.ofHom (algebraMap k K))
  let φ := ExposeV.etaleFundamentalGroup.map Ω (pullback.fst s ρ) y
  have hφ : Continuous φ := ExposeV.etaleFundamentalGroup.continuous_map Ω (pullback.fst s ρ) y
  have hb := bijective_map_pullback_fst k K s Ω y
  let e := Equiv.ofBijective φ hb
  let E : ExposeV.etaleFundamentalGroup Ω y ≃ₜ*
      ExposeV.etaleFundamentalGroup Ω (y ≫ pullback.fst s ρ) :=
    { toMulEquiv := MulEquiv.ofBijective φ hb
      continuous_toFun := hφ
      continuous_invFun := (hφ.homeoOfEquivCompactToT2 (f := e)).symm.continuous }
  obtain ⟨E'⟩ := ExposeV.etaleFundamentalGroup.nonempty_continuousMulEquiv Ω Ω₀
    (y ≫ pullback.fst s ρ) x
  exact ⟨E.trans E'⟩

/-- A pro-`L` surface group stays one under an isomorphism of topological groups. -/
lemma exists_isProLSurfaceGroup_of_equiv {Γ Γ' : Type*} [Group Γ] [TopologicalSpace Γ] [Group Γ']
    [TopologicalSpace Γ'] (E : Γ ≃ₜ* Γ') {L : Set ℕ} {g : ℕ}
    (h : ∃ s t : Fin g → Γ, IsProLSurfaceGroup.{u} L s t (Fin.elim0 : Fin 0 → Γ)) :
    ∃ s t : Fin g → Γ', IsProLSurfaceGroup.{u} L s t (Fin.elim0 : Fin 0 → Γ') := by
  obtain ⟨s, t, h⟩ := h
  have h2 := h.map E
  have hempty (f : Fin 0 → Γ') : f = Fin.elim0 := funext fun i ↦ i.elim0
  rw [hempty (_ ∘ _)] at h2
  exact ⟨_, _, h2⟩

/-- X.2.6 over a field which embeds in `ℂ`. -/
private theorem exists_isProLSurfaceGroup_of_mk_le_continuum (k : Type) [Field k] [IsAlgClosed k]
    [CharZero k] (hk : #k ≤ 𝔠) {X : Scheme.{0}} (f : X ⟶ Spec (.of k))
    [SmoothOfRelativeDimension 1 f] [IsProper f] [ConnectedSpace X] (Ω : Type) [Field Ω]
    [IsSepClosed Ω] (x : Spec (.of Ω) ⟶ X) :
    ∃ (g : ℕ) (s t : Fin g → ExposeV.etaleFundamentalGroup Ω x),
      IsProLSurfaceGroup.{0} Set.univ s t (Fin.elim0 : Fin 0 → _) := by
  obtain ⟨φ⟩ := Complex.nonempty_ringHom_of_mk_le_continuum k hk
  let _ : Algebra k ℂ := φ.toAlgebra
  let ρ := Spec.map (CommRingCat.ofHom (algebraMap k ℂ))
  have : GeometricallyConnected f := geometricallyConnected_of_isAlgClosed f
  have : ConnectedSpace ↥(pullback f ρ) :=
    GeometricallyConnected.connectedSpace_of_subsingleton (f := pullback.snd f ρ)
  let _ : (pullback f ρ).Over (Spec (.of ℂ)) := ⟨pullback.snd f ρ⟩
  have : IsProper (pullback f ρ ↘ Spec (.of ℂ)) := inferInstanceAs (IsProper (pullback.snd f ρ))
  have : SmoothOfRelativeDimension 1 (pullback f ρ ↘ Spec (.of ℂ)) :=
    smoothOfRelativeDimension_baseChange 1 (IsPullback.of_hasPullback f ρ) ‹_›
  obtain ⟨y⟩ : Nonempty ↥(pullback f ρ) := ConnectedSpace.toNonempty
  let t := ExposeV.geometricPointAt _ y
  obtain ⟨g, hg⟩ := exists_isProLSurfaceGroup_curve (pullback f ρ)
  obtain ⟨E⟩ := nonempty_continuousMulEquiv_pullback k ℂ f x t
  exact ⟨g, exists_isProLSurfaceGroup_of_equiv E (hg _ t)⟩

/-- X.2.6, last assertion: let `X` be a smooth proper connected curve over an algebraically closed
field `k` of characteristic `0`, and `g = dim H¹(X, 𝒪_X)` its genus. At every geometric point, `π₁(X)`
is the profinite group with generators `sᵢ, tᵢ` (`i < g`) and the only relation
`∏ sᵢ tᵢ sᵢ⁻¹ tᵢ⁻¹ = 1`. The presentation is stated with `IsProLSurfaceGroup` for the set of all primes:
a homomorphism to a finite group is the same as elements which satisfy the relation. Difference from
SGA: universe `0` (`k : Type`). -/
theorem exists_isProLSurfaceGroup_of_charZero (k : Type) [Field k] [IsAlgClosed k] [CharZero k]
    {X : Scheme.{0}} (f : X ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 f] [IsProper f]
    [ConnectedSpace X] (Ω : Type) [Field Ω] [IsSepClosed Ω] (x : Spec (.of Ω) ⟶ X) :
    ∃ s t : Fin (AlgebraicGeometry.genus f) → ExposeV.etaleFundamentalGroup Ω x,
      IsProLSurfaceGroup.{0} Set.univ s t (Fin.elim0 : Fin 0 → _) := by
  have hsm : Smooth f := SmoothOfRelativeDimension.smooth 1 f
  obtain ⟨k₀, X₀, q₀, e, hk₀, hc, hq₀, -, -, h⟩ :=
    Scheme.exists_isPullback_of_isAlgClosed_countable k f
  have : IsAlgClosed k₀ := hk₀
  let ρ : Spec (.of k) ⟶ Spec (.of k₀) := Spec.map (CommRingCat.ofHom (algebraMap k₀ k))
  have : Flat ρ := by
    rw [HasRingHomProperty.Spec_iff (P := @Flat), CommRingCat.hom_ofHom,
      RingHom.flat_algebraMap_iff]
    infer_instance
  have : Surjective ρ := ⟨fun _ ↦ ⟨IsLocalRing.closedPoint k, Subsingleton.elim _ _⟩⟩
  have : ExposeIX.UniversallySubmersive ρ := inferInstance
  have h' : IsPullback e f q₀ ρ := h
  have : IsProper q₀ := ExposeIX.isProper_of_isPullback h'.flip ‹_›
  have he : Surjective e := MorphismProperty.of_isPullback h'.flip ‹Surjective ρ›
  have : ConnectedSpace X₀ := he.surj.connectedSpace e.continuous
  have : Smooth q₀ := MorphismProperty.of_isPullback_of_descendsAlong
    (P := @Smooth) (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact) h'.flip
    ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩ hsm
  have : SmoothOfRelativeDimension 1 q₀ := smoothOfRelativeDimension_of_isPullback h' 1
  have hk₀c : #k₀ ≤ 𝔠 :=
    (Cardinal.mk_le_aleph0_iff.mpr hc).trans Cardinal.aleph0_le_continuum
  have : ConnectedSpace ↥(pullback q₀ ρ) :=
    h'.isoPullback.hom.surjective.connectedSpace h'.isoPullback.hom.continuous
  -- at a geometric point of `X` with an algebraically closed field
  have key (Ω' : Type) [Field Ω'] [IsSepClosed Ω'] (y : Spec (.of Ω') ⟶ X) :
      ∃ (g : ℕ) (s t : Fin g → ExposeV.etaleFundamentalGroup Ω' y),
        IsProLSurfaceGroup.{0} Set.univ s t (Fin.elim0 : Fin 0 → _) := by
    obtain ⟨g, hg⟩ := exists_isProLSurfaceGroup_of_mk_le_continuum k₀ hk₀c q₀ Ω' (y ≫ e)
    obtain ⟨E⟩ := nonempty_continuousMulEquiv_pullback k₀ k q₀ (y ≫ e) (y ≫ h'.isoPullback.hom)
    obtain ⟨E'⟩ := nonempty_continuousMulEquiv_of_isIso h'.isoPullback.hom y
    exact ⟨g, exists_isProLSurfaceGroup_of_equiv (E'.trans E).symm hg⟩
  obtain ⟨p⟩ : Nonempty X := ConnectedSpace.toNonempty
  let y : Spec (.of (AlgebraicClosure (X.residueField p))) ⟶ X :=
    Spec.map (CommRingCat.ofHom (algebraMap (X.residueField p)
      (AlgebraicClosure (X.residueField p)))) ≫ X.fromSpecResidueField p
  obtain ⟨g, s, t, hst⟩ := key _ y
  have := genus_eq_of_isProLSurfaceGroup f Nat.prime_two (Set.mem_univ 2) (by simp) hst
  subst this
  obtain ⟨E⟩ := ExposeV.etaleFundamentalGroup.nonempty_continuousMulEquiv _ Ω y x
  exact exists_isProLSurfaceGroup_of_equiv E ⟨s, t, hst⟩

end SGA.SGA1.ExposeX
