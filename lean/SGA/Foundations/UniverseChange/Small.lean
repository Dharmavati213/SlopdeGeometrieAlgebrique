/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.UniverseChange.Morphisms

/-!
# Schemes of finite type over a small scheme are small

A scheme is `w`-small if its points and its rings of sections form `w`-small types
(`Scheme.IsSmall`). Then it has a copy in the universe `w`
(`Scheme.IsSmall.exists_universeIso`). A scheme which is quasi-compact and locally of finite type
over a small scheme is small (`Scheme.IsSmall.of_locallyOfFiniteType`).
-/

open CategoryTheory TopologicalSpace Opposite

universe w u v

namespace AlgebraicGeometry.Scheme

/-- A scheme is `w`-small if its points and its rings of sections form `w`-small types. -/
structure IsSmall (X : Scheme.{u}) : Prop where
  small_carrier : Small.{w} X
  small_sections (U : X.Opens) : Small.{w} Γ(X, U)

/-- A small scheme has a copy in the smaller universe. -/
theorem IsSmall.exists_universeIso {X : Scheme.{u}} (h : IsSmall.{w} X) :
    ∃ Y : Scheme.{w}, Nonempty (Y.UniverseIso X) :=
  have := h.small_carrier
  exists_universeIso_of_small X h.small_sections

/-- A scheme which has a copy in the universe `u` is `u`-small. -/
theorem UniverseIso.isSmall {X : Scheme.{u}} {Y : Scheme.{v}} (e : X.UniverseIso Y) :
    IsSmall.{u} Y where
  small_carrier := small_map e.homeo.symm.toEquiv
  small_sections U := small_map (e.sections U (e.preimage U) fun _ ↦ Iff.rfl).toEquiv

theorem _root_.RingHom.FiniteType.small {R S : Type u} [CommRing R] [CommRing S] {f : R →+* S}
    (hf : f.FiniteType) [Small.{w} R] : Small.{w} S := by
  algebraize [f]
  obtain ⟨n, g, hg⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp hf
  have : Small.{w} (MvPolynomial (Fin n) R) :=
    small_of_injective (β := (Fin n →₀ ℕ) → R) (f := fun p m ↦ p.coeff m)
      fun p q h ↦ MvPolynomial.ext _ _ fun m ↦ congrFun h m
  exact small_of_surjective hg

theorem small_primeSpectrum (R : Type u) [CommRing R] [Small.{w} R] :
    Small.{w} (PrimeSpectrum R) :=
  small_of_injective (f := fun p : PrimeSpectrum R ↦ (p.asIdeal : Set R))
    fun _ _ h ↦ PrimeSpectrum.ext (SetLike.coe_injective h)

/-- The spectrum of a small ring is small. -/
theorem isSmall_spec (R : CommRingCat.{u}) [Small.{w} R] : IsSmall.{w} (Spec R) where
  small_carrier := small_primeSpectrum R
  small_sections U := by
    have : Small.{w} (PrimeSpectrum R) := small_primeSpectrum R
    have (x : PrimeSpectrum R) : Small.{w} (LocalizedModule x.asIdeal.primeCompl R) :=
      small_of_surjective (f := fun p : R × x.asIdeal.primeCompl ↦ LocalizedModule.mk p.1 p.2)
        fun y ↦ by
          induction y using LocalizedModule.induction_on with | h a b =>
          exact ⟨(a, b), rfl⟩
    let T (x : {x : PrimeSpectrum R // x ∈ U}) : Type u :=
      LocalizedModule x.1.asIdeal.primeCompl R
    let ev : Γ(Spec R, U) → ∀ x, T x := fun s ↦ s.1
    exact small_of_injective (f := ev) Subtype.val_injective

/-- A scheme which is quasi-compact and locally of finite type over a small scheme is small. -/
theorem IsSmall.of_locallyOfFiniteType {X Y : Scheme.{u}} (f : X ⟶ Y) [LocallyOfFiniteType f]
    [QuasiCompact f] (hY : IsSmall.{w} Y) : IsSmall.{w} X := by
  have := hY.small_carrier
  -- small affine neighbourhoods
  have key (U : X.Opens) (x : X) (hx : x ∈ U) :
      ∃ W : X.Opens, IsAffineOpen W ∧ x ∈ W ∧ W ≤ U ∧ Small.{w} Γ(X, W) := by
    obtain ⟨V, hV, hxV, -⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤) (Opens.mem_top (f x))
    obtain ⟨W, hW, hxW, hWU⟩ :=
      exists_isAffineOpen_mem_and_subset (U := U ⊓ f ⁻¹ᵁ V) (x := x) ⟨hx, hxV⟩
    refine ⟨W, hW, hxW, hWU.trans inf_le_left, ?_⟩
    have := hY.small_sections V
    exact (HasRingHomProperty.appLE (P := @LocallyOfFiniteType) f ‹_› ⟨V, hV⟩ ⟨W, hW⟩
      (hWU.trans inf_le_right)).small
  have hsmall : Small.{w} X := by
    choose V hV hyV _ using fun y : Y ↦
      exists_isAffineOpen_mem_and_subset (U := ⊤) (Opens.mem_top y)
    have hc (y : Y) : Small.{w} (f ⁻¹ᵁ V y : Set X) := by
      choose! W hW hxW hWU hWs using fun x : X ↦ key ⊤ x (Opens.mem_top x)
      have hcomp : IsCompact (f ⁻¹ᵁ V y : Set X) :=
        QuasiCompact.isCompact_preimage (f := f) _ (V y).2 (hV y).isCompact
      obtain ⟨t, -, ht⟩ := hcomp.elim_nhds_subcover (fun x ↦ (W x : Set X))
        fun x _ ↦ (W x).2.mem_nhds (hxW x)
      have hW' (x : X) : Small.{w} (W x : Set X) := by
        have := hWs x
        have := small_primeSpectrum.{w} Γ(X, W x)
        rw [← (hW x).range_fromSpec]
        exact small_range.{w} (fun z : PrimeSpectrum Γ(X, W x) ↦ (hW x).fromSpec z)
      have : Small.{w} (⋃ x : t, (W x.1 : Set X) : Set X) := small_iUnion _
      have hsub : (f ⁻¹ᵁ V y : Set X) ⊆ (⋃ x : t, (W x.1 : Set X) : Set X) := fun z hz ↦ by
        obtain ⟨x, hx, hz⟩ := Set.mem_iUnion₂.mp (ht hz)
        exact Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hz⟩
      exact small_subset hsub
    have : Small.{w} (⋃ y : Y, (f ⁻¹ᵁ V y : Set X) : Set X) := small_iUnion _
    rw [← small_univ_iff]
    have hsub : (Set.univ : Set X) ⊆ (⋃ y : Y, (f ⁻¹ᵁ V y : Set X) : Set X) := fun z _ ↦
      Set.mem_iUnion.mpr ⟨f z, hyV (f z)⟩
    exact small_subset hsub
  refine ⟨hsmall, fun U ↦ ?_⟩
  choose W hW hxW hWU hWs using key U
  have (x : U) : Small.{w} Γ(X, W x.1 x.2) := hWs x.1 x.2
  refine small_of_injective (β := ∀ x : U, Γ(X, W x.1 x.2))
    (f := fun s x ↦ X.presheaf.map (homOfLE (hWU x.1 x.2)).op s) fun s t h ↦ ?_
  refine X.sheaf.eq_of_locally_eq' (fun x : U ↦ W x.1 x.2) U
    (fun x ↦ homOfLE (hWU x.1 x.2)) (fun x hx ↦ ?_) s t fun x ↦ congrFun h x
  exact Opens.mem_iSup.mpr ⟨⟨x, hx⟩, hxW x hx⟩

end AlgebraicGeometry.Scheme
