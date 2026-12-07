/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeX.TameLiftingDescent
import SGA.SGA1.ExposeX.TameLiftingGalois
import SGA.SGA1.ExposeXIII.HomotopySequenceShortExact

/-!
# `1`-aspherical schemes: limits, and torsors

Let `L` be a set of prime numbers.

* `mem_proLKernel_of_isLimit`: let `Z` be the limit of schemes `E i`, with affine maps between them. An element of the fundamental group of `Z` is trivial in the maximal
  pro-`L` quotient, if this is true for its images in the fundamental groups of the `E i`.
* `isOneAspherical_of_forall_torsor`: a connected scheme is `1`-aspherical for `L`, if all torsors under finite constant `L`-groups on it are trivial.

These are tools for SGA 4 XVI 1.5 and 1.6.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite PreGaloisCategory
open AlgebraicGeometry.Scheme (locConstGroup)
open SGA.SGA1
open SGA.SGA1.ExposeXIII hiding FundamentalGroup

namespace SGA.SGA4.ExposeXVI

variable {L : Set ℕ}

/-- The fundamental group of a scheme at a geometric point. -/
local notation "π₁" => SGA.SGA1.ExposeXIII.FundamentalGroup

/-- An element of `π₁` which is trivial in the maximal pro-`L` quotient acts trivially on the Galois coverings whose group is an `L`-group. -/
theorem smul_eq_of_mem_proLKernel {X : Scheme.{u}} [ConnectedSpace X] {Ω : Type u} [Field Ω] [IsSepClosed Ω] (x : Spec (.of Ω) ⟶ X) {σ : π₁ x}
    (hσ : σ ∈ proLKernel L (π₁ x)) (Q : FEt X) [IsGalois Q] (hQ : IsLGroup L (Aut Q)) (q : (ExposeV.FEt.fiber Ω x).obj Q) : σ • q = q := by
  let F := ExposeV.FEt.fiber Ω x
  have hN : (MulAction.stabilizer (Aut F) q).Normal := stabilizer_normal_of_isGalois F Q q
  have hcard : (MulAction.stabilizer (Aut F) q).index = Nat.card (Aut Q) := by
    rw [MulAction.index_stabilizer_of_transitive (Aut F) q, Nat.card_congr (evaluationEquivOfIsGalois F Q q)]
  have hfin := hQ.1
  refine proLKernel_le hN (stabilizer_isOpen (Aut F) q) ⟨?_, fun p hp hd ↦ hQ.2 p hp ?_⟩ hσ
  · rw [hcard]
    exact Nat.card_pos.ne'
  · rwa [← hcard]

section Limit

variable {I : Type u} [Category.{u} I] {E : I ⥤ Scheme.{u}} {c : Cone E} [IsCofiltered I] [∀ {i j} (f : i ⟶ j), IsAffineHom (E.map f)]
  [∀ i, CompactSpace (E.obj i)] [∀ i, QuasiSeparatedSpace (E.obj i)] [∀ i, ConnectedSpace (E.obj i)] [ConnectedSpace c.pt]

/-- Let `Z` be the limit of connected, quasi-compact and quasi-separated schemes `E i`, with affine maps between them. An element of the fundamental group of `Z` is trivial
in the maximal pro-`L` quotient, if each map `Z ⟶ E i` factors through a scheme `T` such that the image in the fundamental group of `T` is trivial in the maximal pro-`L`
quotient. Indeed a Galois covering of `Z` comes from a Galois covering of some `E i` with the same group. -/
theorem mem_proLKernel_of_isLimit (hc : IsLimit c) {Ω : Type u} [Field Ω] [IsSepClosed Ω] (z : Spec (.of Ω) ⟶ c.pt) (σ : π₁ z)
    (h : ∀ i, ∃ (T : Scheme.{u}) (u : c.pt ⟶ T) (v : T ⟶ E.obj i) (_ : u ≫ v = c.π.app i),
      SGA1.ExposeXIII.FundamentalGroup.map u z σ ∈ proLKernel L (π₁ (z ≫ u))) : σ ∈ proLKernel L (π₁ z) := by
  rw [mem_proLKernel]
  intro N hN hNo hNL
  obtain ⟨Q, hQ, hQL, hstab⟩ := exists_isGalois_stabilizer_eq z N hN hNo hNL
  have hfin : Finite (Q ⟶ Q) := inferInstance
  obtain ⟨i, Qi, ⟨φ₀⟩, hlift₀⟩ := ExposeX.exists_liftsEndos_of_isLimit hc Q
  obtain ⟨T, u, v, huv, hT⟩ := h i
  let Fz := ExposeV.FEt.fiber Ω z
  -- the Galois covering of `E i`
  let H₀ : ExposeV.FEt (E.obj i) ⥤ ExposeV.FEt c.pt := ExposeV.FEt.pullback (c.π.app i)
  let e₀ : H₀ ⋙ Fz ≅ ExposeV.FEt.fiber Ω (z ≫ c.π.app i) := fiberPullbackIso (c.π.app i) z
  have hgal : IsGalois (H₀.obj Qi) := ExposeX.isGalois_of_iso Fz φ₀.symm
  have hgali : IsGalois Qi := ExposeX.isGalois_of_liftsEndos H₀ e₀ Qi hlift₀
  have hcard : Nat.card (Aut Qi) = Nat.card (Aut Q) :=
    (ExposeX.natCard_aut_eq_of_isGalois H₀ e₀ Qi).trans (Nat.card_congr (Aut.autMulEquivOfIso φ₀).toEquiv)
  have hQiL : IsLGroup L (Aut Qi) := ⟨inferInstance, fun p hp hd ↦ hQL.2 p hp (hcard ▸ hd)⟩
  -- its inverse image on `T`
  let H : ExposeV.FEt T ⥤ ExposeV.FEt c.pt := ExposeV.FEt.pullback u
  let H₁ : ExposeV.FEt (E.obj i) ⥤ ExposeV.FEt T := ExposeV.FEt.pullback v
  let ρ : H₀ ≅ H₁ ⋙ H := MorphismProperty.Over.pullbackCongr huv.symm ≪≫ MorphismProperty.Over.pullbackComp u v
  let QT : ExposeV.FEt T := H₁.obj Qi
  let φ : H.obj QT ≅ Q := (ρ.app Qi).symm ≪≫ φ₀
  let e : H ⋙ Fz ≅ ExposeV.FEt.fiber Ω (z ≫ u) := fiberPullbackIso u z
  let e₁ : H₁ ⋙ ExposeV.FEt.fiber Ω (z ≫ u) ≅ ExposeV.FEt.fiber Ω ((z ≫ u) ≫ v) := fiberPullbackIso v (z ≫ u)
  obtain ⟨q₀⟩ := nonempty_fiber_of_isConnected Fz (H₀.obj Qi)
  let q : Fz.obj (H.obj QT) := Fz.map (ρ.hom.app Qi) q₀
  have hv : SGA1.ExposeXIII.FundamentalGroup.map v (z ≫ u) (SGA1.ExposeXIII.FundamentalGroup.map u z σ) ∈ proLKernel L (π₁ ((z ≫ u) ≫ v)) :=
    proLKernel_le_comap L _ (SGA1.ExposeXIII.FundamentalGroup.continuous_map v (z ≫ u)) hT
  have h₀ : SGA1.ExposeXIII.FundamentalGroup.map u z σ • fiberEquiv H e QT q = fiberEquiv H e QT q :=
    (fiberEquiv H₁ e₁ Qi).injective ((fiberEquiv_smul H₁ e₁ _ _).trans (smul_eq_of_mem_proLKernel ((z ≫ u) ≫ v) hv Qi hQiL _))
  have h₂ : σ • q = q := (fiberEquiv H e QT).injective ((fiberEquiv_smul H e σ q).trans h₀)
  have h₃ : σ • Fz.map φ.hom q = Fz.map φ.hom q := (mulAction_naturality Fz σ φ.hom q).trans (congrArg (Fz.map φ.hom) h₂)
  have h₄ : σ ∈ MulAction.stabilizer (π₁ z) (Fz.map φ.hom q) := h₃
  rwa [hstab] at h₄

end Limit

/-- A connected scheme is `1`-aspherical for `L`, if all torsors under constant finite `L`-groups on it are trivial. -/
theorem isOneAspherical_of_forall_torsor {X : Scheme.{u}} [ConnectedSpace X]
    (h : ∀ (C : Type u) [Group C], IsLGroup L C → ∀ P : Torsor X.smallEtaleTopology (locConstGroup X C), Nonempty (P.obj.obj (op (Scheme.Etale.top X)))) :
    IsOneAspherical L X := by
  refine ⟨inferInstance, fun Ω _ _ z ↦ ?_⟩
  have key : proLKernel L (π₁ z) = ⊤ := by
    rw [eq_top_iff]
    intro σ _
    rw [mem_proLKernel]
    intro N hN hNo hNL
    obtain ⟨Q, hQ, hQL, hstab⟩ := exists_isGalois_stabilizer_eq z N hN hNo hNL
    obtain ⟨s⟩ := h (Aut Q) hQL (galoisTorsor Q)
    let s' : Scheme.Etale.top X ⟶ fEtObj Q := s
    have hs : s'.left ≫ Q.hom = 𝟙 X := MorphismProperty.Over.w s'
    let F := ExposeV.FEt.fiber Ω z
    let T : FEt X := MorphismProperty.Over.mk ⊤ (𝟙 X) ⟨inferInstance, inferInstance⟩
    let t : T ⟶ Q := MorphismProperty.Over.homMk s'.left hs trivial
    obtain ⟨τ, hτ⟩ := exists_fiberPoint_mk_eq T.prop z (Category.comp_id z)
    have hsub : σ • τ = τ := ExposeV.FEt.fiber_ext_point Ω (by
      have h₁ := ExposeV.FEt.fiberPoint_comp Ω (σ • τ)
      have h₂ := ExposeV.FEt.fiberPoint_comp Ω τ
      exact (Category.comp_id _).symm.trans (h₁.trans (h₂.symm.trans (Category.comp_id _))))
    have h₃ : σ • F.map t τ = F.map t τ := (mulAction_naturality F σ t τ).trans (congrArg (F.map t) hsub)
    have h₄ : σ ∈ MulAction.stabilizer (π₁ z) (F.map t τ) := h₃
    rwa [hstab] at h₄
  refine ⟨fun a b ↦ ?_⟩
  induction a using QuotientGroup.induction_on
  induction b using QuotientGroup.induction_on
  refine QuotientGroup.eq.2 ?_
  rw [key]
  trivial

end SGA.SGA4.ExposeXVI
