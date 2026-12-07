/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Topology.CoveringProd
import SGA.SGA1.ExposeXII.RiemannExtensionTopology

/-!
# A criterion for a covering to be trivial

Let `U` be a path connected space and `Ω` a dense open subset. Assume that `Ω` can be contracted to a point inside `U`, and that removing the
complement of `Ω` does not cut `U` in pieces locally. Then every covering of `U` with finite fibres is trivial
(`exists_homeomorph_prod_of_nullHomotopic`).

Proof. Lift the contraction: every point of the covering over the base point gives a section over `Ω`. The section extends to `U`, because
`U` is not cut in pieces. These sections fill the covering.
-/

open Topology Filter Set unitInterval

namespace SGA.SGA1.ExposeXII

open RiemannExtension

variable {U E : Type*} [TopologicalSpace U] [TopologicalSpace E] {p : E → U} {Ω : Set U}

/-- Let `Ω` be a dense open subset of a path connected space `U`, and `H` a contraction of `Ω` inside `U` to a point `q` of `Ω` that does
not move `q`. Assume that every point off `Ω` has small neighbourhoods that meet `Ω` in a connected set. Then every covering of `U` with
finite fibres is trivial. -/
theorem exists_homeomorph_prod_of_nullHomotopic [PathConnectedSpace U] [T2Space E] [RegularSpace E] (hp : IsCoveringMap p)
    (hfin : ∀ x, (p ⁻¹' {x}).Finite) (hΩ : IsOpen Ω) (hd : Dense Ω) (htr : ∀ x ∉ Ω, HasPreconnectedTraces Ω x) (q : U) (hq : q ∈ Ω)
    (H : C(I × Ω, U)) (H0 : ∀ z, H (0, z) = q) (H1 : ∀ z : Ω, H (1, z) = z) (Hq : ∀ t, H (t, ⟨q, hq⟩) = q) :
    ∃ (F : Set E) (_ : Finite F) (Φ : U × F → E), (letI : TopologicalSpace F := ⊥; IsHomeomorph Φ) ∧ ∀ u i, p (Φ (u, i)) = u := by
  classical
  let F := p ⁻¹' {q}
  have hpF (e : F) : p e.1 = q := e.2
  -- the sections over `Ω`
  let L (e : F) : C(I × Ω, E) := hp.liftHomotopy H (ContinuousMap.const Ω e.1) fun z ↦ (H0 z).trans (hpF e).symm
  have hL (e : F) (t : I) (z : Ω) : p (L e (t, z)) = H (t, z) :=
    congrFun (hp.liftHomotopy_lifts H (ContinuousMap.const Ω e.1) fun z ↦ (H0 z).trans (hpF e).symm) (t, z)
  have hL0 (e : F) (z : Ω) : L e (0, z) = e.1 :=
    hp.liftHomotopy_zero H (ContinuousMap.const Ω e.1) (fun z ↦ (H0 z).trans (hpF e).symm) z
  have hLq (e : F) (t : I) : L e (t, ⟨q, hq⟩) = e.1 := by
    have h1 : (fun t : I ↦ L e (t, ⟨q, hq⟩)) = fun _ ↦ e.1 := by
      refine hp.eq_of_comp_eq (by fun_prop) continuous_const ?_ 0 (hL0 e _)
      funext t
      change p (L e (t, ⟨q, hq⟩)) = p e.1
      rw [hL, Hq, hpF]
    exact congrFun h1 t
  let τ (e : F) : U → E := fun u ↦ if h : u ∈ Ω then L e (1, ⟨u, h⟩) else e.1
  have hτ (e : F) (z : Ω) : τ e z = L e (1, z) := dite_eq_left z.2
  have hτc (e : F) : ContinuousOn (τ e) Ω := by
    rw [continuousOn_iff_continuous_domRestrict]
    have h1 : Ω.domRestrict (τ e) = fun z ↦ L e (1, z) := funext fun z ↦ hτ e z
    rw [h1]
    fun_prop
  have hτp (e : F) (u : U) (hu : u ∈ Ω) : p (τ e u) = u := by
    rw [hτ e ⟨u, hu⟩, hL, H1]
  -- the sections over `U`
  have hid : IsCoveringMap (id : U → U) := IsCoveringMap.id U
  have hsec (e : F) : ∃ sec : U → E, Continuous sec ∧ (∀ u, p (sec u) = u) ∧ ∀ u ∈ Ω, sec u = τ e u :=
    exists_continuous_extension_of_hasPreconnectedTraces hid (hp.isClosedMap_of_finite hfin) hΩ hd htr
      (fun x _ ↦ hfin x) (Φ₀ := τ e) (hτc e) (hτp e)
  choose sec hsecc hsecp hsecτ using hsec
  have hsecq (e : F) : sec e q = e.1 := by
    rw [hsecτ e q hq, hτ e ⟨q, hq⟩, hLq]
  have hF : Finite F := (hfin q).to_subtype
  let _ : TopologicalSpace F := ⊥
  have hFd : DiscreteTopology F := ⟨rfl⟩
  let Φ : U × F → E := fun x ↦ sec x.2 x.1
  have hΦc : Continuous Φ := continuous_prod_of_discrete_right.mpr fun e ↦ hsecc e
  have hΦp (x : U × F) : p (Φ x) = x.1 := hsecp x.2 x.1
  have hΦl : IsLocalHomeomorph Φ := by
    refine IsLocalHomeomorph.of_comp (g := p) ?_ hp.isLocalHomeomorph hΦc
    have h1 : p ∘ Φ = Prod.fst := funext hΦp
    rw [h1]
    refine IsLocalHomeomorph.mk _ fun x ↦ ?_
    have h2 : IsOpenEmbedding fun u : U ↦ (u, x.2) := by
      refine ⟨.of_comp (by fun_prop) continuous_fst .id, ?_⟩
      have h3 : Set.range (fun u : U ↦ (u, x.2)) = Prod.snd ⁻¹' {x.2} := by
        ext ⟨u, e⟩
        simp [eq_comm]
      rw [h3]
      exact (isOpen_discrete _).preimage continuous_snd
    have h4 : IsLocalHomeomorphOn (Prod.fst : U × F → U) ((fun u : U ↦ (u, x.2)) '' Set.univ) :=
      IsLocalHomeomorphOn.of_comp_right (f := fun u : U ↦ (u, x.2)) (Homeomorph.refl U).isLocalHomeomorph.isLocalHomeomorphOn
        h2.isLocalHomeomorph.isLocalHomeomorphOn
    obtain ⟨φ, hφ, hφ'⟩ := h4 x ⟨x.1, Set.mem_univ _, rfl⟩
    exact ⟨φ, hφ, fun y _ ↦ congrFun hφ' y⟩
  have hinj : Function.Injective Φ := by
    rintro ⟨u, e⟩ ⟨u', e'⟩ h
    have h1 : u = u' := (hΦp (u, e)).symm.trans ((congrArg p h).trans (hΦp (u', e')))
    subst h1
    have h2 : sec e = sec e' := by
      refine hp.eq_of_comp_eq (hsecc e) (hsecc e') ?_ u h
      funext x
      exact (hsecp e x).trans (hsecp e' x).symm
    have h3 : e = e' := Subtype.ext (by rw [← hsecq e, ← hsecq e', h2])
    rw [h3]
  have hsurj : Function.Surjective Φ := by
    intro x
    let γ : Path (p x) q := (PathConnectedSpace.joined (p x) q).somePath
    let Γ : C(I, E) := hp.liftPath γ x γ.source
    have hΓ (t : I) : p (Γ t) = γ t := congrFun (hp.liftPath_lifts γ x γ.source) t
    have hΓ0 : Γ 0 = x := hp.liftPath_zero γ x γ.source
    let e : F := ⟨Γ 1, by
      change p (Γ 1) = q
      rw [hΓ, γ.target]⟩
    have h1 : (Γ : I → E) = fun t ↦ sec e (γ t) := by
      refine hp.eq_of_comp_eq Γ.continuous ((hsecc e).comp γ.continuous) ?_ 1 ?_
      · funext t
        exact (hΓ t).trans (hsecp e (γ t)).symm
      · change Γ 1 = sec e (γ 1)
        rw [γ.target, hsecq]
    refine ⟨(p x, e), ?_⟩
    change sec e (p x) = x
    have h2 := congrFun h1 0
    rw [hΓ0, γ.source] at h2
    exact h2.symm
  exact ⟨F, hF, Φ, ⟨hΦc, hΦl.isOpenMap, hinj, hsurj⟩, fun u i ↦ hΦp (u, i)⟩

end SGA.SGA1.ExposeXII
