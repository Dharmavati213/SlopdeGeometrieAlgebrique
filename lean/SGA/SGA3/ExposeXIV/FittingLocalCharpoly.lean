/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeXIV.FittingCharpoly
import SGA.SGA3.ExposeXIV.FittingDecomposition
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.LocalProperties.Reduced
import Mathlib.LinearAlgebra.TensorProduct.Prod
import SGA.Foundations.CommAlg.FreeAway


/-!
# SGA 3, Exposé XIV, 2.13, (i) ⇒ (iv) for finite projective modules over a reduced ring

`FittingCharpoly` proves (i) ⇒ (iv) when the two summands are free. Here `M` is finite projective
(SGA's hypothesis) and the summands are arbitrary: at every prime `p`, over the local ring `A_p`
(where `A_p ⊗ M`, `A_p ⊗ M'`, `A_p ⊗ M''` are free), the characteristic polynomial of `u` is
`t ^ r Q(t)` with `Q(0)` invertible (`exists_charpoly_baseChange_eq_of_hasDecomposition`). The
decomposition is carried over as a product `A_p ⊗ M ≅ (A_p ⊗ M') × (A_p ⊗ M'')`
(`exists_charpoly_prodMap_eq`).

SGA's (iv) is on a Zariski neighbourhood of each point:
`exists_away_charpoly_eq_of_hasDecomposition` gives a basic open `D(f)` around each point over which
`M`, `M'` and `M''` are free, and the same argument applies over `A_f`
(`exists_charpoly_baseChange_eq_of_isCompl`, for any reduced `A`-algebra over which the three
modules are free).
-/

open Polynomial Module TensorProduct

namespace SGA.SGA3.ExposeXIV

variable {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M]

/-- The characteristic polynomial of `u` is `t ^ r Q(t)` with `Q(0)` invertible, for a nilpotent
part of rank `r`: the case of a product. -/
theorem exists_charpoly_prodMap_eq {R M' M'' : Type*} [CommRing R] [IsReduced R]
    [AddCommGroup M'] [Module R M'] [AddCommGroup M''] [Module R M'']
    [Module.Free R M'] [Module.Finite R M'] [Module.Free R M''] [Module.Finite R M'']
    (u' : Module.End R M') (u'' : Module.End R M'') (hn : IsNilpotent u')
    (hb : Function.Bijective u'') :
    ∃ Q : R[X], (u'.prodMap u'').charpoly = X ^ finrank R M' * Q ∧ IsUnit (Q.coeff 0) := by
  refine ⟨u''.charpoly, ?_, ?_⟩
  · rw [LinearMap.charpoly_prodMap, charpoly_eq_X_pow_of_isNilpotent hn]
  · have hdet : IsUnit (LinearMap.det u'') :=
      (LinearMap.isUnit_iff_isUnit_det u'').1 ((Module.End.isUnit_iff u'').2 hb)
    rw [LinearMap.det_eq_sign_charpoly_coeff] at hdet
    exact (IsUnit.mul_iff.1 hdet).2

/-- The summands of a finite projective module are finite projective. -/
lemma finite_projective_of_isCompl [Module.Finite A M] [Module.Projective A M]
    {M' M'' : Submodule A M} (hc : IsCompl M' M'') :
    Module.Finite A M' ∧ Module.Projective A M' := by
  let e : M ≃ₗ[A] M' × M'' := (Submodule.prodEquivOfIsCompl M' M'' hc).symm
  exact ⟨Module.Finite.of_surjective (LinearMap.fst A M' M'' ∘ₗ e.toLinearMap)
      (fun x ↦ ⟨e.symm (x, 0), by simp⟩),
    Module.Projective.of_split (e.symm.toLinearMap ∘ₗ LinearMap.inl A M' M'')
      (LinearMap.fst A M' M'' ∘ₗ e.toLinearMap) (LinearMap.ext fun x ↦ by simp)⟩

/-- **XIV 2.13, (i) ⇒ (iv)** after a base change to a reduced `A`-algebra `B` over which `M` and
the two summands become free: if `M = M' ⊕ M''` with `M'`, `M''` stable, `u` nilpotent on `M'` and
bijective on `M''`, the characteristic polynomial of `u` over `B` is `t ^ r Q(t)` with `Q(0)`
invertible. -/
theorem exists_charpoly_baseChange_eq_of_isCompl {B : Type*} [CommRing B] [IsReduced B]
    [Algebra A B] [Module.Finite A M] {u : Module.End A M} {M' M'' : Submodule A M}
    (hc : IsCompl M' M'') (h' : M' ≤ M'.comap u) (h'' : M'' ≤ M''.comap u) {n : ℕ}
    (hn : M' ≤ LinearMap.ker (u ^ n)) (hb : Set.BijOn u M'' M'')
    [Module.Free B (B ⊗[A] M)] [Module.Free B (B ⊗[A] M')] [Module.Free B (B ⊗[A] M'')] :
    ∃ (r : ℕ) (Q : B[X]), (u.baseChange B).charpoly = X ^ r * Q ∧ IsUnit (Q.coeff 0) := by
  let u' : Module.End A M' := u.restrict h'
  let u'' : Module.End A M'' := u.restrict h''
  let e : M ≃ₗ[A] M' × M'' := (Submodule.prodEquivOfIsCompl M' M'' hc).symm
  have hu : e.conj u = u'.prodMap u'' := by
    refine LinearMap.ext fun ⟨a, b⟩ ↦ e.symm.injective ?_
    rw [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply]
    simp only [e, LinearEquiv.symm_symm, LinearMap.prodMap_apply, LinearEquiv.coe_coe,
      Submodule.coe_prodEquivOfIsCompl', map_add]
    rfl
  have : Module.Finite A M' := Module.Finite.of_surjective
    (LinearMap.fst A M' M'' ∘ₗ e.toLinearMap) (fun x ↦ ⟨e.symm (x, 0), by simp⟩)
  have : Module.Finite A M'' := Module.Finite.of_surjective
    (LinearMap.snd A M' M'' ∘ₗ e.toLinearMap) (fun x ↦ ⟨e.symm (0, x), by simp⟩)
  let E : B ⊗[A] M ≃ₗ[B] (B ⊗[A] M') × (B ⊗[A] M'') :=
    (e.baseChange A B M (M' × M'')).trans (TensorProduct.prodRight A B B M' M'')
  have hE : E.conj (u.baseChange B) = (u'.baseChange B).prodMap (u''.baseChange B) := by
    have hem (m : M) : e (u m) = (u'.prodMap u'') (e m) := by
      rw [← hu, LinearEquiv.conj_apply, LinearMap.comp_apply, LinearMap.comp_apply]
      simp only [LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    have hEy (y : B ⊗[A] M) :
        E (u.baseChange B y) = ((u'.baseChange B).prodMap (u''.baseChange B)) (E y) := by
      induction y using TensorProduct.induction_on with
      | zero => simp only [map_zero]
      | add y z hy hz => simp only [map_add, hy, hz]
      | tmul t m =>
        simp only [E, LinearMap.baseChange_tmul, LinearEquiv.trans_apply,
          LinearEquiv.baseChange_tmul, TensorProduct.prodRight_tmul, LinearMap.prodMap_apply,
          hem]
    refine LinearMap.ext fun z ↦ ?_
    rw [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.coe_coe, hEy, LinearEquiv.apply_symm_apply]
  have hnil : IsNilpotent (u'.baseChange B) := by
    refine ⟨n, ?_⟩
    have : u' ^ n = 0 := LinearMap.ext fun a ↦ Subtype.ext (by
      rw [LinearMap.zero_apply, Submodule.coe_zero, Module.End.pow_restrict]
      exact hn a.2)
    rw [← LinearMap.baseChange_pow, this, LinearMap.baseChange_zero]
  have hbij : Function.Bijective (u''.baseChange B) := by
    have hb'' : Function.Bijective u'' := by
      refine ⟨fun a b hab ↦ Subtype.ext (hb.injOn a.2 b.2 (congrArg Subtype.val hab)), fun b ↦ ?_⟩
      obtain ⟨a, ha, hab⟩ := hb.surjOn b.2
      exact ⟨⟨a, ha⟩, Subtype.ext hab⟩
    exact (LinearEquiv.baseChange A B M'' M'' (LinearEquiv.ofBijective u'' hb'')).bijective
  obtain ⟨Q, hQ, hQ0⟩ := exists_charpoly_prodMap_eq _ _ hnil hbij
  exact ⟨_, Q, by rw [← LinearEquiv.charpoly_conj E, hE, hQ], hQ0⟩


/-- **XIV 2.13, (i) ⇒ (iv)** over a reduced ring, for a finite projective module, at the local
rings: if `M = M' ⊕ M''` with `M'`, `M''` stable, `u` nilpotent on `M'` and bijective on `M''`, then
for every prime `p` the characteristic polynomial of `u` over `A_p` (where `A_p ⊗ M` is free) is
`t ^ r Q(t)` with `Q(0)` invertible. -/
theorem exists_charpoly_baseChange_eq_of_hasDecomposition [IsReduced A] [Module.Finite A M]
    [Module.Projective A M] (u : Module.End A M) (hu : HasDecomposition u) (p : Ideal A)
    [p.IsPrime] :
    letI : Module.Free (Localization.AtPrime p) (Localization.AtPrime p ⊗[A] M) :=
      Module.free_of_flat_of_isLocalRing
    ∃ (r : ℕ) (Q : (Localization.AtPrime p)[X]),
      (u.baseChange (Localization.AtPrime p)).charpoly = X ^ r * Q ∧ IsUnit (Q.coeff 0) := by
  obtain ⟨M', M'', hc, h', h'', ⟨n, hn⟩, hb⟩ := hu
  obtain ⟨_, _⟩ := finite_projective_of_isCompl hc
  obtain ⟨_, _⟩ := finite_projective_of_isCompl hc.symm
  let : Module.Free (Localization.AtPrime p) (Localization.AtPrime p ⊗[A] M) :=
    Module.free_of_flat_of_isLocalRing
  let : Module.Free (Localization.AtPrime p) (Localization.AtPrime p ⊗[A] M') :=
    Module.free_of_flat_of_isLocalRing
  let : Module.Free (Localization.AtPrime p) (Localization.AtPrime p ⊗[A] M'') :=
    Module.free_of_flat_of_isLocalRing
  exact exists_charpoly_baseChange_eq_of_isCompl hc h' h'' hn hb

/-- **XIV 2.13, (i) ⇒ (iv)** over a reduced ring, for a finite projective module, as SGA states it:
every point has a basic open neighbourhood `D(f)` over which `M` is free and the characteristic
polynomial of `u` is `t ^ r Q(t)` with `Q(0)` invertible. -/
theorem exists_away_charpoly_eq_of_hasDecomposition [IsReduced A] [Module.Finite A M]
    [Module.Projective A M] (u : Module.End A M) (hu : HasDecomposition u)
    (p : PrimeSpectrum A) :
    ∃ f ∉ p.asIdeal, ∃ _ : Module.Free (Localization.Away f) (Localization.Away f ⊗[A] M),
      ∃ (r : ℕ) (Q : (Localization.Away f)[X]),
        (u.baseChange (Localization.Away f)).charpoly = X ^ r * Q ∧ IsUnit (Q.coeff 0) := by
  obtain ⟨M', M'', hc, h', h'', ⟨n, hn⟩, hb⟩ := hu
  obtain ⟨_, _⟩ := finite_projective_of_isCompl hc
  obtain ⟨_, _⟩ := finite_projective_of_isCompl hc.symm
  obtain ⟨f, hf, h₁, h₂⟩ := SGA.Foundations.exists_free_away_two (N₁ := M') (N₂ := M'') p
  set B := Localization.Away f
  let E : B ⊗[A] M ≃ₗ[B] (B ⊗[A] M') × (B ⊗[A] M'') :=
    ((Submodule.prodEquivOfIsCompl M' M'' hc).symm.baseChange A B M (M' × M'')).trans
      (TensorProduct.prodRight A B B M' M'')
  have : Module.Free B (B ⊗[A] M) := Module.Free.of_equiv E.symm
  exact ⟨f, hf, this, exists_charpoly_baseChange_eq_of_isCompl hc h' h'' hn hb⟩

end SGA.SGA3.ExposeXIV
