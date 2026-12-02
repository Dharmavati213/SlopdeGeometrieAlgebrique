/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Etale.PurityRegularMorphism
import SGA.SGA1.ExposeXIII.AbhyankarPurity

/-!
# SGA 1, Exposé XIII, 5.5 over a normal base: reduction to codimension one

In the proof of XIII.5.5, SGA extends the étale covering `V'₁` of `U'₁` over an open `W'₁` of
`X'₁ = X₁[Tᵢ]/(Tᵢ^{nᵢ} - fᵢ)` containing the maximal points of `Y'₁` (X.3.6 over the discrete
valuation rings there), and then over all of `X'₁` by SGA 2 XIV 1.20, which applies because
`X'₁` is regular over `S` and `codim(Z'₁ₛ, X'₁ₛ) ≥ 2` over the maximal points `s` of `S`,
`≥ 1` elsewhere (`Z'₁ = X'₁ - W'₁`). This file carries out that argument for the ring
`A' = A[Tᵢ]/(Tᵢ^{nᵢ} - fᵢ)` over a noetherian normal domain `A` (in XIII.5.5,
`A = 𝒪^{sh}_{X,x̄}`, normal when `S` is), with the extension over the codimension-one points
given by `isEtaleAt_integralClosure_of_isTamelyRamifiedAlong_of_isPrime` and the extension across
the rest by purity (`Algebra.etale_of_forall_height_le_one_of_hasPurity`), which SGA 2 XIV 1.20
provides (`AlgebraicGeometry.hasPurity_atPrime_of_flat_of_isGeometricallyRegular`, in
`SGA.Foundations.Etale.PurityRegularMorphism`).

* `etale_integralClosure_of_forall_isEtaleAt_of_hasPurity`,
  `exists_etale_of_forall_isEtaleAt_of_hasPurity`: the purity step of XIII.5.2 over a noetherian
  normal domain in which purity holds at the primes of height `≥ 2` of `V(t)`, generalizing
  `etale_integralClosure_of_forall_isEtaleAt` (regular local rings).
* `exists_etale_kummerAlgebra_of_isTamelyRamifiedAlong_of_hasPurity`: XIII.5.5, ring form, over
  a normal `A`, assuming that `A'` is a normal domain with purity at the primes of height `≥ 2`
  containing `∏ fᵢ`.
* `exists_etale_kummerAlgebra_of_isTamelyRamifiedAlong_of_flat`: the same with the purity
  hypothesis replaced by the hypotheses of SGA 2 XIV 1.20: `A'` is regular (flat with
  geometrically regular closed fibres) over a noetherian normal domain `O` at the primes of
  height `≥ 2` of `V(∏ fᵢ)`, and the closed fibres there have dimension `≥ 1`.
* `exists_etale_kummerAlgebra_of_ringChar_eq_of_flat`: the existence of the `nᵢ` (prime to the
  residue characteristic) when `A` has equal characteristic, e.g. residue characteristic `0`.

Not proved here: that the strict localization `A' = 𝒪^{sh}_{X,x̄}[Tᵢ]/(Tᵢ^{nᵢ} - fᵢ)` of a
scheme with a divisor with strictly normal crossings relative to a normal `S` satisfies these
hypotheses (it is regular over `S`, XIII.5.4), nor the transfer of the tameness hypothesis of
XIII.5.5 from the geometric fibres over the maximal points of `S` to the discrete valuation rings
`A_(fᵢ)` when `S` is not a field, nor that the `nᵢ` can be taken prime to the residue
characteristic in mixed characteristic.
-/

universe u

open IsLocalRing AlgebraicGeometry
open scoped TensorProduct

namespace SGA.SGA1.ExposeXIII

/-- XIII.5.2 and XIII.5.5, purity step over a normal base (SGA 2 XIV 1.11 and 1.20, in the finite
étale form): let `S` be a noetherian normal domain, `t ≠ 0` in `S` and `C` a finite étale
`S[1/t]`-algebra. Assume purity holds for `S_p` at every prime `p ∋ t` of height `≥ 2`. If the
normalization `W` of `S` in `C` is étale over `S` at every prime lying over a height-one prime of
`V(t)` (the maximal points of `V(t)`), then `W` is finite étale over `S` and
`C = S[1/t] ⊗_S W`. For `S` regular local this is `etale_integralClosure_of_forall_isEtaleAt`
(Zariski–Nagata). -/
theorem etale_integralClosure_of_forall_isEtaleAt_of_hasPurity {S : Type u} [CommRing S]
    [IsNoetherianRing S] [IsDomain S] [IsIntegrallyClosed S] {t : S} (ht : t ≠ 0) (C : Type u)
    [CommRing C] [Algebra S C] [Algebra (Localization.Away t) C]
    [IsScalarTower S (Localization.Away t) C] [Module.Finite (Localization.Away t) C]
    [Algebra.Etale (Localization.Away t) C]
    (hpur : ∀ (p : Ideal S) [p.IsPrime], t ∈ p → 2 ≤ p.height →
      HasPurity (Localization.AtPrime p))
    (h : ∀ (q : Ideal (integralClosure S C)) [q.IsPrime],
      t ∈ q.comap (algebraMap S (integralClosure S C)) →
      (q.comap (algebraMap S (integralClosure S C))).height = 1 → Algebra.IsEtaleAt S q) :
    Module.Finite S (integralClosure S C) ∧ Algebra.Etale S (integralClosure S C) ∧
      Nonempty (C ≃ₐ[Localization.Away t] Localization.Away t ⊗[S] integralClosure S C) := by
  classical
  have ht' := powers_le_nonZeroDivisors_of_noZeroDivisors ht
  have : IsDomain (Localization.Away t) := IsLocalization.isDomain_localization ht'
  have : IsIntegrallyClosed (Localization.Away t) :=
    isIntegrallyClosed_of_isLocalization _ (Submonoid.powers t) ht'
  -- `C` is the localization of `W` at `t`
  have hloc := integralClosure.isLocalization_powers t (Localization.Away t) C
  have : IsLocalization (Algebra.algebraMapSubmonoid (integralClosure S C)
      (Submonoid.powers t)) C := by
    rw [Algebra.algebraMapSubmonoid_powers]
    exact hloc
  have hpush := Algebra.isPushout_of_isLocalization (Submonoid.powers t) (Localization.Away t)
    (integralClosure S C) C
  have := hpush.symm
  suffices H : Module.Finite S (integralClosure S C) ∧ Algebra.Etale S (integralClosure S C) from
    ⟨H.1, H.2, ⟨(Algebra.IsPushout.equiv S (Localization.Away t) (integralClosure S C) C).symm⟩⟩
  -- `W` is étale over `S` at every prime not containing `t` and over a prime of height `≤ 1`
  have : Algebra.FormallyEtale S (Localization.Away t) :=
    Algebra.FormallyEtale.of_isLocalization (Submonoid.powers t)
  have : Algebra.FormallyEtale S C := Algebra.FormallyEtale.comp S (Localization.Away t) C
  have hW' : ∀ (q : Ideal (integralClosure S C)) [q.IsPrime],
      t ∉ q.comap (algebraMap S (integralClosure S C)) → Algebra.IsEtaleAt S q := by
    intro q _ htq
    have : Algebra.FormallyEtale S
        (Localization.Away (algebraMap S (integralClosure S C) t)) :=
      Algebra.FormallyEtale.of_equiv ((IsLocalization.algEquiv (Submonoid.powers
        (algebraMap S (integralClosure S C) t)) C _).restrictScalars S)
    exact (Algebra.basicOpen_subset_etaleLocus_iff (R := S)).mpr this
      (show (⟨q, inferInstance⟩ : PrimeSpectrum (integralClosure S C)) ∈
        PrimeSpectrum.basicOpen _ from htq)
  have hW : ∀ (q : Ideal (integralClosure S C)) [q.IsPrime],
      (q.comap (algebraMap S (integralClosure S C))).height ≤ 1 → Algebra.IsEtaleAt S q := by
    intro q _ hq
    by_cases htq : t ∈ q.comap (algebraMap S (integralClosure S C))
    · refine h q htq (le_antisymm hq ?_)
      have : (⊥ : Ideal S).IsPrime := Ideal.isPrime_bot
      have hlt : (⊥ : Ideal S) < q.comap (algebraMap S (integralClosure S C)) :=
        bot_lt_iff_ne_bot.mpr fun h0 ↦ ht (by rw [h0] at htq; exact htq)
      have := Ideal.height_strict_mono_of_isPrime_of_isPrime hlt
      rw [Ideal.height_bot] at this
      exact Order.one_le_iff_pos.mpr this
    · exact hW' q htq
  -- the total ring of fractions `L = C ⊗_{S[1/t]} K` of `C`, `K = Frac S`
  let g : Localization.Away t →+* FractionRing S :=
    IsLocalization.map _ (T := nonZeroDivisors S) (RingHom.id S) ht'
  let : Algebra (Localization.Away t) (FractionRing S) := g.toAlgebra
  have : IsScalarTower S (Localization.Away t) (FractionRing S) :=
    .of_algebraMap_eq fun s ↦ by
      exact (IsLocalization.map_eq (S := Localization.Away t) (Q := FractionRing S)
        (g := RingHom.id S) (T := nonZeroDivisors S) ht' s).symm
  have : IsFractionRing (Localization.Away t) (FractionRing S) :=
    IsFractionRing.isFractionRing_of_isDomain_of_isLocalization (Submonoid.powers t) _ _
  let : Algebra (FractionRing S) (C ⊗[Localization.Away t] FractionRing S) :=
    Algebra.TensorProduct.rightAlgebra
  let eL : FractionRing S ⊗[Localization.Away t] C ≃ₐ[FractionRing S]
      C ⊗[Localization.Away t] FractionRing S :=
    AlgEquiv.ofRingEquiv (f := (Algebra.TensorProduct.comm _ _ _).toRingEquiv) fun _ ↦ rfl
  have : Algebra.Etale (FractionRing S) (C ⊗[Localization.Away t] FractionRing S) :=
    Algebra.Etale.of_equiv eL
  have : Module.Finite (FractionRing S) (C ⊗[Localization.Away t] FractionRing S) :=
    Module.Finite.equiv eL.toLinearEquiv
  have : IsArtinianRing (C ⊗[Localization.Away t] FractionRing S) :=
    IsArtinianRing.of_finite (FractionRing S) _
  have : IsReduced (C ⊗[Localization.Away t] FractionRing S) :=
    Algebra.FormallyUnramified.isReduced_of_field (FractionRing S) _
  have : IsScalarTower S (FractionRing S) (C ⊗[Localization.Away t] FractionRing S) :=
    .of_algebraMap_eq fun s ↦ by
      change algebraMap S C s ⊗ₜ[Localization.Away t] (1 : FractionRing S) =
        (1 : C) ⊗ₜ[Localization.Away t] algebraMap S (FractionRing S) s
      rw [IsScalarTower.algebraMap_apply S (Localization.Away t) C,
        IsScalarTower.algebraMap_apply S (Localization.Away t) (FractionRing S),
        ← mul_one (algebraMap (Localization.Away t) C _), ← Algebra.smul_def,
        TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
  -- `W` is the normalization of `S` in `L`, since `C` is normal (I.9.5)
  have hCL : IsIntegrallyClosedIn C (C ⊗[Localization.Away t] FractionRing S) :=
    SGA.SGA1.ExposeI.isIntegrallyClosedIn_tensor_fractionRing (FractionRing S)
  have hinjCL := IsIntegralClosure.algebraMap_injective C C
    (C ⊗[Localization.Away t] FractionRing S)
  let Ψ : integralClosure S C ≃ₐ[S]
      integralClosure S (C ⊗[Localization.Away t] FractionRing S) :=
    AlgEquiv.ofBijective (IsScalarTower.toAlgHom S C _).mapIntegralClosure
      ⟨fun x y hxy ↦ Subtype.ext (hinjCL (congrArg Subtype.val hxy)), fun y ↦ by
        obtain ⟨c, hc⟩ := (IsIntegralClosure.isIntegral_iff (A := C) (R := C)
          (B := C ⊗[Localization.Away t] FractionRing S)).mp (y.2.tower_top (A := C))
        refine ⟨⟨c, (isIntegral_algHom_iff (IsScalarTower.toAlgHom S C _) hinjCL).mp ?_⟩,
          Subtype.ext hc⟩
        rw [IsScalarTower.coe_toAlgHom', hc]
        exact y.2⟩
  -- `L` is a product of fields `F`, and `W` the product of the normalizations of `S` in the `F`
  let Φ := ((IsArtinianRing.equivPi (C ⊗[Localization.Away t] FractionRing S)).restrictScalars
    S).mapIntegralClosure.trans (integralClosure.piAlgEquiv S
      (fun M : MaximalSpectrum (C ⊗[Localization.Away t] FractionRing S) ↦
        C ⊗[Localization.Away t] FractionRing S ⧸ M.asIdeal))
  let Θ := Ψ.trans Φ
  -- purity on each factor
  have key (M : MaximalSpectrum (C ⊗[Localization.Away t] FractionRing S)) :
      Module.Finite S (integralClosure S (C ⊗[Localization.Away t] FractionRing S ⧸ M.asIdeal)) ∧
      Algebra.Etale S
        (integralClosure S (C ⊗[Localization.Away t] FractionRing S ⧸ M.asIdeal)) := by
    let := Ideal.Quotient.field M.asIdeal
    have : Module.Finite (FractionRing S) (C ⊗[Localization.Away t] FractionRing S ⧸ M.asIdeal) :=
      Module.Finite.of_surjective (Ideal.Quotient.mkₐ _ M.asIdeal).toLinearMap
        Ideal.Quotient.mk_surjective
    have : Algebra.FormallyUnramified (FractionRing S)
        (C ⊗[Localization.Away t] FractionRing S ⧸ M.asIdeal) :=
      Algebra.FormallyUnramified.comp _ (C ⊗[Localization.Away t] FractionRing S) _
    have : Algebra.IsSeparable (FractionRing S)
        (C ⊗[Localization.Away t] FractionRing S ⧸ M.asIdeal) :=
      Algebra.FormallyUnramified.isSeparable _ _
    have hfin := IsIntegralClosure.finite S (FractionRing S)
      (C ⊗[Localization.Away t] FractionRing S ⧸ M.asIdeal)
      (integralClosure S (C ⊗[Localization.Away t] FractionRing S ⧸ M.asIdeal))
    have : IsIntegrallyClosed
        (integralClosure S (C ⊗[Localization.Away t] FractionRing S ⧸ M.asIdeal)) :=
      integralClosure.isIntegrallyClosedOfFiniteExtension (FractionRing S)
    have hinj : Function.Injective (algebraMap S
        (integralClosure S (C ⊗[Localization.Away t] FractionRing S ⧸ M.asIdeal))) := by
      intro a b hab
      have := congrArg Subtype.val hab
      change algebraMap S (C ⊗[Localization.Away t] FractionRing S ⧸ M.asIdeal) a =
        algebraMap S (C ⊗[Localization.Away t] FractionRing S ⧸ M.asIdeal) b at this
      rw [IsScalarTower.algebraMap_apply S (FractionRing S), IsScalarTower.algebraMap_apply S
        (FractionRing S) (C ⊗[Localization.Away t] FractionRing S ⧸ M.asIdeal) b] at this
      exact IsFractionRing.injective S (FractionRing S) ((algebraMap _ _).injective this)
    -- the local ring of a prime `q` is that of a prime of `W`
    have hloc' : ∀ (q : Ideal (integralClosure S
        (C ⊗[Localization.Away t] FractionRing S ⧸ M.asIdeal))) [q.IsPrime],
        (∀ (q' : Ideal (integralClosure S C)) [q'.IsPrime],
          q'.comap (algebraMap S _) = q.comap (algebraMap S _) → Algebra.IsEtaleAt S q') →
        Algebra.IsEtaleAt S q := by
      intro q _ hq
      have h1 := Ideal.bijective_localAlgHom_evalAlgHom (A := S)
        (L := fun M : MaximalSpectrum (C ⊗[Localization.Away t] FractionRing S) ↦
          integralClosure S (C ⊗[Localization.Away t] FractionRing S ⧸ M.asIdeal)) M q
      have h3 := bijective_localAlgHom_algEquiv S Θ (q.comap (Pi.evalAlgHom S
        (fun M : MaximalSpectrum (C ⊗[Localization.Away t] FractionRing S) ↦
          integralClosure S (C ⊗[Localization.Away t] FractionRing S ⧸ M.asIdeal)) M))
      refine Algebra.IsEtaleAt.of_bijective_localAlgHom _ q h1
        (Algebra.IsEtaleAt.of_bijective_localAlgHom _ _ h3 (hq _ ?_))
      change ((q.comap _).comap _).under S = q.under S
      rw [Ideal.under_comap_algHom, Ideal.under_comap_algHom]
    refine ⟨hfin, Algebra.etale_of_forall_height_le_one_of_hasPurity hinj
      (fun q _ hq ↦ hloc' q fun q' _ hq' ↦ hW q' (by rw [hq']; exact hq))
      fun q _ hq2 hne ↦ ?_⟩
    by_cases htq : t ∈ q.comap (algebraMap S
        (integralClosure S (C ⊗[Localization.Away t] FractionRing S ⧸ M.asIdeal)))
    · exact hpur _ htq hq2
    · exact absurd (hloc' q fun q' _ hq' ↦ hW' q' (by rw [hq']; exact htq)) hne
  have : ∀ M : MaximalSpectrum (C ⊗[Localization.Away t] FractionRing S),
      Module.Finite S (integralClosure S (C ⊗[Localization.Away t] FractionRing S ⧸ M.asIdeal)) :=
    fun M ↦ (key M).1
  have : ∀ M : MaximalSpectrum (C ⊗[Localization.Away t] FractionRing S),
      Algebra.Etale S (integralClosure S (C ⊗[Localization.Away t] FractionRing S ⧸ M.asIdeal)) :=
    fun M ↦ (key M).2
  have : Algebra.FormallyEtale S (Π M : MaximalSpectrum (C ⊗[Localization.Away t] FractionRing S),
      integralClosure S (C ⊗[Localization.Away t] FractionRing S ⧸ M.asIdeal)) :=
    (Algebra.FormallyEtale.pi_iff _).mpr fun M ↦ inferInstance
  have : Algebra.FinitePresentation S
      (Π M : MaximalSpectrum (C ⊗[Localization.Away t] FractionRing S),
        integralClosure S (C ⊗[Localization.Away t] FractionRing S ⧸ M.asIdeal)) :=
    Algebra.FinitePresentation.of_finiteType.mp inferInstance
  have : Algebra.Etale S (Π M : MaximalSpectrum (C ⊗[Localization.Away t] FractionRing S),
      integralClosure S (C ⊗[Localization.Away t] FractionRing S ⧸ M.asIdeal)) :=
    ⟨inferInstance, inferInstance⟩
  exact ⟨Module.Finite.equiv Θ.symm.toLinearEquiv, Algebra.Etale.of_equiv Θ.symm⟩


/-- XIII.5.5, reduction to codimension one over a normal base: let `B` be a finite étale
`A[1/π]`-algebra and `S` a noetherian normal domain under `A` in which `π` is nonzero (in
XIII.5.5: `π = ∏ fᵢ` and `S = A' = A[Tᵢ]/(Tᵢ^{nᵢ} - fᵢ)`), with purity at the primes of height
`≥ 2` containing `π`. If the normalization of `S` in `S ⊗_A B` is étale over `S` above the
height-one primes of `S` containing `π` (the maximal points of `Y' = V(π)`), then `S ⊗_A B`
extends to a finite étale `S`-algebra `W`: `S ⊗_A B = S[1/π] ⊗_S W`. For `S` regular local this
is `exists_etale_of_forall_isEtaleAt`. -/
theorem exists_etale_of_forall_isEtaleAt_of_hasPurity {A : Type u} [CommRing A]
    (π : A) (B : Type u) [CommRing B] [Algebra A B] [Algebra (Localization.Away π) B]
    [IsScalarTower A (Localization.Away π) B] [Module.Finite (Localization.Away π) B]
    [Algebra.Etale (Localization.Away π) B] (S : Type u) [CommRing S] [Algebra A S]
    [IsNoetherianRing S] [IsDomain S] [IsIntegrallyClosed S] (hπ : algebraMap A S π ≠ 0)
    (hpur : ∀ (p : Ideal S) [p.IsPrime], algebraMap A S π ∈ p → 2 ≤ p.height →
      HasPurity (Localization.AtPrime p))
    (h : ∀ (q : Ideal (integralClosure S (S ⊗[A] B))) [q.IsPrime],
      algebraMap A S π ∈ q.comap (algebraMap S _) →
      (q.comap (algebraMap S _)).height = 1 → Algebra.IsEtaleAt S q) :
    ∃ (W : Type u) (_ : CommRing W) (_ : Algebra S W), Module.Finite S W ∧ Algebra.Etale S W ∧
      Nonempty (S ⊗[A] B ≃ₐ[S] Localization.Away (algebraMap A S π) ⊗[S] W) := by
  -- `S ⊗_A B = S[1/π] ⊗_{A[1/π]} B`
  let : Algebra (Localization.Away π) (Localization.Away (algebraMap A S π)) :=
    (Localization.awayMap (algebraMap A S) π).toAlgebra
  have : IsScalarTower A (Localization.Away π) (Localization.Away (algebraMap A S π)) :=
    .of_algebraMap_eq fun a ↦ by
      change _ = Localization.awayMap _ _ _
      simp [Localization.awayMap, IsLocalization.Away.map, IsLocalization.map_eq,
        ← IsScalarTower.algebraMap_apply]
  have : IsLocalization (Algebra.algebraMapSubmonoid S (Submonoid.powers π))
      (Localization.Away (algebraMap A S π)) := by
    rw [Algebra.algebraMapSubmonoid_powers]
    infer_instance
  have := Algebra.isPushout_of_isLocalization (Submonoid.powers π) (Localization.Away π) S
    (Localization.Away (algebraMap A S π))
  let e : S ⊗[A] B ≃ₐ[S] Localization.Away (algebraMap A S π) ⊗[Localization.Away π] B :=
    Algebra.TensorProduct.algEquivOfLinearEquivTensorProduct
      (Algebra.IsPushout.cancelBaseChange A S (Localization.Away π)
        (Localization.Away (algebraMap A S π)) B).symm
      (fun _ _ _ _ ↦ by simp [Algebra.TensorProduct.tmul_mul_tmul])
      (by simp [Algebra.TensorProduct.one_def])
  -- purity
  obtain ⟨h1, h2, ⟨e'⟩⟩ := etale_integralClosure_of_forall_isEtaleAt_of_hasPurity hπ
    (Localization.Away (algebraMap A S π) ⊗[Localization.Away π] B) hpur fun q _ hqt hqm ↦ by
    let E : integralClosure S (S ⊗[A] B) ≃ₐ[S] integralClosure S
        (Localization.Away (algebraMap A S π) ⊗[Localization.Away π] B) := e.mapIntegralClosure
    refine Algebra.IsEtaleAt.of_algEquiv (S' := integralClosure S
      (Localization.Away (algebraMap A S π) ⊗[Localization.Away π] B)) E q (h _ ?_ ?_)
    · rw [Ideal.mem_comap, Ideal.mem_comap]
      simpa using hqt
    · convert hqm using 2
      ext x
      rw [Ideal.mem_comap, Ideal.mem_comap, Ideal.mem_comap]
      simp
  exact ⟨_, _, _, h1, h2, ⟨e.trans (e'.restrictScalars S)⟩⟩


/-- XIII.5.5, ring form, over a normal base (reduction to codimension one by SGA 2 XIV 1.20):
let `A` be a noetherian normal domain and `f₁, …, f_r ∈ A` nonzero, generating distinct prime
ideals `(fᵢ)`; let `B` be a finite étale `A[1/∏ fᵢ]`-algebra tamely ramified along `Σ div fᵢ`
(XIII.2.3 c), `IsTamelyRamifiedAlong`), with ramification indices above `(fᵢ)` dividing `nᵢ`, the
`nᵢ` nonzero in the residue fields `κ((f_j))`. Assume that `A' = A[Tᵢ]/(Tᵢ^{nᵢ} - fᵢ)` is a normal
domain in which purity holds at the primes of height `≥ 2` containing `∏ fᵢ` (in XIII.5.5 this is
SGA 2 XIV 1.20, see `exists_etale_kummerAlgebra_of_isTamelyRamifiedAlong_of_flat`). Then the
restriction of `B` to `U' = Spec A'[1/∏ fᵢ]` extends to a finite étale `A'`-algebra `W`.
Compared with XIII.5.5: the tameness is on the discrete valuation rings `A_(fᵢ)` rather than on
the geometric fibres over the maximal points of `S`, the `nᵢ` are given (SGA takes the l.c.m. of
the ramification indices and shows it is prime to the residue characteristic), and the
normality and purity of `A'` are hypotheses. -/
theorem exists_etale_kummerAlgebra_of_isTamelyRamifiedAlong_of_hasPurity (A : Type u)
    [CommRing A] [IsNoetherianRing A] [IsDomain A] [IsIntegrallyClosed A] {r : ℕ}
    (f : Fin r → A) (hne : ∀ i, f i ≠ 0) (hfp : ∀ i, (Ideal.span {f i}).IsPrime)
    (hff : ∀ i j, i ≠ j → f i ∉ Ideal.span {f j})
    (B : Type u) [CommRing B] [Algebra A B] [Algebra (Localization.Away (∏ i, f i)) B]
    [IsScalarTower A (Localization.Away (∏ i, f i)) B]
    [Module.Finite (Localization.Away (∏ i, f i)) B]
    [Algebra.Etale (Localization.Away (∏ i, f i)) B] (hB : IsTamelyRamifiedAlong f B)
    (n : Fin r → ℕ)
    (hdvd : ∀ (i : Fin r) (Q : Ideal (integralClosure A (FractionRing A ⊗[A] B))) [Q.IsPrime],
      Q.LiesOver (Ideal.span {f i}) → Q.ramificationIdx A ∣ n i)
    (hp : ∀ i j, (n i : A) ∉ Ideal.span {f j})
    (hA' : IsDomain (KummerAlgebra n f) ∧ IsIntegrallyClosed (KummerAlgebra n f))
    (hpur : ∀ (P : Ideal (KummerAlgebra n f)) [P.IsPrime],
      algebraMap A (KummerAlgebra n f) (∏ i, f i) ∈ P → 2 ≤ P.height →
        HasPurity (Localization.AtPrime P)) :
    ∃ (W : Type u) (_ : CommRing W) (_ : Algebra (KummerAlgebra n f) W),
      Module.Finite (KummerAlgebra n f) W ∧ Algebra.Etale (KummerAlgebra n f) W ∧
      Nonempty (KummerAlgebra n f ⊗[A] B ≃ₐ[KummerAlgebra n f]
        Localization.Away (algebraMap A (KummerAlgebra n f) (∏ i, f i)) ⊗[KummerAlgebra n f]
          W) := by
  obtain ⟨_, _⟩ := hA'
  have hnpos : ∀ i, 0 < n i := fun i ↦ Nat.pos_of_ne_zero fun h ↦ hp i i (by
    rw [h, Nat.cast_zero]; exact zero_mem _)
  have hπ : algebraMap A (KummerAlgebra n f) (∏ i, f i) ≠ 0 := by
    rw [Ne, map_eq_zero_iff _ (KummerAlgebra.injective_algebraMap f hnpos)]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ hne i
  exact exists_etale_of_forall_isEtaleAt_of_hasPurity (∏ i, f i) B (KummerAlgebra n f) hπ hpur
    fun q _ hqt hqh ↦ isEtaleAt_integralClosure_of_isTamelyRamifiedAlong_of_isPrime A f hne hfp
      hff B hB n hdvd hp inferInstance (KummerAlgebra n f) AlgEquiv.refl q hqt hqh

/-- XIII.5.5, ring form, over a normal base, with the hypotheses of SGA 2 XIV 1.20: as
`exists_etale_kummerAlgebra_of_isTamelyRamifiedAlong_of_hasPurity`, with the purity of
`A' = A[Tᵢ]/(Tᵢ^{nᵢ} - fᵢ)` replaced by the hypotheses under which SGA applies XIV 1.20: `A` is an
algebra over a noetherian normal domain `O` (in XIII.5.5, `O = 𝒪_{S,s}`), and at every prime `P`
of `A'` of height `≥ 2` containing `∏ fᵢ` (a point of `Y'₁` of codimension `≥ 2`), with
`p = P ∩ O`, the map `O_p → A'_P` is flat with geometrically regular closed fibre (`X'₁` is
regular over `S` along `Y'₁`) of dimension `≥ 1` (`codim(Y'₁ₛ, X'₁ₛ) ≥ 1`). SGA 2 XIV 1.20 asks
the fibre condition only on the complement `Z'₁` of the open where the covering already extends;
here it is asked on all of `Y'₁` in codimension `≥ 2`. -/
theorem exists_etale_kummerAlgebra_of_isTamelyRamifiedAlong_of_flat (O A : Type u) [CommRing O]
    [IsNoetherianRing O] [IsDomain O] [IsIntegrallyClosed O] [CommRing A] [IsNoetherianRing A]
    [IsDomain A] [IsIntegrallyClosed A] [Algebra O A] {r : ℕ}
    (f : Fin r → A) (hne : ∀ i, f i ≠ 0) (hfp : ∀ i, (Ideal.span {f i}).IsPrime)
    (hff : ∀ i j, i ≠ j → f i ∉ Ideal.span {f j})
    (B : Type u) [CommRing B] [Algebra A B] [Algebra (Localization.Away (∏ i, f i)) B]
    [IsScalarTower A (Localization.Away (∏ i, f i)) B]
    [Module.Finite (Localization.Away (∏ i, f i)) B]
    [Algebra.Etale (Localization.Away (∏ i, f i)) B] (hB : IsTamelyRamifiedAlong f B)
    (n : Fin r → ℕ)
    (hdvd : ∀ (i : Fin r) (Q : Ideal (integralClosure A (FractionRing A ⊗[A] B))) [Q.IsPrime],
      Q.LiesOver (Ideal.span {f i}) → Q.ramificationIdx A ∣ n i)
    (hp : ∀ i j, (n i : A) ∉ Ideal.span {f j})
    (hA' : IsDomain (KummerAlgebra n f) ∧ IsIntegrallyClosed (KummerAlgebra n f))
    (hreg : ∀ (P : Ideal (KummerAlgebra n f)) [P.IsPrime],
      algebraMap A (KummerAlgebra n f) (∏ i, f i) ∈ P → 2 ≤ P.height →
        letI := Localization.AtPrime.algebraOfLiesOver (P.under O) P
        Module.Flat (Localization.AtPrime (P.under O)) (Localization.AtPrime P) ∧
          Algebra.IsGeometricallyRegular (ResidueField (Localization.AtPrime (P.under O)))
            (ResidueField (Localization.AtPrime (P.under O)) ⊗[Localization.AtPrime
              (P.under O)] Localization.AtPrime P) ∧
          1 ≤ ringKrullDim (ResidueField (Localization.AtPrime (P.under O)) ⊗[Localization.AtPrime
            (P.under O)] Localization.AtPrime P)) :
    ∃ (W : Type u) (_ : CommRing W) (_ : Algebra (KummerAlgebra n f) W),
      Module.Finite (KummerAlgebra n f) W ∧ Algebra.Etale (KummerAlgebra n f) W ∧
      Nonempty (KummerAlgebra n f ⊗[A] B ≃ₐ[KummerAlgebra n f]
        Localization.Away (algebraMap A (KummerAlgebra n f) (∏ i, f i)) ⊗[KummerAlgebra n f]
          W) :=
  exists_etale_kummerAlgebra_of_isTamelyRamifiedAlong_of_hasPurity A f hne hfp hff B hB n hdvd hp
    hA' fun P _ hPt hP2 ↦
      let ⟨h₁, h₂, h₃⟩ := hreg P hPt hP2
      hasPurity_atPrime_of_flat_of_isGeometricallyRegular P hP2 h₁ h₂ h₃

/-- If `f ≠ 0` generates a prime ideal of a noetherian domain `A`, the localization `A_(f)` is a
discrete valuation ring with uniformizer `f` (as for a part of a regular system of parameters,
`IsPartOfRegularSystemOfParameters.isDiscreteValuationRing_localization`). -/
theorem isDiscreteValuationRing_localization_span_singleton {A : Type*} [CommRing A]
    [IsNoetherianRing A] [IsDomain A] {f : A} (hf : f ≠ 0) [(Ideal.span {f}).IsPrime] :
    IsDiscreteValuationRing (Localization.AtPrime (Ideal.span {f})) := by
  have hf0R : algebraMap A (Localization.AtPrime (Ideal.span {f})) f ≠ 0 :=
    (map_ne_zero_iff _ (IsLocalization.injective _
      (Ideal.span {f}).primeCompl_le_nonZeroDivisors)).mpr hf
  have hRm : maximalIdeal (Localization.AtPrime (Ideal.span {f})) =
      Ideal.span {algebraMap A (Localization.AtPrime (Ideal.span {f})) f} := by
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal (Ideal.span {f}), Ideal.map_span,
      Set.image_singleton]
  have hnf : ¬ IsField (Localization.AtPrime (Ideal.span {f})) := fun h ↦ by
    have := (IsLocalRing.isField_iff_maximalIdeal_eq.mp h)
    rw [hRm, Ideal.span_singleton_eq_bot] at this
    exact hf0R this
  have hRp : (maximalIdeal (Localization.AtPrime (Ideal.span {f}))).IsPrincipal := ⟨⟨_, hRm⟩⟩
  exact ((IsDiscreteValuationRing.TFAE _ hnf).out 1 5).mpr hRp

/-- XIII.5.5, ring form, over a normal local ring `A` of equal characteristic (e.g. `A` contains
a field, or its residue field has characteristic `0`), with the hypotheses of SGA 2 XIV 1.20: let
`f₁, …, f_r ∈ A` be nonzero, generating distinct prime ideals, and `B` a finite étale
`A[1/∏ fᵢ]`-algebra tamely ramified along `Σ div fᵢ` (XIII.2.3 c)). Assume that for all `nᵢ > 0`
the ring `A' = A[Tᵢ]/(Tᵢ^{nᵢ} - fᵢ)` is a normal domain, regular (flat with geometrically regular
closed fibres) over a noetherian normal domain `O` at its primes of height `≥ 2` containing
`∏ fᵢ`, with closed fibres of dimension `≥ 1` there. Then there are `nᵢ` prime to the residue
characteristic of `A` (common multiples of the ramification indices above `(fᵢ)`) such that the
restriction of `B` to `A'[1/∏ fᵢ]` extends to a finite étale `A'`-algebra.

Compared with XIII.5.5: the tameness is assumed on the discrete valuation rings `A_(fᵢ)`, not on
the geometric fibres over the maximal points of `S`; equal characteristic replaces SGA's descent
argument showing that the `nᵢ` are prime to `p`; the regularity of `A'` over `O = 𝒪_{S,s}`
(XIII.5.4, `X'₁` regular over `S`) and the normality of `A'` are hypotheses. -/
theorem exists_etale_kummerAlgebra_of_ringChar_eq_of_flat (O A : Type u) [CommRing O]
    [IsNoetherianRing O] [IsDomain O] [IsIntegrallyClosed O] [CommRing A] [IsLocalRing A]
    [IsNoetherianRing A] [IsDomain A] [IsIntegrallyClosed A] [Algebra O A]
    (hchar : ringChar A = ringChar (ResidueField A)) {r : ℕ}
    (f : Fin r → A) (hne : ∀ i, f i ≠ 0) (hfp : ∀ i, (Ideal.span {f i}).IsPrime)
    (hff : ∀ i j, i ≠ j → f i ∉ Ideal.span {f j})
    (B : Type u) [CommRing B] [Algebra A B] [Algebra (Localization.Away (∏ i, f i)) B]
    [IsScalarTower A (Localization.Away (∏ i, f i)) B]
    [Module.Finite (Localization.Away (∏ i, f i)) B]
    [Algebra.Etale (Localization.Away (∏ i, f i)) B] (hB : IsTamelyRamifiedAlong f B)
    (hA' : ∀ n : Fin r → ℕ, (∀ i, 0 < n i) →
      (IsDomain (KummerAlgebra n f) ∧ IsIntegrallyClosed (KummerAlgebra n f)) ∧
      ∀ (P : Ideal (KummerAlgebra n f)) [P.IsPrime],
        algebraMap A (KummerAlgebra n f) (∏ i, f i) ∈ P → 2 ≤ P.height →
          letI := Localization.AtPrime.algebraOfLiesOver (P.under O) P
          Module.Flat (Localization.AtPrime (P.under O)) (Localization.AtPrime P) ∧
            Algebra.IsGeometricallyRegular (ResidueField (Localization.AtPrime (P.under O)))
              (ResidueField (Localization.AtPrime (P.under O)) ⊗[Localization.AtPrime
                (P.under O)] Localization.AtPrime P) ∧
            1 ≤ ringKrullDim (ResidueField (Localization.AtPrime (P.under O)) ⊗[
              Localization.AtPrime (P.under O)] Localization.AtPrime P)) :
    ∃ n : Fin r → ℕ, (∀ i, (n i : A) ∉ maximalIdeal A) ∧
      ∃ (W : Type u) (_ : CommRing W) (_ : Algebra (KummerAlgebra n f) W),
        Module.Finite (KummerAlgebra n f) W ∧ Algebra.Etale (KummerAlgebra n f) W ∧
        Nonempty (KummerAlgebra n f ⊗[A] B ≃ₐ[KummerAlgebra n f]
          Localization.Away (algebraMap A (KummerAlgebra n f) (∏ i, f i)) ⊗[KummerAlgebra n f]
            W) := by
  classical
  -- common multiples of the ramification indices, nonzero in `κ((fⱼ))`
  have hN : ∀ i : Fin r, ∃ m : ℕ, (m : A) ∉ Ideal.span {f i} ∧
      ∀ (Q : Ideal (integralClosure A (FractionRing A ⊗[A] B))) [Q.IsPrime],
        Q.LiesOver (Ideal.span {f i}) → Q.ramificationIdx A ∣ m := fun i ↦ by
    have := hfp i
    have := isDiscreteValuationRing_localization_span_singleton (hne i)
    exact exists_ramificationIdx_dvd_of_isTamelyRamifiedAlong f hne B hB i
  choose n hnf hndvd using hN
  have hle (j : Fin r) : Ideal.span {f j} ≤ maximalIdeal A :=
    le_maximalIdeal (hfp j).ne_top
  have hnm (i : Fin r) : (n i : A) ∉ maximalIdeal A := by
    rw [← natCast_mem_iff_of_ringChar_eq (ringChar_quotient_eq_of_ringChar_eq hchar (hle i))]
    exact hnf i
  have hnpos (i : Fin r) : 0 < n i := Nat.pos_of_ne_zero fun h ↦ hnf i (by
    rw [h, Nat.cast_zero]; exact zero_mem _)
  obtain ⟨hdom, hreg⟩ := hA' n hnpos
  exact ⟨n, hnm, exists_etale_kummerAlgebra_of_isTamelyRamifiedAlong_of_flat O A f hne hfp hff B
    hB n (fun i Q _ hQ ↦ hndvd i Q hQ) (fun i j h ↦ hnm i (hle j h)) hdom hreg⟩

end SGA.SGA1.ExposeXIII
