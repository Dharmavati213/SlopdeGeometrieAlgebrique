/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.Algebra.Module.LocalizedModule.Exact
import Mathlib.RingTheory.Flat.Equalizer
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.Ideal.MinimalPrime.Localization
import Mathlib.RingTheory.LocalRing.ResidueField.Fiber
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Spectrum.Prime.Chevalley
import Mathlib.RingTheory.Spectrum.Prime.Noetherian
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Noetherian
import SGA.Foundations.ConstructibleNoetherian
import SGA.SGA1.ExposeIV.GenericFreeness

/-!
# Specializations on the fibres near a generic point

Let `A` be an algebra of finite type over a noetherian ring `R`, and let `I` be an ideal of `A`. Suppose that the fibre
of `Spec A` over a prime `p` of `R` has a point outside `V(I)` which specializes to a point of `V(I)`. Then
the same is true for the fibres over the points of a nonempty open subset of `V(p)`
(`exists_specialization_of_generic`). This is a part of EGA IV 9.5.3: the closure of an open
subset commutes with fibres, over a nonempty open subset of the base.

The proof uses generic flatness (IV.6.11): an element which is not a zero divisor stays so on these fibres.
-/

open TensorProduct Topology

namespace SGA.SGA1.ExposeIX

section Generic

universe u

variable {R B : Type u} [CommRing R] [CommRing B] [Algebra R B]

/-- Let `B` be of finite type over a noetherian domain `R`, and let `f ∈ B` be no zero divisor. There is
`r ≠ 0` in `R` such that `f` is no zero divisor on the fibres of `B` over the primes not containing `r`. -/
theorem exists_mem_nonZeroDivisors_fiber [IsNoetherianRing R] [IsDomain R]
    [Algebra.FiniteType R B] (f : B) (hf : f ∈ nonZeroDivisors B) :
    ∃ r : R, r ≠ 0 ∧ ∀ (q : Ideal R) [q.IsPrime], r ∉ q →
      (1 ⊗ₜ f : q.Fiber B) ∈ nonZeroDivisors (q.Fiber B) := by
  let M := B ⧸ Ideal.span {f}
  obtain ⟨r, hr, hfree⟩ := ExposeIV.exists_free_localizedModule_of_finiteType (A := R) (B := B) M
  refine ⟨r, hr, fun q _ hrq ↦ ?_⟩
  let S := Submonoid.powers r
  let g : B →ₗ[R] B := LinearMap.mulLeft R f
  let π : B →ₗ[R] M := (Ideal.Quotient.mkₐ R (Ideal.span {f})).toLinearMap
  have hg : Function.Injective g := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    exact (mul_left_mem_nonZeroDivisors_eq_zero_iff hf).1 hx
  have hπ : Function.Surjective π := Ideal.Quotient.mk_surjective
  have hex : Function.Exact g π := by
    intro x
    change Ideal.Quotient.mk _ x = 0 ↔ _
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    exact ⟨fun ⟨c, hc⟩ ↦ ⟨c, hc.symm⟩, fun ⟨c, hc⟩ ↦ ⟨c, hc.symm⟩⟩
  -- the localized sequence
  let gS := (LocalizedModule.map S g).restrictScalars R
  let πS := (LocalizedModule.map S π).restrictScalars R
  have hgS : Function.Injective gS := LocalizedModule.map_injective S g hg
  have hπS : Function.Surjective πS := LocalizedModule.map_surjective S π hπ
  have hexS : Function.Exact gS πS := IsLocalizedModule.map_exact S
    (LocalizedModule.mkLinearMap S B) (LocalizedModule.mkLinearMap S B)
    (LocalizedModule.mkLinearMap S M) g π hex
  have hflat : Module.Flat R (LocalizedModule S M) := by
    have : Module.Free (Localization S) (LocalizedModule S M) := hfree
    have : Module.Flat R (Localization S) := IsLocalization.flat _ S
    exact Module.Flat.trans R (Localization S) (LocalizedModule S M)
  let κ := q.ResidueField
  have h₁ : Function.Injective (gS.lTensor κ) :=
    LinearMap.lTensor_injective_of_exact_of_flat πS hπS gS hgS hexS κ
  -- `r` is invertible on `κ ⊗ B`
  have hrκ : algebraMap R κ r ≠ 0 := by
    rwa [Ne, Ideal.algebraMap_residueField_eq_zero]
  have hSκ (s : S) (x : B ⊗[R] κ) (hx : s • x = 0) : x = 0 := by
    obtain ⟨_, n, rfl⟩ := s
    have hcomm : r ^ n • x = 0 := hx
    have e : (LinearMap.mulLeft R ((algebraMap R κ r ^ n)⁻¹)).lTensor B ∘ₗ
        (r ^ n • (LinearMap.id : B ⊗[R] κ →ₗ[R] B ⊗[R] κ)) = LinearMap.id := by
      refine TensorProduct.ext' fun b c ↦ ?_
      simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply, map_smul,
        LinearMap.lTensor_tmul, LinearMap.mulLeft_apply]
      rw [← TensorProduct.tmul_smul, Algebra.smul_def, map_pow,
        mul_inv_cancel_left₀ (pow_ne_zero n hrκ)]
    have e' := LinearMap.congr_fun e x
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply] at e'
    rw [← e', hcomm, map_zero]
  have h₂ : Function.Injective ((LocalizedModule.mkLinearMap S B).lTensor κ) := by
    rw [LinearMap.lTensor_inj_iff_rTensor_inj, injective_iff_map_eq_zero]
    intro x hx
    have hloc : IsLocalizedModule S (AlgebraTensorModule.rTensor R κ (LocalizedModule.mkLinearMap S B)) :=
      inferInstance
    obtain ⟨s, hs⟩ := (IsLocalizedModule.eq_zero_iff S
      (AlgebraTensorModule.rTensor R κ (LocalizedModule.mkLinearMap S B))).1 hx
    exact hSκ s x hs
  -- conclusion
  have h₃ : Function.Injective (g.lTensor κ) := by
    refine Function.Injective.of_comp (f := (LocalizedModule.mkLinearMap S B).lTensor κ) ?_
    have : (LocalizedModule.mkLinearMap S B).lTensor κ ∘ₗ g.lTensor κ =
        gS.lTensor κ ∘ₗ (LocalizedModule.mkLinearMap S B).lTensor κ := by
      rw [← LinearMap.lTensor_comp, ← LinearMap.lTensor_comp]
      congr 1
      ext x
      simp [gS]
    rw [← LinearMap.coe_comp, this, LinearMap.coe_comp]
    exact h₁.comp h₂
  have h₄ (x : q.Fiber B) : (1 ⊗ₜ f : q.Fiber B) * x = g.lTensor κ x := by
    induction x using TensorProduct.induction_on with
    | zero => rw [mul_zero, map_zero]
    | tmul c b =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
      rfl
    | add x y hx hy => rw [mul_add, hx, hy, map_add]
  refine mem_nonZeroDivisors_iff_right.2 fun x hx ↦ h₃ ?_
  rw [map_zero, ← h₄, mul_comm, hx]

/-- Let `B` be a domain, of finite type over a noetherian domain `R`, and let `I ≠ 0` be an ideal of `B` which
is contained in a prime over `0`. There is `r ≠ 0` in `R` such that over each prime of `R` which does
not contain `r` there are primes `v ≤ w` of `B` with `I ≤ w` and `¬ I ≤ v`. -/
theorem exists_le_of_isDomain [IsNoetherianRing R] [IsDomain R] [IsDomain B]
    [Algebra.FiniteType R B] (I : Ideal B) (hI : I ≠ ⊥) (P : Ideal B) [P.IsPrime] (hP : I ≤ P)
    (hP0 : P.comap (algebraMap R B) = ⊥) :
    ∃ r : R, r ≠ 0 ∧ ∀ (q : Ideal R) [q.IsPrime], r ∉ q →
      ∃ v w : Ideal B, v.IsPrime ∧ w.IsPrime ∧ v ≤ w ∧ v.comap (algebraMap R B) = q ∧
        w.comap (algebraMap R B) = q ∧ I ≤ w ∧ ¬ I ≤ v := by
  obtain ⟨f, hfI, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
  obtain ⟨r₁, hr₁, h₁⟩ := exists_mem_nonZeroDivisors_fiber (R := R) f (mem_nonZeroDivisors_of_ne_zero hf0)
  -- the fibres of `V(I)` are not empty
  obtain ⟨r₂, hr₂, h₂⟩ : ∃ r : R, r ≠ 0 ∧ ∀ (q : Ideal R) [q.IsPrime], r ∉ q →
      ∃ w : Ideal B, w.IsPrime ∧ w.comap (algebraMap R B) = q ∧ I ≤ w := by
    have hfp : (algebraMap R B).FinitePresentation :=
      RingHom.FinitePresentation.of_finiteType.1 (RingHom.finiteType_algebraMap.2 ‹_›)
    have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing R B
    have hC := PrimeSpectrum.isConstructible_comap_image hfp
      (IsConstructible.of_isClosed_of_noetherianSpace
        (PrimeSpectrum.isClosed_zeroLocus (I : Set B)))
    have hη : IsGenericPoint (⊥ : PrimeSpectrum R) Set.univ := by
      rw [isGenericPoint_def, PrimeSpectrum.closure_singleton]
      exact PrimeSpectrum.zeroLocus_bot
    obtain ⟨U, hU, hηU, hUC⟩ := hC.exists_isOpen_of_isGenericPoint isClosed_univ hη
      ⟨⟨P, ‹_›⟩, hP, PrimeSpectrum.ext hP0⟩
    obtain ⟨_, ⟨r, rfl⟩, hηr, hrU⟩ :=
      PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hηU hU
    refine ⟨r, fun h ↦ hηr (by rw [h]; exact zero_mem _), fun q hq hrq ↦ ?_⟩
    obtain ⟨w, hw, hwq⟩ := hUC ⟨hrU (a := ⟨q, hq⟩) hrq, trivial⟩
    exact ⟨w.asIdeal, w.2, congrArg PrimeSpectrum.asIdeal hwq, hw⟩
  refine ⟨r₁ * r₂, mul_ne_zero hr₁ hr₂, fun q _ hq ↦ ?_⟩
  have hq₁ : r₁ ∉ q := fun h ↦ hq (q.mul_mem_right _ h)
  have hq₂ : r₂ ∉ q := fun h ↦ hq (q.mul_mem_left _ h)
  obtain ⟨w, hw, hwq, hIw⟩ := h₂ q hq₂
  -- the fibre over `q`
  let e := PrimeSpectrum.primesOverOrderIsoFiber R B q
  let w' : q.primesOver B := ⟨w, hw, ⟨hwq.symm⟩⟩
  obtain ⟨v', hv', hle⟩ := Ideal.exists_minimalPrimes_le (I := ⊥) (J := (e w').asIdeal) bot_le
  have hv'p : v'.IsPrime := hv'.1.1
  let v := e.symm ⟨v', hv'p⟩
  have hvw : v ≤ w' := by
    rw [← e.le_iff_le, e.apply_symm_apply]
    exact hle
  refine ⟨v.1, w, v.2.1, hw, hvw, v.2.2.1.symm, hwq, hIw, fun hIv ↦ ?_⟩
  have hfv : f ∈ v.1 := hIv hfI
  have hfv' : (1 ⊗ₜ f : q.Fiber B) ∈ v' := by
    have := hfv
    simpa [v, e] using this
  exact Set.disjoint_left.mp (Ideal.disjoint_nonZeroDivisors_of_mem_minimalPrimes hv') hfv'
    (h₁ q hq₁)

/-- Let `A` be of finite type over a noetherian ring `R`, let `a ≤ b` be two primes of `A` over the same
prime `p` of `R`, and let `I` be an ideal with `I ≤ b` and `¬ I ≤ a`. There is `r ∉ p` such that over each prime
of `R` which contains `p` and not `r`, there are primes `v ≤ w` of `A` with `I ≤ w` and `¬ I ≤ v`. -/
theorem exists_specialization_of_generic [IsNoetherianRing R] [Algebra.FiniteType R B]
    (I a b : Ideal B) [a.IsPrime] [b.IsPrime] (hab : a ≤ b) (hIb : I ≤ b) (hIa : ¬ I ≤ a)
    (p : Ideal R) [p.IsPrime] (ha : a.comap (algebraMap R B) = p)
    (hb : b.comap (algebraMap R B) = p) :
    ∃ r : R, r ∉ p ∧ ∀ (q : Ideal R) [q.IsPrime], p ≤ q → r ∉ q →
      ∃ v w : Ideal B, v.IsPrime ∧ w.IsPrime ∧ v ≤ w ∧ v.comap (algebraMap R B) = q ∧
        w.comap (algebraMap R B) = q ∧ I ≤ w ∧ ¬ I ≤ v := by
  let R' := R ⧸ p
  let B' := B ⧸ a
  let φ : R' →+* B' := Ideal.quotientMap a (algebraMap R B) ha.ge
  let _ : Algebra R' B' := φ.toAlgebra
  have hφ (x : R) : algebraMap R' B' (Ideal.Quotient.mk p x) = Ideal.Quotient.mk a (algebraMap R B x) :=
    rfl
  have : IsScalarTower R R' B' := IsScalarTower.of_algebraMap_eq fun x ↦ rfl
  have : Algebra.FiniteType R' B' := by
    have : Algebra.FiniteType R B' := inferInstance
    exact Algebra.FiniteType.of_restrictScalars_finiteType R R' B'
  have hmk : Function.Surjective (Ideal.Quotient.mk a) := Ideal.Quotient.mk_surjective
  have hker : RingHom.ker (Ideal.Quotient.mk a) ≤ b := by rwa [Ideal.mk_ker]
  let b' : Ideal B' := b.map (Ideal.Quotient.mk a)
  have hb' : b'.IsPrime := Ideal.map_isPrime_of_surjective hmk hker
  have hcomap : b'.comap (Ideal.Quotient.mk a) = b := by
    rw [Ideal.comap_map_of_surjective' _ hmk, sup_eq_left.2 hker]
  obtain ⟨r, hr, h⟩ := exists_le_of_isDomain (R := R') (B := B') (I.map (Ideal.Quotient.mk a))
    (by
      rw [Ne, Ideal.map_eq_bot_iff_le_ker, Ideal.mk_ker]
      exact hIa) b' (Ideal.map_mono hIb) (by
      rw [eq_bot_iff]
      intro x hx
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
      have hx' : algebraMap R B x ∈ b := by
        rw [← hcomap]
        exact hx
      have : x ∈ p := hb ▸ hx'
      exact (Ideal.Quotient.eq_zero_iff_mem.2 this : Ideal.Quotient.mk p x = 0))
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective r
  refine ⟨r, fun hrp ↦ hr (Ideal.Quotient.eq_zero_iff_mem.2 hrp), fun q _ hpq hrq ↦ ?_⟩
  have hmkp : Function.Surjective (Ideal.Quotient.mk p) := Ideal.Quotient.mk_surjective
  have hkerp : RingHom.ker (Ideal.Quotient.mk p) ≤ q := by rwa [Ideal.mk_ker]
  have hq' : (q.map (Ideal.Quotient.mk p)).IsPrime := Ideal.map_isPrime_of_surjective hmkp hkerp
  have hqc : (q.map (Ideal.Quotient.mk p)).comap (Ideal.Quotient.mk p) = q := by
    rw [Ideal.comap_map_of_surjective' _ hmkp, sup_eq_left.2 hkerp]
  obtain ⟨v, w, hv, hw, hvw, hvq, hwq, hIw, hIv⟩ := h (q.map (Ideal.Quotient.mk p)) fun hr' ↦
    hrq (by rw [← hqc]; exact hr')
  have key (y : Ideal B') (hy : y.comap (algebraMap R' B') = q.map (Ideal.Quotient.mk p)) :
      (y.comap (Ideal.Quotient.mk a)).comap (algebraMap R B) = q := by
    rw [← hqc, ← hy]
    rfl
  exact ⟨v.comap (Ideal.Quotient.mk a), w.comap (Ideal.Quotient.mk a), hv.comap _, hw.comap _,
    Ideal.comap_mono hvw, key v hvq, key w hwq, Ideal.map_le_iff_le_comap.1 hIw,
    fun hle ↦ hIv (Ideal.map_le_iff_le_comap.2 hle)⟩

end Generic

section Scheme

universe u

open AlgebraicGeometry TopologicalSpace

/-- A part of EGA IV 9.5.3: let `q : Z ⟶ S` be locally of finite type, with `S` locally noetherian, and let `U` be open in
`Z`. Suppose that a point of `U` specializes to a point outside `U` in the same fibre, over `η ∈ S`. Then the
same is true for the fibres over all the specializations of `η` in some neighbourhood of `η`. -/
theorem exists_opens_forall_specializes {Z S : Scheme.{u}} (q : Z ⟶ S) [LocallyOfFiniteType q]
    [IsLocallyNoetherian S] (U : Z.Opens) {u z : Z} (huz : u ⤳ z) (hq : q u = q z) (hu : u ∈ U)
    (hz : z ∉ U) :
    ∃ V : S.Opens, q z ∈ V ∧ ∀ s ∈ V, q z ⤳ s →
      ∃ v w : Z, v ⤳ w ∧ q v = s ∧ q w = s ∧ v ∈ U ∧ w ∉ U := by
  obtain ⟨_, ⟨W, hW, rfl⟩, hzW, -⟩ :=
    S.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (q z)) isOpen_univ
  obtain ⟨_, ⟨Ω, hΩ, rfl⟩, hzΩ, hΩW⟩ :=
    Z.isBasis_affineOpens.exists_subset_of_mem_open (show z ∈ (q ⁻¹ᵁ W : Set Z) from hzW)
      (q ⁻¹ᵁ W).isOpen
  replace hW : IsAffineOpen W := hW
  replace hΩ : IsAffineOpen Ω := hΩ
  have hle : Ω ≤ q ⁻¹ᵁ W := hΩW
  have : IsNoetherianRing Γ(S, W) := IsLocallyNoetherian.component_noetherian ⟨W, hW⟩
  let φ : Γ(S, W) ⟶ Γ(Z, Ω) := q.appLE W Ω hle
  algebraize [φ.hom]
  have : Algebra.FiniteType Γ(S, W) Γ(Z, Ω) := LocallyOfFiniteType.finiteType_appLE q hW hΩ hle
  -- points of `Ω` and `W` as primes
  have hΩr : Set.range hΩ.fromSpec = Ω := hΩ.range_fromSpec
  have hWr : Set.range hW.fromSpec = W := hW.range_fromSpec
  have hcomm (y : Spec Γ(Z, Ω)) : q (hΩ.fromSpec y) = hW.fromSpec (Spec.map φ y) := by
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, hW.SpecMap_appLE_fromSpec q hΩ hle]
  have huΩ : u ∈ Ω := huz.mem_open Ω.isOpen hzΩ
  obtain ⟨z', rfl⟩ : z ∈ Set.range hΩ.fromSpec := hΩr ▸ hzΩ
  obtain ⟨u', rfl⟩ : u ∈ Set.range hΩ.fromSpec := hΩr ▸ huΩ
  have huz' : u' ⤳ z' := hΩ.fromSpec.isOpenEmbedding.isInducing.specializes_iff.1 huz
  have hinjW : Function.Injective hW.fromSpec := hW.fromSpec.isOpenEmbedding.injective
  have hq' : Spec.map φ u' = Spec.map φ z' := hinjW (by rw [← hcomm, ← hcomm, hq])
  -- the ideal of the complement of `U`
  let C : Set (Spec Γ(Z, Ω)) := (hΩ.fromSpec ⁻¹ᵁ U : Set (Spec Γ(Z, Ω)))ᶜ
  have hC : IsClosed C := (hΩ.fromSpec ⁻¹ᵁ U).isOpen.isClosed_compl
  obtain ⟨I, hI⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus_ideal C).1 hC
  have hmem (y : Spec Γ(Z, Ω)) : I ≤ y.asIdeal ↔ hΩ.fromSpec y ∉ U := by
    have : y ∈ C ↔ I ≤ y.asIdeal := by rw [hI]; rfl
    rw [← this]
    rfl
  have hu'p : u'.asIdeal.IsPrime := PrimeSpectrum.isPrime u'
  have hz'p : z'.asIdeal.IsPrime := PrimeSpectrum.isPrime z'
  have hp : (Spec.map φ z').asIdeal.IsPrime := PrimeSpectrum.isPrime _
  obtain ⟨r, hr, h⟩ := exists_specialization_of_generic (R := Γ(S, W)) (B := Γ(Z, Ω)) I u'.asIdeal
    z'.asIdeal ((PrimeSpectrum.le_iff_specializes _ _).2 huz') ((hmem z').2 hz)
    (fun h ↦ (hmem u').1 h hu) (Spec.map φ z').asIdeal (congrArg PrimeSpectrum.asIdeal hq') rfl
  refine ⟨S.basicOpen r, ?_, fun s hs hzs ↦ ?_⟩
  · rw [hcomm, ← Scheme.Hom.mem_preimage, hW.fromSpec_preimage_basicOpen]
    exact hr
  · have hsW : s ∈ W := S.basicOpen_le r hs
    obtain ⟨t, rfl⟩ : s ∈ Set.range hW.fromSpec := hWr ▸ hsW
    rw [hcomm] at hzs
    have hzt : Spec.map φ z' ⤳ t := hW.fromSpec.isOpenEmbedding.isInducing.specializes_iff.1 hzs
    have hrt : r ∉ t.asIdeal := by
      have : t ∈ hW.fromSpec ⁻¹ᵁ S.basicOpen r := hs
      rw [hW.fromSpec_preimage_basicOpen] at this
      exact this
    have ht : t.asIdeal.IsPrime := PrimeSpectrum.isPrime t
    obtain ⟨v, w, hv, hw, hvw, hvt, hwt, hIw, hIv⟩ :=
      h t.asIdeal ((PrimeSpectrum.le_iff_specializes _ _).2 hzt) hrt
    let v' : Spec Γ(Z, Ω) := ⟨v, hv⟩
    let w' : Spec Γ(Z, Ω) := ⟨w, hw⟩
    refine ⟨hΩ.fromSpec v', hΩ.fromSpec w',
      ((PrimeSpectrum.le_iff_specializes v' w').1 hvw).map hΩ.fromSpec.continuous, ?_, ?_, ?_, ?_⟩
    · rw [hcomm]
      exact congrArg _ (PrimeSpectrum.ext hvt)
    · rw [hcomm]
      exact congrArg _ (PrimeSpectrum.ext hwt)
    · by_contra hvU
      exact hIv ((hmem v').2 hvU)
    · exact (hmem w').1 hIw

end Scheme

end SGA.SGA1.ExposeIX
