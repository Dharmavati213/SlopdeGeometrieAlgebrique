/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeXIV.RegularSectionsCartan
import Mathlib.RingTheory.Support
import Mathlib.RingTheory.Spectrum.Prime.Module
import Mathlib.RingTheory.Spectrum.Prime.FreeLocus


/-!
# SGA 3, Exposé XIV, 2.8 and 2.9 (C₁) ⇒ (C₀) over an affine base

Let `L` be a Lie algebra over `A`, finite and projective, and `D` a Cartan subalgebra. At a point
`p` with infinite residue field there are `h ∉ p` and a section `d` of `D` such that `1 ⊗ d` is a
regular section of `L` over `D(h) = Spec A_h`, and then `A_h ⊗ D = Nil(1 ⊗ d)`
(`exists_regularSection_of_isCartanSubalgebra`).

The proof is SGA's. The fibre `D(p)` contains a regular element (XIII 4.5, `k(p)` infinite); a
multiple of it by some `s ∉ p` comes from `D` (`exists_smul_eq_one_tmul`), and is still regular
(`isRegular_smul_iff`). `ad(d)` induces a surjection of `L(p) / D(p)`; the points where it does
are the complement of the support of a cokernel, an open set, containing a basic open `D(h)`. At
these points `d` is regular (XIII 4.6 b)), so `1 ⊗ d` is quasi-regular over `A_h`; it lies in the
Cartan subalgebra `A_h ⊗ D`, which is `Nil(1 ⊗ d)` by 2.6.

Also **2.9, (C₁) ⇒ (C₀)** over an affine base (`isLocallyConstant_rank_of_isCartanSubalgebra`): if
there is a Cartan subalgebra `D`, the nilpotent rank of `L(s)` is the rank of the projective module
`D` at `s`, a locally constant function.
-/

universe u

open TensorProduct

namespace SGA.SGA3.ExposeXIV

/-- Over a field, a nonzero multiple of a regular element is regular. -/
lemma isRegular_smul_iff {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L] [Module.Finite K L]
    {c : K} (hc : c ≠ 0) (a : L) : LieAlgebra.IsRegular K (c • a) ↔ LieAlgebra.IsRegular K a := by
  have h : ExposeXIII.nil K (c • a) = ExposeXIII.nil K a := by
    ext x
    rw [ExposeXIII.mem_nil_iff, ExposeXIII.mem_nil_iff]
    refine exists_congr fun n ↦ ?_
    rw [map_smul, smul_pow, LinearMap.smul_apply, smul_eq_zero, or_iff_right (pow_ne_zero n hc)]
  rw [ExposeXIII.isRegular_iff_finrank_nil, ExposeXIII.isRegular_iff_finrank_nil, h]

section Module

variable {A : Type u} [CommRing A] {L : Type u} [AddCommGroup L] [Module A L]

/-- Every element of `k(p) ⊗ N` (the image of `N`) has a multiple by some `s ∉ p` which comes from
`N`. -/
lemma exists_smul_eq_one_tmul (p : Ideal A) [p.IsPrime] (N : Submodule A L)
    {z : p.ResidueField ⊗[A] L} (hz : z ∈ N.baseChange p.ResidueField) :
    ∃ s : A, s ∉ p ∧ ∃ d ∈ N, algebraMap A p.ResidueField s • z = 1 ⊗ₜ[A] d := by
  have hsm (w : A) (d : L) :
      algebraMap A p.ResidueField w • ((1 : p.ResidueField) ⊗ₜ[A] d) = 1 ⊗ₜ[A] (w • d) := by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one, Algebra.algebraMap_eq_smul_one,
      TensorProduct.smul_tmul]
  rw [Submodule.baseChange_eq_span] at hz
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨d, hd, rfl⟩ := hz
    exact ⟨1, fun h ↦ (Ideal.IsPrime.one_notMem inferInstance) h, d, hd, by simp⟩
  | zero => exact ⟨1, fun h ↦ (Ideal.IsPrime.one_notMem inferInstance) h, 0, N.zero_mem, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨s, hs, d, hd, hsd⟩ := hx
    obtain ⟨t, ht, e, he, hte⟩ := hy
    refine ⟨s * t, fun h ↦ (Ideal.IsPrime.mem_or_mem inferInstance h).elim hs ht, t • d + s • e,
      N.add_mem (N.smul_mem t hd) (N.smul_mem s he), ?_⟩
    rw [smul_add, map_mul, mul_comm, mul_smul, hsd, mul_comm, mul_smul, hte, hsm, hsm,
      TensorProduct.tmul_add]
  | smul c x _ hx =>
    obtain ⟨s, hs, d, hd, hsd⟩ := hx
    obtain ⟨x', y', hy', rfl⟩ := IsFractionRing.div_surjective (A := A ⧸ p) c
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x'
    obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective y'
    have ht : t ∉ p := fun h ↦ (mem_nonZeroDivisors_iff_ne_zero.1 hy')
      (Ideal.Quotient.eq_zero_iff_mem.2 h)
    have hK (w : A) : algebraMap (A ⧸ p) p.ResidueField (Ideal.Quotient.mk p w) =
        algebraMap A p.ResidueField w := (IsScalarTower.algebraMap_apply A (A ⧸ p) _ w).symm
    have htK : algebraMap A p.ResidueField t ≠ 0 := by
      rw [Ne, Ideal.algebraMap_residueField_eq_zero]
      exact ht
    refine ⟨t * s, fun h ↦ (Ideal.IsPrime.mem_or_mem inferInstance h).elim ht hs, x • d,
      N.smul_mem x hd, ?_⟩
    have hc : algebraMap A p.ResidueField t * algebraMap A p.ResidueField s *
        (algebraMap A p.ResidueField x / algebraMap A p.ResidueField t) =
          algebraMap A p.ResidueField x * algebraMap A p.ResidueField s := by
      field_simp
    rw [hK, hK, map_mul, smul_smul, hc, mul_smul, hsd, hsm]

end Module

section Idempotent

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {π f : Module.End R M}

/-- If `idempotentQuotMap π f` is injective, then `f` is injective on `M / range π`. -/
lemma mem_range_of_injective_idempotentQuotMap (hπ : IsIdempotentElem π)
    (hf : ∀ y, f (π y) ∈ LinearMap.range π) (hinj : Function.Injective (idempotentQuotMap π f))
    {x : M} (hx : f x ∈ LinearMap.range π) : x ∈ LinearMap.range π := by
  have hππ (y : M) : π (π y) = π y := congr($(hπ.eq) y)
  have hfix (y : M) (hy : y ∈ LinearMap.range π) : π y = y :=
    (LinearMap.IsIdempotentElem.mem_range_iff hπ).1 hy
  have h0 : idempotentQuotMap π f (x - π x) = 0 := by
    change (f (x - π x - π (x - π x)) - π (f (x - π x - π (x - π x)))) + π (x - π x) = 0
    rw [map_sub π x, hππ, sub_self, sub_zero, map_sub, map_sub, hfix _ hx, hfix _ (hf x)]
    abel
  have : x - π x = 0 := hinj (h0.trans (map_zero _).symm)
  exact (LinearMap.IsIdempotentElem.mem_range_iff hπ).2 (sub_eq_zero.mp this).symm

end Idempotent

variable {A : Type u} [CommRing A] {L : Type u} [LieRing L] [LieAlgebra A L]
  [Module.Finite A L] [Module.Projective A L]

/-- **XIV 2.8**: let `D` be a Cartan subalgebra of `L` and `p` a point with infinite residue field.
There are `h ∉ p` and a section `d` of `D` such that `1 ⊗ d` is a regular section of `L` over
`D(h) = Spec A_h`, and then `A_h ⊗ D = Nil(1 ⊗ d)`. -/
theorem exists_regularSection_of_isCartanSubalgebra {D : LieSubalgebra A L}
    (hD : IsCartanSubalgebra A D) (p : PrimeSpectrum A) [Infinite p.asIdeal.ResidueField] :
    ∃ h : A, h ∉ p.asIdeal ∧ ∃ d ∈ D,
      IsRegularSection (Localization.Away h) ((1 : Localization.Away h) ⊗ₜ[A] d) ∧
      lieSubalgebraBaseChange (Localization.Away h) D =
        ExposeXIII.nil (Localization.Away h) ((1 : Localization.Away h) ⊗ₜ[A] d) := by
  obtain ⟨⟨π, hπ, hrange⟩, hfib⟩ := hD
  -- a section `d` of `D` regular at `p`
  obtain ⟨d, hdD, hdreg⟩ : ∃ d ∈ D, LieAlgebra.IsRegular p.asIdeal.ResidueField
      ((1 : p.asIdeal.ResidueField) ⊗ₜ[A] d) := by
    obtain ⟨a₀, ha₀, hDa₀⟩ := (ExposeXIII.isCartanOverClosure_iff _).1 (hfib p)
    have hmem : a₀ ∈ (lieSubalgebraBaseChange p.asIdeal.ResidueField D).toSubmodule := by
      rw [hDa₀]
      exact (ExposeXIII.mem_nil_iff _ _ _).2 ⟨1, by simp⟩
    obtain ⟨s, hs, d, hd, hsd⟩ := exists_smul_eq_one_tmul p.asIdeal D.toSubmodule hmem
    refine ⟨d, hd, ?_⟩
    rw [← hsd, isRegular_smul_iff]
    · exact ha₀
    · rwa [Ne, Ideal.algebraMap_residueField_eq_zero]
  let ad := LieAlgebra.ad A L d
  have hf (y : L) : ad (π y) ∈ LinearMap.range π := by
    have hy : π y ∈ D := by
      rw [← LieSubalgebra.mem_toSubmodule, ← hrange]
      exact ⟨y, rfl⟩
    rw [hrange]
    exact D.lie_mem hdD hy
  let g := idempotentQuotMap π ad
  have hadK (K : Type u) [Field K] [Algebra A K] :
      ad.baseChange K = LieAlgebra.ad K (K ⊗[A] L) ((1 : K) ⊗ₜ[A] d) :=
    (LieModule.toEnd_baseChange (R := A) (A := K) (L := L) (M := L) d).symm
  have hbc (K : Type u) [Field K] [Algebra A K] :
      g.baseChange K = idempotentQuotMap (π.baseChange K) (ad.baseChange K) := by
    simp only [g, idempotentQuotMap, LinearMap.baseChange_add, LinearMap.baseChange_comp,
      LinearMap.baseChange_sub, LinearMap.baseChange_id]
  have hrK (K : Type u) [Field K] [Algebra A K] :
      LinearMap.range (π.baseChange K) = (lieSubalgebraBaseChange K D).toSubmodule := by
    rw [← range_baseChange_eq, hrange]
    rfl
  -- at a point where `g` is surjective on the fibre, `d` is regular
  have hreg_of (q : PrimeSpectrum A)
      (hq : Function.Surjective (g.lTensor q.asIdeal.ResidueField)) :
      LieAlgebra.IsRegular q.asIdeal.ResidueField ((1 : q.asIdeal.ResidueField) ⊗ₜ[A] d) := by
    set K := q.asIdeal.ResidueField
    have hsurj : Function.Surjective (idempotentQuotMap (π.baseChange K) (ad.baseChange K)) := by
      rw [← hbc]
      exact hq
    have hinj := LinearMap.injective_iff_surjective.2 hsurj
    refine (ExposeXIII.IsCartanOverClosure.isRegular_iff (hfib q)
      (Submodule.tmul_mem_baseChange_of_mem (1 : K) hdD)).2 fun x hx ↦ ?_
    have h1 : ad.baseChange K x ∈ LinearMap.range (π.baseChange K) := by
      rw [hrK, hadK]
      exact hx
    have := mem_range_of_injective_idempotentQuotMap (isIdempotentElem_baseChange hπ K)
      (baseChange_mem_range hπ hf K) hinj h1
    rw [hrK] at this
    exact this
  -- the cokernel of `g`
  let Q := L ⧸ LinearMap.range g
  have hsurj_of (q : PrimeSpectrum A) (hq : q ∉ Module.support A Q) :
      Function.Surjective (g.lTensor q.asIdeal.ResidueField) := by
    rw [Module.mem_support_iff_nontrivial_residueField_tensorProduct,
      not_nontrivial_iff_subsingleton] at hq
    have hex := lTensor_exact q.asIdeal.ResidueField (LinearMap.exact_map_mkQ_range g)
      (Submodule.mkQ_surjective _)
    intro y
    exact (hex y).1 (Subsingleton.elim _ _)
  have hpQ : p ∉ Module.support A Q := by
    rw [Module.mem_support_iff_nontrivial_residueField_tensorProduct,
      not_nontrivial_iff_subsingleton]
    set K := p.asIdeal.ResidueField
    have hadInj := (ExposeXIII.IsCartanOverClosure.isRegular_iff (hfib p)
      (Submodule.tmul_mem_baseChange_of_mem (1 : K) hdD)).1 hdreg
    have hsurj : Function.Surjective (g.lTensor K) := by
      change Function.Surjective (g.baseChange K)
      rw [hbc]
      refine surjective_idempotentQuotMap (isIdempotentElem_baseChange hπ K) fun y hy ↦ ?_
      rw [hrK] at hy ⊢
      rw [hadK] at hy
      exact hadInj y hy
    have hzero : (LinearMap.range g).mkQ ∘ₗ g = 0 := LinearMap.ext fun y ↦
      (Submodule.Quotient.mk_eq_zero _).2 ⟨y, rfl⟩
    refine ⟨fun w w' ↦ ?_⟩
    have hall (w : K ⊗[A] Q) : w = 0 := by
      obtain ⟨y, rfl⟩ := LinearMap.lTensor_surjective K (Submodule.mkQ_surjective
        (LinearMap.range g)) w
      obtain ⟨z, rfl⟩ := hsurj y
      rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp, hzero, LinearMap.lTensor_zero,
        LinearMap.zero_apply]
    rw [hall w, hall w']
  -- a basic open neighbourhood of `p` outside the support
  obtain ⟨_, ⟨h, rfl⟩, hph, hsub⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open
      (show p ∈ (Module.support A Q)ᶜ from hpQ) Module.isClosed_support.isOpen_compl
  set Ah := Localization.Away h
  have hq : IsQuasiRegular Ah ((1 : Ah) ⊗ₜ[A] d) := fun Q' ↦ by
    rw [isRegular_fibre_baseChange_iff Ah Q' d]
    refine hreg_of ⟨Q'.asIdeal.comap (algebraMap A Ah), Ideal.IsPrime.comap _⟩
      (hsurj_of _ (hsub ?_))
    change h ∉ Q'.asIdeal.comap (algebraMap A Ah)
    intro hmem
    exact Q'.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hmem
      (IsLocalization.Away.algebraMap_isUnit h))
  have hDh : IsCartanSubalgebra Ah (lieSubalgebraBaseChange Ah D) :=
    IsCartanSubalgebra.baseChange Ah ⟨⟨π, hπ, hrange⟩, hfib⟩
  have hmem : (1 : Ah) ⊗ₜ[A] d ∈ lieSubalgebraBaseChange Ah D :=
    Submodule.tmul_mem_baseChange_of_mem _ hdD
  exact ⟨h, hph, d, hdD, ⟨hq, _, hDh, hmem⟩, eq_nil_of_isCartanSubalgebra hq hDh hmem⟩

/-- **XIV 2.9, (C₁) ⇒ (C₀)** over an affine base: if `L` has a Cartan subalgebra `D`, the nilpotent
rank of the fibres `L(s)` is a locally constant function of `s`: it is the rank of the projective
module `D` at `s`. -/
theorem isLocallyConstant_rank_of_isCartanSubalgebra {D : LieSubalgebra A L}
    (hD : IsCartanSubalgebra A D) :
    IsLocallyConstant fun s : PrimeSpectrum A ↦
      LieAlgebra.rank s.asIdeal.ResidueField (s.asIdeal.ResidueField ⊗[A] L) := by
  obtain ⟨⟨π, hπ, hrange⟩, hfib⟩ := hD
  -- `D` is a finite projective module, a direct summand of `L`
  have hmem (y : L) : π y ∈ D.toSubmodule := hrange ▸ ⟨y, rfl⟩
  let r : L →ₗ[A] D.toSubmodule := LinearMap.codRestrict D.toSubmodule π hmem
  have hr : r ∘ₗ D.toSubmodule.subtype = LinearMap.id := LinearMap.ext fun x ↦ by
    have hx : (x : L) ∈ LinearMap.range π := by rw [hrange]; exact x.2
    exact Subtype.ext ((LinearMap.IsIdempotentElem.mem_range_iff hπ).1 hx)
  have : Module.Projective A D.toSubmodule := Module.Projective.of_split _ _ hr
  have : Module.Finite A D.toSubmodule := Module.Finite.of_surjective r fun x ↦ ⟨x, by
    have := congr($hr x)
    exact this⟩
  have : Module.FinitePresentation A D.toSubmodule := Module.finitePresentation_of_projective _ _
  convert Module.isLocallyConstant_rankAtStalk (R := A) (M := D.toSubmodule) using 1
  funext s
  set K := s.asIdeal.ResidueField
  rw [← (hfib s).finrank_eq, Module.rankAtStalk_eq]
  -- `K ⊗ D → K ⊗ L` is injective, with image `D(s)`
  have hinj : Function.Injective (D.toSubmodule.subtype.baseChange K) := by
    have h := congrArg (LinearMap.baseChange K) hr
    rw [LinearMap.baseChange_comp, LinearMap.baseChange_id] at h
    exact Function.LeftInverse.injective (g := r.baseChange K) fun x ↦ congr($h x)
  exact (LinearMap.finrank_range_of_inj hinj).trans rfl

end SGA.SGA3.ExposeXIV
