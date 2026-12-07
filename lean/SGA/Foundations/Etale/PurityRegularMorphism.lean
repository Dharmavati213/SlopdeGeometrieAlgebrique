/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import StacksFrontier.AlgebraicGeometry.FundamentalGroup.PurityBranchLocus.ExtendFiniteEtale
import StacksFrontier.AlgebraicGeometry.FundamentalGroup.PurityBranchLocus.PuncturedEtale
import StacksFrontier.AlgebraicGeometry.FundamentalGroup.PurityBranchLocus.RegularPurity
import StacksFrontier.AlgebraicGeometry.FundamentalGroup.PurityLocalCase.FormallySmoothPurity
import StacksFrontier.AlgebraicGeometry.FundamentalGroup.PurityLocalCase.NormalEquivalence
import StacksFrontier.AlgebraicGeometry.Properties.NormalDepthTwo
import StacksFrontier.RingTheory.GeometricallyRegular.FormalSmoothness
import StacksFrontier.RingTheory.RegularLocalRing.FlatLocalHom
import StacksFrontier.RingTheory.Serre.Criterion

/-!
# Purity for flat morphisms with geometrically regular fibres over a normal base

Let `f : X ⟶ S` be flat with geometrically regular fibres (a regular morphism), `S` normal, and
`Z ⊆ X` closed with `codim(Z_s, X_s) ≥ 2` when `s` is a maximal point of `S` and `≥ 1` otherwise.
Then every finite étale cover of `X ∖ Z` extends to a finite étale cover of `X`. This is the form
of SGA 2 XIV 1.20 (`prof hop_Z(X) ≥ 3`, read through XIV 1.4) that SGA 1 XIII.5.5 uses.

The proof needs no étale cohomology. By Stacks 0EY7 it suffices that purity
(`AlgebraicGeometry.HasPurity`: finite étale covers of the punctured spectrum extend) holds for
`B = 𝒪_{X,x}` at every `x ∈ Z`. With `A = 𝒪_{S,f x}`, the map `A → B` is flat and local with
geometrically regular closed fibre, and:
* if `dim A ≤ 1`, then `A` is a field or a discrete valuation ring, `B` is regular (Stacks 031E)
  of dimension `≥ 2`, and purity is Zariski–Nagata (Stacks 0BMA);
* if `dim A ≥ 2`, then `depth A ≥ 2` (Serre's criterion), `A → B` is formally smooth for the
  `𝔪_B`-adic topology (Stacks 07NQ), `dim B > dim A` (Stacks 00ON), and purity is Stacks 0EYC.

## Main results

* `AlgebraicGeometry.hasPurity_of_flat_of_isGeometricallyRegular_of_isIntegrallyClosed`: purity
  for `B` flat over a normal local `A` with geometrically regular closed fibre of dimension `≥ 1`
  (`≥ 2` if `dim A = 0`).
* `AlgebraicGeometry.essSurj_finiteEtaleBaseChange_of_flat_of_isGeometricallyRegular`: the
  global statement (SGA 2 XIV 1.20, finite étale form, normal base).
* `Algebra.etale_of_hasPurity_of_isNormalRing`: purity in ring form (Stacks 0BM9): over a normal
  local ring of dimension `≥ 2` with purity, a finite normal torsion-free algebra étale over the
  punctured spectrum is étale.
* `Algebra.etale_of_forall_height_le_one_of_hasPurity`: a finite normal domain over a noetherian
  normal domain, étale in codimension `≤ 1`, is étale if purity holds at the primes of height
  `≥ 2` where it is not known to be étale (the induction of Stacks 0BMB, with purity as input).

## References

* SGA 2, Exposé XIV, 1.20 and 1.4.
* [Stacks Project, Tag 0EY7](https://stacks.math.columbia.edu/tag/0EY7)
* [Stacks Project, Tag 0EYC](https://stacks.math.columbia.edu/tag/0EYC)
* [Stacks Project, Tag 0BMA](https://stacks.math.columbia.edu/tag/0BMA)
* [Stacks Project, Tag 07NQ](https://stacks.math.columbia.edu/tag/07NQ)
* [Stacks Project, Tag 0BM9](https://stacks.math.columbia.edu/tag/0BM9)
-/

universe u

open CategoryTheory Limits IsLocalRing
open scoped TensorProduct

section RingTheory

/-- A nonnegative finite element `a` of `WithBot ℕ∞` is smaller than `a + d` when `d ≥ 1`. -/
lemma WithBot.lt_add_of_one_le_of_ne_top {a d : WithBot ℕ∞} (ha : a ≠ ⊤) (ha' : a ≠ ⊥)
    (hd : 1 ≤ d) : a < a + d := by
  obtain ⟨a, rfl⟩ := WithBot.ne_bot_iff_exists.mp ha'
  obtain ⟨e, rfl⟩ := WithBot.ne_bot_iff_exists.mp (ne_bot_of_le_ne_bot WithBot.one_ne_bot hd)
  have ha2 : a ≠ ⊤ := fun h ↦ ha (by rw [h]; rfl)
  have he : 1 ≤ e := by exact_mod_cast hd
  rw [← WithBot.coe_add, WithBot.coe_lt_coe]
  obtain ⟨n, rfl⟩ := ENat.ne_top_iff_exists.mp ha2
  induction e using ENat.recTopCoe with
  | top => simp
  | coe m =>
    have : 1 ≤ m := by exact_mod_cast he
    exact_mod_cast (by omega : n < n + m)

/-- A geometrically regular algebra over a field is a regular ring. -/
lemma Algebra.IsGeometricallyRegular.isRegularRing (k R : Type u) [Field k] [CommRing R]
    [Algebra k R] [Algebra.IsGeometricallyRegular k R] : IsRegularRing R :=
  IsRegularRing.of_ringEquiv (Algebra.TensorProduct.lid k R).toRingEquiv

/-- A noetherian normal local domain of dimension `≤ 1` is regular: it is a field or a discrete
valuation ring (Serre's criterion, Stacks 031S). -/
lemma IsRegularLocalRing.of_isIntegrallyClosed_of_ringKrullDim_le_one (A : Type u) [CommRing A]
    [IsLocalRing A] [IsNoetherianRing A] [IsDomain A] [IsIntegrallyClosed A]
    (h : ringKrullDim A ≤ 1) : IsRegularLocalRing A := by
  have hS := (isDomain_and_isIntegrallyClosed_atPrime_iff_isRegularLocalRing_and_min_two_le_depth
    (R := A)).mp fun p _ ↦ ⟨inferInstance,
      isIntegrallyClosed_of_isLocalization _ _ p.primeCompl_le_nonZeroDivisors⟩
  have hm : (maximalIdeal A).height ≤ 1 := by
    have := (IsLocalRing.maximalIdeal_height_eq_ringKrullDim (R := A)).le.trans h
    exact_mod_cast this
  have := hS.1 (maximalIdeal A) hm
  let e : A ≃ₐ[A] Localization.AtPrime (maximalIdeal A) :=
    IsLocalization.atUnits A (maximalIdeal A).primeCompl (fun x ↦ by simpa using! fun a ↦ a)
  exact IsRegularLocalRing.of_ringEquiv e.toRingEquiv.symm

variable (A B : Type u) [CommRing A] [CommRing B] [IsLocalRing A] [Algebra A B]

/-- The closed fibre `B / 𝔪_A B` of an `A`-algebra is `κ(A) ⊗_A B`. -/
noncomputable def ClosedFibre.ringEquivTensorProduct :
    ClosedFibre A B ≃+* ResidueField A ⊗[A] B :=
  (Algebra.TensorProduct.quotIdealMapEquivTensorQuot B (maximalIdeal A)).toRingEquiv.trans
    (Algebra.TensorProduct.comm A B (A ⧸ maximalIdeal A)).toRingEquiv

variable {A B} [IsLocalRing B] [IsNoetherianRing A] [IsNoetherianRing B]
  [IsLocalHom (algebraMap A B)]

/-- The local dimension formula `dim B = dim A + dim (κ(A) ⊗_A B)` for a flat local homomorphism
of noetherian local rings (Stacks 00ON). -/
lemma ringKrullDim_eq_add_ringKrullDim_residueField_tensorProduct [Module.Flat A B] :
    ringKrullDim B = ringKrullDim A + ringKrullDim (ResidueField A ⊗[A] B) := by
  rw [ringKrullDim_eq_add_ringKrullDim_closedFibre A B inferInstance,
    ringKrullDim_eq_of_ringEquiv (ClosedFibre.ringEquivTensorProduct A B)]

/-- Stacks 07NQ, `(1) ⇒ (3)`, for an algebra rather than a ring map: a flat local homomorphism of
noetherian local rings with geometrically regular closed fibre is formally smooth for the
`𝔪_B`-adic topology. -/
lemma formallySmoothNAdic_algebraMap_of_flat_of_isGeometricallyRegular [Module.Flat A B]
    [Algebra.IsGeometricallyRegular (ResidueField A) (ResidueField A ⊗[A] B)] :
    (algebraMap A B).FormallySmoothNAdic.{u} (maximalIdeal B) := by
  have e : (algebraMap A B).toAlgebra = ‹Algebra A B› := Algebra.algebra_ext _ _ fun _ ↦ rfl
  have hl : letI : Algebra A B := (algebraMap A B).toAlgebra
      Module.Flat A B ∧
        Algebra.IsGeometricallyRegular (ResidueField A) (ResidueField A ⊗[A] B) := by
    have key : ∀ I J : Algebra A B, I = J →
        (letI := J; Module.Flat A B ∧
          Algebra.IsGeometricallyRegular (ResidueField A) (ResidueField A ⊗[A] B)) →
        letI := I
        Module.Flat A B ∧
          Algebra.IsGeometricallyRegular (ResidueField A) (ResidueField A ⊗[A] B) := by
      rintro I J rfl h
      exact h
    exact key _ _ e ⟨inferInstance, inferInstance⟩
  exact ((flat_geometricallyRegular_specialFiber_formallySmooth_tfae (algebraMap A B)).out
    1 3).mp hl

end RingTheory

namespace AlgebraicGeometry

section Local

variable {A B : Type u} [CommRing A] [CommRing B] [IsLocalRing A] [IsLocalRing B]
  [IsNoetherianRing A] [IsNoetherianRing B] [Algebra A B] [IsLocalHom (algebraMap A B)]

/-- Purity for a flat local homomorphism `A → B` of noetherian local rings with regular closed
fibre over a regular `A`, when `dim B ≥ 2`: `B` is regular (Stacks 031E) and purity is the
Zariski–Nagata theorem (Stacks 0BMA). -/
theorem hasPurity_of_flat_of_isRegularLocalRing [Module.Flat A B] (hA : IsRegularLocalRing A)
    (hfib : IsRegularRing (ResidueField A ⊗[A] B)) (hdim : 2 ≤ ringKrullDim B) :
    HasPurity B := by
  have : IsRegularRing (ClosedFibre A B) :=
    IsRegularRing.of_ringEquiv (ClosedFibre.ringEquivTensorProduct A B).symm
  have : IsRegularLocalRing (ClosedFibre A B) :=
    IsRegularLocalRing.of_isRegularRing_of_isLocalRing _
  have : IsRegularLocalRing B :=
    isRegularLocalRing_of_flat_of_closedFibre A B hA inferInstance inferInstance
  exact hasPurity_of_isRegularLocalRing B hdim

/-- Purity for a flat local homomorphism `A → B` of noetherian local rings with geometrically
regular closed fibre of dimension `≥ 1`, when `depth A ≥ 2` (Stacks 0EYC, with 07NQ and 00ON). -/
theorem hasPurity_of_flat_of_isGeometricallyRegular_of_two_le_depth [Module.Flat A B]
    [Algebra.IsGeometricallyRegular (ResidueField A) (ResidueField A ⊗[A] B)]
    (hdepth : 2 ≤ Module.depth A (maximalIdeal A) A)
    (hdim : 1 ≤ ringKrullDim (ResidueField A ⊗[A] B)) : HasPurity B := by
  refine Stacks.FundamentalGroup.hasPurity_of_formallySmoothNAdic A B hdepth
    (formallySmoothNAdic_algebraMap_of_flat_of_isGeometricallyRegular (A := A) (B := B)) ?_
  rw [ringKrullDim_eq_add_ringKrullDim_residueField_tensorProduct (A := A) (B := B)]
  exact WithBot.lt_add_of_one_le_of_ne_top ringKrullDim_ne_top ringKrullDim_ne_bot hdim

/-- SGA 2 XIV 1.20 at a point, finite étale form, over a normal base: let `A → B` be a flat local
homomorphism of noetherian local rings with `A` a normal domain and geometrically regular closed
fibre `κ(A) ⊗_A B`. If the closed fibre has dimension `≥ 1`, and `≥ 2` when `dim A = 0`, purity
holds for `B`. If `dim A ≤ 1`, `A` is a field or a discrete valuation ring and `B` is regular of
dimension `≥ 2` (Stacks 031E, 0BMA); otherwise `depth A ≥ 2` and this is Stacks 0EYC. -/
theorem hasPurity_of_flat_of_isGeometricallyRegular_of_isIntegrallyClosed [IsDomain A]
    [IsIntegrallyClosed A] [Module.Flat A B]
    [Algebra.IsGeometricallyRegular (ResidueField A) (ResidueField A ⊗[A] B)]
    (h₀ : ringKrullDim A = 0 → 2 ≤ ringKrullDim (ResidueField A ⊗[A] B))
    (h₁ : 1 ≤ ringKrullDim (ResidueField A ⊗[A] B)) : HasPurity B := by
  by_cases hA : ringKrullDim A ≤ 1
  · have : IsRegularLocalRing A :=
      IsRegularLocalRing.of_isIntegrallyClosed_of_ringKrullDim_le_one A hA
    refine hasPurity_of_flat_of_isRegularLocalRing (A := A) this
      (Algebra.IsGeometricallyRegular.isRegularRing (ResidueField A) (ResidueField A ⊗[A] B)) ?_
    rw [ringKrullDim_eq_add_ringKrullDim_residueField_tensorProduct (A := A) (B := B)]
    rcases eq_or_ne (ringKrullDim A) 0 with h0 | h0
    · rw [h0, zero_add]
      exact h₀ h0
    · have h1 : ringKrullDim A = 1 := by
        refine le_antisymm hA ?_
        simpa using (ENat.WithBot.add_one_le_iff (n := 0)).mpr
          (lt_of_le_of_ne ringKrullDim_nonneg_of_nontrivial (Ne.symm h0))
      rw [h1]
      calc (2 : WithBot ℕ∞) = 1 + 1 := rfl
        _ ≤ 1 + ringKrullDim (ResidueField A ⊗[A] B) := add_le_add_right h₁ 1
  · refine hasPurity_of_flat_of_isGeometricallyRegular_of_two_le_depth (A := A) (B := B)
      (Stacks.NormalDepth.two_le_depth_of_isIntegrallyClosed A ?_) h₁
    rw [show (2 : WithBot ℕ∞) = 1 + 1 from rfl]
    simpa using (ENat.WithBot.add_one_le_iff (n := 1)).mpr (not_le.mp hA)

/-- SGA 2 XIV 1.20 at a prime `P` of an algebra `R` over a noetherian normal domain `O`, finite
étale form: put `p = P ∩ O`. If `O_p → R_P` is flat with geometrically regular closed fibre of
dimension `≥ 1`, and `ht P ≥ 2`, then purity holds for `R_P` (when `p = 0` the closed fibre is
`R_P` itself, of dimension `ht P ≥ 2`). -/
theorem hasPurity_atPrime_of_flat_of_isGeometricallyRegular {O R : Type u} [CommRing O]
    [IsNoetherianRing O] [IsDomain O] [IsIntegrallyClosed O] [CommRing R] [IsNoetherianRing R]
    [Algebra O R] (P : Ideal R) [P.IsPrime] (hP : 2 ≤ P.height)
    (hflat : letI := Localization.AtPrime.algebraOfLiesOver (P.under O) P
      Module.Flat (Localization.AtPrime (P.under O)) (Localization.AtPrime P))
    (hreg : letI := Localization.AtPrime.algebraOfLiesOver (P.under O) P
      Algebra.IsGeometricallyRegular (ResidueField (Localization.AtPrime (P.under O)))
        (ResidueField (Localization.AtPrime (P.under O)) ⊗[Localization.AtPrime (P.under O)]
          Localization.AtPrime P))
    (h₁ : letI := Localization.AtPrime.algebraOfLiesOver (P.under O) P
      1 ≤ ringKrullDim (ResidueField (Localization.AtPrime (P.under O)) ⊗[Localization.AtPrime
        (P.under O)] Localization.AtPrime P)) :
    HasPurity (Localization.AtPrime P) := by
  let _ := Localization.AtPrime.algebraOfLiesOver (P.under O) P
  have : IsLocalHom (algebraMap (Localization.AtPrime (P.under O)) (Localization.AtPrime P)) :=
    inferInstanceAs (IsLocalHom (Localization.localRingHom (P.under O) P (algebraMap O R)
      Ideal.LiesOver.over))
  have : IsIntegrallyClosed (Localization.AtPrime (P.under O)) :=
    isIntegrallyClosed_of_isLocalization _ _ (P.under O).primeCompl_le_nonZeroDivisors
  refine hasPurity_of_flat_of_isGeometricallyRegular_of_isIntegrallyClosed
    (A := Localization.AtPrime (P.under O)) (B := Localization.AtPrime P) (fun h0 ↦ ?_) h₁
  have h := ringKrullDim_eq_add_ringKrullDim_residueField_tensorProduct
    (A := Localization.AtPrime (P.under O)) (B := Localization.AtPrime P)
  rw [h0, zero_add, IsLocalization.AtPrime.ringKrullDim_eq_height P] at h
  rw [← h]
  exact (WithBot.coe_le_coe.mpr hP : ((2 : ℕ∞) : WithBot ℕ∞) ≤ _)

end Local

section Global

/-- SGA 2 XIV 1.20 in the form used by SGA 1 XIII.5.5, for a normal base: let `f : X ⟶ S` be a
morphism from a noetherian scheme to a locally noetherian scheme and `U ⊆ X` an open with
complement `Z`. Assume that at every point `x ∈ Z`, with `s = f x`, the local ring `𝒪_{S,s}` is a
normal domain, `𝒪_{S,s} → 𝒪_{X,x}` is flat with geometrically regular closed fibre
`κ(s) ⊗ 𝒪_{X,x} = 𝒪_{X_s,x}`, and `dim 𝒪_{X_s,x} ≥ 1`, and `≥ 2` when `s` is a maximal point
of `S` (`dim 𝒪_{S,s} = 0`); that is, `codim(Z_s, X_s) ≥ 2` over the maximal points of `S` and
`≥ 1` elsewhere. Then every finite étale cover of `U` extends to a finite étale cover of `X`.

SGA states 1.20 for `f` regular (flat with geometrically regular fibres) and concludes that
`prof hop_Z(X) ≥ 3`; SGA 1 XIII.5.5 uses only the consequence stated here (extension of étale
coverings, through SGA 2 XIV 1.4), under conditions a) and b) of 1.20. Here regularity of `f` is
asked only at the points of `Z`; `S` is assumed normal at their images, which gives
`prof_s(S) ≥ 1` at the non-maximal points `s` of b) (SGA allows any `S` with that depth
condition); clause c) of 1.20 and the uniqueness of the extension (XIV 1.19) are not treated. The
proof is Stacks 0EY7, with purity of `𝒪_{X,x}` from
`hasPurity_of_flat_of_isGeometricallyRegular_of_isIntegrallyClosed`. -/
theorem essSurj_finiteEtaleBaseChange_of_flat_of_isGeometricallyRegular {X S : Scheme.{u}}
    (f : X ⟶ S) [IsNoetherian X] [IsLocallyNoetherian S] (U : X.Opens)
    (hS : ∀ x ∉ U, IsDomain (S.presheaf.stalk (f x)) ∧
      IsIntegrallyClosed (S.presheaf.stalk (f x)))
    (hf : ∀ x ∉ U, letI := (f.stalkMap x).hom.toAlgebra
      Module.Flat (S.presheaf.stalk (f x)) (X.presheaf.stalk x) ∧
        Algebra.IsGeometricallyRegular (ResidueField (S.presheaf.stalk (f x)))
          (ResidueField (S.presheaf.stalk (f x)) ⊗[S.presheaf.stalk (f x)] X.presheaf.stalk x))
    (h₀ : ∀ x ∉ U, letI := (f.stalkMap x).hom.toAlgebra
      ringKrullDim (S.presheaf.stalk (f x)) = 0 → 2 ≤ ringKrullDim
        (ResidueField (S.presheaf.stalk (f x)) ⊗[S.presheaf.stalk (f x)] X.presheaf.stalk x))
    (h₁ : ∀ x ∉ U, letI := (f.stalkMap x).hom.toAlgebra
      1 ≤ ringKrullDim
        (ResidueField (S.presheaf.stalk (f x)) ⊗[S.presheaf.stalk (f x)] X.presheaf.stalk x)) :
    (finiteEtaleBaseChange U.ι).EssSurj := by
  refine essSurj_finiteEtaleBaseChange_of_hasPurity U.ι fun x hx ↦ ?_
  rw [Scheme.Opens.opensRange_ι] at hx
  let _ : Algebra (S.presheaf.stalk (f x)) (X.presheaf.stalk x) := (f.stalkMap x).hom.toAlgebra
  have : IsLocalHom (algebraMap (S.presheaf.stalk (f x)) (X.presheaf.stalk x)) :=
    inferInstanceAs (IsLocalHom (f.stalkMap x).hom)
  obtain ⟨_, _⟩ := hS x hx
  obtain ⟨_, _⟩ := hf x hx
  exact hasPurity_of_flat_of_isGeometricallyRegular_of_isIntegrallyClosed
    (A := S.presheaf.stalk (f x)) (h₀ x hx) (h₁ x hx)

end Global

end AlgebraicGeometry

section RingForm

open AlgebraicGeometry

/-- Purity in ring form (Stacks 0BM9, 0BLK): let `A` be a noetherian normal local ring of
dimension `≥ 2` for which purity holds (`HasPurity A`). A finite `A`-algebra `B` which is a
normal ring, torsion-free over `A`, and étale over `A` at every prime not lying over the maximal
ideal, is étale over `A`. (Its spectrum restricted to the punctured spectrum `U` is a finite
étale cover of `U`, which extends by purity; by 0BM9 `B` is the ring of sections of that cover,
which is finite étale by 0BLK.) -/
theorem Algebra.etale_of_hasPurity_of_isNormalRing (A B : Type u) [CommRing A] [IsLocalRing A]
    [IsNoetherianRing A] [CommRing B] [Algebra A B] (hA : IsNormalRing A)
    (hdim : 2 ≤ ringKrullDim A) (hpur : HasPurity A) [Module.Finite A B] (hB : IsNormalRing B)
    [Module.IsTorsionFree A B]
    (h : ∀ (q : Ideal B) [q.IsPrime], q.comap (algebraMap A B) ≠ maximalIdeal A →
      Algebra.IsEtaleAt A q) :
    Algebra.Etale A B := by
  let U := Stacks.puncturedSpectrum A
  have het₀ := etale_specMap_restrict_puncturedSpectrum_of_isEtaleAt (A := A) (B := B)
    fun q hq hne ↦ h q hne
  have het : AlgebraicGeometry.Etale (pullback.snd
      (Scheme.Spec.map (CommRingCat.ofHom (algebraMap A B)).op)
      (Stacks.puncturedSpectrum A).ι) := by
    rw [← pullbackRestrictIsoRestrict_hom_morphismRestrict]
    have : AlgebraicGeometry.Etale (Scheme.Spec.map (CommRingCat.ofHom (algebraMap A B)).op ∣_
      Stacks.puncturedSpectrum A) := het₀
    infer_instance
  let B' : NormalPurity.NormalFiniteEtaleAwayAlgebra A :=
    ⟨CommAlgCat.of A B, ⟨inferInstance, hB, inferInstance, het⟩⟩
  obtain ⟨F, hF, ⟨e⟩⟩ :=
    NormalPurity.globalSections_isEquivalence_normalFiniteEtaleAwayAlgebra A hA hdim
  -- the finite étale cover `V` of `U` with sections `B`, and its extension `E`
  let V := (F.objPreimage B').unop
  have : IsFinite V.hom := V.prop.1
  have : AlgebraicGeometry.Etale V.hom := V.prop.2
  obtain ⟨E, ⟨i⟩⟩ := hpur.mem_essImage V
  have : IsFinite E.hom := E.prop.1
  have : AlgebraicGeometry.Etale E.hom := E.prop.2
  have hi : i.hom.left ≫ i.inv.left = 𝟙 _ := by
    rw [← MorphismProperty.Comma.comp_left, i.hom_inv_id]; rfl
  have hi' : i.inv.left ≫ i.hom.left = 𝟙 _ := by
    rw [← MorphismProperty.Comma.comp_left, i.inv_hom_id]; rfl
  let e₁ : pullback E.hom U.ι ≅ V.left := ⟨i.hom.left, i.inv.left, hi, hi'⟩
  have hpb : IsPullback V.hom (i.inv.left ≫ pullback.fst E.hom U.ι) U.ι E.hom := by
    refine (IsPullback.of_hasPullback E.hom U.ι).flip.of_iso e₁ (Iso.refl _) (Iso.refl _)
      (Iso.refl _) ?_ ?_ (by simp) (by simp)
    · rw [Iso.refl_hom, Category.comp_id]
      exact (MorphismProperty.Over.w i.hom).symm
    · rw [Iso.refl_hom, Category.comp_id]
      exact ((reassoc_of% hi) (pullback.fst E.hom U.ι)).symm
  obtain ⟨-, hEt⟩ := (NormalPurity.exists_finiteEtale_extension_iff_globalSections_finiteEtale
    A hA hdim V.left V.hom).mp ⟨E.left, E.hom, _, inferInstance, inferInstance, hpb⟩
  -- `B ≅ Γ(V)`
  let φ : CommAlgCat.of A B ≅ (NormalPurity.globalSections A).obj (Opposite.op V) :=
    ((ObjectProperty.ι _).mapIso (F.objObjPreimageIso B')).symm ≪≫ e.app _
  let := NormalPurity.globalSectionsAlgebra A V
  let ψ : B ≃ₐ[A] Γ(V.left, ⊤) := CommAlgCat.algEquivOfIso φ
  exact Algebra.Etale.of_equiv ψ.symm

/-- Purity at a prime, ring form: let `B` be a finite `A`-algebra which is a normal domain
containing the noetherian normal domain `A`, and `p` a prime of `A` with `dim A_p ≥ 2` at which
purity holds. If `B` is étale over `A` above the primes strictly contained in `p`, it is étale
above `p`. (The same argument as for a regular `A_p`, with
`Algebra.etale_of_hasPurity_of_isNormalRing` in place of Zariski–Nagata.) -/
theorem Algebra.isEtaleAt_of_hasPurity {A B : Type u} [CommRing A] [IsNoetherianRing A]
    [IsDomain A] [IsIntegrallyClosed A] [CommRing B] [Algebra A B] [Module.Finite A B]
    [IsDomain B] [IsIntegrallyClosed B] (hinj : Function.Injective (algebraMap A B))
    (p : Ideal A) [p.IsPrime] (hpur : HasPurity (Localization.AtPrime p))
    (hdim : 2 ≤ ringKrullDim (Localization.AtPrime p))
    (hU : ∀ (q : Ideal B) [q.IsPrime], q.comap (algebraMap A B) ≤ p →
      q.comap (algebraMap A B) ≠ p → Algebra.IsEtaleAt A q)
    (q : Ideal B) [q.IsPrime] (hq : q.comap (algebraMap A B) = p) : Algebra.IsEtaleAt A q := by
  let M := p.primeCompl
  let Ap := Localization.AtPrime p
  let Bp := Localization (Algebra.algebraMapSubmonoid B M)
  have hM : Algebra.algebraMapSubmonoid B M ≤ nonZeroDivisors B := by
    rintro _ ⟨a, ha, rfl⟩
    refine mem_nonZeroDivisors_of_ne_zero fun h0 ↦ ha ?_
    rw [(map_eq_zero_iff _ hinj).mp h0]
    exact zero_mem _
  have : IsDomain Bp := IsLocalization.isDomain_localization hM
  have : IsIntegrallyClosed Bp := isIntegrallyClosed_of_isLocalization (S := Bp) _ hM
  have : IsIntegrallyClosed Ap :=
    isIntegrallyClosed_of_isLocalization _ _ p.primeCompl_le_nonZeroDivisors
  have hinjp : Function.Injective (algebraMap Ap Bp) :=
    localizationAlgebra_injective (M := M) (Rₘ := Ap) (Sₘ := Bp) hinj
  have : Module.IsTorsionFree Ap Bp := Module.isTorsionFree_iff_algebraMap_injective.mpr hinjp
  have hEt : Algebra.Etale Ap Bp := by
    refine Algebra.etale_of_hasPurity_of_isNormalRing Ap Bp (IsNormalRing.of_isIntegrallyClosed Ap)
      hdim hpur (IsNormalRing.of_isIntegrallyClosed Bp) fun Q _ hQ ↦ ?_
    let q' := Q.comap (algebraMap B Bp)
    let P := Q.comap (algebraMap Ap Bp)
    have hq' : q'.comap (algebraMap A B) = P.comap (algebraMap A Ap) := by
      simp only [q', P, Ideal.comap_comap, ← IsScalarTower.algebraMap_eq]
    have hPle : P.comap (algebraMap A Ap) ≤ p := by
      exact (Ideal.comap_mono (le_maximalIdeal (Ideal.IsPrime.ne_top inferInstance))).trans
        (IsLocalization.AtPrime.under_maximalIdeal Ap p).le
    have hPne : P.comap (algebraMap A Ap) ≠ p := by
      intro h
      apply hQ
      change P = _
      have h' : Ideal.map (algebraMap A Ap) (Ideal.comap (algebraMap A Ap) P) = P :=
        IsLocalization.map_under M Ap P
      rw [h] at h'
      rw [← h']
      exact IsLocalization.AtPrime.map_eq_maximalIdeal p Ap
    have := hU q' (hq' ▸ hPle) (hq' ▸ hPne)
    have e := IsLocalization.localizationLocalizationAtPrimeIsoLocalization
      (Algebra.algebraMapSubmonoid B M) Q
    have : Algebra.FormallyEtale A (Localization.AtPrime Q) :=
      Algebra.FormallyEtale.of_equiv (e.restrictScalars A)
    have : Algebra.FormallyUnramified A Ap :=
      Algebra.FormallyUnramified.of_isLocalization M
    exact Algebra.FormallyEtale.of_restrictScalars (R := A)
  -- conclusion at `q`
  have hdisj : Disjoint (Algebra.algebraMapSubmonoid B M : Set B) q := by
    rw [Set.disjoint_left]
    rintro _ ⟨s, hs, rfl⟩ hsq
    apply hs
    rw [← hq]
    exact hsq
  let Q := q.map (algebraMap B Bp)
  have : Q.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint _ Bp q ‹_› hdisj
  have hQq : Q.comap (algebraMap B Bp) = q :=
    IsLocalization.under_map_of_isPrime_disjoint _ Bp ‹_› hdisj
  have : Algebra.FormallyEtale A Ap := Algebra.FormallyEtale.of_isLocalization M
  have : Algebra.FormallyEtale A (Localization.AtPrime Q) :=
    Algebra.FormallyEtale.comp A Ap _
  have hL : IsLocalization.AtPrime (Localization.AtPrime Q) (Q.comap (algebraMap B Bp)) :=
    inferInstance
  have : IsLocalization.AtPrime (Localization.AtPrime Q) q := by
    convert hL using 2; exact hQq.symm
  let e' : Localization.AtPrime q ≃ₐ[B] Localization.AtPrime Q :=
    IsLocalization.algEquiv q.primeCompl _ _
  exact Algebra.FormallyEtale.of_equiv (e'.restrictScalars A).symm

/-- Purity of the branch locus with purity as input (the induction of Stacks 0BMB): let `B` be a
finite `A`-algebra which is a normal domain containing the noetherian normal domain `A`. If `B`
is étale over `A` at the primes lying over primes of height `≤ 1`, and purity holds for `A_p` at
every prime `p` of height `≥ 2` under a prime of `B` at which `B` is not known to be étale, then
`B` is étale over `A`. -/
theorem Algebra.etale_of_forall_height_le_one_of_hasPurity {A B : Type u} [CommRing A]
    [IsNoetherianRing A] [IsDomain A] [IsIntegrallyClosed A] [CommRing B] [Algebra A B]
    [Module.Finite A B] [IsDomain B] [IsIntegrallyClosed B]
    (hinj : Function.Injective (algebraMap A B))
    (h : ∀ (q : Ideal B) [q.IsPrime], (q.comap (algebraMap A B)).height ≤ 1 →
      Algebra.IsEtaleAt A q)
    (hpur : ∀ (q : Ideal B) [q.IsPrime], 2 ≤ (q.comap (algebraMap A B)).height →
      ¬ Algebra.IsEtaleAt A q → HasPurity (Localization.AtPrime (q.comap (algebraMap A B)))) :
    Algebra.Etale A B := by
  have : Algebra.FinitePresentation A B := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  have key : ∀ n : ℕ, ∀ (q : Ideal B) [q.IsPrime],
      (q.comap (algebraMap A B)).height = n → Algebra.IsEtaleAt A q := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro q _ hqn
      by_cases hn : n ≤ 1
      · exact h q (by rw [hqn]; exact_mod_cast hn)
      by_contra hq
      have h2 : (2 : ℕ∞) ≤ (q.comap (algebraMap A B)).height := by
        rw [hqn]; exact_mod_cast (by omega : 2 ≤ n)
      have hdim : 2 ≤ ringKrullDim (Localization.AtPrime (q.comap (algebraMap A B))) := by
        rw [IsLocalization.AtPrime.ringKrullDim_eq_height (q.comap (algebraMap A B))
          (Localization.AtPrime (q.comap (algebraMap A B)))]
        exact (WithBot.coe_le_coe.mpr h2 : ((2 : ℕ∞) : WithBot ℕ∞) ≤ _)
      refine hq (Algebra.isEtaleAt_of_hasPurity hinj _ (hpur q h2 hq) hdim
        (fun q' _ hle hne ↦ ?_) q rfl)
      have hlt := Ideal.height_strict_mono_of_isPrime_of_isPrime (lt_of_le_of_ne hle hne)
      obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp
        (Ideal.height_ne_top_of_isPrime (I := q'.comap (algebraMap A B)))
      rw [← hm, hqn] at hlt
      exact ih m (by exact_mod_cast hlt) q' hm.symm
  refine Algebra.etaleLocus_eq_univ_iff_etale.mp (Set.eq_univ_of_forall fun q ↦ ?_)
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp
    (Ideal.height_ne_top_of_isPrime (I := q.asIdeal.comap (algebraMap A B)))
  exact key n q.asIdeal hn.symm

end RingForm
