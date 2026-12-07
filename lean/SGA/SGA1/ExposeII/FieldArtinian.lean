/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeII.DifferentiallySmooth
import SGA.SGA1.ExposeII.Field

/-!
# SGA 1, II.5.6, for a local Artin ring

`Field` proves II.5.6 for a finitely generated field extension `K` of `k`. SGA states it for a local Artin
ring `K` that is a localization of a `k`-algebra of finite type. This file proves that form. It includes the
fact that each of the conditions implies that `K` is a field.

* `isSeparable_tfae_of_isArtinianRing`: II.5.6, (i) ⇔ (ii) ⇔ (ii bis) ⇔ (iv).
* `isSeparable_iff_exists_bijective_powerSeriesMap`: II.5.6, (i) ⇔ (iii).

SGA's `n` is the transcendence degree of the residue field of `K` over `k`. ("Over `K`" in the text is a
misprint.)
-/

universe u

open Algebra KaehlerDifferential IsLocalRing Function
open scoped TensorProduct

namespace SGA.SGA1.ExposeII

variable {k : Type u} [Field k]

section Artinian

variable {K : Type u} [CommRing K] [IsLocalRing K] [IsArtinianRing K] [Algebra k K]

variable (K) in
private lemma isNilpotent_maximalIdeal : IsNilpotent (maximalIdeal K) := by
  rw [← jacobson_eq_maximalIdeal ⊥ bot_ne_top]
  exact IsArtinianRing.isNilpotent_jacobson_bot

private lemma maximalIdeal_eq_bot_of_isReduced [IsReduced K] : maximalIdeal K = ⊥ := by
  obtain ⟨n, hn⟩ := isNilpotent_maximalIdeal K
  rw [eq_bot_iff]
  intro x hx
  have h : x ^ n = 0 := by
    have := Ideal.pow_mem_pow hx n
    rwa [hn] at this
  exact eq_zero_of_pow_eq_zero h

/-- If the residue field of `K` is smooth over `k`, and `Ω¹_{K/k}` has not more generators than the rank of
`Ω¹` of the residue field, then `K` is a field. -/
private lemma maximalIdeal_eq_bot_of_span_eq_top [FormallySmooth k (ResidueField K)] {n : ℕ}
    (hn : Module.finrank (ResidueField K) Ω[ResidueField K⁄k] = n)
    [Module.Finite (ResidueField K) Ω[ResidueField K⁄k]] (ω : Fin n → Ω[K⁄k])
    (hω : Submodule.span K (Set.range ω) = ⊤) : maximalIdeal K = ⊥ := by
  have hker : RingHom.ker (algebraMap K (ResidueField K)) = maximalIdeal K := by
    rw [ResidueField.algebraMap_eq, ker_residue]
  -- the conormal map is injective
  let f : K →ₐ[k] ResidueField K := IsScalarTower.toAlgHom k K (ResidueField K)
  have hf : Surjective f := residue_surjective
  have hnil : IsNilpotent (RingHom.ker (f : K →+* ResidueField K)) := by
    have : RingHom.ker (f : K →+* ResidueField K) = maximalIdeal K := hker
    rw [this]
    exact isNilpotent_maximalIdeal K
  let s : ResidueField K →ₐ[k] K := FormallySmooth.liftOfSurjective (AlgHom.id k _) f hf hnil
  have hs : f.comp s = AlgHom.id k _ :=
    AlgHom.ext fun x ↦ FormallySmooth.liftOfSurjective_apply (AlgHom.id k _) f hf hnil x
  let l := (retractionKerCotangentToTensorEquivSection (R := k) (P := K) (S := ResidueField K) hf).symm
    ⟨(Ideal.Quotient.mkₐ k _).comp s, AlgHom.ext fun x ↦ DFunLike.congr_fun hs x⟩
  have hinj : Injective (kerCotangentToTensor k K (ResidueField K)) :=
    LeftInverse.injective (g := l.1) fun x ↦ LinearMap.congr_fun l.2 x
  -- `κ ⊗ Ω¹_K → Ω¹_κ` is injective, by dimensions
  have hspan : Submodule.span (ResidueField K)
      (Set.range fun i ↦ (1 : ResidueField K) ⊗ₜ[K] ω i) = ⊤ := by
    have := Submodule.baseChange_span (R := K) (A := ResidueField K) (Set.range ω)
    rw [hω, Submodule.baseChange_top, ← Set.range_comp] at this
    exact this.symm
  have hfin : Module.Finite (ResidueField K) (ResidueField K ⊗[K] Ω[K⁄k]) :=
    ⟨⟨(Set.finite_range fun i ↦ (1 : ResidueField K) ⊗ₜ[K] ω i).toFinset, by
      rw [Set.Finite.coe_toFinset, hspan]⟩⟩
  have hsurj : Surjective (mapBaseChange k K (ResidueField K)) :=
    KaehlerDifferential.mapBaseChange_surjective k K (ResidueField K) residue_surjective
  have hle : Module.finrank (ResidueField K) (ResidueField K ⊗[K] Ω[K⁄k]) ≤ n := by
    have := finrank_range_le_card (R := ResidueField K) fun i ↦ (1 : ResidueField K) ⊗ₜ[K] ω i
    rw [Set.finrank, hspan, finrank_top, Fintype.card_fin] at this
    exact this
  have heq : Module.finrank (ResidueField K) (ResidueField K ⊗[K] Ω[K⁄k]) =
      Module.finrank (ResidueField K) Ω[ResidueField K⁄k] :=
    le_antisymm (hle.trans hn.ge) (LinearMap.finrank_le_finrank_of_surjective hsurj)
  have hinj' : Injective (mapBaseChange k K (ResidueField K)) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank heq).mpr hsurj
  -- so `𝔪/𝔪² = 0`
  have hsub : Subsingleton (RingHom.ker (algebraMap K (ResidueField K))).Cotangent := by
    refine subsingleton_of_forall_eq 0 fun x ↦ hinj ?_
    apply hinj'
    rw [(KaehlerDifferential.exact_kerCotangentToTensor_mapBaseChange k K (ResidueField K)
      residue_surjective).apply_apply_eq_zero, map_zero, map_zero]
  rw [hker] at hsub
  have hidem : IsIdempotentElem (maximalIdeal K) := (Ideal.cotangent_subsingleton_iff _).mp hsub
  obtain ⟨m, hm⟩ := isNilpotent_maximalIdeal K
  rcases m with _ | m
  · rw [pow_zero, Submodule.zero_eq_bot] at hm
    exact absurd hm.symm (by rw [Ideal.one_eq_top]; exact bot_ne_top)
  · rw [hidem.pow_succ_eq] at hm
    exact hm

/-- If `K` is a field, it is its own residue field. -/
private noncomputable def equivResidueField (h : maximalIdeal K = ⊥) : K ≃ₐ[k] ResidueField K :=
  AlgEquiv.ofBijective (IsScalarTower.toAlgHom k K (ResidueField K))
    ⟨(RingHom.injective_iff_ker_eq_bot (algebraMap K (ResidueField K))).mpr (by
      rw [ResidueField.algebraMap_eq, ker_residue, h]), residue_surjective⟩

private lemma nonempty_basis_of_field {L : Type u} [Field L] [Algebra k L] [EssFiniteType k L]
    [IsGeometricallyReduced k L] {n : ℕ} (hn : trdeg k L = n) : Nonempty (Module.Basis (Fin n) L Ω[L⁄k]) := by
  have h := ((isSeparablyGenerated_tfae (k := k) L).out 4 2).mp ‹_›
  rw [hn] at h
  have hfin : Module.finrank L Ω[L⁄k] = n := Module.finrank_eq_of_rank_eq h
  exact ⟨Module.finBasisOfFinrankEq L _ hfin⟩

omit [IsArtinianRing K] in
variable (k K) in
/-- A local ring essentially of finite type over `k` is the local ring of an algebra of finite type at a
prime. -/
lemma exists_localization_equiv [EssFiniteType k K] :
    ∃ (S : Type u) (_ : CommRing S) (_ : Algebra k S) (Q : Ideal S) (_ : Q.IsPrime)
      (_ : FiniteType k S), Nonempty (K ≃ₐ[k] Localization.AtPrime Q) := by
  let S := EssFiniteType.subalgebra k K
  let Q : Ideal S := (maximalIdeal K).comap (algebraMap S K)
  have hQ : Q.primeCompl = EssFiniteType.submonoid k K := by
    ext s
    change ¬ (algebraMap S K s ∈ maximalIdeal K) ↔ IsUnit (algebraMap S K s)
    rw [mem_maximalIdeal, mem_nonunits_iff, not_not]
  have : IsLocalization Q.primeCompl K := by
    rw [hQ]
    infer_instance
  exact ⟨S, inferInstance, inferInstance, Q, inferInstance, inferInstance,
    ⟨(IsLocalization.algEquiv Q.primeCompl K (Localization.AtPrime Q)).restrictScalars k⟩⟩

variable (k K) in
/-- **II.5.6**: let `K` be a local Artin ring, essentially of finite type over a field `k` (a localization of an
algebra of finite type), and let `n` be the transcendence degree over `k` of its residue field `κ`. The
following are equivalent:

1. (i) `K` is a field (its maximal ideal is `0`, so `K = κ`), and it is separable algebraic over a purely
   transcendental extension `k(t₁,…,tₙ)`;
2. (ii) `Ω¹_{K/k}` is a free `K`-module of rank `n`;
3. (ii bis) `Ω¹_{K/k}` is generated by `n` elements;
4. (iv) `K` is separable over `k` (that is, geometrically reduced);
5. `K` is formally smooth over `k`.

Condition (iii) is `isSeparable_iff_exists_bijective_powerSeriesMap`. -/
theorem isSeparable_tfae_of_isArtinianRing [EssFiniteType k K] (n : ℕ)
    (hn : trdeg k (ResidueField K) = n) : List.TFAE [
      maximalIdeal K = ⊥ ∧ HasSeparatingTranscendenceBasis k (ResidueField K),
      Nonempty (Module.Basis (Fin n) K Ω[K⁄k]),
      ∃ ω : Fin n → Ω[K⁄k], Submodule.span K (Set.range ω) = ⊤,
      IsGeometricallyReduced k K,
      FormallySmooth k K] := by
  have hess : EssFiniteType k (ResidueField K) := .comp k K _
  have htfae := isSeparablyGenerated_tfae (k := k) (ResidueField K)
  tfae_have 1 → 4 := by
    rintro ⟨hK, h⟩
    have : IsGeometricallyReduced k (ResidueField K) := (htfae.out 1 4).mp h
    exact IsGeometricallyReduced.of_injective (equivResidueField hK).toAlgHom
      (equivResidueField hK).injective
  tfae_have 4 → 1 := by
    intro _
    have := isReduced_of_isGeometricallyReduced (k := k) (A := K)
    have hK := maximalIdeal_eq_bot_of_isReduced (K := K)
    have : IsGeometricallyReduced k (ResidueField K) :=
      IsGeometricallyReduced.of_injective (equivResidueField hK).symm.toAlgHom
        (equivResidueField hK).symm.injective
    exact ⟨hK, (htfae.out 4 1).mp this⟩
  tfae_have 1 → 2 := by
    rintro ⟨hK, h⟩
    have hgr : IsGeometricallyReduced k K := by
      have : IsGeometricallyReduced k (ResidueField K) := (htfae.out 1 4).mp h
      exact IsGeometricallyReduced.of_injective (equivResidueField hK).toAlgHom
        (equivResidueField hK).injective
    have hKf : IsField K := isField_iff_maximalIdeal_eq.mpr hK
    have hn' : trdeg k K = n := by
      rw [← hn]
      exact (equivResidueField hK).trdeg_eq
    exact @nonempty_basis_of_field k _ K hKf.toField _ _ hgr n hn'
  tfae_have 2 → 3 := fun ⟨b⟩ ↦ ⟨b, b.span_eq⟩
  tfae_have 3 → 1 := by
    rintro ⟨ω, hω⟩
    -- `Ω¹_κ` is generated by `n` elements
    have hsurj : Surjective (KaehlerDifferential.map k k K (ResidueField K)) :=
      map_surjective_of_surjective k k K (ResidueField K) residue_surjective
    have hspan : Submodule.span (ResidueField K)
        (Set.range fun i ↦ KaehlerDifferential.map k k K (ResidueField K) (ω i)) = ⊤ := by
      rw [_root_.eq_top_iff]
      rintro x -
      obtain ⟨y, rfl⟩ := hsurj x
      have hy : y ∈ Submodule.span K (Set.range ω) := hω ▸ Submodule.mem_top
      induction hy using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨i, rfl⟩ := hy
        exact Submodule.subset_span ⟨i, rfl⟩
      | zero => rw [map_zero]; exact Submodule.zero_mem _
      | add a b _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
      | smul c a _ ha =>
        rw [map_smul, ← algebraMap_smul (ResidueField K) c]
        exact Submodule.smul_mem _ _ ha
    have hrank : Module.rank (ResidueField K) Ω[ResidueField K⁄k] ≤ trdeg k (ResidueField K) := by
      rw [hn, ← rank_top, ← hspan]
      refine (rank_span_le _).trans ?_
      have h := Cardinal.mk_range_le_lift
        (f := fun i ↦ KaehlerDifferential.map k k K (ResidueField K) (ω i))
      rwa [Cardinal.mk_fin, Cardinal.lift_natCast, Cardinal.lift_le_nat_iff] at h
    have h := (htfae.out 3 1).mp hrank
    have : FormallySmooth k (ResidueField K) := (htfae.out 3 5).mp hrank
    have hrank' := (htfae.out 3 2).mp hrank
    rw [hn] at hrank'
    exact ⟨maximalIdeal_eq_bot_of_span_eq_top (Module.finrank_eq_of_rank_eq hrank') ω hω, h⟩
  tfae_have 1 → 5 := by
    rintro ⟨hK, h⟩
    have : FormallySmooth k (ResidueField K) := (htfae.out 1 5).mp h
    exact .of_equiv (equivResidueField hK).symm
  tfae_have 5 → 1 := by
    intro _
    obtain ⟨S, _, _, Q, hQ, hS, ⟨e⟩⟩ := exists_localization_equiv k K
    have : IsSmoothAt k Q := .of_equiv e
    have : IsRegularLocalRing (Localization.AtPrime Q) := isRegularLocalRing_of_isSmoothAt k Q
    have : IsDomain K := e.toMulEquiv.isDomain_iff.mpr inferInstance
    have hK := maximalIdeal_eq_bot_of_isReduced (K := K)
    have : FormallySmooth k (ResidueField K) := .of_equiv (equivResidueField hK)
    exact ⟨hK, (htfae.out 5 1).mp this⟩
  tfae_finish

end Artinian

section Completion

variable (k) {S : Type u} [CommRing S] [Algebra k S] (Q : Ideal S) [Q.IsPrime]

/-- The prime of `S ⊗_k S` of the diagonal point `Δ(x)`, where `x` is the point `Q` of `Spec S`. -/
abbrev diagonalPrime : Ideal (S ⊗[k] S) :=
  Q.comap (TensorProduct.lmul'' k : S ⊗[k] S →ₐ[S] S)

omit [Q.IsPrime] in
lemma comap_includeLeft_diagonalPrime : Q =
    (diagonalPrime k Q).comap (Algebra.TensorProduct.includeLeftRingHom : S →+* S ⊗[k] S) := by
  ext s
  have : (TensorProduct.lmul'' k : S ⊗[k] S →ₐ[S] S) (s ⊗ₜ 1) = s * 1 :=
    Algebra.TensorProduct.lmul'_apply_tmul (R := k) s 1
  rw [mul_one] at this
  change s ∈ Q ↔ (TensorProduct.lmul'' k : S ⊗[k] S →ₐ[S] S) (s ⊗ₜ 1) ∈ Q
  rw [this]

/-- `S_Q → (S ⊗_k S)_{Δ(x)}`, through the first factor. -/
noncomputable def toDiagonalLocalization :
    Localization.AtPrime Q →+* Localization.AtPrime (diagonalPrime k Q) :=
  Localization.localRingHom Q (diagonalPrime k Q) Algebra.TensorProduct.includeLeftRingHom
    (comap_includeLeft_diagonalPrime k Q)

/-- The multiplication `(S ⊗_k S)_{Δ(x)} → S_Q`. -/
noncomputable def diagonalLocalizationMul :
    Localization.AtPrime (diagonalPrime k Q) →+* Localization.AtPrime Q :=
  Localization.localRingHom (diagonalPrime k Q) Q
    (TensorProduct.lmul'' k : S ⊗[k] S →ₐ[S] S).toRingHom rfl

lemma diagonalLocalizationMul_comp :
    (diagonalLocalizationMul k Q).comp (toDiagonalLocalization k Q) = RingHom.id _ := by
  apply IsLocalization.ringHom_ext Q.primeCompl
  refine RingHom.ext fun s ↦ ?_
  simp only [RingHom.comp_apply, toDiagonalLocalization, diagonalLocalizationMul,
    Localization.localRingHom_to_map, RingHom.id_apply]
  refine (Localization.localRingHom_to_map _ _ _ _ _).trans ?_
  exact congrArg (algebraMap S (Localization.AtPrime Q))
    ((Algebra.TensorProduct.lmul'_apply_tmul (R := k) s 1).trans (mul_one s))

lemma ker_diagonalLocalizationMul : RingHom.ker (diagonalLocalizationMul k Q) =
    (KaehlerDifferential.ideal k S).map (algebraMap _ (Localization.AtPrime (diagonalPrime k Q))) := by
  refine (IsLocalization.ker_map (M := (diagonalPrime k Q).primeCompl) (T := Q.primeCompl)
    (S := Localization.AtPrime (diagonalPrime k Q)) (Localization.AtPrime Q)
    (TensorProduct.lmul'' k : S ⊗[k] S →ₐ[S] S).toRingHom ?_).trans rfl
  apply le_antisymm
  · rintro _ ⟨z, hz, rfl⟩
    exact hz
  · intro s hs
    refine ⟨s ⊗ₜ 1, fun h ↦ hs ?_, ?_⟩
    · rw [comap_includeLeft_diagonalPrime k Q]
      exact h
    · exact (Algebra.TensorProduct.lmul'_apply_tmul (R := k) s 1).trans (mul_one s)

/-- **II.5.6, (i) ⇔ (iii)**: let `K = S_Q` be a local Artin ring, with `S` of finite type over a field `k`.
Then `K` is a field and separable over `k` (see `isSeparable_tfae_of_isArtinianRing`) if and only if the
completion of `K ⊗_k K` along the ideal of the diagonal is a formal power series ring over `K`: there are
generators `x₁,…,xₘ` of that ideal, such that `K[[t₁,…,tₘ]] → O'`, `tᵢ ↦ xᵢ`, is an isomorphism.

As in `isGeometricallyReduced_fractionRing_iff_exists_bijective_powerSeriesMap`, the completion is computed
in the local ring of `S ⊗_k S` at the diagonal point. It is the local ring of `K ⊗_k K` at the diagonal, so
it has the same completion. It is a `K`-algebra through the first factor. -/
theorem isSeparable_iff_exists_bijective_powerSeriesMap [FiniteType k S]
    [IsArtinianRing (Localization.AtPrime Q)] :
    letI := (toDiagonalLocalization k Q).toAlgebra
    (maximalIdeal (Localization.AtPrime Q) = ⊥ ∧
      HasSeparatingTranscendenceBasis k (ResidueField (Localization.AtPrime Q))) ↔
      ∃ (m : ℕ) (x : Fin m → Localization.AtPrime (diagonalPrime k Q)),
        Ideal.span (Set.range x) = (KaehlerDifferential.ideal k S).map (algebraMap _ _) ∧
          Bijective (powerSeriesMap (B := Localization.AtPrime Q) x) := by
  let := (toDiagonalLocalization k Q).toAlgebra
  have : EssFiniteType k (Localization.AtPrime Q) := .comp k S _
  have : EssFiniteType k (ResidueField (Localization.AtPrime Q)) :=
    .comp k (Localization.AtPrime Q) _
  obtain ⟨n, hn⟩ : ∃ n : ℕ, trdeg k (ResidueField (Localization.AtPrime Q)) = n :=
    Cardinal.lt_aleph0.mp (trdeg_lt_aleph0 k _)
  refine ((isSeparable_tfae_of_isArtinianRing k (Localization.AtPrime Q) n hn).out 1 5).trans
    ((isSmoothAt_iff_differentiallySmoothAt_of_field Q).trans ?_)
  let σA : Localization.AtPrime (diagonalPrime k Q) →ₐ[Localization.AtPrime Q] Localization.AtPrime Q :=
    { diagonalLocalizationMul k Q with
      commutes' q := congr($(diagonalLocalizationMul_comp k Q) q) }
  refine exists_congr fun n ↦ exists_congr fun x ↦ and_congr_right fun hx ↦ ?_
  exact isRegularSystemOfGenerators_iff_bijective_powerSeriesMap_of_section σA
    (hx.trans (ker_diagonalLocalizationMul k Q).symm)

end Completion

end SGA.SGA1.ExposeII
