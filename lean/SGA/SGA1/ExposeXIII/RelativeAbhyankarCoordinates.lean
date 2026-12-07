/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.SubschemeStalk
import SGA.SGA1.ExposeII.Coordinates
import SGA.SGA1.ExposeII.FiberDifferentials
import SGA.SGA1.ExposeXIII.NormalCrossings

/-!
# SGA 1, Exposé XIII, 5.4 over a general base: étale coordinates

Let `p : X ⟶ S` be a morphism and `D = Σ div fᵢ` a divisor with strictly normal crossings
relative to `S` (`IsStrictNormalCrossings`). At a point `x` of `Y = Supp D`, with `s = p(x)`,
`X` is smooth of relative dimension `n` over `S` near `x` and `Z = V(fᵢ, i ∈ I(x))` is smooth of
relative dimension `m = n - |I(x)|` near `x`. The conormal sequence
`J/J² → κ(x) ⊗ Ω¹_{X/S} → κ(x) ⊗ Ω¹_{Z/S} → 0` (`J = (fᵢ)`) then shows that the differentials
`dfᵢ(x)` are linearly independent, so that (II.4.11) the `fᵢ` can be completed to étale
coordinates: `𝒪_{X,x}` is formally étale over `𝒪_{S,s}[tᵢ, u_k]`, `tᵢ ↦ fᵢ`. This is the form in
which XIII.5.4 is used over a non-regular base: `X → 𝔸^{I(x)}_S`, `x ↦ (fᵢ)`, is smooth at `x`.

* `formallySmooth_and_kaehlerSpanLE_localRingHom`: at a prime, a ring map which is locally
  standard smooth of relative dimension `n` is formally smooth with `Ω¹` free of rank `n`.
* `formallySmooth_and_kaehlerSpanLE_stalkMap`: the same for the stalk maps of a morphism smooth
  of relative dimension `n` near a point.
* `linearIndependent_one_tmul_D_of_finrank`: the dimension count in the conormal sequence.
* `exists_formallyEtale_aeval_sumElim`: II.4.11 for a family indexed by any finite type.
* `exists_formallyEtale_aeval_germ_of_isStrictNormalCrossings`: XIII.5.4 over a general base,
  in the form of étale coordinates at `x`.
-/

universe u

open CategoryTheory AlgebraicGeometry IsLocalRing KaehlerDifferential
open scoped TensorProduct

namespace SGA.SGA1.ExposeXIII

open SGA.SGA1.ExposeII

section Ring

/-- A free module of finite rank `n` over a nontrivial commutative ring is not spanned by fewer
than `n` elements. -/
lemma not_exists_span_eq_top_of_finrank {B M : Type*} [CommRing B] [Nontrivial B]
    [AddCommGroup M] [Module B M] [Module.Free B M] [Module.Finite B M] {k : ℕ}
    (hk : k < Module.finrank B M) :
    ¬ ∃ ω : Fin k → M, Submodule.span B (Set.range ω) = ⊤ := by
  rintro ⟨ω, hω⟩
  have := finrank_range_le_card (R := B) ω
  rw [Set.finrank, hω, finrank_top, Fintype.card_fin] at this
  omega

/-- A free module of finite rank `n` is spanned by `n` elements. -/
lemma exists_span_eq_top_of_finrank {B M : Type*} [CommRing B] [Nontrivial B]
    [AddCommGroup M] [Module B M] [Module.Free B M] [Module.Finite B M] :
    ∃ ω : Fin (Module.finrank B M) → M, Submodule.span B (Set.range ω) = ⊤ :=
  ⟨Module.finBasis B M, (Module.finBasis B M).span_eq⟩

/-- At a prime `J` of `S`, a ring map `f : R → S` which is locally standard smooth of relative
dimension `n` induces a formally smooth local homomorphism `R_{f⁻¹J} → S_J` whose module of
differentials is spanned by `n` elements and not by fewer (it is free of rank `n`). -/
theorem formallySmooth_and_kaehlerSpanLE_localRingHom {n : ℕ} {R S : Type u} [CommRing R]
    [CommRing S] (f : R →+* S)
    (hf : RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension n) f) (J : Ideal S)
    [J.IsPrime] :
    (Localization.localRingHom (J.comap f) J f rfl).FormallySmooth ∧
      KaehlerSpanLE n (Localization.localRingHom (J.comap f) J f rfl) ∧
      ∀ k < n, ¬ KaehlerSpanLE k (Localization.localRingHom (J.comap f) J f rfl) := by
  classical
  obtain ⟨s, hs, hsP⟩ := hf
  obtain ⟨t, hts, htJ⟩ : ∃ t ∈ s, t ∉ J := by
    by_contra! h
    exact (inferInstance : J.IsPrime).ne_top (by
      rw [eq_top_iff, ← hs, Ideal.span_le]
      exact h)
  let _ : Algebra R S := f.toAlgebra
  set St := Localization.Away t
  set SJ := Localization.AtPrime J
  set Rp := Localization.AtPrime (J.comap f)
  have hSt : Algebra.IsStandardSmoothOfRelativeDimension n R St := by
    have h := hsP t hts
    change RingHom.IsStandardSmoothOfRelativeDimension n ((algebraMap S St).comp f) at h
    have h2 : (algebraMap S St).comp f = algebraMap R St :=
      (IsScalarTower.algebraMap_eq R S St).symm
    rwa [h2, RingHom.isStandardSmoothOfRelativeDimension_algebraMap] at h
  have : Algebra.IsStandardSmooth R St := hSt.isStandardSmooth
  -- `S_J` is a localization of `S_t`
  have hle : Submonoid.powers t ≤ J.primeCompl := Submonoid.powers_le.mpr htJ
  let _ : Algebra St SJ :=
    IsLocalization.localizationAlgebraOfSubmonoidLe _ _ _ J.primeCompl hle
  have : IsScalarTower S St SJ :=
    IsLocalization.localization_isScalarTower_of_submonoid_le _ _ _ J.primeCompl hle
  have : IsLocalization (J.primeCompl.map (algebraMap S St)) SJ :=
    IsLocalization.isLocalization_of_submonoid_le _ _ _ J.primeCompl hle
  have : Algebra.FormallyEtale St SJ :=
    .of_isLocalization (J.primeCompl.map (algebraMap S St))
  have : IsScalarTower R St SJ := IsScalarTower.of_algebraMap_eq fun r ↦ by
    rw [IsScalarTower.algebraMap_apply R S St, ← IsScalarTower.algebraMap_apply S St SJ,
      ← IsScalarTower.algebraMap_apply]
  have : Algebra.FormallySmooth R SJ := .comp R St SJ
  have : Nontrivial St := (algebraMap St SJ).domain_nontrivial
  -- `Ω_{S_J/R}` is free of rank `n`
  have : Module.Free SJ (SJ ⊗[St] Ω[St⁄R]) := inferInstance
  have hrank : Module.finrank SJ (SJ ⊗[St] Ω[St⁄R]) = n := by
    rw [Module.finrank_baseChange]
    exact finrank_kaehler_of_isStandardSmoothOfRelativeDimension R St n
  let e₁ := tensorKaehlerEquivOfFormallyEtale R St SJ
  -- the base `R_p`
  let _ : Algebra Rp SJ := (Localization.localRingHom (J.comap f) J f rfl).toAlgebra
  have : IsScalarTower R Rp SJ := IsScalarTower.of_algebraMap_eq fun r ↦ by
    change _ = Localization.localRingHom (J.comap f) J f rfl (algebraMap R Rp r)
    rw [Localization.localRingHom_to_map]
    rfl
  have hfs : Algebra.FormallySmooth Rp SJ := .localization_base (J.comap f).primeCompl
  have : Algebra.FormallyEtale R Rp := .of_isLocalization (J.comap f).primeCompl
  -- `Ω_{S_J/R} ≅ Ω_{S_J/R_p}`
  have hinj : Function.Injective (KaehlerDifferential.map R Rp SJ SJ) := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨y, rfl⟩ := (KaehlerDifferential.exact_mapBaseChange_map R Rp SJ x).mp hx
    rw [Subsingleton.elim y 0, map_zero]
  let e₂ : Ω[SJ⁄R] ≃ₗ[SJ] Ω[SJ⁄Rp] := LinearEquiv.ofBijective (KaehlerDifferential.map R Rp SJ SJ)
    ⟨hinj, KaehlerDifferential.map_surjective R Rp SJ⟩
  let e := e₁.trans e₂
  have : Module.Free SJ Ω[SJ⁄Rp] := .of_equiv e
  have : Module.Finite SJ Ω[SJ⁄Rp] := .equiv e
  have hrank' : Module.finrank SJ Ω[SJ⁄Rp] = n := by rw [← e.finrank_eq, hrank]
  refine ⟨hfs, ?_, fun k hk ↦ ?_⟩
  · rw [KaehlerSpanLE]
    convert exists_span_eq_top_of_finrank (B := SJ) (M := Ω[SJ⁄Rp]) using 1; rw [hrank']
  · rw [KaehlerSpanLE]
    exact not_exists_span_eq_top_of_finrank (hrank'.symm ▸ hk)

/-- The property "formally smooth, with `Ω¹` spanned by `n` elements and not by fewer" of ring
maps respects isomorphisms. -/
lemma respectsIso_formallySmooth_and_kaehlerSpanLE (n : ℕ) :
    RingHom.RespectsIso (fun {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S) ↦
      φ.FormallySmooth ∧ KaehlerSpanLE n φ ∧ ∀ k < n, ¬ KaehlerSpanLE k φ) := by
  refine RingHom.FormallySmooth.respectsIso.and ((kaehlerSpanLE_respectsIso n).and ⟨?_, ?_⟩)
  · intro R S T _ _ _ f e hf k hk h
    refine hf k hk ?_
    have := (kaehlerSpanLE_respectsIso k).1 _ e.symm h
    convert this using 1
    ext x
    simp
  · intro R S T _ _ _ f e hf k hk h
    refine hf k hk ?_
    have := (kaehlerSpanLE_respectsIso k).2 _ e.symm h
    convert this using 1
    ext x
    simp

variable {O B : Type u} [CommRing O] [CommRing B] [Algebra O B] [IsLocalRing B]

/-- XIII.5.4, the dimension count: let `B` be a local `O`-algebra with `Ω¹_{B/O}` free of rank
`n`, `gᵢ ∈ 𝔪_B` (`i ∈ ι`) and `J = (gᵢ)`, such that `Ω¹_{(B/J)/O}` is generated by `m` elements,
with `m + |ι| = n`. Then the `dgᵢ(x) = 1 ⊗ dgᵢ` are linearly independent in `κ ⊗ Ω¹_{B/O}`: by
the conormal sequence, `κ ⊗ Ω¹_{B/O}` modulo their span is `κ ⊗ Ω¹_{(B/J)/O}`, of dimension
`≤ m`. -/
theorem linearIndependent_one_tmul_D_of_finrank [Module.Free B Ω[B⁄O]] [Module.Finite B Ω[B⁄O]]
    {ι : Type*} [Fintype ι] (g : ι → B) (hg : ∀ i, g i ∈ maximalIdeal B) {n m : ℕ}
    (hn : Module.finrank B Ω[B⁄O] = n)
    (hm : ∃ ω : Fin m → Ω[(B ⧸ Ideal.span (Set.range g))⁄O],
      Submodule.span (B ⧸ Ideal.span (Set.range g)) (Set.range ω) = ⊤)
    (hmn : m + Fintype.card ι = n) :
    LinearIndependent (ResidueField B) fun i ↦ (1 : ResidueField B) ⊗ₜ[B] D O B (g i) := by
  classical
  set J := Ideal.span (Set.range g)
  set C := B ⧸ J
  set κ := ResidueField B
  have hJ : J ≤ maximalIdeal B := Ideal.span_le.mpr (Set.range_subset_iff.mpr hg)
  let _ : Algebra C κ := (Ideal.Quotient.factor hJ).toAlgebra
  have : IsScalarTower B C κ := .of_algebraMap_eq fun _ ↦ rfl
  set V := κ ⊗[B] Ω[B⁄O]
  set W := Submodule.span κ (Set.range fun i ↦ (1 : κ) ⊗ₜ[B] D O B (g i))
  have hV : Module.finrank κ V = n := by rw [Module.finrank_baseChange, hn]
  -- the elements `1 ⊗ dj`, `j ∈ J`, lie in `W`
  have hJW : ∀ j ∈ J, (1 : κ) ⊗ₜ[B] D O B j ∈ W := by
    intro j hj
    induction hj using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact Submodule.subset_span ⟨i, rfl⟩
    | zero => simp
    | add x y _ _ hx hy => rw [map_add, TensorProduct.tmul_add]; exact W.add_mem hx hy
    | smul c x hxJ hx =>
      rw [smul_eq_mul, Derivation.leibniz, TensorProduct.tmul_add, TensorProduct.tmul_smul,
        TensorProduct.tmul_smul, ← algebraMap_smul κ c, ← algebraMap_smul κ x,
        ResidueField.algebraMap_eq, (residue_eq_zero_iff x).mpr (hJ hxJ), zero_smul, add_zero]
      exact W.smul_mem _ hx
  -- the map `κ ⊗_B Ω_{B/O} → κ ⊗_C Ω_{C/O}` and its kernel
  have hsurjC : Function.Surjective (algebraMap B C) := Ideal.Quotient.mk_surjective
  obtain ⟨hex, hsurj⟩ := ExposeII.exact_kerCotangentToTensor_mapBaseChange O B C hsurjC
  let ecan := TensorProduct.AlgebraTensorModule.cancelBaseChange B C κ κ Ω[B⁄O]
  let Φ : V →ₗ[κ] κ ⊗[C] Ω[C⁄O] :=
    ((mapBaseChange O B C).baseChange κ) ∘ₗ ecan.symm.toLinearMap
  have hker : LinearMap.ker Φ ≤ W := by
    intro x hx
    have hx' : (mapBaseChange O B C).lTensor κ (ecan.symm x) = 0 := by
      rw [← LinearMap.baseChange_eq_ltensor]
      exact hx
    obtain ⟨y, hy⟩ := (lTensor_exact (R := C) κ
      (LinearMap.exact_subtype_ker_map (mapBaseChange O B C)) hsurj (ecan.symm x)).mp hx'
    rw [← ecan.apply_symm_apply x, ← hy]
    clear hy hx hx'
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul a c =>
      obtain ⟨c', hc'⟩ := (hex c.1).mp c.2
      obtain ⟨j, rfl⟩ := Ideal.toCotangent_surjective _ c'
      rw [LinearMap.lTensor_tmul, Submodule.subtype_apply, ← hc',
        kerCotangentToTensor_toCotangent,
        TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul, one_smul]
      have : a ⊗ₜ[B] D O B j.1 = a • ((1 : κ) ⊗ₜ[B] D O B j.1) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [this]
      refine W.smul_mem _ (hJW _ ?_)
      exact Ideal.Quotient.eq_zero_iff_mem.mp j.2
    | add y z hy hz => rw [map_add, map_add]; exact W.add_mem hy hz
  -- `κ ⊗_C Ω_{C/O}` has dimension `≤ m`
  obtain ⟨ω, hω⟩ := hm
  have hspanC : Submodule.span κ (Set.range fun i ↦ (1 : κ) ⊗ₜ[C] ω i) = ⊤ := by
    have := Submodule.baseChange_span (R := C) (A := κ) (Set.range ω)
    rw [hω, Submodule.baseChange_top, ← Set.range_comp] at this
    exact this.symm
  have : Module.Finite κ (κ ⊗[C] Ω[C⁄O]) :=
    ⟨by rw [← hspanC]; exact Submodule.fg_span (Set.finite_range _)⟩
  have hC : Module.finrank κ (κ ⊗[C] Ω[C⁄O]) ≤ m := by
    have := finrank_range_le_card (R := κ) fun i ↦ (1 : κ) ⊗ₜ[C] ω i
    rwa [Set.finrank, hspanC, finrank_top, Fintype.card_fin] at this
  -- rank-nullity
  have h1 := LinearMap.finrank_range_add_finrank_ker Φ
  have h2 : Module.finrank κ (LinearMap.range Φ) ≤ m :=
    (Submodule.finrank_le _).trans hC
  have h3 : Module.finrank κ (LinearMap.ker Φ) ≤ Module.finrank κ W :=
    Submodule.finrank_mono hker
  have h4 : Module.finrank κ W ≤ Fintype.card ι := finrank_range_le_card _
  rw [linearIndependent_iff_card_eq_finrank_span]
  change Fintype.card ι = Module.finrank κ W
  omega

/-- Completing a linearly independent family to a basis with vectors taken from a spanning
family (as in `SGA.SGA1.ExposeII.Coordinates`). -/
private lemma exists_sumElim_basis' {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {ι α : Type*} (v : ι → V) (hv : LinearIndependent K v) (w : α → V)
    (hw : Submodule.span K (Set.range w) = ⊤) :
    ∃ (q : ℕ) (a : Fin q → α), LinearIndependent K (Sum.elim v (w ∘ a)) ∧
      Submodule.span K (Set.range (Sum.elim v (w ∘ a))) = ⊤ := by
  set W := Submodule.span K (Set.range v)
  obtain ⟨κ, a', -, hsp, hli⟩ := exists_linearIndependent' K (W.mkQ ∘ w)
  have htop : Submodule.span K (Set.range (W.mkQ ∘ w)) = ⊤ := by
    rw [Set.range_comp, ← Submodule.map_span, hw, Submodule.map_top, Submodule.range_mkQ]
  rw [htop] at hsp
  have : Finite κ := Module.Finite.finite_basis (Module.Basis.mk hli hsp.ge)
  let e := Finite.equivFin κ
  refine ⟨Nat.card κ, a' ∘ e.symm, ?_, ?_⟩
  · have hv' : LinearIndependent K (fun i ↦ (⟨v i, Submodule.subset_span ⟨i, rfl⟩⟩ : W)) :=
      LinearIndependent.of_comp W.subtype hv
    exact hv'.sumElim_of_quotient (w ∘ a' ∘ e.symm) (hli.comp e.symm e.symm.injective)
  · set U := Submodule.span K (Set.range (Sum.elim v (w ∘ a' ∘ e.symm)))
    have hWU : W ≤ U := Submodule.span_mono fun _ ⟨i, hi⟩ ↦ ⟨Sum.inl i, hi⟩
    have hmap : Submodule.map W.mkQ U = ⊤ := by
      rw [_root_.eq_top_iff, ← hsp, Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      refine ⟨w (a' j), Submodule.subset_span ⟨Sum.inr (e j), by simp⟩, rfl⟩
    rw [Submodule.map_mkQ_eq_top, sup_eq_right.mpr hWU] at hmap
    exact hmap

/-- II.4.11 for a family indexed by any type: if `B` is local, essentially of finite type and
formally smooth over `O`, and the `dgᵢ(x)` are linearly independent in `κ ⊗ Ω¹_{B/O}`, the `gᵢ`
can be completed by `h₁, …, h_q` to étale coordinates: `B` is formally étale over
`O[tᵢ, u_k]`, `tᵢ ↦ gᵢ`, `u_k ↦ h_k`. -/
theorem exists_formallyEtale_aeval_sumElim [Algebra.FormallySmooth O B] [Algebra.EssFiniteType O B]
    {ι : Type} (g : ι → B)
    (hli : LinearIndependent (ResidueField B) fun i ↦ (1 : ResidueField B) ⊗ₜ[B] D O B (g i)) :
    ∃ (q : ℕ) (h : Fin q → B),
      (MvPolynomial.aeval (R := O) (Sum.elim g h)).toRingHom.FormallyEtale := by
  have hw : Submodule.span (ResidueField B)
      (Set.range fun a : B ↦ (1 : ResidueField B) ⊗ₜ[B] D O B a) = ⊤ := by
    have := Submodule.baseChange_span (R := B) (A := ResidueField B) (Set.range (D O B))
    rw [span_range_derivation, Submodule.baseChange_top, ← Set.range_comp] at this
    exact this.symm
  obtain ⟨q, a, hli', hsp⟩ := exists_sumElim_basis' _ hli _ hw
  refine ⟨q, a, ?_⟩
  algebraize [(MvPolynomial.aeval (R := O) (Sum.elim g a)).toRingHom]
  have : IsScalarTower O (MvPolynomial (ι ⊕ Fin q) O) B :=
    .of_algHom (MvPolynomial.aeval (Sum.elim g a))
  have hfun : (fun i ↦ (1 : ResidueField B) ⊗ₜ[B]
      D O B (algebraMap (MvPolynomial (ι ⊕ Fin q) O) B (.X i))) =
      Sum.elim (fun i ↦ (1 : ResidueField B) ⊗ₜ[B] D O B (g i))
        ((fun a : B ↦ (1 : ResidueField B) ⊗ₜ[B] D O B a) ∘ a) := by
    ext (i | j) <;> simp [RingHom.algebraMap_toAlgebra]
  refine (formallyEtale_mvPolynomial_iff_residueField (R := O) (B := B)
    (ι := ι ⊕ Fin q)).mpr ?_
  rw [hfun]
  exact ⟨hli', hsp⟩

end Ring

section Scheme

variable {X S : Scheme.{u}}

/-- II.4.3 (ii), at a point: if `X` is smooth of relative dimension `n` over `S` near `x`, the
stalk map `𝒪_{S,p(x)} → 𝒪_{X,x}` is formally smooth and essentially of finite type, and
`Ω¹_{𝒪_{X,x}/𝒪_{S,s}}` is generated by `n` elements and not by fewer (it is free of rank `n`). -/
theorem formallySmooth_and_kaehlerSpanLE_stalkMap (p : X ⟶ S) {n : ℕ} {x : X}
    (h : IsSmoothOfRelativeDimensionAt p n x) :
    ((p.stalkMap x).hom.FormallySmooth ∧ KaehlerSpanLE n (p.stalkMap x).hom ∧
      ∀ k < n, ¬ KaehlerSpanLE k (p.stalkMap x).hom) ∧ (p.stalkMap x).hom.EssFiniteType := by
  obtain ⟨V, hxV, hV⟩ := h
  have hP := respectsIso_formallySmooth_and_kaehlerSpanLE.{u} n
  let x' : (V : Scheme.{u}) := ⟨x, hxV⟩
  have H := HasRingHomProperty.stalkMap_of_respectsIso (P := @SmoothOfRelativeDimension n) hP
    (fun f hf J _ ↦ formallySmooth_and_kaehlerSpanLE_localRingHom f hf J) hV x'
  have : SmoothOfRelativeDimension n (V.ι ≫ p) := hV
  have : Smooth (V.ι ≫ p) := SmoothOfRelativeDimension.smooth n _
  have H' := LocallyOfFiniteType.stalkMap (V.ι ≫ p) x'
  have e := Scheme.Hom.stalkMap_comp V.ι p x'
  rw [e] at H H'
  exact ⟨(hP.cancel_right_isIso (p.stalkMap (V.ι x')) (V.ι.stalkMap x')).mp H,
    (RingHom.EssFiniteType.respectsIso.cancel_right_isIso (p.stalkMap (V.ι x'))
      (V.ι.stalkMap x')).mp H'⟩

/-- XIII.5.4 over a general base, at a point: let `Z = V(fᵢ, i ∈ I)` and `v ∈ Z` with image `x`
in `X`, all `fᵢ` (`i ∈ I`) vanishing at `x`. If `X` is smooth of relative dimension `n` near `x`
and `Z` is smooth of relative dimension `m` near `v`, with `m + |I| = n`, then the germs of the
`fᵢ` can be completed to étale coordinates of `𝒪_{X,x}` over `𝒪_{S,p(x)}`. -/
theorem exists_formallyEtale_aeval_germ_of_smooth (p : X ⟶ S) {ι : Type} (f : ι → Γ(X, ⊤))
    (I : Set ι) [Finite I] (v : (zeroSubscheme f I).subscheme)
    (hI : ∀ i ∈ I, (zeroSubscheme f I).subschemeι v ∈ X.zeroLocus {f i}) {n m : ℕ}
    (hX : IsSmoothOfRelativeDimensionAt p n ((zeroSubscheme f I).subschemeι v))
    (hZ : IsSmoothOfRelativeDimensionAt ((zeroSubscheme f I).subschemeι ≫ p) m v)
    (hnm : m + Nat.card I = n) :
    letI := (p.stalkMap ((zeroSubscheme f I).subschemeι v)).hom.toAlgebra
    ∃ (q : ℕ) (h : Fin q → X.presheaf.stalk ((zeroSubscheme f I).subschemeι v)),
      (MvPolynomial.aeval (R := S.presheaf.stalk (p ((zeroSubscheme f I).subschemeι v)))
        (Sum.elim (fun i : I ↦ X.presheaf.germ ⊤ ((zeroSubscheme f I).subschemeι v) trivial
          (f i)) h)).toRingHom.FormallyEtale := by
  classical
  have : Fintype I := Fintype.ofFinite I
  obtain ⟨⟨hfs, hspan, hspan'⟩, hfin⟩ := formallySmooth_and_kaehlerSpanLE_stalkMap p hX
  let Z := zeroSubscheme f I
  let x := Z.subschemeι v
  let B := X.presheaf.stalk x
  let O := S.presheaf.stalk (p x)
  let _ : Algebra O B := (p.stalkMap x).hom.toAlgebra
  have : Algebra.FormallySmooth O B := hfs
  have : Algebra.EssFiniteType O B := hfin
  have : Module.Free B Ω[B⁄O] := free_kaehler_of_formallySmooth O B
  have hrank : Module.finrank B Ω[B⁄O] = n := by
    obtain ⟨ω, hω⟩ := (kaehlerSpanLE_algebraMap (R := O) (S := B) n).mp hspan
    refine le_antisymm ?_ (not_lt.mp fun hlt ↦ hspan' _ hlt
      ((kaehlerSpanLE_algebraMap (R := O) (S := B) _).mpr exists_span_eq_top_of_finrank))
    have := finrank_range_le_card (R := B) ω
    rwa [Set.finrank, hω, finrank_top, Fintype.card_fin] at this
  -- the germs `gᵢ` of the `fᵢ` lie in the maximal ideal
  let g : I → B := fun i ↦ X.presheaf.germ ⊤ x trivial (f i)
  have hg (i : I) : g i ∈ maximalIdeal B := by
    have := hI i i.2
    rw [Scheme.zeroLocus_singleton, Set.mem_compl_iff, SetLike.mem_coe,
      Scheme.mem_basicOpen X (f i) x trivial] at this
    exact this
  -- `𝒪_{Z,v} = 𝒪_{X,x}/(gᵢ)`
  have hker : RingHom.ker (Z.subschemeι.stalkMap v).hom = Ideal.span (Set.range g) := by
    have := Scheme.IdealSheafData.ker_stalkMap_subschemeι_ofIdealTop (Ideal.span (f '' I)) v
    refine this.trans ?_
    rw [Ideal.map_span, Set.image_image]
    exact congrArg Ideal.span (Set.image_eq_range _ _)
  let e : B ⧸ Ideal.span (Set.range g) ≃+* Z.subscheme.presheaf.stalk v :=
    (Ideal.quotEquivOfEq hker.symm).trans
      (RingHom.quotientKerEquivOfSurjective (Z.subschemeι.stalkMap_surjective v))
  have he : (e.toRingHom.comp (algebraMap O (B ⧸ Ideal.span (Set.range g)))) =
      ((Z.subschemeι ≫ p).stalkMap v).hom := by
    rw [Scheme.Hom.stalkMap_comp]
    ext b
    rfl
  obtain ⟨⟨-, hspanZ, -⟩, -⟩ := formallySmooth_and_kaehlerSpanLE_stalkMap _ hZ
  rw [← he] at hspanZ
  have hspanC : KaehlerSpanLE m (algebraMap O (B ⧸ Ideal.span (Set.range g))) := by
    have h1 := (kaehlerSpanLE_respectsIso m).1 _ e.symm hspanZ
    have h2 : e.symm.toRingHom.comp (e.toRingHom.comp
        (algebraMap O (B ⧸ Ideal.span (Set.range g)))) =
        algebraMap O (B ⧸ Ideal.span (Set.range g)) := by
      ext
      simp
    exact h2 ▸ h1
  rw [kaehlerSpanLE_algebraMap] at hspanC
  have hli := linearIndependent_one_tmul_D_of_finrank g hg hrank hspanC
    (by rwa [Nat.card_eq_fintype_card] at hnm)
  exact exists_formallyEtale_aeval_sumElim g hli

/-- XIII.5.4 over a general base: if `D = Σ div fᵢ` has strictly normal crossings relative to
`S`, then at every point `x` of `Supp D` the germs of the `fᵢ`, `i ∈ I(x)`, can be completed to
étale coordinates of `𝒪_{X,x}` over `𝒪_{S,p(x)}`: `𝒪_{X,x}` is formally étale over the
polynomial ring `𝒪_{S,p(x)}[tᵢ, u_k]`, `tᵢ ↦ fᵢ`. In other words `(fᵢ)_{i ∈ I(x)} : X → 𝔸^{I(x)}_S`
is smooth at `x` (and the `dfᵢ(x)` are linearly independent in `Ω¹_{X/S}(x)`). For `S` regular
this gives back `isPartOfRegularSystemOfParameters_germ_of_isStrictNormalCrossings_of_isRegular`. -/
theorem exists_formallyEtale_aeval_germ_of_isStrictNormalCrossings (p : X ⟶ S) {ι : Type}
    [Finite ι] (f : ι → Γ(X, ⊤)) (hf : IsStrictNormalCrossings p f) (x : X)
    (hx : x ∈ ⋃ i, X.zeroLocus {f i}) :
    letI := (p.stalkMap x).hom.toAlgebra
    ∃ (q : ℕ) (h : Fin q → X.presheaf.stalk x),
      (MvPolynomial.aeval (R := S.presheaf.stalk (p x))
        (Sum.elim (fun i : {i | x ∈ X.zeroLocus {f i}} ↦ X.presheaf.germ ⊤ x trivial (f i))
          h)).toRingHom.FormallyEtale := by
  obtain ⟨n, m, hX, hnm, v, hv, hZ⟩ := hf x hx
  have hX' : IsSmoothOfRelativeDimensionAt p n
      ((zeroSubscheme f {i | x ∈ X.zeroLocus {f i}}).subschemeι v) := by
    rw [hv]
    exact hX
  have h := exists_formallyEtale_aeval_germ_of_smooth p f {i | x ∈ X.zeroLocus {f i}} v
    (fun i hi ↦ by rw [hv]; exact hi) hX' hZ hnm
  rw [hv] at h
  exact h

end Scheme

end SGA.SGA1.ExposeXIII
