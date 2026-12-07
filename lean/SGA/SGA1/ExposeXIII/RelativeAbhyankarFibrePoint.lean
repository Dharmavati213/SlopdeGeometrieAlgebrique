/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.RelativeAbhyankarMaximalFibre

/-!
# SGA 1, Exposé XIII, 5.5: the generic points of the divisor in a geometric fibre

Let `O → A` be a local homomorphism of local rings, and suppose that `A` is weakly étale over
`O[tᵢ, u_k]`, `tᵢ ↦ aᵢ ∈ 𝔪_A`, as `A = 𝒪^{sh}_{X,x̄}` over `O = 𝒪^{sh}_{S,s̄}` in XIII 5.5. Let `O → K` be a map
to an algebraically closed field.

* `weaklyEtale_fibreCoordinates`: `A ⊗_O K` is weakly étale over `K[tᵢ, u_k]`.
* `nontrivial_quotient_span_tmul`: `aⱼ` is not a unit in `A ⊗_O K`.
* `exists_isTameAtLocalRing_of_coordinates`: the local ring of `A ⊗_O K` at a prime which is minimal
  over `aⱼ` is a discrete valuation ring, and the hypothesis of XIII 5.5 says that the covering is
  tamely ramified over it.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry IsLocalRing TopologicalSpace
open scoped TensorProduct

namespace SGA.SGA1.ExposeXIII

open SGA.SGA1.ExposeV SGA.SGA1.ExposeIX

section Coordinates

variable {σ : Type} {O A : Type u} [CommRing O] [CommRing A] [Algebra O A] (x : σ → A)

/-- The map `O[x_σ] → A` given by elements of `A`. -/
noncomputable abbrev coordinateHom : MvPolynomial σ O →+* A :=
  MvPolynomial.eval₂Hom (algebraMap O A) x

/-- The map `K[x_σ] → A ⊗_O K`. -/
noncomputable abbrev fibreCoordinateHom (K : Type u) [CommRing K] [Algebra O K] :
    MvPolynomial σ K →+* A ⊗[O] K :=
  MvPolynomial.eval₂Hom (Algebra.TensorProduct.includeRight : K →ₐ[O] A ⊗[O] K).toRingHom
    fun v ↦ x v ⊗ₜ 1

/-- `A ⊗_O K` is weakly étale over `K[x_σ]` if `A` is weakly étale over `O[x_σ]`. -/
theorem weaklyEtale_fibreCoordinates
    (h : @Algebra.WeaklyEtale _ A _ _ (coordinateHom (O := O) x).toAlgebra) (K : Type u) [CommRing K]
    [Algebra O K] :
    @Algebra.WeaklyEtale _ (A ⊗[O] K) _ _ (fibreCoordinateHom (O := O) x K).toAlgebra := by
  let P := MvPolynomial σ O
  let PK := MvPolynomial σ K
  let _ : Algebra P A := (coordinateHom (O := O) x).toAlgebra
  have hA : Algebra.WeaklyEtale P A := h
  let _ : Algebra P PK := (MvPolynomial.map (algebraMap O K)).toAlgebra
  let T := A ⊗[O] K
  let _ : Algebra PK T := (fibreCoordinateHom (O := O) x K).toAlgebra
  have hOA : IsScalarTower O P A := .of_algebraMap_eq fun c ↦ (MvPolynomial.eval₂_C _ _ _).symm
  have hsc : SMulCommClass O P A := inferInstance
  have t₁ : IsScalarTower P A T := inferInstance
  have t₂ : IsScalarTower P PK T := by
    refine .of_algebraMap_eq fun p ↦ ?_
    have : (algebraMap A T).comp (coordinateHom (O := O) x) =
        (fibreCoordinateHom (O := O) x K).comp (MvPolynomial.map (algebraMap O K)) := by
      refine MvPolynomial.ringHom_ext (fun c ↦ ?_) (fun v ↦ ?_)
      · rw [RingHom.comp_apply, RingHom.comp_apply, MvPolynomial.map_C, MvPolynomial.coe_eval₂Hom,
          MvPolynomial.eval₂_C, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C]
        change algebraMap O A c ⊗ₜ[O] (1 : K) = (1 : A) ⊗ₜ[O] algebraMap O K c
        rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
      · rw [RingHom.comp_apply, RingHom.comp_apply, MvPolynomial.map_X, MvPolynomial.coe_eval₂Hom,
          MvPolynomial.eval₂_X, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X]
        rfl
    rw [IsScalarTower.algebraMap_apply P A T]
    exact congr($this p)
  let N := PK ⊗[P] A
  -- the two maps between `N = K[x] ⊗_{O[x]} A` and `T = A ⊗_O K`
  let f : N →ₐ[PK] T := Algebra.TensorProduct.lift (Algebra.ofId PK T) (IsScalarTower.toAlgHom P A T)
    fun _ _ ↦ .all _ _
  have hON (c : O) : algebraMap O N c = algebraMap PK N (MvPolynomial.C (algebraMap O K c)) := rfl
  let gA : A →ₐ[O] N :=
    { (Algebra.TensorProduct.includeRight : A →ₐ[P] N).toRingHom with
      commutes' := fun c ↦ by
        rw [hON]
        change (1 : PK) ⊗ₜ[P] algebraMap O A c = (MvPolynomial.C (algebraMap O K c) : PK) ⊗ₜ[P] (1 : A)
        have e₁ : algebraMap P A (MvPolynomial.C c) = algebraMap O A c := MvPolynomial.eval₂_C _ _ _
        have e₂ : algebraMap P PK (MvPolynomial.C c) = MvPolynomial.C (algebraMap O K c) :=
          MvPolynomial.map_C _ _
        rw [← e₁, ← e₂, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
          TensorProduct.smul_tmul] }
  let gK : K →ₐ[O] N :=
    { (algebraMap PK N).comp (MvPolynomial.C : K →+* PK) with commutes' := fun c ↦ (hON c).symm }
  let g : T →ₐ[O] N := Algebra.TensorProduct.lift gA gK fun _ _ ↦ .all _ _
  have hg (y : A) (c : K) : g (y ⊗ₜ c) = (MvPolynomial.C c : PK) ⊗ₜ[P] y := by
    change Algebra.TensorProduct.lift gA gK (fun _ _ ↦ .all _ _) (y ⊗ₜ c) = _
    rw [Algebra.TensorProduct.lift_tmul]
    change ((1 : PK) ⊗ₜ[P] y) * ((MvPolynomial.C c : PK) ⊗ₜ[P] (1 : A)) = _
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
  have hf (p : PK) (y : A) : f (p ⊗ₜ y) = algebraMap PK T p * (y ⊗ₜ 1) := by
    change Algebra.TensorProduct.lift _ _ (fun _ _ ↦ .all _ _) (p ⊗ₜ y) = _
    rw [Algebra.TensorProduct.lift_tmul]
    rfl
  have hfg (z : T) : f (g z) = z := by
    induction z using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero]
    | tmul y c =>
      rw [hg, hf]
      have : algebraMap PK T (MvPolynomial.C c) = (1 : A) ⊗ₜ[O] c := MvPolynomial.eval₂_C _ _ _
      rw [this, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
    | add y z hy hz => rw [map_add, map_add, hy, hz]
  have hgP : g.toRingHom.comp (algebraMap PK T) = algebraMap PK N := by
    refine MvPolynomial.ringHom_ext (fun c ↦ ?_) (fun v ↦ ?_)
    · have : algebraMap PK T (MvPolynomial.C c) = (1 : A) ⊗ₜ[O] c := MvPolynomial.eval₂_C _ _ _
      rw [RingHom.comp_apply, this]
      exact hg 1 c
    · have : algebraMap PK T (MvPolynomial.X v) = x v ⊗ₜ[O] (1 : K) := MvPolynomial.eval₂_X _ _ _
      rw [RingHom.comp_apply, this]
      refine (hg _ _).trans ?_
      have e₁ : algebraMap P A (MvPolynomial.X v) = x v := MvPolynomial.eval₂_X _ _ _
      have e₂ : algebraMap P PK (MvPolynomial.X v) = MvPolynomial.X v := MvPolynomial.map_X _ _
      change (MvPolynomial.C (1 : K) : PK) ⊗ₜ[P] x v = (MvPolynomial.X v : PK) ⊗ₜ[P] (1 : A)
      rw [← e₁, ← e₂, map_one, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
        TensorProduct.smul_tmul]
  have hgf (z : N) : g (f z) = z := by
    induction z using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero]
    | tmul p y =>
      rw [hf, map_mul, hg]
      have : g (algebraMap PK T p) = algebraMap PK N p := congr($hgP p)
      rw [this]
      change (p ⊗ₜ[P] (1 : A)) * ((MvPolynomial.C (1 : K) : PK) ⊗ₜ[P] y) = _
      rw [Algebra.TensorProduct.tmul_mul_tmul, map_one, one_mul, mul_one]
    | add y z hy hz => rw [map_add, map_add, hy, hz]
  let e : N ≃ₐ[PK] T := AlgEquiv.ofBijective f ⟨fun y z hyz ↦ by rw [← hgf y, hyz, hgf],
    fun z ↦ ⟨g z, hfg z⟩⟩
  let _ : Algebra N T := e.toRingEquiv.toRingHom.toAlgebra
  have t₃ : IsScalarTower PK N T := .of_algebraMap_eq fun p ↦ (e.commutes p).symm
  have hNT : Algebra.Etale N T := Algebra.Etale.of_equiv (A := N)
    (AlgEquiv.ofRingEquiv (f := e.toRingEquiv) fun _ ↦ rfl)
  have hN : Algebra.WeaklyEtale PK N := inferInstance
  exact Algebra.WeaklyEtale.trans PK N T

/-- `O[x_σ]/(x_j)` is flat over `O`: it is a direct summand of `O[x_σ]`. -/
instance flat_mvPolynomial_quotient_span_X (j : σ) :
    Module.Flat O (MvPolynomial σ O ⧸ Ideal.span {(MvPolynomial.X j : MvPolynomial σ O)}) := by
  classical
  let P := MvPolynomial σ O
  let J : Ideal P := Ideal.span {MvPolynomial.X j}
  let s₀ : P →ₐ[O] P := MvPolynomial.aeval fun v ↦ if v = j then 0 else MvPolynomial.X v
  have hs₀ : s₀ (MvPolynomial.X j) = 0 := by
    change MvPolynomial.aeval _ (MvPolynomial.X j) = _
    rw [MvPolynomial.aeval_X, ite_eq_left rfl]
  let s : P ⧸ J →ₐ[O] P := Ideal.Quotient.liftₐ J s₀ fun p hp ↦ by
    have hle : J ≤ RingHom.ker s₀ := (Ideal.span_singleton_le_iff_mem _).mpr hs₀
    exact hle hp
  have hcomp : (Ideal.Quotient.mkₐ O J).comp s₀ = Ideal.Quotient.mkₐ O J := by
    refine MvPolynomial.algHom_ext fun v ↦ ?_
    have hv : s₀ (MvPolynomial.X v) = if v = j then 0 else MvPolynomial.X v := MvPolynomial.aeval_X _ _
    rw [AlgHom.comp_apply, hv]
    split_ifs with h
    · subst h
      rw [map_zero]
      exact (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)).symm
    · rfl
  refine Module.Flat.of_retract s.toLinearMap (Ideal.Quotient.mkₐ O J).toLinearMap ?_
  refine LinearMap.ext fun y ↦ ?_
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective y
  exact congr($hcomp p)

/-- `A/(a)` is flat over `O`, when `A` is flat over `O[x_σ]` and `x_j ↦ a`. -/
lemma flat_quotient_span_coordinate
    (h : @Module.Flat (MvPolynomial σ O) A _ _ (coordinateHom (O := O) x).toAlgebra.toModule) (j : σ) :
    Module.Flat O (A ⧸ Ideal.span {x j}) := by
  let P := MvPolynomial σ O
  let J : Ideal P := Ideal.span {MvPolynomial.X j}
  let _ : Algebra P A := (coordinateHom (O := O) x).toAlgebra
  have hA : Module.Flat P A := h
  have hX : algebraMap P A (MvPolynomial.X j) = x j := MvPolynomial.eval₂_X _ _ _
  let J' : Ideal A := Ideal.span {x j}
  have hJ : J.map (algebraMap P A) = J' := by rw [Ideal.map_span, Set.image_singleton, hX]
  let _ : Algebra (P ⧸ J) (A ⧸ J') :=
    (Ideal.quotientMap J' (algebraMap P A) (Ideal.map_le_iff_le_comap.mp hJ.le)).toAlgebra
  have hst : IsScalarTower P (P ⧸ J) (A ⧸ J') := .of_algebraMap_eq fun _ ↦ rfl
  have h₁ : Module.Flat (P ⧸ J) ((P ⧸ J) ⊗[P] A) := inferInstance
  have h₂ : Module.Flat (P ⧸ J) (A ⧸ J') :=
    Module.Flat.of_linearEquiv (AlgEquiv.ofBijective _ (bijective_lift_quotient J J' hJ)).symm.toLinearEquiv
  have hst' : IsScalarTower O (P ⧸ J) (A ⧸ J') := .of_algebraMap_eq fun c ↦ by
    have : algebraMap P A (MvPolynomial.C c) = algebraMap O A c := MvPolynomial.eval₂_C _ _ _
    change Ideal.Quotient.mk J' (algebraMap O A c) =
      Ideal.quotientMap J' (algebraMap P A) _ (Ideal.Quotient.mk J (MvPolynomial.C c))
    rw [Ideal.quotientMap_mk, this]
  exact Module.Flat.trans O (P ⧸ J) (A ⧸ J')

/-- `a ⊗ 1` is not a unit in `A ⊗_O K`, when `A/(a)` is flat over `O`, `a ∈ 𝔪_A` and `O → A` is local. -/
lemma span_tmul_ne_top [IsLocalRing O] [IsLocalRing A] [IsLocalHom (algebraMap O A)] (a : A)
    (ha : a ∈ maximalIdeal A) [Module.Flat O (A ⧸ Ideal.span {a})] (K : Type u) [Field K] [Algebra O K] :
    Ideal.span {(a ⊗ₜ 1 : A ⊗[O] K)} ≠ ⊤ := by
  let N := A ⧸ Ideal.span {a}
  have hne : Ideal.span {a} ≠ ⊤ := ne_top_of_le_ne_top (maximalIdeal.isMaximal A).ne_top
    ((Ideal.span_singleton_le_iff_mem _).mpr ha)
  have : Nontrivial N := Ideal.Quotient.nontrivial_iff.mpr hne
  have : IsLocalRing N := .of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
  have h₁ : IsLocalHom (algebraMap A N) := IsLocalHom.of_surjective _ Ideal.Quotient.mk_surjective
  have h₂ : IsLocalHom (algebraMap O N) := by
    rw [IsScalarTower.algebraMap_eq O A N]
    infer_instance
  have h₃ : Module.FaithfullyFlat O N := .of_flat_of_isLocalHom
  have h₄ : Nontrivial (N ⊗[O] K) := inferInstance
  intro htop
  let q : A ⊗[O] K →ₐ[O] N ⊗[O] K :=
    Algebra.TensorProduct.map (Ideal.Quotient.mkₐ O (Ideal.span {a})) (AlgHom.id O K)
  have hq : q (a ⊗ₜ 1) = 0 := by
    change Algebra.TensorProduct.map _ _ (a ⊗ₜ (1 : K)) = 0
    rw [Algebra.TensorProduct.map_tmul]
    have : Ideal.Quotient.mkₐ O (Ideal.span {a}) a = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self a)
    rw [this, TensorProduct.zero_tmul]
  have hle : Ideal.span {(a ⊗ₜ 1 : A ⊗[O] K)} ≤ RingHom.ker q :=
    (Ideal.span_singleton_le_iff_mem _).mpr hq
  have h₅ : (1 : A ⊗[O] K) ∈ RingHom.ker q := hle (htop ▸ trivial)
  have h₆ : q 1 = 0 := h₅
  rw [map_one] at h₆
  exact one_ne_zero h₆

end Coordinates

section Main

variable {O A K : Type u} [CommRing O] [IsLocalRing O] [CommRing A] [IsLocalRing A] [Algebra O A]
  [IsLocalHom (algebraMap O A)] [Field K] [IsAlgClosed K] [Algebra O K] {I κ : Type} [Fintype I]
  [Finite κ] (a : I → A) (ha : ∀ i, a i ∈ maximalIdeal A) (h : κ → A)
  (hA : @Algebra.WeaklyEtale _ A _ _ (coordinateHom (O := O) (Sum.elim a h)).toAlgebra)
  {S : Scheme.{u}} (m : Spec (.of O) ⟶ S) [WeaklyEtale m]

include ha hA in
/-- **XIII 5.5, the tameness hypothesis in terms of discrete valuation rings.** Let `A` be weakly étale
over `O[tᵢ, u_k]` (`tᵢ ↦ aᵢ ∈ 𝔪_A`), `O → K` a map to an algebraically closed field and `V₁` an étale
covering of `U₁ = D(∏ aᵢ)` which is tamely ramified along the complement at the geometric point
`Spec K ⟶ Spec O ⟶ S`. Suppose that `V₁` is the inverse image of an étale covering `V₀` of an open subset
of `Spec B₀`. For each `j` there is a local ring `D` of `A ⊗_O K`, a discrete valuation ring which is
weakly étale over `K[tᵢ, u_k]` with uniformizer `t_j`, over which `Γ(V₀)` is tamely ramified. -/
theorem exists_isTameAtLocalRing_of_coordinates {U₁ : (Spec (.of A)).Opens}
    (hU : U₁ = PrimeSpectrum.basicOpen (∏ i, a i)) (V₁ : FEt (U₁ : Scheme.{u}))
    (hV : haveI : Etale V₁.hom := V₁.prop.2
      IsTamelyRamifiedSheafAt (Spec.map (CommRingCat.ofHom (algebraMap O A)) ≫ m)
        (U₁ : Set (Spec (.of A)))ᶜ U₁ ((Scheme.etaleYoneda _).obj (Scheme.Etale.mk V₁.hom)) K
        (Spec.map (CommRingCat.ofHom (algebraMap O K)) ≫ m)) {B₀ : Type u} [CommRing B₀] (β : B₀ →+* A)
    {b₀ : B₀} {U₀ : (Spec (.of B₀)).Opens} (hU₀ : U₀ = PrimeSpectrum.basicOpen b₀)
    (V₀ : FEt (U₀ : Scheme.{u})) (u : (U₁ : Scheme.{u}) ⟶ U₀)
    (hu : u ≫ U₀.ι = U₁.ι ≫ Spec.map (CommRingCat.ofHom β)) (eV : V₁ ≅ (FEt.pullback u).obj V₀)
    (j : I) :
    letI : Algebra B₀ Γ(V₀.left, ⊤) :=
      ((Scheme.ΓSpecIso (.of B₀)).inv ≫ (V₀.hom ≫ U₀.ι).appTop).hom.toAlgebra
    ∃ (D : Type u) (_ : CommRing D) (_ : IsDomain D) (_ : IsDiscreteValuationRing D)
      (τ : A ⊗[O] K →+* D) (d : MvPolynomial (I ⊕ κ) K →+* D),
      (∀ x, d (MvPolynomial.C x) = τ (1 ⊗ₜ x)) ∧
      (∀ v, d (MvPolynomial.X v) = τ (Sum.elim a h v ⊗ₜ 1)) ∧
      @Algebra.WeaklyEtale _ D _ _ d.toAlgebra ∧
      maximalIdeal D = Ideal.span {d (MvPolynomial.X (Sum.inl j))} ∧
      (maximalIdeal D).comap d = Ideal.span {MvPolynomial.X (Sum.inl j)} ∧
      IsTameAtLocalRing Γ(V₀.left, ⊤) ((τ.comp (algebraMap A (A ⊗[O] K))).comp β) := by
  classical
  let T := A ⊗[O] K
  let PK := MvPolynomial (I ⊕ κ) K
  let x : I ⊕ κ → A := Sum.elim a h
  let _ : Algebra PK T := (fibreCoordinateHom (O := O) x K).toAlgebra
  have hT : Algebra.WeaklyEtale PK T := weaklyEtale_fibreCoordinates x hA K
  have hTX (v : I ⊕ κ) : algebraMap PK T (MvPolynomial.X v) = x v ⊗ₜ 1 := MvPolynomial.eval₂_X _ _ _
  have hTC (c : K) : algebraMap PK T (MvPolynomial.C c) = 1 ⊗ₜ c := MvPolynomial.eval₂_C _ _ _
  -- a prime `𝔶` minimal over `a j`
  have hfl : Module.Flat O (A ⧸ Ideal.span {a j}) :=
    flat_quotient_span_coordinate x hA.flat (Sum.inl j)
  have hne : Ideal.span {(a j ⊗ₜ 1 : T)} ≠ ⊤ := span_tmul_ne_top (a j) (ha j) K
  obtain ⟨M, hM, hMle⟩ := Ideal.exists_le_maximal _ hne
  have hMp : M.IsPrime := hM.isPrime
  obtain ⟨𝔶, h𝔶min, -⟩ := Ideal.exists_minimalPrimes_le hMle
  have h𝔶p : 𝔶.IsPrime := h𝔶min.1.1
  have haj : (a j ⊗ₜ 1 : T) ∈ 𝔶 := h𝔶min.1.2 (Ideal.mem_span_singleton_self _)
  have hmin (z : Ideal T) (hz : z.IsPrime) (haz : (a j ⊗ₜ 1 : T) ∈ z) (hle : z ≤ 𝔶) : z = 𝔶 :=
    le_antisymm hle (h𝔶min.2 ⟨hz, (Ideal.span_singleton_le_iff_mem _).mpr haz⟩ hle)
  have hcomap : 𝔶.comap (algebraMap PK T) = Ideal.span {MvPolynomial.X (Sum.inl j)} := by
    refine Algebra.WeaklyEtale.comap_eq_of_minimal 𝔶 ?_ fun z hz hzx hle ↦ ?_
    · rw [hTX]
      exact haj
    · rw [hTX] at hzx
      exact hmin z hz hzx hle
  have hprod : ((∏ i, a i) ⊗ₜ 1 : T) = ∏ i, (a i ⊗ₜ 1 : T) :=
    map_prod (algebraMap A T) a Finset.univ
  have hprodX : ((∏ i, a i) ⊗ₜ 1 : T) =
      algebraMap PK T (∏ i, MvPolynomial.X (Sum.inl i)) := by
    rw [hprod, map_prod]
    exact Finset.prod_congr rfl fun i _ ↦ (hTX (Sum.inl i)).symm
  have hmin' (z : Ideal T) (hz : z.IsPrime) (haz : ((∏ i, a i) ⊗ₜ 1 : T) ∈ z) (hle : z ≤ 𝔶) : z = 𝔶 := by
    rw [hprod] at haz
    obtain ⟨i, -, hi⟩ := (Ideal.IsPrime.prod_mem_iff (hp := hz)).mp haz
    have h₁ : (MvPolynomial.X (Sum.inl i) : PK) ∈ 𝔶.comap (algebraMap PK T) := by
      rw [Ideal.mem_comap, hTX]
      exact hle hi
    rw [hcomap, Ideal.mem_span_singleton, MvPolynomial.X_dvd_X, Sum.inl.injEq] at h₁
    subst h₁
    exact hmin z hz hi hle
  have hprodmem : ((∏ i, a i) ⊗ₜ 1 : T) ∈ 𝔶 := by
    rw [hprod]
    exact (Ideal.IsPrime.prod_mem_iff (hp := h𝔶p)).mpr ⟨j, Finset.mem_univ j, haj⟩
  obtain ⟨D, _, _, _, hloc, hD⟩ := exists_isTameAtLocalRing_of_isTamelyRamifiedSheafAt m hU V₁ hV 𝔶
    hprodmem hmin' β hU₀ V₀ u hu eV
  -- `D` is a discrete valuation ring
  let d : PK →+* D := (algebraMap T D).comp (algebraMap PK T)
  let _ : Algebra PK D := d.toAlgebra
  have hst : IsScalarTower PK T D := .of_algebraMap_eq fun _ ↦ rfl
  have hTD : Algebra.WeaklyEtale T D :=
    (weaklyEtale_of_isLocalization_etale_filteredColimit.{u, u, u} T).1 D 𝔶.primeCompl
  have hPD : Algebra.WeaklyEtale PK D := .trans PK T D
  have hDm : (maximalIdeal D).comap (algebraMap PK D) = Ideal.span {MvPolynomial.X (Sum.inl j)} := by
    rw [IsScalarTower.algebraMap_eq PK T D, ← Ideal.comap_comap]
    refine Eq.trans (congrArg _ ?_) hcomap
    exact IsLocalization.AtPrime.under_maximalIdeal D 𝔶
  obtain ⟨hdom, hdvr, hmax⟩ := Algebra.WeaklyEtale.exists_isDiscreteValuationRing_of_comap hDm
  have hinj : Function.Injective (algebraMap PK D) := by
    have : Module.IsTorsionFree PK D := inferInstance
    exact Module.isTorsionFree_iff_algebraMap_injective.mp this
  have hne0 : algebraMap T D ((∏ i, a i) ⊗ₜ 1) ≠ 0 := by
    rw [hprodX, ← IsScalarTower.algebraMap_apply PK T D]
    refine (map_ne_zero_iff _ hinj).mpr (Finset.prod_ne_zero_iff.mpr fun i _ ↦ MvPolynomial.X_ne_zero _)
  refine ⟨D, inferInstance, hdom, hdvr, algebraMap T D, d, fun c ↦ congrArg (algebraMap T D) (hTC c),
    fun v ↦ congrArg (algebraMap T D) (hTX v), hPD, hmax, hDm, hD hne0⟩

end Main

end SGA.SGA1.ExposeXIII
