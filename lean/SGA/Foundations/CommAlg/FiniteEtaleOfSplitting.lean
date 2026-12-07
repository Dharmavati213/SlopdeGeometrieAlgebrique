/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.RingTheory.Etale.Descent
import Mathlib.RingTheory.Etale.Locus
import Mathlib.RingTheory.Etale.Pi
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# Finite étale algebras split by flat local base change

Let `A` be a ring, `R` an `A`-algebra and `ι : M →ₗ[A] R` an `A`-linear map from a finite
`A`-module. A *local splitting* of `ι` at a maximal ideal `𝔪` (`LinearMap.LocalSplitting`) is a
flat local `A`-algebra `B` with `𝔪 B ⊆ 𝔪_B`, a finite type `T` and `A`-algebra maps
`γ_t : R → B` such that `B ⊗_A M → B^T`, `b ⊗ m ↦ (b γ_t(ι m))_t`, is bijective.

If `ι` has a local splitting at every maximal ideal, then (`A` noetherian):

* `ι` is injective (`LinearMap.LocalSplitting.injective`): if `ι m = 0` then `1 ⊗ m = 0` in
  `B ⊗_A M`, and by flatness `B ⊗_A A m = B / Ann(m) B` vanishes, so `Ann(m) ⊄ 𝔪` for every
  maximal `𝔪` (`LinearMap.LocalSplitting.eq_zero_of_forall_one_tmul_eq_zero`);
* if its image is a subalgebra `S` of `R` (contains `1`, closed under products), then `S` is a
  finite étale `A`-algebra (`LinearMap.LocalSplitting.etale`, `LinearMap.LocalSplitting.finite`):
  `B ⊗_A S ≅ B^T` (`LinearMap.LocalSplitting.tensorAlgEquiv`) is étale over `B`, so the flat base
  changes `B ⊗_A Ω_{S/A}` and `B ⊗_A H¹(L_{S/A})` vanish, hence so do `Ω_{S/A}` and
  `H¹(L_{S/A})` (same argument as for injectivity);
* for a ring map `res : B → K` to a field, the `A`-algebra maps `S → K` are exactly the
  `res ∘ γ_t`, `t ∈ T`, each once (`LinearMap.LocalSplitting.bijective_algHom`): they are the
  `B`-algebra maps `B ⊗_A S ≅ B^T → K`, i.e. evaluations at the points of `T`.

This is the algebra behind SGA 1 XII.5.1 for projective `X`: `S = Γ(U, F)` for the coherent
algebra `F` with `F^an = p_* 𝒪_E` of a finite covering `p : E → X(ℂ)`, `B = 𝒪_{X^an,x}`,
`T = p⁻¹(x)`.

References: Stacks Project, Tags 05VM (étale descends along faithfully flat maps), 00U2.
-/

universe u

open TensorProduct

namespace LinearMap

variable {A R M : Type u} [CommRing A] [CommRing R] [Algebra A R] [AddCommGroup M] [Module A M]
  (ι : M →ₗ[A] R)

/-- A local splitting of `ι : M → R` at an ideal `𝔪` (used for maximal `𝔪`): a flat local
`A`-algebra `B` with `𝔪 B ⊆ 𝔪_B`, and `A`-algebra maps `γ_t : R → B` (`t ∈ T`, `T` finite) such
that `B ⊗_A M → B^T`, `b ⊗ m ↦ (b γ_t(ι m))_t`, is bijective. -/
structure LocalSplitting (𝔪 : Ideal A) where
  /-- The local ring. -/
  B : Type u
  [commRing : CommRing B]
  [isLocalRing : IsLocalRing B]
  [algebra : Algebra A B]
  [flat : Module.Flat A B]
  algebraMap_mem : ∀ a ∈ 𝔪, algebraMap A B a ∈ IsLocalRing.maximalIdeal B
  /-- The index set of the splitting. -/
  T : Type u
  [fintype : Fintype T]
  /-- The components of the splitting. -/
  γ : T → R →ₐ[A] B
  bijective : Function.Bijective
    (LinearMap.liftBaseChange B (LinearMap.pi fun t ↦ (γ t).toLinearMap ∘ₗ ι))

namespace LocalSplitting

attribute [instance] commRing isLocalRing algebra flat fintype

variable {ι} {𝔪 : Ideal A}

/-- A ring map `res : B → K` as an `A`-algebra map, `K` being an `A`-algebra through `res`. -/
def residueAlgHom (D : LocalSplitting ι 𝔪) {K : Type u} [CommRing K] (res : D.B →+* K) :
    letI : Algebra A K := (res.comp (algebraMap A D.B)).toAlgebra
    D.B →ₐ[A] K :=
  letI : Algebra A K := (res.comp (algebraMap A D.B)).toAlgebra
  { res with commutes' := fun _ ↦ rfl }

/-- If `B` is a flat `A`-algebra, `J ≠ ⊤` an ideal of `B` with `𝔪 B ⊆ J`, and `1 ⊗ n = 0` in
`B ⊗_A N`, then the annihilator of `n` is not contained in `𝔪`. -/
theorem torsionOf_not_le_of_one_tmul_eq_zero {B N : Type*} [CommRing B] [Algebra A B]
    [Module.Flat A B] [AddCommGroup N] [Module A N] {J : Ideal B} (hJ : J ≠ ⊤) {𝔫 : Ideal A}
    (h𝔫 : ∀ a ∈ 𝔫, algebraMap A B a ∈ J) {n : N} (hn : (1 : B) ⊗ₜ[A] n = 0) :
    ¬ Ideal.torsionOf A N n ≤ 𝔫 := by
  intro hle
  have hi : Function.Injective ((A ∙ n).subtype.lTensor B) :=
    Module.Flat.lTensor_preserves_injective_linearMap _ (Submodule.injective_subtype _)
  have h0 : (1 : B) ⊗ₜ[A] (⟨n, Submodule.mem_span_singleton_self n⟩ : A ∙ n) = 0 :=
    hi (by simpa using hn)
  let q : (A ⧸ Ideal.torsionOf A N n) →ₗ[A] B ⧸ J :=
    Submodule.liftQ _ (Algebra.linearMap A (B ⧸ J)) fun a ha ↦ by
      rw [LinearMap.mem_ker, Algebra.linearMap_apply, IsScalarTower.algebraMap_apply A B (B ⧸ J),
        Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq_zero_iff_mem]
      exact h𝔫 a (hle ha)
  let φ := q ∘ₗ (Ideal.quotTorsionOfEquivSpanSingleton A N n).symm.toLinearMap
  have hφ : φ ⟨n, Submodule.mem_span_singleton_self n⟩ = 1 := by
    have : (Ideal.quotTorsionOfEquivSpanSingleton A N n).symm
        ⟨n, Submodule.mem_span_singleton_self n⟩ = Submodule.Quotient.mk 1 := by
      rw [LinearEquiv.symm_apply_eq, Ideal.quotTorsionOfEquivSpanSingleton_apply_mk, one_smul]
    simp only [φ, q, LinearMap.comp_apply, LinearEquiv.coe_coe, this, Submodule.liftQ_apply,
      Algebra.linearMap_apply, map_one]
  have h1 := congrArg (φ.liftBaseChange B) h0
  rw [LinearMap.liftBaseChange_tmul, one_smul, hφ, map_zero] at h1
  exact hJ ((Ideal.eq_top_iff_one J).mpr (Ideal.Quotient.eq_zero_iff_mem.mp
    (by simpa using h1)))

/-- An element `n` of an `A`-module with `1 ⊗ n = 0` in every `B ⊗_A N`, for all local
splittings at maximal ideals, is zero. -/
theorem eq_zero_of_forall_one_tmul_eq_zero
    (H : ∀ 𝔪 : Ideal A, 𝔪.IsMaximal → Nonempty (LocalSplitting ι 𝔪)) {N : Type*}
    [AddCommGroup N] [Module A N] {n : N}
    (hn : ∀ (𝔪 : Ideal A) (_ : 𝔪.IsMaximal) (D : LocalSplitting ι 𝔪), (1 : D.B) ⊗ₜ[A] n = 0) :
    n = 0 := by
  rw [← Ideal.torsionOf_eq_top_iff A]
  by_contra h
  obtain ⟨𝔪, h𝔪, hle⟩ := Ideal.exists_le_maximal _ h
  obtain ⟨D⟩ := H 𝔪 h𝔪
  exact torsionOf_not_le_of_one_tmul_eq_zero (IsLocalRing.maximalIdeal.isMaximal D.B).ne_top
    D.algebraMap_mem (hn 𝔪 h𝔪 D) hle

/-- An `A`-module `N` with `B ⊗_A N = 0` for all local splittings at maximal ideals is zero. -/
theorem subsingleton_of_forall_subsingleton_tensorProduct
    (H : ∀ 𝔪 : Ideal A, 𝔪.IsMaximal → Nonempty (LocalSplitting ι 𝔪)) {N : Type*}
    [AddCommGroup N] [Module A N]
    (hN : ∀ (𝔪 : Ideal A) (_ : 𝔪.IsMaximal) (D : LocalSplitting ι 𝔪),
      Subsingleton (D.B ⊗[A] N)) :
    Subsingleton N := by
  have h (x : N) : x = 0 := eq_zero_of_forall_one_tmul_eq_zero H fun 𝔪 h𝔪 D ↦
    (hN 𝔪 h𝔪 D).elim ((1 : D.B) ⊗ₜ[A] x) 0
  exact ⟨fun x y ↦ (h x).trans (h y).symm⟩

/-- If `ι` splits at every maximal ideal, it is injective. -/
theorem injective (H : ∀ 𝔪 : Ideal A, 𝔪.IsMaximal → Nonempty (LocalSplitting ι 𝔪)) :
    Function.Injective ι := by
  rw [injective_iff_map_eq_zero]
  intro m hm
  refine eq_zero_of_forall_one_tmul_eq_zero H fun 𝔪 _ D ↦ D.bijective.injective ?_
  rw [map_zero, LinearMap.liftBaseChange_tmul, one_smul]
  funext t
  simp [hm]

variable (hone : (1 : R) ∈ LinearMap.range ι)
  (hmul : ∀ x y, x ∈ LinearMap.range ι → y ∈ LinearMap.range ι → x * y ∈ LinearMap.range ι)

/-- `ι` as a surjective `A`-linear map onto its image `S`. -/
def toRange : M →ₗ[A] (LinearMap.range ι).toSubalgebra hone hmul where
  toFun m := ⟨ι m, LinearMap.mem_range_self ι m⟩
  map_add' x y := Subtype.ext (map_add ι x y)
  map_smul' a x := Subtype.ext (map_smul ι a x)

@[simp]
theorem coe_toRange (m : M) : (toRange hone hmul m : R) = ι m := rfl

theorem surjective_toRange : Function.Surjective (toRange hone hmul) := by
  rintro ⟨_, m, rfl⟩
  exact ⟨m, rfl⟩

/-- The image of `ι` is a finite `A`-algebra. -/
theorem finite [Module.Finite A M] :
    Module.Finite A ((LinearMap.range ι).toSubalgebra hone hmul) :=
  Module.Finite.of_surjective _ (surjective_toRange hone hmul)

section Splitting

variable (D : LocalSplitting ι 𝔪)

/-- The `B`-algebra isomorphism `B ⊗_A S ≅ B^T`, `b ⊗ s ↦ (b γ_t(s))_t`, for the image `S` of
`ι`. -/
noncomputable def tensorAlgEquiv :
    D.B ⊗[A] (LinearMap.range ι).toSubalgebra hone hmul ≃ₐ[D.B] (D.T → D.B) :=
  AlgEquiv.ofBijective
    (AlgHom.liftEquiv A D.B _ (D.T → D.B)
      (AlgHom.pi fun t ↦
        (D.γ t).comp ((LinearMap.range ι).toSubalgebra hone hmul).val)) <| by
    set F := AlgHom.liftEquiv A D.B _ (D.T → D.B)
      (AlgHom.pi fun t ↦
        (D.γ t).comp ((LinearMap.range ι).toSubalgebra hone hmul).val)
    have hg : Function.Surjective ((toRange hone hmul).lTensor D.B) :=
      LinearMap.lTensor_surjective _ (surjective_toRange hone hmul)
    have hF : ∀ x, F ((toRange hone hmul).lTensor D.B x) =
        LinearMap.liftBaseChange D.B (LinearMap.pi fun t ↦ (D.γ t).toLinearMap ∘ₗ ι) x := by
      intro x
      induction x with
      | zero => simp
      | tmul b m =>
        rw [LinearMap.lTensor_tmul, AlgHom.liftEquiv_tmul, LinearMap.liftBaseChange_tmul]
        rfl
      | add x y hx hy => rw [map_add, map_add, hx, hy, map_add]
    refine ⟨fun x y hxy ↦ ?_, fun z ↦ ?_⟩
    · obtain ⟨x, rfl⟩ := hg x
      obtain ⟨y, rfl⟩ := hg y
      rw [hF, hF] at hxy
      rw [D.bijective.injective hxy]
    · obtain ⟨x, rfl⟩ := D.bijective.surjective z
      exact ⟨_, hF x⟩

@[simp]
theorem tensorAlgEquiv_tmul (b : D.B) (s : (LinearMap.range ι).toSubalgebra hone hmul) :
    D.tensorAlgEquiv hone hmul (b ⊗ₜ s) = fun t ↦ b * D.γ t s :=
  rfl

/-- `B ⊗_A S ≅ B^T` is formally étale over `B`. -/
theorem formallyEtale_tensorProduct :
    Algebra.FormallyEtale D.B (D.B ⊗[A] (LinearMap.range ι).toSubalgebra hone hmul) :=
  Algebra.FormallyEtale.of_equiv (D.tensorAlgEquiv hone hmul).symm

end Splitting

/-- If `ι` splits at every maximal ideal and its image is a subalgebra `S`, then `S` is an étale
`A`-algebra (`A` noetherian, `M` finite). -/
theorem etale [IsNoetherianRing A] [Module.Finite A M]
    (H : ∀ 𝔪 : Ideal A, 𝔪.IsMaximal → Nonempty (LocalSplitting ι 𝔪)) :
    Algebra.Etale A ((LinearMap.range ι).toSubalgebra hone hmul) := by
  set S := (LinearMap.range ι).toSubalgebra hone hmul
  have : Module.Finite A S := finite hone hmul
  have : Algebra.FinitePresentation A S :=
    Algebra.FinitePresentation.of_finiteType.mp inferInstance
  have : Algebra.FormallyEtale A S := by
    rw [Algebra.formallyEtale_iff]
    constructor
    · refine subsingleton_of_forall_subsingleton_tensorProduct H fun 𝔪 _ D ↦ ?_
      have := D.formallyEtale_tensorProduct hone hmul
      let _ : Algebra S (D.B ⊗[A] S) := Algebra.TensorProduct.rightAlgebra
      exact (KaehlerDifferential.tensorKaehlerEquivBase A D.B S (D.B ⊗[A] S)).subsingleton
    · refine subsingleton_of_forall_subsingleton_tensorProduct H fun 𝔪 _ D ↦ ?_
      have := D.formallyEtale_tensorProduct hone hmul
      exact (Algebra.tensorH1CotangentOfFlat A S D.B).subsingleton
  exact ⟨‹_›, ‹_›⟩

/-- A `B`-algebra map from `B^T` (`T` finite) to a field is `x ↦ x t` followed by `B → K`, for
some `t`. -/
theorem exists_algHom_pi_apply_eq {B K T : Type*} [CommRing B] [Field K] [Algebra B K]
    [Finite T] (G : (T → B) →ₐ[B] K) : ∃ t, ∀ x, G x = algebraMap B K (x t) := by
  classical
  have : Fintype T := Fintype.ofFinite T
  have hsum : ∑ t, G (Pi.single t 1) = 1 := by
    rw [← map_sum, ← map_one G]
    congr 1
    simpa using Finset.univ_sum_single (1 : T → B)
  obtain ⟨t, -, ht⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hsum ▸ one_ne_zero)
  have hidem : G (Pi.single t 1) = 1 := by
    have h2 : G (Pi.single t 1) * G (Pi.single t 1) = G (Pi.single t 1) * 1 := by
      rw [← map_mul, mul_one]
      congr 1
      funext t'
      by_cases h : t' = t
      · subst h; simp
      · simp [Pi.single_eq_of_ne h]
    exact mul_left_cancel₀ ht h2
  refine ⟨t, fun x ↦ ?_⟩
  have hx : x * Pi.single t 1 = algebraMap B (T → B) (x t) * Pi.single t 1 := by
    funext t'
    by_cases h : t' = t
    · subst h; simp
    · simp [Pi.single_eq_of_ne h]
  calc G x = G x * G (Pi.single t 1) := by rw [hidem, mul_one]
    _ = G (x * Pi.single t 1) := (map_mul G _ _).symm
    _ = algebraMap B K (x t) := by rw [hx, map_mul, AlgHom.commutes, hidem, mul_one]

/-- The points of the image `S` of an injective `ι` with values in a field `K`, over `A → B → K`:
the `A`-algebra maps `S → K` are the `res ∘ γ_t`, `t ∈ T`, each exactly once. (The injectivity
hypothesis is not used: `B ⊗_A S ≅ B^T` holds for any `ι` with a local splitting.) -/
theorem bijective_algHom (D : LocalSplitting ι 𝔪) (_hinj : Function.Injective ι)
    {K : Type u} [Field K] (res : D.B →+* K) :
    letI : Algebra A K := (res.comp (algebraMap A D.B)).toAlgebra
    Function.Bijective fun t : D.T ↦
      (D.residueAlgHom res).comp
        ((D.γ t).comp ((LinearMap.range ι).toSubalgebra hone hmul).val) := by
  classical
  let _ : Algebra A K := (res.comp (algebraMap A D.B)).toAlgebra
  let _ : Algebra D.B K := res.toAlgebra
  have : IsScalarTower A D.B K := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  set S := (LinearMap.range ι).toSubalgebra hone hmul
  set e := D.tensorAlgEquiv hone hmul
  have key (g : S →ₐ[A] K) (s : S) :
      g s = AlgHom.liftEquiv A D.B S K g (e.symm fun t ↦ D.γ t s) := by
    have h1 : e (1 ⊗ₜ s) = fun t ↦ D.γ t s :=
      (tensorAlgEquiv_tmul hone hmul D 1 s).trans (by simp)
    rw [← h1, e.symm_apply_apply, AlgHom.liftEquiv_tmul, one_smul]
  have hres (t : D.T) (s : S) : (D.residueAlgHom res).comp ((D.γ t).comp S.val) s =
      algebraMap D.B K (D.γ t s) := rfl
  have hF (t : D.T) (x : D.T → D.B) : AlgHom.liftEquiv A D.B S K
      ((D.residueAlgHom res).comp ((D.γ t).comp S.val)) (e.symm x) = algebraMap D.B K (x t) := by
    have : AlgHom.liftEquiv A D.B S K ((D.residueAlgHom res).comp ((D.γ t).comp S.val)) =
        ((Algebra.ofId D.B K).comp (Pi.evalAlgHom D.B (fun _ ↦ D.B) t)).comp e.toAlgHom := by
      apply Algebra.TensorProduct.ext_ring
      ext s
      simp only [AlgHom.coe_comp, AlgHom.coe_restrictScalars', Function.comp_apply,
        Algebra.TensorProduct.includeRight_apply, AlgHom.liftEquiv_tmul, one_smul, hres,
        Pi.evalAlgHom_apply, Algebra.ofId_apply]
      exact congrArg _ (one_mul _).symm
    rw [this]
    simp
  constructor
  · intro t t' h
    by_contra hne
    have h1 := congrArg (fun g ↦ AlgHom.liftEquiv A D.B S K g (e.symm (Pi.single t 1))) h
    simp only [hF, Pi.single_eq_same, Pi.single_eq_of_ne' hne, map_one, map_zero] at h1
    exact one_ne_zero h1
  · intro g
    obtain ⟨t, ht⟩ := exists_algHom_pi_apply_eq
      ((AlgHom.liftEquiv A D.B S K g).comp e.symm.toAlgHom)
    refine ⟨t, AlgHom.ext fun s ↦ ?_⟩
    rw [hres, key g s]
    exact (ht fun t ↦ D.γ t s).symm

end LocalSplitting

end LinearMap
