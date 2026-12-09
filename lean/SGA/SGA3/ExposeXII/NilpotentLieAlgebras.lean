/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeXIX.RootDecomposition

/-!
# SGA 3, Exposé XII, 4.9: nilpotent Lie algebras and maximal tori

Let `T = D(Γ) → G = Spec A` be given by a map of bialgebras `φ : A → R[Γ]`.
* The Lie algebra `𝔤` of `G` is the module of derivations at the unit `A → R`. Its bracket is
  `[D, X] = D X - X D` for the convolution product (`LieAffineScheme.lieEquiv_bracket`).
* The Lie algebra of `T` is the module of derivations at the unit `δ : R[Γ] → R`, that is, the
  additive maps `Γ → R`. Its image in `𝔤` is `δ ∘ φ`.

* `convCommutator_of_mem_weightSpace`: for `X ∈ 𝔤^α`, `[δ ∘ φ, X] = δ(α) X`. This is SGA's remark
  that the `ad(t)`, `t ∈ Lie(T)`, are semisimple. The proof compares the `ε`-parts of
  `Ad(1 + εδ) X = (1 + εδ(α)) X` over the dual numbers.
* `pointDerivation_eq_zero_of_isNilpotent`: over a field, if the roots generate `Γ` and every
  `ad(D)` is nilpotent on `𝔤`, then `Lie(T) = 0`.
* `eq_one_of_isNilpotent`: **4.9**, the main step. If moreover `Γ` is free (`T` is a torus), then
  `T` is trivial.
* `lieTransport_bracket`, `eq_one_of_isNilpotent_lie`: the same for a group scheme `G ≅ Spec C`,
  with `Lie(G)` nilpotent for its own bracket.

SGA's statement: if `G` is smooth, connected and affine over an algebraically closed field, with
trivial reductive centre and nilpotent Lie algebra, then `G` is unipotent. SGA's proof:
1. A maximal torus `T` acts faithfully on `𝔤` (4.7 d)).
2. The `ad(t)` are semisimple and nilpotent, so `Lie(T) = 0`.
3. Hence `T = 1`, and BIBLE gives that `G` is unipotent.

Differences from SGA:
* The hypothesis "trivial reductive centre" is replaced by "the roots generate `Γ`". For a maximal
  torus these are the same, by XII 4.8 (`ExposeXIX.isReductiveCentre_of_roots_of_field`).
* "Nilpotent" is stated as: every `ad(D)` of the convolution bracket is nilpotent.
* The conclusion is `T = 1`. The last step, "reductive rank `0` implies unipotent", is not
  assembled here.
-/

universe u

open WithConv TensorProduct HopfAdjoint

namespace SGA.SGA3.ExposeXII

/-- In a ring `W` over `S`, for `e ∈ S` with `e² = 0`: conjugating by `1 + e L` adds `e [L, X]`. -/
lemma conj_one_add_smul {S W : Type*} [CommRing S] [Ring W] [Module S W] [IsScalarTower S W W]
    [SMulCommClass S W W] {e : S} (he : e * e = 0) (L X Ginv : W) (h : (1 + e • L) * Ginv = 1) :
    (1 + e • L) * X * Ginv = X + e • (L * X - X * L) := by
  have hsq (Y Z : W) : (e • Y) * (e • Z) = 0 := by
    rw [smul_mul_smul_comm, he, zero_smul]
  have h2 : (1 - e • L) * (1 + e • L) = 1 := by
    rw [sub_mul, one_mul, mul_add, mul_one, hsq, add_zero, add_sub_cancel_right]
  have hG : Ginv = 1 - e • L := by
    calc Ginv = (1 - e • L) * (1 + e • L) * Ginv := by rw [h2, one_mul]
      _ = 1 - e • L := by rw [mul_assoc, h, mul_one]
  have h3 : (e • L) * X * (e • L) = 0 := by
    rw [smul_mul_assoc, hsq]
  rw [hG]
  simp only [mul_sub, mul_one, add_mul, one_mul]
  rw [h3, smul_mul_assoc, mul_smul_comm, smul_sub]
  abel

variable {R A Γ : Type u} [CommRing R] [CommRing A] [HopfAlgebra R A] [CommGroup Γ]
  (φ : A →ₐc[R] MonoidAlgebra R Γ)

local notation "DN" => TrivSqZeroExt R R

theorem convCommutator_of_mem_weightSpace {α : Γ} {X : pointDerivations R A R}
    (hX : X ∈ weightSpace φ α) {δ : MonoidAlgebra R Γ →ₗ[R] R}
    (hδ : δ ∈ pointDerivations R (MonoidAlgebra R Γ) R) :
    (toConv (δ ∘ₗ (φ : A →ₗ[R] MonoidAlgebra R Γ)) * toConv X.1 -
      toConv X.1 * toConv (δ ∘ₗ (φ : A →ₗ[R] MonoidAlgebra R Γ))).ofConv =
      δ (MonoidAlgebra.single α 1) • X.1 := by
  set D' := δ ∘ₗ (φ : A →ₗ[R] MonoidAlgebra R Γ)
  set t := dualPointAlgHom hδ
  set g : A →ₐ[R] DN := t.comp (φ : A →ₐ[R] MonoidAlgebra R Γ)
  have h := (mem_weightSpace_iff φ α X).1 hX DN t
  have hg : g.toLinearMap = dualPoint D' := by
    refine LinearMap.ext fun a ↦ TrivSqZeroExt.ext ?_ ?_
    · change (dualPoint δ (φ a)).fst = (dualPoint D' a).fst
      rw [fst_dualPoint, fst_dualPoint, CoalgHomClass.counit_comp_apply]
    · rfl
  set e : DN := TrivSqZeroExt.inr 1
  set L : WithConv (A →ₗ[R] DN) := toConv ((TrivSqZeroExt.inlAlgHom R R R).toLinearMap ∘ₗ D')
  set X' : WithConv (A →ₗ[R] DN) := toConv (Algebra.linearMap R DN ∘ₗ X.1)
  have he : e * e = 0 := TrivSqZeroExt.inr_mul_inr R 1 1
  have hG : toConv g.toLinearMap = 1 + e • L := by rw [hg, toConv_dualPoint]
  have hconj : toConv (conj g (Algebra.linearMap R DN ∘ₗ X.1)) = X' + e • (L * X' - X' * L) := by
    rw [toConv_conj, hG]
    exact conj_one_add_smul he L X' _ (by rw [← hG]; exact mul_comp_antipode g)
  have key : X' + e • (L * X' - X' * L) =
      toConv (t (MonoidAlgebra.single α 1) • (Algebra.linearMap R DN ∘ₗ X.1)) := by
    rw [← hconj]
    exact congrArg toConv h
  have hfst (P Q : WithConv (A →ₗ[R] DN)) (a : A) : ((P * Q).ofConv a).fst =
      (toConv ((TrivSqZeroExt.fstHom R R R).toLinearMap ∘ₗ P.ofConv) *
        toConv ((TrivSqZeroExt.fstHom R R R).toLinearMap ∘ₗ Q.ofConv)).ofConv a :=
    congr($(LinearMap.algHom_comp_convMul_distrib (TrivSqZeroExt.fstHom R R R) P Q) a)
  have hL : (TrivSqZeroExt.fstHom R R R).toLinearMap ∘ₗ L.ofConv = D' := by
    ext a; rfl
  have hX' : (TrivSqZeroExt.fstHom R R R).toLinearMap ∘ₗ X'.ofConv = X.1 := by
    ext a; rfl
  have ht : t (MonoidAlgebra.single α 1) =
      1 + TrivSqZeroExt.inr (δ (MonoidAlgebra.single α 1)) := by
    refine TrivSqZeroExt.ext ?_ ?_
    · change (dualPoint δ (MonoidAlgebra.single α 1)).fst = _
      rw [fst_dualPoint, MonoidAlgebra.counit_single]
      simp
    · change (dualPoint δ (MonoidAlgebra.single α 1)).snd = _
      rw [snd_dualPoint]
      simp
  refine LinearMap.ext fun a ↦ ?_
  have ka := congr((($key).ofConv a).snd)
  rw [ht] at ka
  have hX'a : X'.ofConv a = TrivSqZeroExt.inl (X.1 a) := rfl
  have he1 : e.fst = 0 := rfl
  have he2 : e.snd = 1 := rfl
  simp only [ofConv_add, ofConv_smul, LinearMap.add_apply, LinearMap.smul_apply,
    TrivSqZeroExt.snd_add, smul_eq_mul, TrivSqZeroExt.snd_mul, hX'a, he1, he2,
    TrivSqZeroExt.snd_inl, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_one, TrivSqZeroExt.snd_one,
    TrivSqZeroExt.snd_inr, TrivSqZeroExt.fst_inr, zero_mul, zero_add, op_smul_eq_mul, one_mul,
    add_zero] at ka
  rw [ofConv_sub, LinearMap.sub_apply, TrivSqZeroExt.fst_sub, hfst, hfst, hL, hX',
    LinearMap.comp_apply, Algebra.linearMap_apply, TrivSqZeroExt.algebraMap_eq_inl,
    TrivSqZeroExt.snd_inl, TrivSqZeroExt.fst_inl, zero_add] at ka
  rw [ofConv_sub, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, ka, mul_comm]


omit [CommGroup Γ] in
lemma commutator_add {W : Type*} [Ring W] (d x y : W) :
    d * (x + y) - (x + y) * d = (d * x - x * d) + (d * y - y * d) := by
  rw [mul_add, add_mul]
  abel

omit [CommGroup Γ] in
lemma commutator_smul {S W : Type*} [CommRing S] [Ring W] [Module S W] [IsScalarTower S W W]
    [SMulCommClass S W W] (c : S) (d x : W) : d * (c • x) - (c • x) * d = c • (d * x - x * d) := by
  rw [mul_smul_comm, smul_mul_assoc, smul_sub]

/-- The convolution commutator `X ↦ D X - X D` on `A → R`. -/
noncomputable def convAd (D : A →ₗ[R] R) : (A →ₗ[R] R) →ₗ[R] (A →ₗ[R] R) where
  toFun X := (toConv D * toConv X - toConv X * toConv D).ofConv
  map_add' X Y := congrArg ofConv (commutator_add (toConv D) (toConv X) (toConv Y))
  map_smul' c X := congrArg ofConv (commutator_smul c (toConv D) (toConv X))

variable {φ} in
lemma convAd_iterate_of_mem_weightSpace {α : Γ} {X : pointDerivations R A R}
    (hX : X ∈ weightSpace φ α) {δ : MonoidAlgebra R Γ →ₗ[R] R}
    (hδ : δ ∈ pointDerivations R (MonoidAlgebra R Γ) R) (n : ℕ) :
    (convAd (δ ∘ₗ (φ : A →ₗ[R] MonoidAlgebra R Γ)))^[n] X.1 =
      δ (MonoidAlgebra.single α 1) ^ n • X.1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, map_smul, pow_succ, mul_smul]
    congr 1
    exact convCommutator_of_mem_weightSpace φ hX hδ

/-- The additive map `Γ → R`, `γ ↦ δ(γ)`, of a derivation at the unit of `R[Γ]`. -/
lemma pointDerivation_single_mul {δ : MonoidAlgebra R Γ →ₗ[R] R}
    (hδ : δ ∈ pointDerivations R (MonoidAlgebra R Γ) R) (γ γ' : Γ) :
    δ (MonoidAlgebra.single (γ * γ') 1) =
      δ (MonoidAlgebra.single γ 1) + δ (MonoidAlgebra.single γ' 1) := by
  have h := hδ (MonoidAlgebra.single γ 1) (MonoidAlgebra.single γ' 1)
  rw [MonoidAlgebra.single_mul_single, one_mul, MonoidAlgebra.counit_single,
    MonoidAlgebra.counit_single, Algebra.algebraMap_self, RingHom.id_apply] at h
  rw [h, Bialgebra.counit_one, one_mul, one_mul, add_comm]

/-- **XII 4.9**, the algebraic core: let `T = D(Γ) → G = Spec A` be given by `φ`, over a field `k`.
If the roots generate `Γ` and every `ad(D)` is nilpotent on the Lie algebra `𝔤` of `G`, then every
derivation at the unit of `k[Γ]` (every element of the Lie algebra of `T`) is zero. -/
theorem pointDerivation_eq_zero_of_isNilpotent {k : Type u} [Field k] [HopfAlgebra k A]
    (ψ : A →ₐc[k] MonoidAlgebra k Γ) (hgen : Subgroup.closure (ExposeXIX.roots ψ) = ⊤)
    (hnil : ∀ D ∈ pointDerivations k A k, ∀ X ∈ pointDerivations k A k,
      ∃ n, (convAd D)^[n] X = 0)
    {δ : MonoidAlgebra k Γ →ₗ[k] k} (hδ : δ ∈ pointDerivations k (MonoidAlgebra k Γ) k) :
    δ = 0 := by
  have hD' : δ ∘ₗ (ψ : A →ₗ[k] MonoidAlgebra k Γ) ∈ pointDerivations k A k := by
    intro a b
    change δ (ψ (a * b)) = _ * δ (ψ b) + _ * δ (ψ a)
    rw [map_mul, hδ, CoalgHomClass.counit_comp_apply, CoalgHomClass.counit_comp_apply]
  have hroot (α : Γ) (hα : α ∈ ExposeXIX.roots ψ) : δ (MonoidAlgebra.single α 1) = 0 := by
    obtain ⟨X, hX, hX0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hα.2
    obtain ⟨n, hn⟩ := hnil _ hD' X.1 X.2
    rw [convAd_iterate_of_mem_weightSpace hX hδ n] at hn
    have hX1 : X.1 ≠ 0 := fun h ↦ hX0 (Subtype.ext h)
    exact eq_zero_of_pow_eq_zero (smul_eq_zero.mp hn |>.resolve_right hX1)
  have hone : δ (MonoidAlgebra.single 1 1) = 0 := by
    have h := pointDerivation_single_mul hδ (1 : Γ) 1
    rw [mul_one] at h
    exact left_eq_add.mp h
  have hall (γ : Γ) : δ (MonoidAlgebra.single γ 1) = 0 := by
    have hγ : γ ∈ Subgroup.closure (ExposeXIX.roots ψ) := hgen ▸ Subgroup.mem_top γ
    induction hγ using Subgroup.closure_induction with
    | mem x hx => exact hroot x hx
    | one => exact hone
    | mul x y _ _ hx hy => rw [pointDerivation_single_mul hδ, hx, hy, add_zero]
    | inv x _ hx =>
      have h := pointDerivation_single_mul hδ x⁻¹ x
      rw [inv_mul_cancel, hone, hx, add_zero] at h
      exact h.symm
  refine LinearMap.ext fun x ↦ ?_
  induction x using MonoidAlgebra.induction_linear with
  | zero => rw [map_zero, map_zero]
  | add x y hx hy => rw [map_add, hx, hy, map_add]
  | single γ c =>
    rw [show (MonoidAlgebra.single γ c : MonoidAlgebra k Γ) = c • MonoidAlgebra.single γ 1 by
      rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one], map_smul, hall, smul_zero,
      LinearMap.zero_apply]


section TorusDerivations

variable {k : Type u} [Field k]

/-- The derivation at the unit `c γ ↦ c f(γ)` of `k[Γ]`, for an additive `f : Γ → k`. -/
noncomputable def derivOfAdd (f : Additive Γ →+ k) : MonoidAlgebra k Γ →ₗ[k] k :=
  Finsupp.linearCombination k (fun γ ↦ f (Additive.ofMul γ)) ∘ₗ
    (MonoidAlgebra.coeffLinearEquiv k).toLinearMap

omit [CommRing A] [HopfAlgebra R A] in
lemma derivOfAdd_single (f : Additive Γ →+ k) (γ : Γ) (c : k) :
    derivOfAdd f (MonoidAlgebra.single γ c) = c * f (Additive.ofMul γ) := by
  change Finsupp.linearCombination k _ ((MonoidAlgebra.single γ c).coeff) = _
  rw [MonoidAlgebra.coeff_single, Finsupp.linearCombination_single, smul_eq_mul]

omit [CommRing A] [HopfAlgebra R A] in
lemma derivOfAdd_mem (f : Additive Γ →+ k) :
    derivOfAdd f ∈ pointDerivations k (MonoidAlgebra k Γ) k := by
  intro x y
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x x' hx hx' => simp only [add_mul, map_add, hx, hx', mul_add]; ring
  | single γ c =>
    induction y using MonoidAlgebra.induction_linear with
    | zero => simp
    | add y y' hy hy' => simp only [mul_add, map_add, hy, hy', mul_add]; ring
    | single γ' c' =>
      rw [MonoidAlgebra.single_mul_single, derivOfAdd_single, derivOfAdd_single,
        derivOfAdd_single, MonoidAlgebra.counit_single, MonoidAlgebra.counit_single,
        ofMul_mul, map_add]
      simp only [Algebra.algebraMap_self, RingHom.id_apply]
      change c * c' * _ = c * (c' * _) + c' * (c * _)
      ring

end TorusDerivations

/-- **XII 4.9**, the algebraic core: let `T = D(Γ) → G = Spec A` be given by `φ`, over a field `k`,
with `Γ` free (`T` a torus). If the roots generate `Γ` (by XII 4.8, the reductive centre of `G` is
trivial when `T` is a maximal torus) and every `ad(D)` is nilpotent on the Lie algebra `𝔤` of `G`,
then `T` is trivial. -/
theorem eq_one_of_isNilpotent {k : Type u} [Field k] [HopfAlgebra k A]
    (ψ : A →ₐc[k] MonoidAlgebra k Γ) [Module.Free ℤ (Additive Γ)]
    (hgen : Subgroup.closure (ExposeXIX.roots ψ) = ⊤)
    (hnil : ∀ D ∈ pointDerivations k A k, ∀ X ∈ pointDerivations k A k,
      ∃ n, (convAd D)^[n] X = 0) (γ : Γ) : γ = 1 := by
  by_contra hγ
  let b := Module.Free.chooseBasis ℤ (Additive Γ)
  have hne : Additive.ofMul γ ≠ 0 := hγ
  obtain ⟨i, hi⟩ : ∃ i, b.repr (Additive.ofMul γ) i ≠ 0 := by
    by_contra h
    push Not at h
    exact hne (b.repr.injective (Finsupp.ext fun i ↦ by simpa using h i))
  let f : Additive Γ →+ k := (Int.castAddHom k).comp (b.coord i).toAddMonoidHom
  have hf : derivOfAdd f = 0 := pointDerivation_eq_zero_of_isNilpotent ψ hgen hnil
    (derivOfAdd_mem f)
  have h1 := congr($hf (MonoidAlgebra.single (Additive.toMul (b i)) 1))
  rw [derivOfAdd_single, one_mul, LinearMap.zero_apply] at h1
  simp [f] at h1

section Transport

open CategoryTheory Opposite AlgebraicGeometry LieAffineScheme ExposeXIX
open SGA.SGA3.ExposeIX (specGrp)

variable {k : Type u} [CommRing k] {G : Grp (Over (Spec (.of k)))}
  {C : Type u} [CommRing C] [HopfAlgebra k C]

/-- The transport `𝔤 ≃ Der_k(C, k)` given by `G ≅ Spec C` takes the bracket of `Lie(G)` to the
commutator of the convolution product. -/
theorem lieTransport_bracket (eG : G ≅ specGrp k C) (x y : GroupLie G) :
    (lieTransport eG ⁅x, y⁆).1 = convAd (lieTransport eG x).1 (lieTransport eG y).1 := by
  rw [lieTransport_apply, lieTransport_apply, lieTransport_apply, Lie.mapHom_bracket]
  set a := Lie.mapHom (yonedaIsoSpec eG).hom x
  set b := Lie.mapHom (yonedaIsoSpec eG).hom y
  change (baseRingEquiv k).symm.toLinearMap ∘ₗ (lieEquiv ⁅a, b⁆).1 =
    (toConv ((baseRingEquiv k).symm.toLinearMap ∘ₗ (lieEquiv a).1) *
      toConv ((baseRingEquiv k).symm.toLinearMap ∘ₗ (lieEquiv b).1) -
      toConv ((baseRingEquiv k).symm.toLinearMap ∘ₗ (lieEquiv b).1) *
      toConv ((baseRingEquiv k).symm.toLinearMap ∘ₗ (lieEquiv a).1)).ofConv
  rw [lieEquiv_bracket, ofConv_sub, LinearMap.comp_sub]
  have h (P Q : WithConv (C →ₗ[k] (structureRing (Spec (.of k))).obj (op (base k)))) :
      (baseRingEquiv k).symm.toLinearMap ∘ₗ (P * Q).ofConv =
        (toConv ((baseRingEquiv k).symm.toLinearMap ∘ₗ P.ofConv) *
          toConv ((baseRingEquiv k).symm.toLinearMap ∘ₗ Q.ofConv)).ofConv :=
    LinearMap.algHom_comp_convMul_distrib (baseRingEquiv k).symm.toAlgHom P Q
  rw [h, h, ofConv_sub]

/-- If every `ad(x)` is nilpotent on `Lie(G)`, every `ad(D)` is nilpotent on `Der_k(C, k)`. -/
theorem convAd_nilpotent (eG : G ≅ specGrp k C)
    (hnil : ∀ x y : GroupLie G, ∃ n, (fun z ↦ ⁅x, z⁆)^[n] y = 0) :
    ∀ D ∈ pointDerivations k C k, ∀ X ∈ pointDerivations k C k, ∃ n, (convAd D)^[n] X = 0 := by
  intro D hD X hX
  set x := (lieTransport eG).symm ⟨D, hD⟩
  set y := (lieTransport eG).symm ⟨X, hX⟩
  have hx : (lieTransport eG x).1 = D := by simp [x]
  have hy : (lieTransport eG y).1 = X := by simp [y]
  obtain ⟨n, hn⟩ := hnil x y
  refine ⟨n, ?_⟩
  have key (m : ℕ) : (convAd D)^[m] X = (lieTransport eG ((fun z ↦ ⁅x, z⁆)^[m] y)).1 := by
    induction m with
    | zero => exact hy.symm
    | succ m ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, lieTransport_bracket, hx]
  rw [key, hn, map_zero]
  rfl

end Transport

/-- **XII 4.9**, the main step for a group scheme: let `G ≅ Spec C` over a field `k`, and let
`ψ : C → k[Γ]` be a homomorphism `T = D(Γ) → G`, with `Γ` free. If the roots generate `Γ` and
`Lie(G)` is nilpotent (every `ad(x)` is nilpotent), then `T` is trivial. -/
theorem eq_one_of_isNilpotent_lie {k : Type u} [Field k]
    {G : CategoryTheory.Grp (CategoryTheory.Over (AlgebraicGeometry.Spec (.of k)))} {C : Type u}
    [CommRing C] [HopfAlgebra k C] (eG : G ≅ ExposeIX.specGrp k C)
    (ψ : C →ₐc[k] MonoidAlgebra k Γ) [Module.Free ℤ (Additive Γ)]
    (hgen : Subgroup.closure (ExposeXIX.roots ψ) = ⊤)
    (hnil : ∀ x y : ExposeXIX.GroupLie G, ∃ n, (fun z ↦ ⁅x, z⁆)^[n] y = 0) (γ : Γ) : γ = 1 :=
  eq_one_of_isNilpotent ψ hgen (convAd_nilpotent eG hnil) γ

end SGA.SGA3.ExposeXII
