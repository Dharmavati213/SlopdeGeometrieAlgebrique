/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeVIIA.HeightOneStructure
import SGA.SGA3.ExposeVIIA.LiePAlgebras

/-!
# SGA 3, Exposé VII_A, 7.4 and 8.1.2: classification of groups of height `≤ 1`

Let `R` be a ring of characteristic `p`, and `B` a commutative bialgebra over `R`. Let `I` be the augmentation ideal.

* `lieDualEquiv`: the Lie algebra of `Spec B` (right invariant derivations) is the dual of `I / I²`.
* `tautologicalLieHom`: the identity of the Lie algebra, as a homomorphism of Lie `p`-algebras to the linear forms on `B`.
* `bijective_toBialgHom`: 7.4, (iii) ⇒ (i'). If `f ^ p = 0` for all `f ∈ I` (this is "height `≤ 1`"), `I` is finitely generated, and `I / I²` is free of
  finite rank, then `B` is the algebra of functions on `G_p(L)`, where `L` is the Lie algebra of `Spec B`.
* `exists_bialgEquiv_of_field`: 8.1.2, "every group of height `≤ 1` is of the form `G_p(L)`", over a field.

SGA treats any base, and groups that are not assumed affine; over a field a group of height `≤ 1` is
affine (`isAffine_of_hasHeightLEOne`, `Frobenius`). (iv) is not done.
-/

set_option backward.isDefEq.respectTransparency.types false

open TensorProduct LieAlgebra LieAlgebra.PBW Coalgebra WithConv

namespace SGA.SGA3.ExposeVIIA

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
attribute [local instance] hopfAlgebra

universe u v

section Tautological

variable {R : Type u} [CommRing R] {B : Type v} [CommRing B] [Bialgebra R B]

/-- The linear form `ε ∘ E` of an invariant derivation `E`. -/
noncomputable def unitForm (E : rightInvariantDerivations R B) : HopfDual R B :=
  HopfDual.toDual.symm (Coalgebra.counit (R := R) ∘ₗ (E.1 : B →ₗ[R] B))

lemma unitForm_apply (E : rightInvariantDerivations R B) (b : B) : (unitForm E) b = Coalgebra.counit (R := R) (E.1 b) := rfl

lemma convolveLeft_unitForm (E : rightInvariantDerivations R B) : convolveLeft (HopfDual.toDual (unitForm E)) = (E.1 : B →ₗ[R] B) := by
  have h := congrArg (fun F : rightInvariantDerivations R B ↦ (F.1 : B →ₗ[R] B)) (pointDerivationEquiv.apply_symm_apply E)
  exact h

/-- The convolution product of two such linear forms. -/
lemma unitForm_mul_apply (E F : rightInvariantDerivations R B) (b : B) :
    (unitForm F * unitForm E) b = Coalgebra.counit (R := R) (E.1 (F.1 b)) := by
  have h := LinearMap.congr_fun (map_convolveLeft (HopfDual.toDual (unitForm F)) (HopfDual.toDual (unitForm E))) b
  rw [convolveLeft_unitForm] at h
  exact h.symm

lemma unitForm_mem (E : rightInvariantDerivations R B) : HopfDual.toDual (unitForm E) ∈ pointDerivations R B R :=
  (pointDerivationEquiv.symm E).2

variable (p : ℕ) [CharP R p] [Fact p.Prime]

lemma unitForm_pow (E : rightInvariantDerivations R B) : unitForm ((rightInvariantPStructure R B p).pow E) = unitForm E ^ p := by
  refine HopfDual.ext fun b ↦ ?_
  have h1 := convolveLeft_pow (HopfDual.toDual (unitForm E)) p
  rw [convolveLeft_unitForm] at h1
  have h2 := LinearMap.congr_fun (counit_comp_convolveLeft ((toConv (HopfDual.toDual (unitForm E))) ^ p).ofConv) b
  rw [← h1] at h2
  exact h2

variable (R) in
lemma neg_pow_char {A : Type*} [Ring A] [Algebra R A] (a : A) : (-a) ^ p = -a ^ p := by
  have hp := (Fact.out : p.Prime)
  rcases hp.eq_two_or_odd' with h | h
  · subst h
    have h2 : (2 : A) = 0 := by
      have : ((2 : ℕ) : A) = 0 := by rw [← map_natCast (algebraMap R A), CharP.cast_eq_zero, map_zero]
      exact_mod_cast this
    rw [neg_sq, eq_neg_iff_add_eq_zero, ← two_mul, h2, zero_mul]
  · exact h.neg_pow a

/-- VII_A 7.4.2: the Lie algebra of `Spec B`, as a Lie `p`-algebra of linear forms on `B`. The invariant derivation `E` corresponds to the linear form
`-ε ∘ E`. (The sign is the one of II 4.11.) -/
noncomputable def tautologicalLieHom : PLieHom (rightInvariantPStructure R B p) B where
  toLieHom :=
    { toFun E := -unitForm E
      map_add' E F := HopfDual.ext fun b ↦ by
        change -(Coalgebra.counit (R := R) (E.1 b + F.1 b)) = -Coalgebra.counit (R := R) (E.1 b) + -Coalgebra.counit (R := R) (F.1 b)
        rw [map_add, neg_add]
      map_smul' c E := HopfDual.ext fun b ↦ by
        change -(Coalgebra.counit (R := R) (c • E.1 b)) = c * -Coalgebra.counit (R := R) (E.1 b)
        rw [map_smul, smul_eq_mul, mul_neg]
      map_lie' := fun {E F} ↦ by
        rw [LieRing.of_associative_ring_bracket, neg_mul_neg, neg_mul_neg]
        refine HopfDual.ext fun b ↦ ?_
        have h1 := unitForm_mul_apply E F b
        have h2 := unitForm_mul_apply F E b
        change -(Coalgebra.counit (R := R) (E.1 (F.1 b) - F.1 (E.1 b))) = (unitForm E * unitForm F) b - (unitForm F * unitForm E) b
        rw [h1, h2, map_sub, neg_sub] }
  mem E := neg_mem (unitForm_mem E)
  map_pow E := by
    change -unitForm ((rightInvariantPStructure R B p).pow E) = (-unitForm E) ^ p
    rw [unitForm_pow, neg_pow_char R p]

lemma tautologicalLieHom_apply (E : rightInvariantDerivations R B) (b : B) :
    ((tautologicalLieHom (R := R) (B := B) p).toLieHom E) b = -Coalgebra.counit (R := R) (E.1 b) := rfl

end Tautological

section Dual

variable (R : Type u) [CommRing R] (B : Type v) [CommRing B] [Bialgebra R B]

/-- The augmentation ideal of a bialgebra. -/
noncomputable abbrev augIdeal : Ideal B := RingHom.ker (Bialgebra.counitAlgHom R B)

variable {R B}

lemma sub_counit_mem (b : B) : b - algebraMap R B (Coalgebra.counit (R := R) b) ∈ augIdeal R B := by
  rw [RingHom.mem_ker, map_sub, AlgHom.commutes]
  exact sub_self _

/-- The element `b - ε(b)` of the augmentation ideal, modulo `I²`. -/
noncomputable def toCot : B →ₗ[R] (augIdeal R B).Cotangent where
  toFun b := (augIdeal R B).toCotangent ⟨b - algebraMap R B (Coalgebra.counit (R := R) b), sub_counit_mem b⟩
  map_add' b c := by
    rw [← map_add]
    congr 1
    refine Subtype.ext ?_
    change b + c - algebraMap R B _ = (b - algebraMap R B _) + (c - algebraMap R B _)
    rw [map_add, map_add]
    ring
  map_smul' r b := by
    have h : (⟨r • b - algebraMap R B (Coalgebra.counit (R := R) (r • b)), sub_counit_mem (r • b)⟩ : augIdeal R B) =
        algebraMap R B r • ⟨b - algebraMap R B (Coalgebra.counit (R := R) b), sub_counit_mem b⟩ := by
      refine Subtype.ext ?_
      change r • b - algebraMap R B _ = algebraMap R B r * (b - algebraMap R B _)
      rw [map_smul, smul_eq_mul, map_mul, Algebra.smul_def]
      ring
    rw [h, map_smul, algebraMap_smul, RingHom.id_apply]

lemma toCot_coe (f : augIdeal R B) : toCot (R := R) f.1 = (augIdeal R B).toCotangent f := by
  change (augIdeal R B).toCotangent _ = _
  congr 1
  refine Subtype.ext ?_
  change f.1 - algebraMap R B (Coalgebra.counit (R := R) f.1) = f.1
  rw [show Coalgebra.counit (R := R) f.1 = 0 from f.2, map_zero, sub_zero]

lemma toCot_mul (b c : B) : toCot (R := R) (b * c) = Coalgebra.counit (R := R) b • toCot c + Coalgebra.counit (R := R) c • toCot b := by
  have e : toCot (R := R) (b * c) - (Coalgebra.counit (R := R) b • toCot c + Coalgebra.counit (R := R) c • toCot b) = 0 := by
    rw [← map_smul, ← map_smul, ← map_add, ← map_sub]
    change (augIdeal R B).toCotangent _ = 0
    rw [Ideal.toCotangent_eq_zero, pow_two]
    have h : ∀ x y : B, x = y → x ∈ augIdeal R B * augIdeal R B → y ∈ augIdeal R B * augIdeal R B := fun x y h hx ↦ h ▸ hx
    refine h _ _ ?_ (Ideal.mul_mem_mul (sub_counit_mem (R := R) b) (sub_counit_mem (R := R) c))
    simp only [map_sub, map_add, Bialgebra.counit_mul, Algebra.smul_def, map_mul, Bialgebra.counit_algebraMap]
    ring
  exact sub_eq_zero.mp e

/-- The derivation at the unit of a linear form on `I / I²`. -/
noncomputable def pointDerivationOfDual (ψ : Module.Dual R (augIdeal R B).Cotangent) : pointDerivations R B R :=
  ⟨ψ ∘ₗ toCot, fun b c ↦ by
    rw [LinearMap.comp_apply, toCot_mul, map_add, map_smul, map_smul]
    rfl⟩

/-- A derivation at the unit defines a linear form on `I / I²`. -/
noncomputable def dualOfPointDerivation (D : pointDerivations R B R) : Module.Dual R (augIdeal R B).Cotangent :=
  Ideal.Cotangent.lift (D.1.comp ((augIdeal R B).subtype.restrictScalars R)) fun f g ↦ by
    change D.1 (f.1 * g.1) = 0
    rw [D.2, show Coalgebra.counit (R := R) f.1 = 0 from f.2, show Coalgebra.counit (R := R) g.1 = 0 from g.2]
    simp

/-- II 4.11.4, VII_A 7.4: derivations at the unit are linear forms on `I / I²`. -/
noncomputable def pointDerivationDualEquiv : pointDerivations R B R ≃ₗ[R] Module.Dual R (augIdeal R B).Cotangent where
  toFun := dualOfPointDerivation
  map_add' D E := LinearMap.ext fun c ↦ by
    obtain ⟨f, rfl⟩ := (augIdeal R B).toCotangent_surjective c
    rfl
  map_smul' r D := LinearMap.ext fun c ↦ by
    obtain ⟨f, rfl⟩ := (augIdeal R B).toCotangent_surjective c
    rfl
  invFun := pointDerivationOfDual
  left_inv D := Subtype.ext (LinearMap.ext fun b ↦ by
    change D.1 (b - algebraMap R B (Coalgebra.counit (R := R) b)) = D.1 b
    have h1 : D.1 1 = 0 := by
      have h := D.2 1 1
      rw [mul_one, Bialgebra.counit_one, map_one (algebraMap R R), one_mul] at h
      exact left_eq_add.mp h
    rw [map_sub, Algebra.algebraMap_eq_smul_one, map_smul, h1, smul_zero, sub_zero])
  right_inv ψ := LinearMap.ext fun c ↦ by
    obtain ⟨f, rfl⟩ := (augIdeal R B).toCotangent_surjective c
    change ψ (toCot f.1) = _
    rw [toCot_coe]

/-- The Lie algebra of `Spec B` is the dual of `I / I²`. The invariant derivation `E` corresponds to the linear form `-ε ∘ E`. -/
noncomputable def lieDualEquiv : rightInvariantDerivations R B ≃ₗ[R] Module.Dual R (augIdeal R B).Cotangent :=
  (pointDerivationEquiv.symm.trans (LinearEquiv.neg R)).trans pointDerivationDualEquiv

lemma lieDualEquiv_apply (E : rightInvariantDerivations R B) (f : augIdeal R B) :
    lieDualEquiv E ((augIdeal R B).toCotangent f) = -Coalgebra.counit (R := R) (E.1 f.1) := rfl

end Dual

section Classification

variable {R : Type u} [CommRing R] (p : ℕ) [CharP R p] [Fact p.Prime] {B : Type v} [CommRing B] [Bialgebra R B]

/-- The Lie algebra of `Spec B` is free of finite rank, if `I / I²` is. -/
lemma free_finite_lie [Module.Free R (augIdeal R B).Cotangent] [Module.Finite R (augIdeal R B).Cotangent] :
    Module.Free R (rightInvariantDerivations R B) ∧ Module.Finite R (rightInvariantDerivations R B) :=
  ⟨Module.Free.of_equiv lieDualEquiv.symm, Module.Finite.equiv lieDualEquiv.symm⟩

/-- VII_A 7.4, (iii) ⇒ (i'): let `B` be a commutative bialgebra over a ring `R` of characteristic `p`, with augmentation ideal `I`. Suppose that `f ^ p = 0`
for all `f ∈ I` (SGA: `Spec B` is of height `≤ 1`), that `I` is finitely generated (SGA: `B` is of finite type), and that `I / I²` is free of finite rank
(SGA: locally free). Then the homomorphism of VII_A 7.2 defined by the identity of the Lie algebra is an isomorphism: `B` is the algebra of functions on
`G_p(L)`, where `L` is the Lie algebra of `Spec B`. -/
theorem bijective_toBialgHom (hB : ∀ f ∈ augIdeal R B, f ^ p = 0) (hfg : (augIdeal R B).FG) [Module.Free R (augIdeal R B).Cotangent]
    [Module.Finite R (augIdeal R B).Cotangent] :
    haveI := (free_finite_lie (R := R) (B := B)).1
    haveI := (free_finite_lie (R := R) (B := B)).2
    Function.Bijective (tautologicalLieHom (R := R) (B := B) p).toBialgHom := by
  have h1 := (free_finite_lie (R := R) (B := B)).1
  have h2 := (free_finite_lie (R := R) (B := B)).2
  have hnt : Nontrivial R := nontrivial_of_charP R p
  let P := rightInvariantPStructure R B p
  let θ : B →ₐc[R] Functions P := (tautologicalLieHom (R := R) (B := B) p).toBialgHom
  let ω := Module.finBasis R (augIdeal R B).Cotangent
  let b : Module.Basis _ R (rightInvariantDerivations R B) := ω.dualBasis.map (lieDualEquiv (R := R) (B := B)).symm
  choose τ hτ using fun i ↦ (augIdeal R B).toCotangent_surjective (ω i)
  have hb (i k) : -Coalgebra.counit (R := R) ((b k).1 (τ i).1) = if i = k then 1 else 0 := by
    rw [← lieDualEquiv_apply, hτ, Module.Basis.map_apply, LinearEquiv.apply_symm_apply, Module.Basis.dualBasis_apply, Module.Basis.repr_self,
      Finsupp.single_apply]
  let t : Fin _ → Functions P := fun i ↦ θ (τ i).1
  have ht (i) : t i ∈ augmentation P := by
    change (θ (τ i).1) 1 = 0
    rw [← HopfDual.counit_apply, CoalgHomClass.counit_comp_apply]
    exact (τ i).2
  have htb (i k) : (t i) (P.j (b k)) = if i = k then 1 else 0 := by
    rw [← hb i k]
    change ((tautologicalLieHom (R := R) (B := B) p).lift (P.j (b k))) (τ i).1 = _
    rw [PLieHom.lift_j, tautologicalLieHom_apply]
  -- the polynomial ring
  let ψ : MvPolynomial (Fin _) R →ₐ[R] B := MvPolynomial.aeval fun i ↦ (τ i).1
  have hψ : (θ : B →ₐ[R] Functions P).comp ψ = polyHom P t := MvPolynomial.algHom_ext fun i ↦ by
    rw [AlgHom.comp_apply, MvPolynomial.aeval_X, polyHom, MvPolynomial.aeval_X]
    rfl
  have hψs : Function.Surjective ψ := by
    rw [← AlgHom.range_eq_top]
    refine eq_top_of_isNilpotent (Bialgebra.counitAlgHom R B) ψ.range (fun y hy ↦ ?_)
      (hfg.isNilpotent_iff_le_nilradical.mpr fun f hf ↦ ⟨p, hB f hf⟩)
    have hX (k) : (τ k).1 ∈ ψ.range := ⟨MvPolynomial.X k, MvPolynomial.aeval_X _ _⟩
    refine ⟨∑ k, ω.repr ((augIdeal R B).toCotangent ⟨y, hy⟩) k • (τ k).1, Subalgebra.sum_mem _ fun k _ ↦ Subalgebra.smul_mem _ (hX k) _, ?_⟩
    have hmem : ∑ k, ω.repr ((augIdeal R B).toCotangent ⟨y, hy⟩) k • τ k = ∑ k, algebraMap R B (ω.repr ((augIdeal R B).toCotangent ⟨y, hy⟩) k) • τ k :=
      Finset.sum_congr rfl fun k _ ↦ (algebraMap_smul B _ _).symm
    have h0 : (augIdeal R B).toCotangent (⟨y, hy⟩ - ∑ k, ω.repr ((augIdeal R B).toCotangent ⟨y, hy⟩) k • τ k) = 0 := by
      rw [map_sub, hmem, map_sum, sub_eq_zero]
      conv_lhs => rw [← ω.sum_repr ((augIdeal R B).toCotangent ⟨y, hy⟩)]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [map_smul, hτ, algebraMap_smul]
    rw [Ideal.toCotangent_eq_zero] at h0
    have e : ((⟨y, hy⟩ - ∑ k, ω.repr ((augIdeal R B).toCotangent ⟨y, hy⟩) k • τ k : augIdeal R B) : B) =
        y - ∑ k, ω.repr ((augIdeal R B).toCotangent ⟨y, hy⟩) k • (τ k).1 := by
      rw [AddSubgroupClass.coe_sub, AddSubmonoidClass.coe_finsetSum]
      rfl
    rwa [e] at h0
  have hbij := bijective_truncated P b t ht htb
  constructor
  · refine (injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_
    obtain ⟨q, rfl⟩ := hψs x
    have hq : polyHom P t q = 0 := by rw [← hψ]; exact hx
    have hq' : (Ideal.Quotient.mk (powIdeal R p _)) q = 0 := hbij.1 (hq.trans (map_zero _).symm)
    rw [Ideal.Quotient.eq_zero_iff_mem] at hq'
    have hle : powIdeal R p _ ≤ RingHom.ker ψ := Ideal.span_le.mpr (by
      rintro _ ⟨i, rfl⟩
      change ψ (MvPolynomial.X i ^ p) = 0
      rw [map_pow, MvPolynomial.aeval_X, hB _ (τ i).2])
    exact hle hq'
  · intro f
    obtain ⟨q, rfl⟩ := surjective_polyHom P b t ht htb f
    exact ⟨ψ q, congrArg (fun h : MvPolynomial (Fin _) R →ₐ[R] Functions P ↦ h q) hψ⟩

/-- If the augmentation ideal `I` is finitely generated, `I / I²` is a finite module over `R`. -/
lemma finite_cotangent {R : Type u} [CommRing R] {B : Type v} [CommRing B] [Bialgebra R B] (hfg : (augIdeal R B).FG) :
    Module.Finite R (augIdeal R B).Cotangent := by
  classical
  obtain ⟨s, hs⟩ := hfg
  refine ⟨⟨s.image (toCot (R := R)), top_unique fun c _ ↦ ?_⟩⟩
  obtain ⟨⟨f, hf⟩, rfl⟩ := (augIdeal R B).toCotangent_surjective c
  rw [← toCot_coe]
  have hsub (x : B) (hx : x ∈ Ideal.span (s : Set B)) : x ∈ augIdeal R B := hs ▸ hx
  have key : ∀ x ∈ Submodule.span B (s : Set B), toCot (R := R) x ∈ Submodule.span R ((s.image (toCot (R := R)) : Finset _) : Set _) := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hx))
    | zero => rw [map_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | smul b x hx h =>
      rw [smul_eq_mul, toCot_mul, show Coalgebra.counit (R := R) x = 0 from hsub x hx, zero_smul, add_zero]
      exact Submodule.smul_mem _ _ h
  have hf' : f ∈ Ideal.span (s : Set B) := by rwa [hs]
  exact key f hf'

/-- VII_A 8.1.2, for affine groups: let `k` be a field of characteristic `p`, and `B` a commutative bialgebra of finite type over `k` such that `f ^ p = 0`
for all `f` in the augmentation ideal (SGA: an algebraic group of height `≤ 1`). Then `B` is the algebra of functions on `G_p(L)`, where `L` is the Lie
algebra of `Spec B`, a Lie `p`-algebra of finite dimension. (With VII_A 7.2, this is the equivalence of categories of 8.1.2.) -/
theorem exists_bialgEquiv_of_field {k : Type u} [Field k] (p : ℕ) [CharP k p] [Fact p.Prime] {B : Type v} [CommRing B] [Bialgebra k B]
    [Algebra.FiniteType k B] (hB : ∀ f ∈ augIdeal k B, f ^ p = 0) :
    ∃ (_ : Module.Free k (rightInvariantDerivations k B)) (_ : Module.Finite k (rightInvariantDerivations k B)),
      Nonempty (B ≃ₐc[k] Functions (rightInvariantPStructure k B p)) := by
  have hn : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing k B
  have hfg : (augIdeal k B).FG := IsNoetherian.noetherian _
  have := finite_cotangent (R := k) hfg
  obtain ⟨h1, h2⟩ := free_finite_lie (R := k) (B := B)
  exact ⟨h1, h2, ⟨BialgEquiv.ofBijective _ (bijective_toBialgHom p hB hfg)⟩⟩

end Classification

end SGA.SGA3.ExposeVIIA
