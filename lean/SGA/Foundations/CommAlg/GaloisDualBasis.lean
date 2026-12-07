/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.FieldTheory.Galois.IsGaloisGroup
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.IsGaloisGroup.Basic
import Mathlib.RingTheory.Trace.Basic

/-!
# Galois extensions with a dual basis, and subrings over which they are defined

Let `Ω/Q` be a finite Galois extension with group `G`, and let `a i`, `b i` be finitely many elements of `Ω` such that `∑ i, a i * g (b i)` is zero for
`g ≠ 1`, and is `c ≠ 0` for `g = 1`. Such elements exist when an étale covering is given by a Galois extension.

* `GaloisDualBasis.mul_eq_sum_trace`: `c * x` is the sum of the `a i * Tr (b i * x)`.
* `GaloisDualBasis.exists_normalization`: let `R₁` be a noetherian normal domain with fraction field `Q₁ ⊆ Q`, such that `a i`, `b i` are integral over
  `R₁` and that finitely many traces are in `Q₁`. Then `Ω/Q` comes from a Galois extension of `Q₁` with the same group. The normalization `N` of `R₁` in
  this extension is made of the elements `x` of `Ω`, integral over `R₁`, such that all `Tr (b i * x)` are in `Q₁`.
-/

universe u

namespace GaloisDualBasis

variable {Q Ω : Type*} [Field Q] [Field Ω] [Algebra Q Ω] [FiniteDimensional Q Ω] [IsGalois Q Ω] {ι : Type*} [Fintype ι] {a b : ι → Ω} {c : Ω}

open Classical in
/-- The elements `a i`, `b i` are dual bases, up to the factor `c`. -/
theorem mul_eq_sum_trace (hab : ∀ g : Gal(Ω/Q), ∑ i, a i * g (b i) = if g = 1 then c else 0) (x : Ω) :
    c * x = ∑ i, a i * algebraMap Q Ω (Algebra.trace Q Ω (b i * x)) := by
  simp_rw [trace_eq_sum_automorphisms, Finset.mul_sum]
  rw [Finset.sum_comm]
  have h1 : ∀ g : Gal(Ω/Q), ∑ i, a i * g (b i * x) = (if g = 1 then c else 0) * g x := fun g => by
    rw [← hab, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by rw [map_mul, mul_assoc]
  simp_rw [h1]
  rw [Finset.sum_eq_single 1]
  · simp
  · intro g _ hg
    rw [ite_eq_right hg, zero_mul]
  · simp

open Classical in
/-- Let `R₁` be a noetherian normal domain with fraction field `Q₁ ⊆ Q`. Suppose that the `a i`, `b i` are integral over `R₁`, and that `Q₁` contains the
traces of the `a i`, of the `b i`, and of the products of `b i` with `a j * a k`, with the conjugates of `a j` and with the conjugates of `b j`. Then
there is a finite normal domain `N` over `R₁`, with an action of `G = Gal(Ω/Q)` for which `G` is the Galois group of `N` over `R₁`. It is made of the
elements `x` of `Ω`, integral over `R₁`, such that the traces of the `b i * x` are in `Q₁`. -/
theorem exists_normalization {Q Ω : Type u} [Field Q] [Field Ω] [Algebra Q Ω] [FiniteDimensional Q Ω] [IsGalois Q Ω] {ι : Type*} [Fintype ι]
    {a b : ι → Ω} {c : Ω} (hc : c ≠ 0) (hab : ∀ g : Gal(Ω/Q), ∑ i, a i * g (b i) = if g = 1 then c else 0)
    (R₁ : Type u) [CommRing R₁] [IsDomain R₁] [IsNoetherianRing R₁] [IsIntegrallyClosed R₁] (Q₁ : Type u) [Field Q₁] [Algebra R₁ Q₁]
    [IsFractionRing R₁ Q₁] [Algebra Q₁ Q] [Algebra Q₁ Ω] [IsScalarTower Q₁ Q Ω] [Algebra R₁ Ω] [IsScalarTower R₁ Q₁ Ω]
    (hcQ : c ∈ (algebraMap Q₁ Ω).range) (hn : (Module.finrank Q Ω : Q₁) ≠ 0)
    (ha : ∀ i, IsIntegral R₁ (a i)) (hb : ∀ i, IsIntegral R₁ (b i)) (hta : ∀ i, Algebra.trace Q Ω (a i) ∈ (algebraMap Q₁ Q).range)
    (htb : ∀ i, Algebra.trace Q Ω (b i) ∈ (algebraMap Q₁ Q).range)
    (haa : ∀ i j k, Algebra.trace Q Ω (b i * (a j * a k)) ∈ (algebraMap Q₁ Q).range)
    (hga : ∀ i j (g : Gal(Ω/Q)), Algebra.trace Q Ω (b i * g (a j)) ∈ (algebraMap Q₁ Q).range)
    (hgb : ∀ i j (g : Gal(Ω/Q)), Algebra.trace Q Ω (b i * g (b j)) ∈ (algebraMap Q₁ Q).range) :
    ∃ (N : Type u) (_ : CommRing N) (_ : IsDomain N) (_ : IsIntegrallyClosed N) (_ : Algebra R₁ N) (_ : Module.Finite R₁ N)
      (_ : MulSemiringAction Gal(Ω/Q) N) (_ : IsGaloisGroup Gal(Ω/Q) R₁ N) (j : N →+* Ω), Function.Injective j ∧
      (∀ r, j (algebraMap R₁ N r) = algebraMap R₁ Ω r) ∧ (∀ (g : Gal(Ω/Q)) x, j (g • x) = g (j x)) ∧
      ∀ y : Ω, y ∈ j.range ↔ IsIntegral R₁ y ∧ ∀ i, Algebra.trace Q Ω (b i * y) ∈ (algebraMap Q₁ Q).range := by
  let G := Gal(Ω/Q)
  let T : Set Ω := Set.range (fun p : G × ι => p.1 (a p.2)) ∪ Set.range (fun p : G × ι => p.1 (b p.2))
  let L := IntermediateField.adjoin Q₁ T
  let V : Submodule Q₁ Ω := Submodule.span Q₁ (Set.range a)
  have hQ : ∀ (q : Q₁), algebraMap Q₁ Ω q = algebraMap Q Ω (algebraMap Q₁ Q q) := fun q => IsScalarTower.algebraMap_apply _ _ _ _
  have haV : ∀ i, a i ∈ V := fun i => Submodule.subset_span ⟨i, rfl⟩
  obtain ⟨c₁, hc₁⟩ := hcQ
  have hc₁0 : c₁ ≠ 0 := by
    rintro rfl
    exact hc (by rw [← hc₁, map_zero])
  -- the elements of `V`
  have hV : ∀ y : Ω, (∀ i, Algebra.trace Q Ω (b i * y) ∈ (algebraMap Q₁ Q).range) → y ∈ V := by
    intro y hy
    choose q hq using hy
    have h1 := mul_eq_sum_trace hab y
    have h2 : c₁ • y ∈ V := by
      rw [Algebra.smul_def, hc₁, h1]
      refine Submodule.sum_mem _ fun i _ => ?_
      rw [← hq i, ← hQ, mul_comm, ← Algebra.smul_def]
      exact V.smul_mem _ (haV i)
    have h3 := V.smul_mem c₁⁻¹ h2
    rwa [smul_smul, inv_mul_cancel₀ hc₁0, one_smul] at h3
  have hV1 : (1 : Ω) ∈ V := hV 1 fun i => by rw [mul_one]; exact htb i
  have hVmul : ∀ x ∈ V, ∀ y ∈ V, x * y ∈ V := by
    intro x hx y hy
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨j, rfl⟩ := hx
      induction hy using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨k, rfl⟩ := hy
        exact hV _ fun i => haa i j k
      | zero => rw [mul_zero]; exact V.zero_mem
      | add y y' _ _ h h' => rw [mul_add]; exact V.add_mem h h'
      | smul q y _ h => rw [mul_smul_comm]; exact V.smul_mem q h
    | zero => rw [zero_mul]; exact V.zero_mem
    | add x x' _ _ h h' => rw [add_mul]; exact V.add_mem h h'
    | smul q x _ h => rw [smul_mul_assoc]; exact V.smul_mem q h
  have hTV : ∀ x ∈ T, x ∈ V := by
    rintro _ (⟨⟨g, j⟩, rfl⟩ | ⟨⟨g, j⟩, rfl⟩)
    · exact hV _ fun i => hga i j g
    · exact hV _ fun i => hgb i j g
  have hgR : ∀ (g : G) (r : R₁), g (algebraMap R₁ Ω r) = algebraMap R₁ Ω r := fun g r => by
    rw [IsScalarTower.algebraMap_apply R₁ Q₁ Ω, hQ]
    exact g.commutes _
  have hgQ : ∀ (g : G) (q : Q₁), g (algebraMap Q₁ Ω q) = algebraMap Q₁ Ω q := fun g q => by
    rw [hQ]
    exact g.commutes _
  have hgint : ∀ (g : G) (x : Ω), IsIntegral R₁ x → IsIntegral R₁ (g x) := fun g x hx => by
    let gR : Ω →ₐ[R₁] Ω := { (g : Ω →ₐ[Q] Ω).toRingHom with commutes' := hgR g }
    exact hx.map gR
  have hTint : ∀ x ∈ T, IsIntegral R₁ x := by
    rintro _ (⟨⟨g, j⟩, rfl⟩ | ⟨⟨g, j⟩, rfl⟩)
    · exact hgint g _ (ha j)
    · exact hgint g _ (hb j)
  have hTalg : ∀ x ∈ T, IsAlgebraic Q₁ x := fun x hx => ((hTint x hx).tower_top).isAlgebraic
  have hLV : ∀ x ∈ L, x ∈ V := by
    have h1 : ∀ x ∈ Algebra.adjoin Q₁ T, x ∈ V := by
      intro x hx
      induction hx using Algebra.adjoin_induction with
      | mem x hx => exact hTV x hx
      | algebraMap q => rw [Algebra.algebraMap_eq_smul_one]; exact V.smul_mem q hV1
      | add x y _ _ h h' => exact V.add_mem h h'
      | mul x y _ _ h h' => exact hVmul x h y h'
    intro x hx
    refine h1 x ?_
    rw [← IntermediateField.adjoin_toSubalgebra_of_isAlgebraic hTalg]
    exact hx
  have haL : ∀ i, a i ∈ L := fun i => IntermediateField.subset_adjoin _ _ (Or.inl ⟨(1, i), rfl⟩)
  have hbL : ∀ i, b i ∈ L := fun i => IntermediateField.subset_adjoin _ _ (Or.inr ⟨(1, i), rfl⟩)
  have htrV : ∀ x ∈ V, Algebra.trace Q Ω x ∈ (algebraMap Q₁ Q).range := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact hta i
    | zero => rw [map_zero]; exact zero_mem _
    | add x y _ _ h h' => rw [map_add]; exact add_mem h h'
    | smul q x _ h =>
      have e : q • x = algebraMap Q₁ Q q • x := (algebraMap_smul Q q x).symm
      rw [e, map_smul, smul_eq_mul]
      exact mul_mem ⟨q, rfl⟩ h
  -- the action of `G` on `L`
  have hstab : ∀ (g : G) (x : Ω), x ∈ L → g x ∈ L := by
    intro g x hx
    let gQ : Ω →ₐ[Q₁] Ω := { (g : Ω →ₐ[Q] Ω).toRingHom with commutes' := hgQ g }
    have h1 : L.map gQ ≤ L := by
      rw [IntermediateField.adjoin_map, IntermediateField.adjoin_le_iff]
      rintro _ ⟨_, ⟨⟨h, i⟩, rfl⟩ | ⟨⟨h, i⟩, rfl⟩, rfl⟩
      · exact IntermediateField.subset_adjoin _ _ (Or.inl ⟨(g * h, i), rfl⟩)
      · exact IntermediateField.subset_adjoin _ _ (Or.inr ⟨(g * h, i), rfl⟩)
    exact h1 ⟨x, hx, rfl⟩
  let : MulSemiringAction G L :=
    { smul := fun g x => ⟨g x, hstab g x x.2⟩
      one_smul := fun _ => Subtype.ext rfl
      mul_smul := fun _ _ _ => Subtype.ext rfl
      smul_zero := fun g => Subtype.ext (map_zero g)
      smul_add := fun g x y => Subtype.ext (map_add g (x : Ω) y)
      smul_one := fun g => Subtype.ext (map_one g)
      smul_mul := fun g x y => Subtype.ext (map_mul g (x : Ω) y) }
  have hcoe : ∀ (g : G) (x : L), ((g • x : L) : Ω) = g x := fun _ _ => rfl
  have hcommQ : SMulCommClass G Q₁ L := ⟨fun g q x => Subtype.ext (by
    rw [hcoe, IntermediateField.coe_smul, IntermediateField.coe_smul, hcoe, Algebra.smul_def, Algebra.smul_def, map_mul, hgQ])⟩
  have hcommR : SMulCommClass G R₁ L := ⟨fun g r x => by
    rw [← algebraMap_smul Q₁ r x, ← algebraMap_smul Q₁ r (g • x), smul_comm]⟩
  have hfaith : FaithfulSMul G L := ⟨fun {g h} hgh => by
    have h1 : ∀ i, (h⁻¹ * g) (b i) = b i := fun i => by
      have h2 : g (b i) = h (b i) := congrArg Subtype.val (hgh ⟨b i, hbL i⟩)
      rw [AlgEquiv.mul_apply, h2, ← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]
    have h2 := hab (h⁻¹ * g)
    have h3 := hab 1
    simp only [h1, AlgEquiv.one_apply, ite_true] at h2 h3
    rw [h3] at h2
    by_contra hne
    rw [ite_eq_right (fun h4 => hne (inv_mul_eq_one.1 h4).symm)] at h2
    exact hc h2⟩
  have hinv : Algebra.IsInvariant Q₁ L G := ⟨fun x hx => by
    obtain ⟨q, hq⟩ := htrV x (hLV x x.2)
    have h1 : algebraMap Q Ω (Algebra.trace Q Ω (x : Ω)) = Module.finrank Q Ω • (x : Ω) := by
      rw [trace_eq_sum_automorphisms, ← IsGalois.card_aut_eq_finrank, Nat.card_eq_fintype_card, ← Finset.card_univ, ← Finset.sum_const]
      exact Finset.sum_congr rfl fun g _ => congrArg Subtype.val (hx g)
    refine ⟨(Module.finrank Q Ω : Q₁)⁻¹ * q, Subtype.ext ?_⟩
    change algebraMap Q₁ Ω ((Module.finrank Q Ω : Q₁)⁻¹ * q) = x
    rw [map_mul, hQ q, hq, h1, nsmul_eq_mul, ← mul_assoc, ← map_natCast (algebraMap Q₁ Ω), ← map_mul, inv_mul_cancel₀ hn, map_one, one_mul]⟩
  have hGL : IsGaloisGroup G Q₁ L := ⟨hfaith, hcommQ, hinv⟩
  have hfd : FiniteDimensional Q₁ L := IsGaloisGroup.finiteDimensional G Q₁ L
  have hgal : IsGalois Q₁ L := IsGaloisGroup.isGalois G Q₁ L
  -- the normalization
  have htower : IsScalarTower R₁ L Ω := .of_algebraMap_eq fun r => by
    rw [IsScalarTower.algebraMap_apply R₁ Q₁ L, ← IsScalarTower.algebraMap_apply Q₁ L Ω, ← IsScalarTower.algebraMap_apply R₁ Q₁ Ω]
  let N := integralClosure R₁ L
  have hfrN : IsFractionRing N L := integralClosure.isFractionRing_of_finite_extension Q₁ L
  have hNic : IsIntegrallyClosed N := integralClosure.isIntegrallyClosedOfFiniteExtension Q₁
  have hNfin : Module.Finite R₁ N := IsIntegralClosure.finite R₁ Q₁ L N
  have hGN : IsGaloisGroup G R₁ N := IsGaloisGroup.of_isFractionRing G R₁ N Q₁ L
  let j : N →+* Ω := L.val.toRingHom.comp (algebraMap N L)
  refine ⟨N, inferInstance, inferInstance, hNic, inferInstance, hNfin, inferInstance, hGN, j, ?_, fun r => rfl, fun g x => rfl, fun y => ⟨?_, ?_⟩⟩
  · exact Subtype.val_injective.comp Subtype.val_injective
  · rintro ⟨x, rfl⟩
    refine ⟨x.2.map (IsScalarTower.toAlgHom R₁ L Ω), fun i => htrV _ (hLV _ (mul_mem (hbL i) x.1.2))⟩
  · rintro ⟨hy, hy'⟩
    have hyL : y ∈ L := by
      have hle : V ≤ Subalgebra.toSubmodule L.toSubalgebra := by
        rw [Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        exact haL i
      exact hle (hV y hy')
    have hint : IsIntegral R₁ (⟨y, hyL⟩ : L) :=
      (isIntegral_algHom_iff (IsScalarTower.toAlgHom R₁ L Ω) Subtype.val_injective).1 hy
    exact ⟨⟨⟨y, hyL⟩, hint⟩, rfl⟩

end GaloisDualBasis
