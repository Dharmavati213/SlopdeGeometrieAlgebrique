/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeXIII.NilSubalgebras
import SGA.SGA3.ExposeXIII.CartanAutomorphisms
import Mathlib.Algebra.Lie.BaseChange
import Mathlib.LinearAlgebra.Charpoly.BaseChange
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Algebra.MvPolynomial.Funext

/-!
# SGA 3, Exposé XIII, 4.2–4.3 over any field

`NilSubalgebras` proves 4.2 and 4.3 over a field `K` with at least `dim L` elements. Here they hold
over any field, as in SGA, by extending the field:

* the nilpotent rank and the dimension of `Nil(a, L)` do not change under an extension `K'` of `K`
  (`rank_baseChange`, `finrank_nil_baseChange`), so a regular element stays regular
  (`isRegular_baseChange`);
* `x ↦ 1 ⊗ x` embeds `Nil(a, L)` in `Nil(1 ⊗ a, K' ⊗ L)` as Lie rings (`nilToBaseChange`); for `K'`
  an algebraic closure, which is infinite, the latter is nilpotent, hence so is the former
  (`isNilpotent_nil_of_isRegular`).

Then `isCartanSubalgebra_nil_of_isRegular`, `nil_le_nil_of_isRegular` (4.2) and
`isNilpotent_iff_le_nil_of_isRegular` (4.3). Also the remark after 4.5, one direction: extending the
field, a Cartan subalgebra `Nil(a, L)` becomes `Nil(1 ⊗ a, K' ⊗ L)` (`baseChange_nil`,
`IsCartan.baseChange`), and the converse over an infinite field (`isCartan_of_baseChange`: a
regular element descends, `exists_isRegular_of_baseChange`, since a polynomial nonzero over `K'` is
nonzero over `K`). Over any field, SGA's Cartan subalgebras are those which become Cartan over an
algebraic closure (`IsCartanOverClosure`); they are nilpotent and self-normalizing, and 4.6 holds
(`existsUnique_isCartanOverClosure`, `IsCartanOverClosure.isRegular_iff`), and so does 4.7
(`map_baseChange_eq_iff_of_isCartanOverClosure`).
-/

open LinearMap Module.Free TensorProduct

namespace SGA.SGA3.ExposeXIII

lemma natTrailingDegree_map_of_injective {R S : Type*} [Semiring R] [Semiring S] {f : R →+* S}
    (hf : Function.Injective f) (p : Polynomial R) :
    (p.map f).natTrailingDegree = p.natTrailingDegree := by
  by_cases hp : p = 0
  · simp [hp]
  have hp' : p.map f ≠ 0 := (Polynomial.map_ne_zero_iff hf).2 hp
  apply le_antisymm
  · apply Polynomial.natTrailingDegree_le_of_ne_zero
    rw [Polynomial.coeff_map]
    exact (map_ne_zero_iff f hf).2 (Polynomial.trailingCoeff_nonzero_iff_nonzero.2 hp)
  · refine Polynomial.le_natTrailingDegree hp' fun m hm ↦ ?_
    rw [Polynomial.coeff_map, Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hm, map_zero]

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L] [Module.Finite K L]
  (K' : Type*) [Field K'] [Algebra K K']

attribute [local instance 100] LieRing.ofAssociativeRing

omit [Module.Finite K L] in
/-- The adjoint representation of `K' ⊗ L` is the base change of that of `L`. -/
lemma toEnd_baseChange_eq :
    (LieModule.toEnd K' (K' ⊗[K] L) (K' ⊗[K] L)).toLinearMap =
      LinearMap.tensorProduct K K' L L ∘ₗ (LieModule.toEnd K L L).toLinearMap.baseChange K' := by
  refine TensorProduct.AlgebraTensorModule.ext fun a x ↦ ?_
  have h : a ⊗ₜ[K] x = a • ((1 : K') ⊗ₜ[K] x) := by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.baseChange_tmul,
    LinearMap.tensorProduct_apply, LieHom.coe_toLinearMap]
  rw [h, map_smul, LieModule.toEnd_baseChange]
  rfl

/-- The rank of a Lie algebra does not change under an extension of the base field. -/
lemma rank_baseChange : LieAlgebra.rank K' (K' ⊗[K] L) = LieAlgebra.rank K L := by
  let b := Module.Free.chooseBasis K L
  rw [LieAlgebra.rank, LieModule.rank, LieAlgebra.rank, LieModule.rank,
    nilRank_eq_polyCharpoly_natTrailingDegree _ (Algebra.TensorProduct.basis K' b),
    nilRank_eq_polyCharpoly_natTrailingDegree _ b, toEnd_baseChange_eq, polyCharpoly_baseChange]
  exact natTrailingDegree_map_of_injective
    (MvPolynomial.map_injective _ (algebraMap K K').injective) _


omit [Module.Finite K L] in
lemma ad_one_tmul (a : L) :
    LieAlgebra.ad K' (K' ⊗[K] L) ((1 : K') ⊗ₜ[K] a) = (LieAlgebra.ad K L a).baseChange K' :=
  LieModule.toEnd_baseChange (R := K) (A := K') (L := L) (M := L) (x := a)

/-- `Nil(1 ⊗ a, K' ⊗ L)` has the dimension of `Nil(a, L)`. -/
lemma finrank_nil_baseChange (a : L) :
    Module.finrank K' (nil K' ((1 : K') ⊗ₜ[K] a)) = Module.finrank K (nil K a) := by
  rw [nil, nil, LieAlgebra.finrank_engel, LieAlgebra.finrank_engel, ad_one_tmul,
    LinearMap.charpoly_baseChange]
  exact natTrailingDegree_map_of_injective (algebraMap K K').injective _

/-- Regular elements stay regular after an extension of the base field. -/
lemma isRegular_baseChange {a : L} (ha : LieAlgebra.IsRegular K a) :
    LieAlgebra.IsRegular K' ((1 : K') ⊗ₜ[K] a) := by
  rw [isRegular_iff_finrank_nil] at ha ⊢
  rw [finrank_nil_baseChange, ha, rank_baseChange]

omit [Module.Finite K L] in
lemma one_tmul_mem_nil {a x : L} (hx : x ∈ nil K a) :
    (1 : K') ⊗ₜ[K] x ∈ nil K' ((1 : K') ⊗ₜ[K] a) := by
  obtain ⟨n, hn⟩ := (mem_nil_iff K a x).1 hx
  refine (mem_nil_iff K' _ _).2 ⟨n, ?_⟩
  rw [ad_one_tmul, ← LinearMap.baseChange_pow, LinearMap.baseChange_tmul, hn,
    TensorProduct.tmul_zero]

/-- `x ↦ 1 ⊗ x`, from `Nil(a, L)` to `Nil(1 ⊗ a, K' ⊗ L)`, as a morphism of Lie rings. -/
noncomputable def nilToBaseChange (a : L) : nil K a →ₗ⁅ℤ⁆ nil K' ((1 : K') ⊗ₜ[K] a) where
  toFun x := ⟨(1 : K') ⊗ₜ[K] (x : L), one_tmul_mem_nil K' x.2⟩
  map_add' x y := Subtype.ext (TensorProduct.tmul_add _ _ _)
  map_smul' z x := Subtype.ext (by simp)
  map_lie' {x y} := Subtype.ext (by
    change (1 : K') ⊗ₜ[K] ⁅(x : L), (y : L)⁆ = ⁅(1 : K') ⊗ₜ[K] (x : L), (1 : K') ⊗ₜ[K] (y : L)⁆
    rw [LieAlgebra.ExtendScalars.bracket_tmul, mul_one])

omit [Module.Finite K L] in
lemma injective_nilToBaseChange (a : L) : Function.Injective (nilToBaseChange K' (K := K) a) := by
  intro x y hxy
  have h := congrArg Subtype.val hxy
  change (1 : K') ⊗ₜ[K] (x : L) = (1 : K') ⊗ₜ[K] (y : L) at h
  have hinj : Function.Injective ((Algebra.linearMap K K').rTensor L) :=
    Module.Flat.rTensor_preserves_injective_linearMap _ (algebraMap K K').injective
  have h' : ((Algebra.linearMap K K').rTensor L) ((TensorProduct.lid K L).symm x) =
      ((Algebra.linearMap K K').rTensor L) ((TensorProduct.lid K L).symm y) := by
    simpa using h
  exact Subtype.ext ((TensorProduct.lid K L).symm.injective (hinj h'))

/-- **XIII 4.2**, over any field: if `a` is regular, `Nil(a, L)` is nilpotent. (Over an algebraic
closure, which is infinite, this is `isNilpotent_nil`; nilpotency descends.) -/
theorem isNilpotent_nil_of_isRegular {a : L} (ha : LieAlgebra.IsRegular K a) :
    LieRing.IsNilpotent (nil K a) := by
  let K' := AlgebraicClosure K
  have hreg := isRegular_baseChange K' ha
  have hcard : (Module.finrank K' (K' ⊗[K] L) : Cardinal) ≤ Cardinal.mk K' :=
    Cardinal.natCast_lt_aleph0.le.trans (Cardinal.infinite_iff.1 inferInstance)
  have := isNilpotent_nil hcard hreg
  exact Function.Injective.lieAlgebra_isNilpotent (injective_nilToBaseChange K' a)


/-- **XIII 4.2**, over any field: if `a` is regular, `Nil(a, L)` is a Cartan subalgebra. -/
theorem isCartanSubalgebra_nil_of_isRegular {a : L} (ha : LieAlgebra.IsRegular K a) :
    (nil K a).IsCartanSubalgebra where
  nilpotent := isNilpotent_nil_of_isRegular ha
  self_normalizing := normalizer_nil K a

/-- **XIII 4.2**, over any field: if `a` is regular, `Nil(a, L) ⊆ Nil(x, L)` for every `x` in
`Nil(a, L)`. -/
theorem nil_le_nil_of_isRegular {a : L} (ha : LieAlgebra.IsRegular K a) {x : L}
    (hx : x ∈ nil K a) : nil K a ≤ nil K x :=
  have := isNilpotent_nil_of_isRegular ha
  le_nil_of_isNilpotent hx

/-- **XIII 4.3**, over any field: let `a` be regular and `H` a Lie subalgebra which contains `a`.
Then `H` is nilpotent iff it is contained in `Nil(a, L)`. -/
theorem isNilpotent_iff_le_nil_of_isRegular {a : L} (ha : LieAlgebra.IsRegular K a)
    {H : LieSubalgebra K L} (haH : a ∈ H) : LieRing.IsNilpotent H ↔ H ≤ nil K a := by
  refine ⟨fun _ ↦ le_nil_of_isNilpotent haH, fun hle ↦ ?_⟩
  have := isNilpotent_nil_of_isRegular ha
  exact Function.Injective.lieAlgebra_isNilpotent (f := LieSubalgebra.inclusion hle)
    (LieSubalgebra.inclusion_injective hle)

omit [LieRing L] [LieAlgebra K L] in
/-- Over a field, extending scalars keeps the dimension of a subspace. -/
lemma finrank_submodule_baseChange [AddCommGroup L] [Module K L] (p : Submodule K L) :
    Module.finrank K' (p.baseChange K') = Module.finrank K p := by
  have hinj : Function.Injective (p.subtype.baseChange K') :=
    Module.Flat.lTensor_preserves_injective_linearMap _ p.injective_subtype
  rw [Submodule.baseChange, LinearMap.finrank_range_of_inj hinj, Module.finrank_baseChange]

/-- The nilspace of `1 ⊗ a` is obtained from that of `a` by extending scalars. -/
theorem baseChange_nil (a : L) :
    (nil K a).toSubmodule.baseChange K' = (nil K' ((1 : K') ⊗ₜ[K] a)).toSubmodule := by
  refine Submodule.eq_of_le_of_finrank_le ?_ ?_
  · rw [Submodule.baseChange_eq_span, Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    exact one_tmul_mem_nil K' hx
  · rw [finrank_submodule_baseChange]
    exact (finrank_nil_baseChange K' a).le

/-- **XIII**, the remark after 4.5, one direction: over an infinite field, a Cartan subalgebra
stays one under every extension of the field: if `D = Nil(a, L)` with `a` regular, then
`K' ⊗ D = Nil(1 ⊗ a, K' ⊗ L)` and `1 ⊗ a` is regular. -/
theorem IsCartan.baseChange [Infinite K] {D : LieSubalgebra K L} (h : IsCartan D) :
    ∃ a' : K' ⊗[K] L, LieAlgebra.IsRegular K' a' ∧
      D.toSubmodule.baseChange K' = (nil K' a').toSubmodule := by
  obtain ⟨a, ha, rfl⟩ := h
  exact ⟨_, isRegular_baseChange K' ha, baseChange_nil K' a⟩

attribute [local instance 100] LieRing.ofAssociativeRing in
open LinearMap in
/-- A subspace `p` of `L` such that `K' ⊗ p` contains a regular element of `K' ⊗ L` contains a
regular element of `L`, if `K` is infinite. -/
theorem exists_isRegular_of_baseChange [Infinite K] (p : Submodule K L) {a' : K' ⊗[K] L}
    (ha' : LieAlgebra.IsRegular K' a') (hp : a' ∈ p.baseChange K') :
    ∃ x ∈ p, LieAlgebra.IsRegular K x := by
  classical
  let φ : p →ₗ[K] Module.End K L := (LieAlgebra.ad K L).toLinearMap ∘ₗ p.subtype
  let d := Module.Free.chooseBasis K p
  let r := LieAlgebra.rank K L
  let Q := (polyCharpoly φ d).coeff r
  -- the base change of `φ` is the adjoint representation of `K' ⊗ L` on `K' ⊗ p`
  have hφ : LinearMap.tensorProduct K K' L L ∘ₗ φ.baseChange K' =
      (LieAlgebra.ad K' (K' ⊗[K] L)).toLinearMap ∘ₗ p.subtype.baseChange K' := by
    have h := toEnd_baseChange_eq (K := K) (L := L) K'
    simp only [φ, LinearMap.baseChange_comp, ← LinearMap.comp_assoc]
    exact (congrArg (· ∘ₗ LinearMap.baseChange K' p.subtype) h).symm
  obtain ⟨z, rfl⟩ := hp
  rw [LieAlgebra.isRegular_def, rank_baseChange] at ha'
  have hQ : Q.map (algebraMap K K') ≠ 0 := by
    intro h0
    apply ha'
    have h1 := polyCharpoly_coeff_eval (LinearMap.tensorProduct K K' L L ∘ₗ φ.baseChange K')
      (Algebra.TensorProduct.basis K' d) z r
    rw [polyCharpoly_baseChange, Polynomial.coeff_map] at h1
    change MvPolynomial.eval _ (MvPolynomial.map (algebraMap K K') Q) = _ at h1
    rw [h0, map_zero, hφ] at h1
    exact h1.symm
  obtain ⟨t, ht⟩ : ∃ t : _ → K, MvPolynomial.eval t Q ≠ 0 := by
    by_contra! h
    have hQ0 : Q = 0 := MvPolynomial.funext fun t ↦ by simpa using h t
    exact hQ (by rw [hQ0, map_zero])
  let x : p := d.equivFun.symm t
  refine ⟨x, x.2, ?_⟩
  have h2 := polyCharpoly_coeff_eval φ d x r
  have h3 : (d.repr x : _ → K) = t := by
    ext i
    simp [x, Finsupp.single_apply]
  rw [h3] at h2
  rw [LieAlgebra.isRegular_def]
  change (charpoly (φ x)).coeff r ≠ 0
  rw [← h2]
  exact ht


omit [LieRing L] [LieAlgebra K L] [Module.Finite K L] in
lemma one_tmul_injective_of_field [AddCommGroup L] [Module K L] :
    Function.Injective (fun x : L ↦ (1 : K') ⊗ₜ[K] x) := by
  intro x y h
  have hinj : Function.Injective ((Algebra.linearMap K K').rTensor L) :=
    Module.Flat.rTensor_preserves_injective_linearMap _ (algebraMap K K').injective
  have h' : ((Algebra.linearMap K K').rTensor L) ((TensorProduct.lid K L).symm x) =
      ((Algebra.linearMap K K').rTensor L) ((TensorProduct.lid K L).symm y) := by
    simpa using h
  exact (TensorProduct.lid K L).symm.injective (hinj h')

/-- `K' ⊗ D = Nil(a')` with `a'` regular: `D` is nilpotent (over any field). -/
theorem isNilpotent_of_baseChange_eq_nil (K' : Type*) [Field K'] [Algebra K K']
    (D : LieSubalgebra K L) {a' : K' ⊗[K] L} (ha' : LieAlgebra.IsRegular K' a')
    (hD : D.toSubmodule.baseChange K' = (nil K' a').toSubmodule) : LieRing.IsNilpotent D := by
  have hmem (y : D) : (1 : K') ⊗ₜ[K] (y : L) ∈ nil K' a' := by
    have h := Submodule.tmul_mem_baseChange_of_mem (A := K') (1 : K') y.2
    rw [hD] at h
    exact h
  let f : D →ₗ⁅ℤ⁆ nil K' a' :=
    { toFun := fun y ↦ ⟨(1 : K') ⊗ₜ[K] (y : L), hmem y⟩
      map_add' := fun y z ↦ Subtype.ext (TensorProduct.tmul_add _ _ _)
      map_smul' := fun n y ↦ Subtype.ext (by simp)
      map_lie' := fun {y z} ↦ Subtype.ext (by
        change (1 : K') ⊗ₜ[K] ⁅(y : L), (z : L)⁆ = ⁅(1 : K') ⊗ₜ[K] (y : L), (1 : K') ⊗ₜ[K] (z : L)⁆
        rw [LieAlgebra.ExtendScalars.bracket_tmul, mul_one]) }
  have hf : Function.Injective f := fun y z h ↦
    Subtype.ext (one_tmul_injective_of_field (K := K) (L := L) K' (congrArg Subtype.val h))
  have := isNilpotent_nil_of_isRegular ha'
  exact Function.Injective.lieAlgebra_isNilpotent hf

/-- `K' ⊗ D = Nil(a')` with `a'` regular: `D` has dimension the rank of `L`. -/
theorem finrank_eq_rank_of_baseChange_eq_nil (K' : Type*) [Field K'] [Algebra K K']
    (D : LieSubalgebra K L) {a' : K' ⊗[K] L} (ha' : LieAlgebra.IsRegular K' a')
    (hD : D.toSubmodule.baseChange K' = (nil K' a').toSubmodule) :
    Module.finrank K D = LieAlgebra.rank K L := by
  rw [← rank_baseChange (K := K) (L := L) K', ← (isRegular_iff_finrank_nil a').1 ha']
  change Module.finrank K D.toSubmodule = Module.finrank K' (nil K' a').toSubmodule
  rw [← hD, finrank_submodule_baseChange]

/-- **XIII**, the remark after 4.5, the converse: over an infinite field `K`, if `D` becomes a
Cartan subalgebra after an extension `K'` of `K` (`K' ⊗ D = Nil(a', K' ⊗ L)`, `a'` regular), then
`D` is a Cartan subalgebra. -/
theorem isCartan_of_baseChange [Infinite K] (D : LieSubalgebra K L) {a' : K' ⊗[K] L}
    (ha' : LieAlgebra.IsRegular K' a')
    (hD : D.toSubmodule.baseChange K' = (nil K' a').toSubmodule) :
    IsCartan D := by
  obtain ⟨x, hxD, hx⟩ := exists_isRegular_of_baseChange K' D.toSubmodule ha' (by
    rw [hD]
    exact (mem_nil_iff K' a' a').2 ⟨1, by simp⟩)
  have := isNilpotent_of_baseChange_eq_nil K' D ha' hD
  have hle : D ≤ nil K x := le_nil_of_isNilpotent hxD
  refine ⟨x, hx, LieSubalgebra.toSubmodule_injective (Submodule.eq_of_le_of_finrank_le hle ?_)⟩
  change Module.finrank K (nil K x) ≤ Module.finrank K D
  rw [(isRegular_iff_finrank_nil x).1 hx, finrank_eq_rank_of_baseChange_eq_nil K' D ha' hD]

variable (K) in
/-- XIII, the definition after 4.5, over any field: `D` is a Cartan subalgebra of `L` if it becomes
one over an algebraic closure `K̄` of `K`, an infinite field: `K̄ ⊗ D = Nil(a', K̄ ⊗ L)` for a
regular element `a'`. -/
def IsCartanOverClosure (D : LieSubalgebra K L) : Prop :=
  ∃ a' : AlgebraicClosure K ⊗[K] L, LieAlgebra.IsRegular (AlgebraicClosure K) a' ∧
    D.toSubmodule.baseChange (AlgebraicClosure K) = (nil (AlgebraicClosure K) a').toSubmodule

/-- Over an infinite field, this is `IsCartan` (the remark after 4.5). -/
theorem isCartanOverClosure_iff [Infinite K] (D : LieSubalgebra K L) :
    IsCartanOverClosure K D ↔ IsCartan D :=
  ⟨fun ⟨_, ha', hD⟩ ↦ isCartan_of_baseChange _ D ha' hD, IsCartan.baseChange _⟩

theorem IsCartanOverClosure.isNilpotent {D : LieSubalgebra K L} (h : IsCartanOverClosure K D) :
    LieRing.IsNilpotent D :=
  isNilpotent_of_baseChange_eq_nil _ D h.choose_spec.1 h.choose_spec.2

theorem IsCartanOverClosure.finrank_eq {D : LieSubalgebra K L} (h : IsCartanOverClosure K D) :
    Module.finrank K D = LieAlgebra.rank K L :=
  finrank_eq_rank_of_baseChange_eq_nil _ D h.choose_spec.1 h.choose_spec.2

/-- The nilspace of a regular element is a Cartan subalgebra, over any field. -/
theorem isCartanOverClosure_nil {a : L} (ha : LieAlgebra.IsRegular K a) :
    IsCartanOverClosure K (nil K a) :=
  ⟨_, isRegular_baseChange _ ha, baseChange_nil _ a⟩

/-- **XIII 4.6 a)**, over any field: a regular element is contained in one and only one Cartan
subalgebra. -/
theorem existsUnique_isCartanOverClosure {a : L} (ha : LieAlgebra.IsRegular K a) :
    ∃! D : LieSubalgebra K L, IsCartanOverClosure K D ∧ a ∈ D := by
  refine ⟨nil K a, ⟨isCartanOverClosure_nil ha, (mem_nil_iff K a a).mpr ⟨1, by simp⟩⟩, ?_⟩
  rintro D ⟨hD, haD⟩
  have := hD.isNilpotent
  have hle : D ≤ nil K a := le_nil_of_isNilpotent haD
  refine le_antisymm hle (LieSubalgebra.toSubmodule_injective
    (Submodule.eq_of_le_of_finrank_le hle ?_)).ge
  change Module.finrank K (nil K a) ≤ Module.finrank K D
  rw [hD.finrank_eq, (isRegular_iff_finrank_nil a).1 ha]

/-- **XIII 4.6 b)**, over any field: let `a` be an element of a Cartan subalgebra `D`. Then `a` is
regular iff `ad(a)` is injective on `L / D`. -/
theorem IsCartanOverClosure.isRegular_iff {D : LieSubalgebra K L} (h : IsCartanOverClosure K D)
    {a : L} (ha : a ∈ D) : LieAlgebra.IsRegular K a ↔ AdInjective D a := by
  have := h.isNilpotent
  constructor
  · intro hreg
    have h1 : D = nil K a := (existsUnique_isCartanOverClosure hreg).unique ⟨h, ha⟩
      ⟨isCartanOverClosure_nil hreg, (mem_nil_iff K a a).mpr ⟨1, by simp⟩⟩
    rw [h1]
    exact adInjective_nil a
  · intro hinj
    rw [isRegular_iff_finrank_nil, ← eq_nil_of_adInjective ha hinj, h.finrank_eq]


omit [LieRing L] [LieAlgebra K L] [Module.Finite K L] in
/-- Over a field, `1 ⊗ x ∈ K' ⊗ p` only if `x ∈ p`. -/
lemma mem_of_one_tmul_mem_baseChange [AddCommGroup L] [Module K L] (K' : Type*) [Field K']
    [Algebra K K'] (p : Submodule K L) {x : L} (h : (1 : K') ⊗ₜ[K] x ∈ p.baseChange K') :
    x ∈ p := by
  obtain ⟨z, hz⟩ := h
  have h1 : (p.mkQ.baseChange K') ((p.subtype.baseChange K') z) = 0 := by
    rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp]
    have : p.mkQ ∘ₗ p.subtype = 0 := by
      ext y
      simp
    rw [this, LinearMap.baseChange_zero, LinearMap.zero_apply]
  rw [hz, LinearMap.baseChange_tmul] at h1
  have h2 : p.mkQ x = 0 :=
    one_tmul_injective_of_field (L := L ⧸ p) K' (h1.trans (TensorProduct.tmul_zero _ _).symm)
  exact (Submodule.Quotient.mk_eq_zero p).1 h2

/-- XIII, after 4.5, over any field: a Cartan subalgebra is its own normalizer. -/
theorem IsCartanOverClosure.normalizer_eq {D : LieSubalgebra K L} (h : IsCartanOverClosure K D) :
    D.normalizer = D := by
  obtain ⟨a', ha', hD⟩ := h
  refine le_antisymm (fun x hx ↦ ?_) (LieSubalgebra.le_normalizer D)
  rw [LieSubalgebra.mem_normalizer_iff'] at hx
  apply mem_of_one_tmul_mem_baseChange (AlgebraicClosure K) D.toSubmodule
  rw [hD, ← normalizer_nil]
  change (1 : AlgebraicClosure K) ⊗ₜ[K] x ∈ (nil _ a').normalizer
  rw [LieSubalgebra.mem_normalizer_iff']
  intro y hy
  change y ∈ (nil _ a').toSubmodule at hy
  rw [← hD, Submodule.baseChange_eq_span] at hy
  change ⁅y, (1 : AlgebraicClosure K) ⊗ₜ[K] x⁆ ∈ (nil _ a').toSubmodule
  rw [← hD, Submodule.baseChange_eq_span]
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨d, hd, rfl⟩ := hy
    refine Submodule.subset_span ⟨⁅d, x⁆, hx d hd, ?_⟩
    change (1 : AlgebraicClosure K) ⊗ₜ[K] ⁅d, x⁆ = ⁅(1 : AlgebraicClosure K) ⊗ₜ[K] d, _⁆
    rw [LieAlgebra.ExtendScalars.bracket_tmul, mul_one]
  | zero => simp
  | add y z _ _ hy hz =>
    rw [add_lie]
    exact Submodule.add_mem _ hy hz
  | smul c y _ hy =>
    rw [smul_lie]
    exact Submodule.smul_mem _ c hy


/-- **XIII 4.7**, over any field: let `D` be a Cartan subalgebra of `L`, `a` a regular element in
`D`, `A` a commutative `K`-algebra and `u` an automorphism of `A ⊗ L`. Then `u` maps `A ⊗ D` onto
itself iff `u(a)` is in `A ⊗ D`. -/
theorem map_baseChange_eq_iff_of_isCartanOverClosure {D : LieSubalgebra K L}
    (hD : IsCartanOverClosure K D) {a : L} (ha : a ∈ D) (hreg : LieAlgebra.IsRegular K a)
    {A : Type*} [CommRing A] [Algebra K A] (u : (A ⊗[K] L) ≃ₗ⁅A⁆ (A ⊗[K] L)) :
    u '' (LinearMap.range (inclBaseChange A D) : Set (A ⊗[K] L)) =
        LinearMap.range (inclBaseChange A D) ↔
      u (1 ⊗ₜ a) ∈ LinearMap.range (inclBaseChange A D) :=
  have := hD.isNilpotent
  map_baseChange_eq_iff_of_eq_nil ((existsUnique_isCartanOverClosure hreg).unique ⟨hD, ha⟩
    ⟨isCartanOverClosure_nil hreg, (mem_nil_iff K a a).mpr ⟨1, by simp⟩⟩) ha u

end SGA.SGA3.ExposeXIII
