/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeXXI.DynkinStructures


/-!
# SGA 3, Exposé XXI, 7.4.5, 7.4.6: `E_Δ` and the automorphisms of the root datum

* `rootForm_indexEquiv`, `ellMin_indexEquiv`, `long_indexEquiv`: an automorphism of a root datum
  preserves `ℓ(α)`, the components and the lengths `long` (7.2.6).
* `baseStab P b`: the automorphisms of the datum which stabilize the base `Δ`;
  `toDynkinAut`: the automorphism of the Dynkin diagram that one of them induces.
* `bijective_toDynkinAut`, `dynkinAutEquiv`: for a reduced adjoint datum, `E_Δ` (the automorphism
  group of the Dynkin diagram, `DynkinStructure.autGroup`) is this stabilizer. Injective by
  `equiv_ext`, surjective by 7.4.4 (`exists_equiv_of_isDynkinIso`).
* `mem_autGroup_iff_cartan`: for a reduced adjoint datum, `E_Δ` is the stabilizer of the Cartan
  matrix in the permutations of `Δ` (7.4.3).
* `existsUnique_weylGroup_mul_baseStab`: with 6.7.2, `Aut(R)` is the semidirect product of the Weyl
  group by the stabilizer of `Δ`, hence by `E_Δ` for reduced adjoint data.

The list of the groups `E_Δ` for the connected types (7.4.6) is not done.
-/

open Set

namespace SGA.SGA3.ExposeXXI

variable {ι M M' : Type*} [AddCommGroup M] [AddCommGroup M'] {P : RootDatum ι M M'}

section Invariance

variable [Fintype ι]

variable (e : RootPairing.Aut P)

/-- An automorphism of the datum preserves the lengths `ℓ(α)`. -/
lemma rootForm_indexEquiv (i : ι) :
    P.RootForm (P.root (e.indexEquiv i)) (P.root (e.indexEquiv i)) =
      P.RootForm (P.root i) (P.root i) := by
  rw [RootPairing.rootForm_root_self, RootPairing.rootForm_root_self]
  rw [← Equiv.sum_comp e.indexEquiv]
  simp only [RootPairing.Hom.pairing]

omit [Fintype ι] in
/-- An automorphism of the datum maps components to components. -/
lemma mem_component_indexEquiv {i j : ι} (h : j ∈ component P i) :
    e.indexEquiv j ∈ component P (e.indexEquiv i) :=
  Relation.ReflTransGen.lift (p := fun a c ↦ P.pairing a c ≠ 0) e.indexEquiv
    (fun a c hac ↦ by
      change P.pairing (e.indexEquiv a) (e.indexEquiv c) ≠ 0
      rwa [RootPairing.Hom.pairing (P := P) (Q := P) e.toHom]) i j h

omit [Fintype ι] in
lemma indexEquiv_inv_apply (i : ι) : (e⁻¹).indexEquiv (e.indexEquiv i) = i :=
  e.indexEquiv.symm_apply_apply i

/-- An automorphism of the datum preserves `ellMin`. -/
lemma ellMin_indexEquiv (i : ι) : ellMin P (e.indexEquiv i) = ellMin P i := by
  obtain ⟨j, hj, hej, hjmin⟩ := exists_ellMin (P := P) i
  obtain ⟨j', hj', hej', hj'min⟩ := exists_ellMin (P := P) (e.indexEquiv i)
  refine le_antisymm ?_ ?_
  · rw [hej', hej, ← rootForm_indexEquiv e j]
    exact hj'min _ (mem_component_indexEquiv e hj)
  · have h := mem_component_indexEquiv e⁻¹ hj'
    rw [indexEquiv_inv_apply] at h
    rw [hej, hej', ← rootForm_indexEquiv e⁻¹ j']
    exact hjmin _ h

/-- An automorphism of the datum preserves the lengths `long` (7.2.6). -/
lemma long_indexEquiv (i : ι) : long P (e.indexEquiv i) = long P i := by
  rw [long, long, rootForm_indexEquiv, ellMin_indexEquiv]

end Invariance

section Stabilizer

variable (P) in
/-- The automorphisms of the datum which stabilize a base `Δ`. -/
def baseStab (b : P.Base) : Subgroup (RootPairing.Aut P) where
  carrier := {e | ∀ i, i ∈ b.support ↔ RootPairing.Equiv.indexHom P e i ∈ b.support}
  one_mem' i := by simp
  mul_mem' {e f} he hf i := by
    rw [map_mul, Equiv.Perm.mul_apply, hf i, he]
  inv_mem' {e} he i := by
    have h := he ((RootPairing.Equiv.indexHom P e)⁻¹ i)
    rw [show (RootPairing.Equiv.indexHom P e) ((RootPairing.Equiv.indexHom P e)⁻¹ i) = i from
      (RootPairing.Equiv.indexHom P e).apply_symm_apply i] at h
    rw [map_inv]
    exact h.symm

variable (b : P.Base)

/-- The permutation of `Δ` defined by an automorphism stabilizing `Δ`. -/
noncomputable def baseStabPerm : baseStab P b →* Equiv.Perm b.support where
  toFun e := Equiv.Perm.subtypePerm (RootPairing.Equiv.indexHom P e.1) fun i ↦ (e.2 i).symm
  map_one' := Equiv.ext fun i ↦ Subtype.ext (by simp)
  map_mul' e f := Equiv.ext fun i ↦ rfl

/-- `e` stabilizes `Δ` iff it maps `Δ` onto `Δ`. -/
lemma mem_baseStab_iff (e : RootPairing.Aut P) :
    e ∈ baseStab P b ↔ (b.map e).support = b.support := by
  classical
  rw [RootPairing.Base.support_map_eq]
  constructor
  · intro he
    ext i
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact (he j).1 hj
    · intro hi
      refine ⟨e.indexEquiv.symm i, ?_, e.indexEquiv.apply_symm_apply i⟩
      refine (he _).2 ?_
      change e.indexEquiv (e.indexEquiv.symm i) ∈ b.support
      rwa [e.indexEquiv.apply_symm_apply]
  · intro he i
    constructor
    · intro hi
      rw [← he]
      exact Finset.mem_image_of_mem _ hi
    · intro hi
      change e.indexEquiv i ∈ b.support at hi
      rw [← he, Finset.mem_image] at hi
      obtain ⟨j, hj, hji⟩ := hi
      rwa [← e.indexEquiv.injective hji]

/-- An automorphism which induces a permutation of `Δ` stabilizes `Δ`. -/
lemma mem_baseStab_of_eq {φ : RootPairing.Aut P} {u : Equiv.Perm b.support}
    (hφ : ∀ i : b.support, φ.indexEquiv i.1 = (u i).1) : φ ∈ baseStab P b := by
  intro i
  constructor
  · intro hi
    change φ.indexEquiv i ∈ b.support
    rw [hφ ⟨i, hi⟩]
    exact (u ⟨i, hi⟩).2
  · intro hi
    set j := u.symm ⟨_, hi⟩
    have h2 := hφ j
    rw [show u j = ⟨_, hi⟩ from u.apply_symm_apply _] at h2
    rw [← φ.indexEquiv.injective h2]
    exact j.2

lemma baseStabPerm_apply (e : baseStab P b) (i : b.support) :
    (baseStabPerm b e i : ι) = e.1.indexEquiv i := rfl

end Stabilizer

section Dynkin

variable [Fintype ι] [P.IsReduced] [Module.Free ℤ M] [Module.Finite ℤ M] [Module.Free ℤ M']
  [Module.Finite ℤ M'] (b : P.Base)

/-- An automorphism stabilizing `Δ` induces an automorphism of the Dynkin diagram. -/
lemma baseStabPerm_mem (e : baseStab P b) :
    baseStabPerm b e ∈ (dynkinDiagram P b).autGroup := by
  refine (DynkinStructure.mem_autGroup _ _).2 ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · change (i ≠ j ∧ P.pairing i.1 j.1 ≠ 0) ↔
      (baseStabPerm b e i ≠ baseStabPerm b e j ∧
        P.pairing (baseStabPerm b e i).1 (baseStabPerm b e j).1 ≠ 0)
    rw [(baseStabPerm b e).injective.ne_iff, baseStabPerm_apply, baseStabPerm_apply,
      RootPairing.Hom.pairing (P := P) (Q := P) e.1.toHom]
  · change long P (baseStabPerm b e i).1 = long P i.1
    rw [baseStabPerm_apply, long_indexEquiv]

/-- The map from the stabilizer of `Δ` to `E_Δ`. -/
noncomputable def toDynkinAut : baseStab P b →* (dynkinDiagram P b).autGroup :=
  (baseStabPerm b).codRestrict _ (baseStabPerm_mem b)

/-- **XXI 7.4.5, 7.4.6**: for a reduced adjoint root datum, `E_Δ`, the automorphism group of the
Dynkin diagram, is the group of automorphisms of the datum which stabilize the base `Δ`. -/
theorem bijective_toDynkinAut (hP : IsAdjoint P) : Function.Bijective (toDynkinAut b) := by
  constructor
  · rw [injective_iff_map_eq_one]
    intro e he
    have h1 : ∀ i ∈ b.support, e.1.indexEquiv i = (1 : RootPairing.Aut P).indexEquiv i := by
      intro i hi
      have := congrArg (fun u : (dynkinDiagram P b).autGroup ↦ (u.1 ⟨i, hi⟩ : ι)) he
      exact this
    obtain ⟨hw, -, -⟩ := equiv_ext b hP h1
    refine Subtype.ext (RootPairing.Equiv.weightHom_injective P
      (LinearEquiv.toLinearMap_injective ?_))
    exact hw
  · intro u
    have hu := isDynkinIso_of_isIso ((DynkinStructure.mem_autGroup _ _).1 u.2)
    obtain ⟨φ, hφ⟩ := exists_equiv_of_isDynkinIso b b u.1 hu hP hP
    exact ⟨⟨φ, mem_baseStab_of_eq b hφ⟩, Subtype.ext (Equiv.ext fun i ↦ Subtype.ext (hφ i))⟩

/-- **XXI 7.4.3, 7.4.6**: for a reduced adjoint root datum, `E_Δ` consists of the permutations of
`Δ` which preserve the Cartan matrix. -/
theorem mem_autGroup_iff_cartan (hP : IsAdjoint P) (σ : Equiv.Perm b.support) :
    σ ∈ (dynkinDiagram P b).autGroup ↔ ∀ i j, cartan b (σ i) (σ j) = cartan b i j := by
  constructor
  · intro h
    exact (isDynkinIso_iff b b σ).1
      (isDynkinIso_of_isIso ((DynkinStructure.mem_autGroup _ _).1 h))
  · intro h
    obtain ⟨φ, hφ⟩ := exists_equiv_of_cartan_eq b b σ h hP hP
    have hmem := baseStabPerm_mem b ⟨φ, mem_baseStab_of_eq b hφ⟩
    rwa [show baseStabPerm b ⟨φ, mem_baseStab_of_eq b hφ⟩ = σ from
      Equiv.ext fun i ↦ Subtype.ext (hφ i)] at hmem

/-- **XXI 7.4.5, 7.4.6**: `E_Δ` as the stabilizer of `Δ` in the automorphism group of a reduced
adjoint root datum. -/
noncomputable def dynkinAutEquiv (hP : IsAdjoint P) :
    baseStab P b ≃* (dynkinDiagram P b).autGroup :=
  MulEquiv.ofBijective (toDynkinAut b) (bijective_toDynkinAut b hP)

omit [Fintype ι] [Module.Free ℤ M] [Module.Finite ℤ M] [Module.Free ℤ M'] [Module.Finite ℤ M'] in
/-- **XXI 7.4.6** (with 6.7.2, `existsUnique_mul_stabilizer`): every automorphism of a reduced
datum is `w e` for a unique `w` in the Weyl group and `e` stabilizing `Δ`; so, for a reduced
adjoint datum, `Aut(R)` is the semidirect product of `W` by `E_Δ` (`dynkinAutEquiv`). -/
theorem existsUnique_weylGroup_mul_baseStab [Finite ι] (u : RootPairing.Aut P) :
    ∃! w : RootPairing.Aut P, w ∈ P.weylGroup ∧ w⁻¹ * u ∈ baseStab P b := by
  classical
  simpa only [mem_baseStab_iff] using existsUnique_mul_stabilizer b u

end Dynkin


end SGA.SGA3.ExposeXXI
