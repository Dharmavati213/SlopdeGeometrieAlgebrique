/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.TensorProduct.Quotient
import SGA.Foundations.GroupScheme.AffineGroupModule
import SGA.Foundations.GroupScheme.InfinitesimalPoints
import SGA.Foundations.GroupScheme.IntegralLiftingHopf

/-!
# The ideal of a thickening, after base change

Let `𝔟 ⊆ 𝔞 ⊆ J` be ideals of a ring `R` with `J 𝔞 ⊆ 𝔟`. So `𝔞 / 𝔟` is a module over `R / J`. We write it as an `R`-module `V` with an
injection `ι : V → R / 𝔟` whose image is `𝔞 / 𝔟` (`ThickeningModule`).

For an `R`-algebra `C` there is a map `κ : (C / J C) ⊗ V → C / 𝔟 C` with image `𝔞 C / 𝔟 C` (`ThickeningModule.sqZeroMap`). It is
injective if `C` is flat (`κ_injective`).

## References

* SGA 3, Exposé III, 0.3–0.5.
-/

universe u

open TensorProduct

namespace GroupPoints

variable {R : Type u} [CommRing R]

/-- The module `V = 𝔞 / 𝔟`, for ideals `𝔟 ⊆ 𝔞 ⊆ J` with `J 𝔞 ⊆ 𝔟`. -/
structure ThickeningModule (𝔟 𝔞 J : Ideal R) (V : Type u) [AddCommGroup V] [Module R V] where
  le : 𝔟 ≤ 𝔞
  le' : 𝔞 ≤ J
  mul_le : J * 𝔞 ≤ 𝔟
  /-- The inclusion of `V` in `R / 𝔟`. -/
  ι : V →ₗ[R] R ⧸ 𝔟
  injective : Function.Injective ι
  mem_range (x : R ⧸ 𝔟) : (∃ v, ι v = x) ↔ x ∈ 𝔞.map (Ideal.Quotient.mk 𝔟)

namespace ThickeningModule

variable {𝔟 𝔞 J : Ideal R} {V : Type u} [AddCommGroup V] [Module R V] (T : ThickeningModule 𝔟 𝔞 J V)

/-- The module `𝔞 / 𝔟`, as a submodule of `R / 𝔟`. -/
def of (h : 𝔟 ≤ 𝔞) (h' : 𝔞 ≤ J) (hm : J * 𝔞 ≤ 𝔟) :
    ThickeningModule 𝔟 𝔞 J ((𝔞.map (Ideal.Quotient.mk 𝔟)).restrictScalars R) where
  le := h
  le' := h'
  mul_le := hm
  ι := Submodule.subtype _
  injective := Subtype.val_injective
  mem_range x := ⟨by rintro ⟨v, rfl⟩; exact v.2, fun hx ↦ ⟨⟨x, hx⟩, rfl⟩⟩

lemma exists_rep (v : V) : ∃ a ∈ 𝔞, T.ι v = Ideal.Quotient.mk 𝔟 a := by
  have h := (T.mem_range _).mp ⟨v, rfl⟩
  rw [Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at h
  obtain ⟨a, ha, hv⟩ := h
  exact ⟨a, ha, hv.symm⟩

include T in
lemma smul_eq_zero {j : R} (hj : j ∈ J) (v : V) : j • v = 0 := by
  refine T.injective ?_
  obtain ⟨a, ha, hv⟩ := T.exists_rep v
  rw [map_smul, hv, map_zero, Algebra.smul_def, Ideal.Quotient.algebraMap_eq, ← map_mul, Ideal.Quotient.eq_zero_iff_mem]
  exact T.mul_le (Ideal.mul_mem_mul hj ha)

variable (C : Type u) [CommRing C] [Algebra R C]

/-- The map `R / 𝔟 → C / 𝔟 C`. -/
def ofQuot (𝔟 : Ideal R) : (R ⧸ 𝔟) →ₐ[R] C ⧸ extIdeal 𝔟 C :=
  Ideal.quotientMapₐ (extIdeal 𝔟 C) (Algebra.ofId R C) (Ideal.map_le_iff_le_comap.mp le_rfl)

/-- The map `V → C / 𝔟 C`. -/
def ιC : V →ₗ[R] C ⧸ extIdeal 𝔟 C := (ofQuot C 𝔟).toLinearMap ∘ₗ T.ι

lemma ιC_eq {v : V} {a : R} (h : T.ι v = Ideal.Quotient.mk 𝔟 a) : T.ιC C v = red 𝔟 C (algebraMap R C a) := by
  change ofQuot C 𝔟 (T.ι v) = _
  rw [h]
  rfl

/-- The multiplication `C → V → C / 𝔟 C`. -/
def preB : C →ₗ[R] V →ₗ[R] C ⧸ extIdeal 𝔟 C :=
  ((LinearMap.mul R (C ⧸ extIdeal 𝔟 C)).compl₂ (T.ιC C)) ∘ₗ (red 𝔟 C).toLinearMap

lemma preB_apply (c : C) (v : V) : T.preB C c v = red 𝔟 C c * T.ιC C v := rfl

lemma preB_eq_zero {c : C} (hc : c ∈ extIdeal J C) : T.preB C c = 0 := by
  let I : Ideal C :=
    { carrier := {c | T.preB C c = 0}
      add_mem' := fun {a b} ha hb ↦ by
        change T.preB C (a + b) = 0
        rw [map_add, show T.preB C a = 0 from ha, show T.preB C b = 0 from hb, add_zero]
      zero_mem' := map_zero _
      smul_mem' := fun d a ha ↦ LinearMap.ext fun v ↦ by
        have h : T.preB C a v = 0 := congr(($(show T.preB C a = 0 from ha)) v)
        rw [preB_apply] at h
        rw [preB_apply, smul_eq_mul, map_mul, mul_assoc, h, mul_zero]
        rfl }
  have hI : extIdeal J C ≤ I := Ideal.map_le_iff_le_comap.mpr fun j hj ↦ ?_
  · exact hI hc
  refine LinearMap.ext fun v ↦ ?_
  obtain ⟨a, ha, hv⟩ := T.exists_rep v
  rw [preB_apply, T.ιC_eq C hv, ← map_mul, ← map_mul]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ (T.mul_le (Ideal.mul_mem_mul hj ha)))

/-- The multiplication `C / J C → V → C / 𝔟 C`. -/
def bil : (C ⧸ extIdeal J C) →ₗ[R] V →ₗ[R] C ⧸ extIdeal 𝔟 C :=
  ((extIdeal J C).restrictScalars R).liftQ (T.preB C) fun _ hc ↦ T.preB_eq_zero C hc

lemma bil_red (c : C) (v : V) : T.bil C (red J C c) v = red 𝔟 C c * T.ιC C v := rfl

/-- The map `(C / J C) ⊗ V → C / 𝔟 C`. -/
def κ : (C ⧸ extIdeal J C) ⊗[R] V →ₗ[R] C ⧸ extIdeal 𝔟 C := TensorProduct.lift (T.bil C)

lemma κ_tmul (c : C) (v : V) : T.κ C (red J C c ⊗ₜ v) = red 𝔟 C c * T.ιC C v := rfl

/-- The projection `C / 𝔟 C → C / J C`. -/
abbrev proj : (C ⧸ extIdeal 𝔟 C) →ₐ[R] C ⧸ extIdeal J C := trans C (T.le.trans T.le')

lemma exists_red_eq (x : C ⧸ extIdeal J C) : ∃ c, red J C c = x := Ideal.Quotient.mk_surjective x

lemma κ_smul (c : C ⧸ extIdeal 𝔟 C) (n : (C ⧸ extIdeal J C) ⊗[R] V) : T.κ C (T.proj C c • n) = c * T.κ C n := by
  obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective c
  induction n using TensorProduct.induction_on with
  | zero => rw [smul_zero, map_zero, mul_zero]
  | add x y hx hy => rw [smul_add, map_add, hx, hy, map_add, mul_add]
  | tmul d v =>
    obtain ⟨d, rfl⟩ := exists_red_eq C d
    have h : T.proj C (Ideal.Quotient.mk _ c) • (red J C d ⊗ₜ[R] v) = red J C (c * d) ⊗ₜ v := by
      rw [TensorProduct.smul_tmul', map_mul]
      rfl
    rw [h, κ_tmul, κ_tmul, map_mul, mul_assoc]
    rfl

lemma κ_mul (n n' : (C ⧸ extIdeal J C) ⊗[R] V) : T.κ C n * T.κ C n' = 0 := by
  induction n using TensorProduct.induction_on with
  | zero => rw [map_zero, zero_mul]
  | add x y hx hy => rw [map_add, add_mul, hx, hy, add_zero]
  | tmul d v =>
    obtain ⟨d, rfl⟩ := exists_red_eq C d
    induction n' using TensorProduct.induction_on with
    | zero => rw [map_zero, mul_zero]
    | add x y hx hy => rw [map_add, mul_add, hx, hy, add_zero]
    | tmul d' v' =>
      obtain ⟨d', rfl⟩ := exists_red_eq C d'
      obtain ⟨a, ha, hv⟩ := T.exists_rep v
      obtain ⟨a', ha', hv'⟩ := T.exists_rep v'
      rw [κ_tmul, κ_tmul, T.ιC_eq C hv, T.ιC_eq C hv', mul_mul_mul_comm, ← map_mul (red 𝔟 C) (algebraMap R C a), ← map_mul (algebraMap R C)]
      have h : red 𝔟 C (algebraMap R C (a * a')) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ (T.mul_le (Ideal.mul_mem_mul (T.le' ha) ha')))
      rw [h, mul_zero]

/-- The map `κ`, with its properties. -/
def sqZeroMap : SqZeroMap (T.proj C) ((C ⧸ extIdeal J C) ⊗[R] V) where
  κ := (T.κ C).toAddMonoidHom
  smul := T.κ_smul C
  mul := T.κ_mul C

variable {C} in
/-- The map `κ` is compatible with homomorphisms of algebras. -/
lemma κ_natural {C' : Type u} [CommRing C'] [Algebra R C'] (φ : C →ₐ[R] C') (n : (C ⧸ extIdeal J C) ⊗[R] V) :
    redMap 𝔟 φ (T.κ C n) = T.κ C' (AffOver.baseMap V (redMap J φ) n) := by
  induction n using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul d v =>
    obtain ⟨d, rfl⟩ := exists_red_eq C d
    obtain ⟨a, ha, hv⟩ := T.exists_rep v
    rw [AffOver.baseMap_tmul, redMap_red, κ_tmul, κ_tmul, T.ιC_eq C hv, T.ιC_eq C' hv, map_mul, redMap_red, redMap_red,
      φ.commutes]

/-- The image of `κ` is the kernel of `C / 𝔟 C → C / 𝔞 C`. -/
lemma trans_eq_zero_iff (c : C ⧸ extIdeal 𝔟 C) : trans C T.le c = 0 ↔ ∃ n, T.κ C n = c := by
  constructor
  · intro h
    obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective c
    have hc : c ∈ extIdeal 𝔞 C := Ideal.Quotient.eq_zero_iff_mem.mp h
    induction hc using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, ha, rfl⟩ := hx
      obtain ⟨v, hv⟩ := (T.mem_range (Ideal.Quotient.mk 𝔟 a)).mpr (Ideal.mem_map_of_mem _ ha)
      exact ⟨red J C 1 ⊗ₜ v, by rw [κ_tmul, T.ιC_eq C hv, map_one, one_mul]; rfl⟩
    | zero => exact ⟨0, by simp⟩
    | add x y hx hy ihx ihy =>
      obtain ⟨n, hn⟩ := ihx (Ideal.Quotient.eq_zero_iff_mem.mpr hx)
      obtain ⟨n', hn'⟩ := ihy (Ideal.Quotient.eq_zero_iff_mem.mpr hy)
      exact ⟨n + n', by rw [map_add, hn, hn', map_add]⟩
    | smul r x hx ihx =>
      obtain ⟨n, hn⟩ := ihx (Ideal.Quotient.eq_zero_iff_mem.mpr hx)
      exact ⟨T.proj C (Ideal.Quotient.mk _ r) • n, by rw [κ_smul, hn, smul_eq_mul, map_mul]⟩
  · rintro ⟨n, rfl⟩
    induction n using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero]
    | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]
    | tmul d v =>
      obtain ⟨d, rfl⟩ := exists_red_eq C d
      obtain ⟨a, ha, hv⟩ := T.exists_rep v
      rw [κ_tmul, T.ιC_eq C hv, map_mul]
      have h : trans C T.le (red 𝔟 C (algebraMap R C a)) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ ha)
      rw [h, mul_zero]

/-- The map `κ` is injective if `C` is flat. -/
lemma κ_injective [Module.Flat R C] : Function.Injective (T.κ C) := by
  let s : C ⊗[R] V →ₗ[R] (C ⧸ extIdeal J C) ⊗[R] V := (red J C).toLinearMap.rTensor V
  have hs : Function.Surjective s := LinearMap.rTensor_surjective V (exists_red_eq C)
  let e := (Algebra.TensorProduct.quotIdealMapEquivTensorQuot C 𝔟)
  have key (z : C ⊗[R] V) : e (T.κ C (s z)) = (T.ι.lTensor C) z := by
    induction z using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul c v =>
      obtain ⟨a, ha, hv⟩ := T.exists_rep v
      have h₁ : T.κ C (s (c ⊗ₜ v)) = red 𝔟 C (c * algebraMap R C a) := by
        rw [map_mul, ← T.ιC_eq C hv]
        rfl
      rw [h₁, LinearMap.lTensor_tmul, hv]
      have h₂ : e (red 𝔟 C (c * algebraMap R C a)) = (c * algebraMap R C a) ⊗ₜ 1 := rfl
      rw [h₂, mul_comm, ← Algebra.smul_def, TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
      rfl
  intro n n' h
  obtain ⟨z, rfl⟩ := hs n
  obtain ⟨z', rfl⟩ := hs n'
  have h' := congrArg e h
  rw [key, key] at h'
  rw [Module.Flat.lTensor_preserves_injective_linearMap (M := C) T.ι T.injective h']

end ThickeningModule

end GroupPoints
