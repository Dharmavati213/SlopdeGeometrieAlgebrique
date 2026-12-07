/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXI.UnirationalCocycles
import SGA.SGA1.ExposeXI.Geometry
import StacksFrontier.AlgebraicGeometry.DeRham.Complex.AffineOpenDeRhamRestriction

/-!
# Differential forms on affine open sets, inside the function field (used for XI.1.4)

Let `X` be an integral scheme over a field `k`, with function field `F`. A section of `Ωⁿ_{X/k}`
over an affine open set `U` gives an `n`-form of `F/k` (`algFormVal`). This is compatible with
restriction (`algFormVal_restrict`) and with products by functions (`algFormVal_smul`). If `R` is a
subring of `F` that contains the functions on `U`, the form is a sum of `c dz₁ ∧ … ∧ dz_n` with
`c, zᵢ ∈ R` (`algFormVal_mem_regForms`).

Also: the alternating sum of the products of differences `(L₁ - L₀) ∧ … ∧ (L_n - L_{n-1})`, with one
index omitted, is zero (`sum_ιMulti_sub_succAbove_eq_zero`). So the forms `dlog ∧ … ∧ dlog` are Čech
cocycles.
-/

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry Opposite KaehlerDifferential
open Stacks.AlgebraicGeometry.AffineOpenDeRham
open AlgebraicGeometry.Scheme.Hom (relativeDifferentialForms)

namespace SGA.SGA1.ExposeXI

section Telescope

/-- The alternating sum of the products of differences of `L₀, …, L_{n+1}`, with one `L_j` omitted,
is zero. -/
theorem sum_ιMulti_sub_succAbove_eq_zero {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {n : ℕ} (L : Fin (n + 2) → M) :
    ∑ j : Fin (n + 2), (-1 : ℤ) ^ (j : ℕ) • exteriorPower.ιMulti R n (fun i : Fin n ↦
      L (j.succAbove i.succ) - L (j.succAbove i.castSucc)) = 0 := by
  classical
  let v (i : Fin (n + 1)) : M := L i.succ - L i.castSucc
  let W (i : Fin (n + 1)) : ⋀[R]^n M := exteriorPower.ιMulti R n (v ∘ i.succAbove)
  -- the terms
  have h0 : exteriorPower.ιMulti R n (fun i : Fin n ↦
      L ((0 : Fin (n + 2)).succAbove i.succ) - L ((0 : Fin (n + 2)).succAbove i.castSucc)) =
      W 0 := by
    congr 1
  have hlast : exteriorPower.ιMulti R n (fun i : Fin n ↦
      L ((Fin.last (n + 1)).succAbove i.succ) - L ((Fin.last (n + 1)).succAbove i.castSucc)) =
      W (Fin.last n) := by
    congr 1
    funext i
    simp [v]
  have hmid (t : Fin n) : exteriorPower.ιMulti R n (fun i : Fin n ↦
      L (t.succ.castSucc.succAbove i.succ) - L (t.succ.castSucc.succAbove i.castSucc)) =
      W t.castSucc + W t.succ := by
    let u : Fin n → M := v ∘ t.castSucc.succAbove
    have hidx (a b : Fin (n + 2)) (h : a.val = b.val) : L a = L b := congrArg L (Fin.ext h)
    have e1 : (fun i : Fin n ↦ L (t.succ.castSucc.succAbove i.succ) -
        L (t.succ.castSucc.succAbove i.castSucc)) =
        Function.update u t (v t.castSucc + v t.succ) := by
      funext i
      rcases lt_trichotomy i t with hi | rfl | hi
      · rw [Function.update_of_ne hi.ne]
        have hi' := Fin.lt_def.1 hi
        simp only [u, v, Function.comp_apply]
        congr 1 <;> apply hidx <;>
          (simp only [val_succAbove, skipIdx, Fin.val_succ, Fin.val_castSucc]; split_ifs <;> omega)
      · rw [Function.update_self]
        simp only [v]
        have h1 : L (i.succ.castSucc.succAbove i.succ) = L i.succ.succ := by
          apply hidx
          (simp only [val_succAbove, skipIdx, Fin.val_succ, Fin.val_castSucc]; split_ifs <;> omega)
        have h2 : L (i.succ.castSucc.succAbove i.castSucc) = L i.castSucc.castSucc := by
          apply hidx
          (simp only [val_succAbove, skipIdx, Fin.val_succ, Fin.val_castSucc]; split_ifs <;> omega)
        have h3 : L i.castSucc.succ = L i.succ.castSucc := by
          apply hidx
          simp
        rw [h1, h2, h3]
        abel
      · rw [Function.update_of_ne hi.ne']
        have hi' := Fin.lt_def.1 hi
        simp only [u, v, Function.comp_apply]
        congr 1 <;> apply hidx <;>
          (simp only [val_succAbove, skipIdx, Fin.val_succ, Fin.val_castSucc]; split_ifs <;> omega)
    have e2 : Function.update u t (v t.succ) = u := by
      rw [Function.update_eq_self_iff]
      simp [u]
    have e3 : Function.update u t (v t.castSucc) = v ∘ t.succ.succAbove := by
      funext i
      rcases lt_trichotomy i t with hi | rfl | hi
      · rw [Function.update_of_ne hi.ne]
        have hi' := Fin.lt_def.1 hi
        simp only [u, Function.comp_apply]
        congr 1
        apply Fin.ext
        (simp only [val_succAbove, skipIdx, Fin.val_succ, Fin.val_castSucc]; split_ifs <;> omega)
      · rw [Function.update_self, Function.comp_apply]
        congr 1
        apply Fin.ext
        (simp only [val_succAbove, skipIdx, Fin.val_succ, Fin.val_castSucc]; split_ifs <;> omega)
      · rw [Function.update_of_ne hi.ne']
        have hi' := Fin.lt_def.1 hi
        simp only [u, Function.comp_apply]
        congr 1
        apply Fin.ext
        (simp only [val_succAbove, skipIdx, Fin.val_succ, Fin.val_castSucc]; split_ifs <;> omega)
    rw [e1, (exteriorPower.ιMulti R n).map_update_add, e2, e3, add_comm]
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ]
  have h0' : exteriorPower.ιMulti R n (fun i : Fin n ↦
      L ((0 : Fin (n + 1)).castSucc.succAbove i.succ) -
        L ((0 : Fin (n + 1)).castSucc.succAbove i.castSucc)) = W 0 := h0
  rw [h0', hlast]
  simp only [hmid]
  -- the telescoping sum
  let w (i : ℕ) : ⋀[R]^n M := if hi : i < n + 1 then (-1 : ℤ) ^ i • W ⟨i, hi⟩ else 0
  have hw (t : Fin n) : (-1 : ℤ) ^ (t.succ.castSucc : ℕ) • (W t.castSucc + W t.succ) =
      w (t + 1) - w t := by
    have ht := t.2
    simp only [w, dite_eq_left (show (t : ℕ) < n + 1 by omega),
      dite_eq_left (show (t : ℕ) + 1 < n + 1 by omega), smul_add, Fin.val_castSucc, Fin.val_succ]
    have h1 : (⟨t, by omega⟩ : Fin (n + 1)) = t.castSucc := rfl
    have h2 : (⟨t + 1, by omega⟩ : Fin (n + 1)) = t.succ := rfl
    rw [h1, h2, pow_succ, mul_neg_one, neg_smul, neg_smul]
    abel
  simp only [hw]
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ w (i + 1) - w i) n, Finset.sum_range_sub]
  have hw0 : w 0 = W 0 := by simp [w]
  have hwn : w n = (-1 : ℤ) ^ n • W (Fin.last n) := by
    simp only [w, dite_eq_left (Nat.lt_succ_self n)]
    rfl
  rw [hw0, hwn]
  simp only [Fin.castSucc_zero, Fin.val_zero, pow_zero, one_smul, Fin.val_last, pow_succ,
    mul_neg_one, neg_smul]
  abel

end Telescope

section Value

variable {k : Type u} [Field k] {X : Scheme.{u}} [IsIntegral X] (f : X ⟶ Spec (.of k))

/-- The map from the functions on `Spec k` to the function field. -/
noncomputable def baseToField : Γ(Spec (.of k), ⊤) ⟶ X.functionField :=
  f.appTop ≫ X.presheaf.germ ⊤ (genericPoint X) trivial

lemma appLE_comp_germ {U : X.Opens} (hη : genericPoint X ∈ U) :
    f.appLE ⊤ U le_top ≫ X.presheaf.germ U (genericPoint X) hη = baseToField f := by
  change (f.app ⊤ ≫ X.presheaf.map (homOfLE _).op) ≫ X.presheaf.germ U (genericPoint X) hη = _
  rw [Category.assoc, TopCat.Presheaf.germ_res]
  rfl

lemma baseToField_apply (r : Γ(Spec (.of k), ⊤)) :
    baseToField f r = functionFieldMap f ((Scheme.ΓSpecIso (.of k)).hom r) := by
  rw [functionFieldMap, baseToField]
  change _ = X.presheaf.germ ⊤ (genericPoint X) trivial (f.appTop
    ((Scheme.ΓSpecIso (.of k)).inv ((Scheme.ΓSpecIso (.of k)).hom r)))
  rw [Iso.hom_inv_id_apply]
  rfl

lemma baseToField_isScalarTower :
    letI := (functionFieldMap f).toAlgebra
    letI := (baseToField f).hom.toAlgebra
    letI := (Scheme.ΓSpecIso (.of k)).hom.hom.toAlgebra
    IsScalarTower Γ(Spec (.of k), ⊤) k X.functionField := by
  let _ := (functionFieldMap f).toAlgebra
  let _ := (baseToField f).hom.toAlgebra
  let _ := (Scheme.ΓSpecIso (.of k)).hom.hom.toAlgebra
  exact IsScalarTower.of_algebraMap_eq (baseToField_apply f)

/-- Differentials relative to the functions on `Spec k` are differentials relative to `k`. -/
noncomputable def baseKaehlerMap :
    letI := (functionFieldMap f).toAlgebra
    (CommRingCat.KaehlerDifferential (baseToField f)) →ₗ[X.functionField]
      Ω[X.functionField⁄k] :=
  letI := (functionFieldMap f).toAlgebra
  letI := (baseToField f).hom.toAlgebra
  letI := (Scheme.ΓSpecIso (.of k)).hom.hom.toAlgebra
  haveI := baseToField_isScalarTower f
  KaehlerDifferential.map Γ(Spec (.of k), ⊤) k X.functionField X.functionField

lemma baseKaehlerMap_d (g : X.functionField) :
    letI := (functionFieldMap f).toAlgebra
    baseKaehlerMap f (CommRingCat.KaehlerDifferential.d (f := baseToField f) g) =
      KaehlerDifferential.D k X.functionField g := by
  let _ := (functionFieldMap f).toAlgebra
  let _ := (baseToField f).hom.toAlgebra
  let _ := (Scheme.ΓSpecIso (.of k)).hom.hom.toAlgebra
  have := baseToField_isScalarTower f
  exact KaehlerDifferential.map_D Γ(Spec (.of k), ⊤) k X.functionField X.functionField g

variable {U : X.Opens} (hU : IsAffineOpen U) (hη : genericPoint X ∈ U) (n : ℕ)

/-- The value in the function field of an `n`-form over an affine open set, from the algebra. -/
noncomputable def algFormVal (x : ⋀[Γ(X, U)]^n
      ↥(CommRingCat.KaehlerDifferential (f.appLE ⊤ U le_top))) :
    letI := (functionFieldMap f).toAlgebra
    ⋀[X.functionField]^n Ω[X.functionField⁄k] :=
  letI := (functionFieldMap f).toAlgebra
  exteriorPower.map n (baseKaehlerMap f) (formsMap (f.appLE ⊤ U le_top) (baseToField f)
    (X.presheaf.germ U (genericPoint X) hη) (appLE_comp_germ f hη) n x)

lemma algFormVal_add (x y : ⋀[Γ(X, U)]^n
      ↥(CommRingCat.KaehlerDifferential (f.appLE ⊤ U le_top))) :
    algFormVal f hη n (x + y) = algFormVal f hη n x + algFormVal f hη n y := by
  rw [algFormVal, formsMap_add, map_add]
  rfl

lemma algFormVal_zero : algFormVal f hη n 0 = 0 := by
  rw [algFormVal, formsMap_zero, map_zero]

lemma algFormVal_smul (a : Γ(X, U)) (x : ⋀[Γ(X, U)]^n
      ↥(CommRingCat.KaehlerDifferential (f.appLE ⊤ U le_top))) :
    letI := (functionFieldMap f).toAlgebra
    algFormVal f hη n (a • x) = X.presheaf.germ U (genericPoint X) hη a • algFormVal f hη n x := by
  let _ := (functionFieldMap f).toAlgebra
  rw [algFormVal, formsMap_smul, map_smul]
  rfl

lemma algFormVal_ιMulti_d (a : Fin n → Γ(X, U)) :
    letI := (functionFieldMap f).toAlgebra
    algFormVal f hη n (exteriorPower.ιMulti Γ(X, U) n fun i ↦
        CommRingCat.KaehlerDifferential.d (f := f.appLE ⊤ U le_top) (a i)) =
      exteriorPower.ιMulti X.functionField n fun i ↦
        KaehlerDifferential.D k X.functionField (X.presheaf.germ U (genericPoint X) hη (a i)) := by
  let _ := (functionFieldMap f).toAlgebra
  rw [algFormVal, formsMap_ιMulti_d, exteriorPower.map_apply_ιMulti]
  congr 1
  funext i
  exact baseKaehlerMap_d f _

/-- The value of a restricted form. -/
lemma algFormVal_restrict {U' : X.Opens} (hη' : genericPoint X ∈ U') (hle : U' ≤ U)
    (x : ⋀[Γ(X, U)]^n ↥(CommRingCat.KaehlerDifferential (f.appLE ⊤ U le_top))) :
    algFormVal f hη' n (formsRestriction f le_top le_top hle n x) = algFormVal f hη n x := by
  let _ := (functionFieldMap f).toAlgebra
  refine eq_of_smul_ιMulti_d (f.appLE ⊤ U le_top) n
    (fun x ↦ algFormVal f hη' n (formsRestriction f le_top le_top hle n x))
    (fun x ↦ algFormVal f hη n x) ?_ ?_ ?_ ?_ x
  · unfold formsRestriction
    rw [formsMap_zero, algFormVal_zero, algFormVal_zero]
  · intro y z hy hz
    unfold formsRestriction
    rw [formsMap_add, algFormVal_add, algFormVal_add]
    exact congrArg₂ (· + ·) hy hz
  · intro b y hy
    unfold formsRestriction
    rw [formsMap_smul, algFormVal_smul, algFormVal_smul,
      TopCat.Presheaf.germ_res_apply]
    exact congrArg _ hy
  · intro c
    unfold formsRestriction
    rw [formsMap_ιMulti_d, algFormVal_ιMulti_d, algFormVal_ιMulti_d]
    congr 1
    funext i
    rw [TopCat.Presheaf.germ_res_apply]

/-- The value of a form over `U` lies in the forms with coefficients in a ring that contains the
functions on `U`. -/
lemma algFormVal_mem_regForms
    (R : letI := (functionFieldMap f).toAlgebra; Subalgebra k X.functionField)
    (hR : ∀ s : Γ(X, U), X.presheaf.germ U (genericPoint X) hη s ∈ R)
    (x : ⋀[Γ(X, U)]^n ↥(CommRingCat.KaehlerDifferential (f.appLE ⊤ U le_top))) :
    letI := (functionFieldMap f).toAlgebra
    algFormVal f hη n x ∈ regForms k n R := by
  let _ := (functionFieldMap f).toAlgebra
  have hx : x ∈ Submodule.span Γ(X, U) _ :=
    (Submodule.eq_top_iff'.1 (span_smul_ιMulti_d_eq_top (f.appLE ⊤ U le_top) n)) x
  induction hx using Submodule.closure_induction with
  | zero => rw [algFormVal_zero]; exact zero_mem _
  | add y z _ _ hy hz => rw [algFormVal_add]; exact add_mem hy hz
  | smul_mem b y hy =>
    obtain ⟨c, rfl⟩ := hy
    rw [algFormVal_smul, algFormVal_smul, algFormVal_ιMulti_d, smul_smul]
    exact AddSubgroup.subset_closure ⟨_, mul_mem (hR _) (hR _), _, fun i ↦ hR _, rfl⟩

end Value

end SGA.SGA1.ExposeXI
