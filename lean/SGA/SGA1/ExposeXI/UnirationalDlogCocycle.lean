/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXI.UnirationalCharts
import SGA.SGA1.ExposeXI.UnirationalDifferentialForms
import SGA.Foundations.Cohomology.SerreDualityCech

/-!
# The Čech cocycle of the forms `dlog ∧ … ∧ dlog` (used for XI.1.4)

Let `X` be an integral scheme over a field `k`, with function field `F`, and let `(U_i)` be open
sets with affine intersections. Let `ℓ_i ∈ F` be nonzero elements such that `ℓ_a / ℓ_b` is a
function on `U_b`. The forms `dlog(ℓ₁/ℓ₀) ∧ … ∧ dlog(ℓ_n/ℓ_{n-1})` are sections of `Ωⁿ` over the
intersections of `n + 1` of the sets `U_i`, and they form a Čech cocycle (`exists_dlog_cocycle`).

* `formVal`: the value in the function field of a section of `Ωⁿ` over an affine open set.
* `cechAt_comp_rev`: the Čech differential and tuples read backwards. We need this because in our
  products the forms are on the left and the functions on the right (`SerreDualityCech`).
-/

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry Opposite KaehlerDifferential
open Stacks.AlgebraicGeometry.AffineOpenDeRham
open AlgebraicGeometry.Scheme.Hom (relativeDifferentialForms)
open Stacks.Cohomology.CechSheaf (abSections)

namespace SGA.SGA1.ExposeXI

section Reverse

/-- The Čech differential of the cochain with reversed tuples. -/
lemma cechAt_comp_rev {G : Type*} [AddCommGroup G] {m : ℕ} {T : Type*} (g : (Fin m → T) → G)
    (y : Fin (m + 1) → T) :
    cechAt (fun z ↦ g (z ∘ Fin.rev)) y = (-1 : ℤ) ^ m • cechAt g (y ∘ Fin.rev) := by
  rw [cechAt, cechAt, Finset.smul_sum]
  refine Fintype.sum_equiv Fin.revPerm _ _ fun i ↦ ?_
  have h1 : (y ∘ i.succAbove) ∘ Fin.rev = (y ∘ Fin.rev) ∘ (Fin.revPerm i).succAbove := by
    funext l
    simp only [Function.comp_apply, Fin.revPerm_apply]
    rw [Fin.succAbove_rev_right]
  have h2 : (-1 : ℤ) ^ (i : ℕ) = (-1) ^ m * (-1) ^ ((Fin.revPerm i : Fin (m + 1)) : ℕ) := by
    have hi := i.2
    rw [Fin.revPerm_apply, Fin.val_rev, ← pow_add]
    have h3 : m + (m + 1 - (i + 1)) = i + 2 * (m - i) := by omega
    rw [h3, pow_add, pow_mul, neg_one_sq, one_pow, mul_one]
  rw [h1, h2, mul_smul]

/-- Reversing the factors of a product and changing their signs multiplies by a sign. -/
lemma exists_ιMulti_neg_rev (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M] (n : ℕ) :
    ∃ ε : ℤ, ∀ D : Fin n → M, exteriorPower.ιMulti R n (fun i ↦ -D i.rev) =
      ε • exteriorPower.ιMulti R n D := by
  refine ⟨(-1) ^ n * (Equiv.Perm.sign (Fin.revPerm (n := n)) : ℤˣ), fun D ↦ ?_⟩
  have h1 : (fun i : Fin n ↦ -D i.rev) = fun i ↦ (-1 : R) • (D ∘ Fin.revPerm) i := by
    funext i
    rw [neg_one_smul]
    rfl
  rw [h1, (exteriorPower.ιMulti R n).map_smul_univ, AlternatingMap.map_perm, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, mul_smul, ← Units.smul_def]
  rcases Nat.even_or_odd n with hn | hn
  · rw [hn.neg_one_pow, hn.neg_one_pow, one_smul, one_smul]
  · rw [hn.neg_one_pow, hn.neg_one_pow, neg_one_smul, neg_one_smul]

/-- The alternating sum of the reversed products of differences is zero. -/
theorem sum_ιMulti_rev_eq_zero {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {n : ℕ} (L : Fin (n + 2) → M) :
    ∑ j : Fin (n + 2), (-1 : ℤ) ^ (j : ℕ) • exteriorPower.ιMulti R n (fun i : Fin n ↦
      L (j.succAbove i.succ.rev) - L (j.succAbove i.castSucc.rev)) = 0 := by
  obtain ⟨ε, hε⟩ := exists_ιMulti_neg_rev R M n
  have h1 (j : Fin (n + 2)) : exteriorPower.ιMulti R n (fun i : Fin n ↦
      L (j.succAbove i.succ.rev) - L (j.succAbove i.castSucc.rev)) =
      ε • exteriorPower.ιMulti R n (fun i : Fin n ↦
        L (j.succAbove i.succ) - L (j.succAbove i.castSucc)) := by
    rw [← hε]
    congr 1
    funext i
    rw [neg_sub, Fin.rev_succ, Fin.rev_castSucc]
  simp only [h1, smul_comm _ ε]
  rw [← Finset.smul_sum, sum_ιMulti_sub_succAbove_eq_zero, smul_zero]

/-- The logarithmic differential of a quotient of two units. -/
lemma smul_d_eq_sub {A : Type*} {R : Type*} [CommRing R] [CommRing A] [Algebra R A]
    {u v a b a' b' : A}
    (huv : u * v = 1) (hua : u * a = b) (ha : a * a' = 1) (hb : b * b' = 1) :
    v • KaehlerDifferential.D R A u =
      b' • KaehlerDifferential.D R A b - a' • KaehlerDifferential.D R A a := by
  have hb' : b' = v * a' := by
    calc b' = b' * (u * v) * (a * a') := by rw [huv, ha, mul_one, mul_one]
      _ = (u * a) * b' * (v * a') := by ring
      _ = v * a' := by rw [hua, hb, one_mul]
  rw [← hua, Derivation.leibniz, hb', smul_add, smul_smul, smul_smul]
  have h1 : v * a' * u = a' := by
    calc v * a' * u = (u * v) * a' := by ring
      _ = a' := by rw [huv, one_mul]
  have h2 : v * a' * a = v := by
    calc v * a' * a = v * (a * a') := by ring
      _ = v := by rw [ha, mul_one]
  rw [h1, h2]
  abel

/-- The logarithmic differential of a quotient of two units, for a map of rings. -/
lemma smul_d_eq_sub' {R A : CommRingCat.{u}} (φ : R ⟶ A) {u v a b a' b' : A}
    (huv : u * v = 1) (hua : u * a = b) (ha : a * a' = 1) (hb : b * b' = 1) :
    v • CommRingCat.KaehlerDifferential.d (f := φ) u =
      b' • CommRingCat.KaehlerDifferential.d (f := φ) b -
        a' • CommRingCat.KaehlerDifferential.d (f := φ) a := by
  let _ := φ.hom.toAlgebra
  exact smul_d_eq_sub (R := R) (A := A) huv hua ha hb

end Reverse

section Value

variable {k : Type u} [Field k] {X : Scheme.{u}} [IsIntegral X] (f : X ⟶ Spec (.of k))

/-- The value in the function field of a section of `Ωⁿ` over an affine open set. -/
noncomputable def formVal {U : X.Opens} (hU : IsAffineOpen U) (hη : genericPoint X ∈ U) (n : ℕ)
    (y : Γ(relativeDifferentialForms f (n : ℤ), U)) :
    letI := (functionFieldMap f).toAlgebra
    ⋀[X.functionField]^n Ω[X.functionField⁄k] :=
  algFormVal f hη n ((formsSectionsIso f hU (isAffineOpen_top _) le_top n).hom y)

variable {U : X.Opens} (hU : IsAffineOpen U) (hη : genericPoint X ∈ U) (n : ℕ)

lemma formVal_inv (w : ⋀[Γ(X, U)]^n ↥(CommRingCat.KaehlerDifferential (f.appLE ⊤ U le_top))) :
    formVal f hU hη n ((formsSectionsIso f hU (isAffineOpen_top _) le_top n).inv w) =
      algFormVal f hη n w := by
  rw [formVal, Iso.inv_hom_id_apply]

lemma formVal_add (y z : Γ(relativeDifferentialForms f (n : ℤ), U)) :
    formVal f hU hη n (y + z) = formVal f hU hη n y + formVal f hU hη n z := by
  rw [formVal, formVal, formVal, ← algFormVal_add]
  exact congrArg _ (map_add (formsSectionsIso f hU (isAffineOpen_top _) le_top n).hom.hom y z)

lemma formVal_zero : formVal f hU hη n 0 = 0 := by
  have h := formVal_add f hU hη n 0 0
  rw [add_zero] at h
  exact left_eq_add.1 h

lemma formVal_smul (a : Γ(X, U)) (y : Γ(relativeDifferentialForms f (n : ℤ), U)) :
    letI := (functionFieldMap f).toAlgebra
    formVal f hU hη n (a • y) =
      X.presheaf.germ U (genericPoint X) hη a • formVal f hU hη n y := by
  rw [formVal, formVal, ← algFormVal_smul]
  exact congrArg _ (map_smul (formsSectionsIso f hU (isAffineOpen_top _) le_top n).hom.hom a y)

lemma formVal_restrict {U' : X.Opens} (hU' : IsAffineOpen U') (hη' : genericPoint X ∈ U')
    (hle : U' ≤ U) (y : Γ(relativeDifferentialForms f (n : ℤ), U)) :
    formVal f hU' hη' n ((relativeDifferentialForms f (n : ℤ)).presheaf.map (homOfLE hle).op y) =
      formVal f hU hη n y := by
  rw [formVal, formVal, formsSectionsIso_hom_restrict hU hU' (isAffineOpen_top _) le_top le_top hle]
  exact algFormVal_restrict f hη n hη' hle _

lemma formVal_mem_regForms
    (R : letI := (functionFieldMap f).toAlgebra; Subalgebra k X.functionField)
    (hR : ∀ s : Γ(X, U), X.presheaf.germ U (genericPoint X) hη s ∈ R)
    (y : Γ(relativeDifferentialForms f (n : ℤ), U)) :
    letI := (functionFieldMap f).toAlgebra
    formVal f hU hη n y ∈ regForms k n R :=
  algFormVal_mem_regForms f hη n R hR _

end Value

section Dlog

open CechCochains (inter)

variable {k : Type u} [Field k] {X : Scheme.{u}} [IsIntegral X] (f : X ⟶ Spec (.of k))
  {I : Type u} (U : I → X.Opens) (ℓ : I → X.functionField) (hℓ : ∀ i, ℓ i ≠ 0)
  (hquot : ∀ a b, ∀ y ∈ U b, ℓ a / ℓ b ∈ FunctionFieldCharts.localRingAt y)
  (hη : ∀ {m : ℕ} (x : Fin (m + 1) → I), genericPoint X ∈ inter U x)
  (hUa : ∀ {m : ℕ} (x : Fin (m + 1) → I), IsAffineOpen (inter U x))

include hquot in
lemma exists_quot {m : ℕ} (x : Fin (m + 1) → I) (a b : Fin (m + 1)) :
    ∃ s : Γ(X, inter U x), X.presheaf.germ (inter U x) (genericPoint X) (hη x) s =
      ℓ (x a) / ℓ (x b) :=
  FunctionFieldCharts.exists_germ_eq_of_forall_mem (hη x) fun y hy ↦
    hquot _ _ y ((iInf_le (fun l ↦ U (x l)) b : inter U x ≤ U (x b)) hy)

include hℓ hquot in
/-- **The forms `dlog ∧ … ∧ dlog` are a Čech cocycle.** (Tuples are read backwards.) -/
theorem exists_dlog_cocycle (n : ℕ) :
    letI := (functionFieldMap f).toAlgebra
    ∃ c : CechCochains.Cochain U (abSections (relativeDifferentialForms f (n : ℤ))) n,
      CechCochains.cechD U (abSections (relativeDifferentialForms f (n : ℤ))) n c = 0 ∧
      ∀ x, formVal f (hUa x) (hη x) n (c x) = dlogForm (k := k) fun i ↦ ℓ (x i.rev) := by
  let _ := (functionFieldMap f).toAlgebra
  choose t ht using fun (m : ℕ) (x : Fin (m + 1) → I) (a b : Fin (m + 1)) ↦
    exists_quot U ℓ hquot hη x a b
  let K {m : ℕ} (x : Fin (m + 1) → I) :=
    CommRingCat.KaehlerDifferential (f.appLE ⊤ (inter U x) le_top)
  let w (x : Fin (n + 1) → I) : ⋀[Γ(X, inter U x)]^n ↥(K x) :=
    (∏ i : Fin n, t n x i.castSucc.rev i.succ.rev) •
      exteriorPower.ιMulti Γ(X, inter U x) n fun i ↦
        CommRingCat.KaehlerDifferential.d (f := f.appLE ⊤ (inter U x) le_top)
          (t n x i.succ.rev i.castSucc.rev)
  let c : CechCochains.Cochain U (abSections (relativeDifferentialForms f (n : ℤ))) n := fun x ↦
    (formsSectionsIso f (hUa x) (isAffineOpen_top _) le_top n).inv (w x)
  refine ⟨c, ?_, fun x ↦ ?_⟩
  · funext y
    have hinj := germ_injective_of_isIntegral X (genericPoint X) (hη y)
    -- the units `ℓ_a / ℓ₀` and their logarithmic differentials
    let z (a : Fin (n + 2)) : Γ(X, inter U y) := t (n + 1) y a 0
    let z' (a : Fin (n + 2)) : Γ(X, inter U y) := t (n + 1) y 0 a
    let L (a : Fin (n + 2)) : ↥(K y) :=
      z' a • CommRingCat.KaehlerDifferential.d (f := f.appLE ⊤ (inter U y) le_top) (z a)
    have hz (a) : z a * z' a = 1 := by
      apply hinj
      rw [map_mul, map_one]
      change X.presheaf.germ _ _ _ (t _ _ _ _) * X.presheaf.germ _ _ _ (t _ _ _ _) = 1
      rw [ht, ht, div_mul_div_cancel₀ (hℓ _), div_self (hℓ _)]
    -- the restrictions
    have hres (j : Fin (n + 2)) :
        formsRestriction f le_top le_top (CechCochains.inter_le_omit U y j) n
            (w (y ∘ j.succAbove)) =
          exteriorPower.ιMulti Γ(X, inter U y) n (fun i : Fin n ↦
          L (j.succAbove i.succ.rev) - L (j.succAbove i.castSucc.rev)) := by
      have hterm (a b : Fin (n + 1)) : (X.presheaf.map
            (homOfLE (CechCochains.inter_le_omit U y j)).op (t n (y ∘ j.succAbove) b a)) •
          CommRingCat.KaehlerDifferential.d (f := f.appLE ⊤ (inter U y) le_top)
            (X.presheaf.map (homOfLE (CechCochains.inter_le_omit U y j)).op
              (t n (y ∘ j.succAbove) a b)) = L (j.succAbove a) - L (j.succAbove b) := by
        have hgerm (a b : Fin (n + 1)) : X.presheaf.germ (inter U y) (genericPoint X) (hη y)
            (X.presheaf.map (homOfLE (CechCochains.inter_le_omit U y j)).op
              (t n (y ∘ j.succAbove) a b)) =
            ℓ (y (j.succAbove a)) / ℓ (y (j.succAbove b)) := by
          rw [TopCat.Presheaf.germ_res_apply]
          exact ht n (y ∘ j.succAbove) a b
        have hgz (a) : X.presheaf.germ (inter U y) (genericPoint X) (hη y) (z a) =
            ℓ (y a) / ℓ (y 0) := ht (n + 1) y a 0
        refine smul_d_eq_sub' _ ?_ ?_ (hz _) (hz _)
        · apply hinj
          rw [map_mul, map_one, hgerm, hgerm, div_mul_div_cancel₀ (hℓ _), div_self (hℓ _)]
        · apply hinj
          rw [map_mul, hgerm, hgz, hgz, div_mul_div_cancel₀ (hℓ _)]
      simp only [← hterm]
      unfold formsRestriction
      rw [formsMap_smul, formsMap_ιMulti_d, map_prod]
      exact ((exteriorPower.ιMulti Γ(X, inter U y) n).map_smul_univ _ _).symm
    let E : ⋀[Γ(X, inter U y)]^n ↥(K y) →+ Γ(relativeDifferentialForms f (n : ℤ), inter U y) :=
      (formsSectionsIso f (hUa y) (isAffineOpen_top _) le_top n).inv.hom.toAddMonoidHom
    have hsum : CechCochains.cechD U (abSections (relativeDifferentialForms f (n : ℤ))) n c y =
        E (∑ j : Fin (n + 2), (-1 : ℤ) ^ (j : ℕ) •
            formsRestriction f le_top le_top (CechCochains.inter_le_omit U y j) n
              (w (y ∘ j.succAbove))) := by
      have hE (j : Fin (n + 2)) : (relativeDifferentialForms f (n : ℤ)).presheaf.map
          (homOfLE (CechCochains.inter_le_omit U y j)).op (c (y ∘ j.succAbove)) =
          E (formsRestriction f le_top le_top (CechCochains.inter_le_omit U y j) n
              (w (y ∘ j.succAbove))) :=
        formsSectionsIso_inv_restrict (hUa (y ∘ j.succAbove)) (hUa y) (isAffineOpen_top _)
          le_top le_top (CechCochains.inter_le_omit U y j) n (w (y ∘ j.succAbove))
      rw [map_sum]
      simp only [map_zsmul, ← hE]
      rfl
    rw [hsum]
    simp only [hres]
    rw [sum_ιMulti_rev_eq_zero (R := Γ(X, inter U y)) (M := ↥(K y)) L]
    exact map_zero E
  · rw [show formVal f (hUa x) (hη x) n (c x) = algFormVal f (hη x) n (w x) from
      formVal_inv f (hUa x) (hη x) n (w x)]
    rw [algFormVal_smul, algFormVal_ιMulti_d, map_prod, dlogForm_eq_smul]
    congr 1
    · refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [ht, inv_div]
    · congr 1
      funext i
      rw [ht]

end Dlog

end SGA.SGA1.ExposeXI
