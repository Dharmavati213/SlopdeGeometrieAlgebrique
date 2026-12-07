/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.GroupScheme.HomLifting

/-!
# Lifting group laws of functors

Let `Y` be a group functor, `M` a commutative group functor on which `Y` acts, and `p : X → Y` a map of functors of sets. Suppose
that `M` acts on `X` and that `X` is formally principal homogeneous under `M` over `Y` (`LawLiftingData`).

A composition law on `X` is *admissible* (`LawLiftingData.AdmissibleLaw`) if it lifts the law of `Y` and
`P(m · x, n · y) = (m + p(x) n) · P(x, y)`.

We assume that invariant maps `Xⁿ → M` factor uniquely through `Yⁿ` (`LawLiftingData.Factors n`), for small `n`.

* `autEquiv`: the automorphisms of `X` over `Y` which commute with `M` are the maps `Y → M`.
* `AdmissibleLaw.assocDefect`: the cocycle of degree 3 which measures how far a law is from an associative law.
* `AdmissibleLaw.obstruction`: its class in `H³(Y, M)`, which does not depend on the law (`obstruction_eq`). It vanishes if
  and only if there is an associative admissible law (`obstruction_eq_zero_iff`).
* `AdmissibleLaw.diff`: the difference of two laws, a cochain of degree 2. For associative laws it is a cocycle, and every
  cocycle occurs (`isAssoc_twist_iff`). Its class in `H²(Y, M)` is zero if and only if the two laws are equivalent
  (`toCohomology_diff_eq_zero_iff`).

## References

* SGA 3, Exposé III, 1.3.
-/

universe t w v u

open CategoryTheory Opposite Limits CategoryTheory.GModule

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] {O : Cᵒᵖ ⥤ RingCat.{w}}

/-- A map of functors `p : X → Y` to a group functor, and an action on `X` of a commutative group functor `M` with an action of `Y`,
such that `X` is formally principal homogeneous under `M` over `Y`. -/
structure LawLiftingData (X : Cᵒᵖ ⥤ Type w) (Y : Cᵒᵖ ⥤ GrpCat.{w}) (M : GModule.{t} O Y) where
  /-- The map to the group functor. -/
  p (U : Cᵒᵖ) : X.obj U → Y.obj U
  map_p {U V : Cᵒᵖ} (φ : U ⟶ V) (x : X.obj U) : (Y.map φ).hom (p U x) = p V (X.map φ x)
  /-- The action of `M` on `X`. -/
  act (U : Cᵒᵖ) : M.module.obj U → X.obj U → X.obj U
  act_zero (U : Cᵒᵖ) (x : X.obj U) : act U 0 x = x
  act_add (U : Cᵒᵖ) (m n : M.module.obj U) (x : X.obj U) : act U (m + n) x = act U m (act U n x)
  map_act {U V : Cᵒᵖ} (φ : U ⟶ V) (m : M.module.obj U) (x : X.obj U) :
    X.map φ (act U m x) = act V (M.module.restrictₛₗ φ m) (X.map φ x)
  p_act (U : Cᵒᵖ) (m : M.module.obj U) (x : X.obj U) : p U (act U m x) = p U x
  exists_act (U : Cᵒᵖ) (x y : X.obj U) (h : p U x = p U y) : ∃ m, act U m x = y
  act_injective (U : Cᵒᵖ) (x : X.obj U) : Function.Injective fun m ↦ act U m x

namespace LawLiftingData

variable {X : Cᵒᵖ ⥤ Type w} {Y : Cᵒᵖ ⥤ GrpCat.{w}} {M : GModule.{t} O Y} (L : LawLiftingData X Y M)

/-- Uniqueness in the condition `(+)ₙ`: a map `Yⁿ → M` is determined by the composite `Xⁿ → Yⁿ → M`. -/
def FactorsUnique (n : ℕ) : Prop :=
  ∀ ψ ψ' : globalMaps (groupPower Y n) M.module,
    (∀ (U : Cᵒᵖ) (x : Fin n → X.obj U), ψ.1 U (fun i ↦ L.p U (x i)) = ψ'.1 U (fun i ↦ L.p U (x i))) → ψ = ψ'

/-- The condition `(+)ₙ` (SGA 3 III 1.3): every map `Xⁿ → M` invariant under `Mⁿ` factors uniquely through `Yⁿ`. -/
def Factors (n : ℕ) : Prop :=
  L.FactorsUnique n ∧ ∀ φ : ∀ U : Cᵒᵖ, (Fin n → X.obj U) → M.module.obj U,
    (∀ ⦃U V : Cᵒᵖ⦄ (f : U ⟶ V) (x : Fin n → X.obj U), M.module.restrictₛₗ f (φ U x) = φ V fun i ↦ X.map f (x i)) →
    (∀ (U : Cᵒᵖ) (m : Fin n → M.module.obj U) (x : Fin n → X.obj U), φ U (fun i ↦ L.act U (m i) (x i)) = φ U x) →
      ∃ ψ : globalMaps (groupPower Y n) M.module, ∀ (U : Cᵒᵖ) (x : Fin n → X.obj U), ψ.1 U (fun i ↦ L.p U (x i)) = φ U x

/-- The point of `M` which carries `x` to `y`, if `x` and `y` have the same image in `Y`. -/
noncomputable def sub (U : Cᵒᵖ) (x y : X.obj U) (h : L.p U x = L.p U y) : M.module.obj U := (L.exists_act U x y h).choose

@[simp] lemma act_sub (U : Cᵒᵖ) (x y : X.obj U) (h : L.p U x = L.p U y) : L.act U (L.sub U x y h) x = y :=
  (L.exists_act U x y h).choose_spec

lemma eq_sub {U : Cᵒᵖ} {x y : X.obj U} (h : L.p U x = L.p U y) {m : M.module.obj U} (hm : L.act U m x = y) :
    m = L.sub U x y h := L.act_injective U x (hm.trans (L.act_sub U x y h).symm)

lemma restrict_sub {U V : Cᵒᵖ} (φ : U ⟶ V) (x y : X.obj U) (h : L.p U x = L.p U y) (h' : L.p V (X.map φ x) = L.p V (X.map φ y)) :
    M.module.restrictₛₗ φ (L.sub U x y h) = L.sub V (X.map φ x) (X.map φ y) h' := by
  refine L.eq_sub h' ?_
  rw [← L.map_act, act_sub]

lemma act_comm (U : Cᵒᵖ) (m n : M.module.obj U) (x : X.obj U) : L.act U m (L.act U n x) = L.act U n (L.act U m x) := by
  rw [← L.act_add, ← L.act_add, add_comm]

section Aut

/-- A map of functors `u : X → X` over `Y` which commutes with the action of `M`. -/
structure FibreAut where
  /-- The map. -/
  toFun (U : Cᵒᵖ) : X.obj U → X.obj U
  map_toFun {U V : Cᵒᵖ} (φ : U ⟶ V) (x : X.obj U) : X.map φ (toFun U x) = toFun V (X.map φ x)
  p_toFun (U : Cᵒᵖ) (x : X.obj U) : L.p U (toFun U x) = L.p U x
  toFun_act (U : Cᵒᵖ) (m : M.module.obj U) (x : X.obj U) : toFun U (L.act U m x) = L.act U m (toFun U x)

variable {L}

@[ext]
lemma FibreAut.ext {u u' : L.FibreAut} (h : ∀ U x, u.toFun U x = u'.toFun U x) : u = u' := by
  cases u; cases u'; congr; funext U x; exact h U x

/-- The map `u_h(x) = h(p(x)) · x` defined by a map `h : Y → M`. -/
def fibreAut (h : globalMaps (groupPower Y 1) M.module) : L.FibreAut where
  toFun U x := L.act U (h.1 U ![L.p U x]) x
  map_toFun {U V} φ x := by
    rw [L.map_act, h.2 φ, ← L.map_p]
    exact congrArg (fun z ↦ L.act V (h.1 V z) _) (HomLiftingData.fin_one_eta _)
  p_toFun U x := L.p_act U _ x
  toFun_act U m x := by rw [L.p_act, L.act_comm]

lemma fibreAut_toFun (h : globalMaps (groupPower Y 1) M.module) (U : Cᵒᵖ) (x : X.obj U) :
    (fibreAut h : L.FibreAut).toFun U x = L.act U (h.1 U ![L.p U x]) x := rfl

lemma fibreAut_add (h h' : globalMaps (groupPower Y 1) M.module) (U : Cᵒᵖ) (x : X.obj U) :
    (fibreAut (h + h') : L.FibreAut).toFun U x = (fibreAut h : L.FibreAut).toFun U ((fibreAut h' : L.FibreAut).toFun U x) := by
  simp only [fibreAut_toFun, L.p_act]
  exact L.act_add U _ _ x

lemma fibreAut_zero (U : Cᵒᵖ) (x : X.obj U) : (fibreAut 0 : L.FibreAut).toFun U x = x := L.act_zero U x

/-- The maps `u_h` are automorphisms: `u_h` and `u_{-h}` are inverse to each other. -/
lemma fibreAut_neg_fibreAut (h : globalMaps (groupPower Y 1) M.module) (U : Cᵒᵖ) (x : X.obj U) :
    (fibreAut (-h) : L.FibreAut).toFun U ((fibreAut h : L.FibreAut).toFun U x) = x := by
  rw [← fibreAut_add, neg_add_cancel, fibreAut_zero]

lemma fibreAut_injective (hL : L.FactorsUnique 1) :
    Function.Injective (fibreAut : globalMaps (groupPower Y 1) M.module → L.FibreAut) := by
  intro h h' e
  refine hL h h' fun U x ↦ ?_
  rw [HomLiftingData.fin_one_eta fun i ↦ L.p U (x i)]
  refine L.act_injective U (x 0) ?_
  exact congrArg (fun u ↦ u.toFun U (x 0)) e

lemma fibreAut_surjective (hL : L.Factors 1) :
    Function.Surjective (fibreAut : globalMaps (groupPower Y 1) M.module → L.FibreAut) := by
  intro u
  obtain ⟨ψ, hψ⟩ := hL.2 (fun U x ↦ L.sub U (x 0) (u.toFun U (x 0)) (u.p_toFun U _).symm) (fun U V f x ↦ by
      refine L.eq_sub _ ?_
      rw [← L.map_act, act_sub, u.map_toFun]) (fun U m x ↦ by
      refine (L.eq_sub _ ?_).symm
      rw [u.toFun_act, L.act_comm, act_sub])
  refine ⟨ψ, FibreAut.ext fun U x ↦ ?_⟩
  have h := hψ U ![x]
  rw [HomLiftingData.fin_one_eta fun i ↦ L.p U (![x] i)] at h
  rw [fibreAut_toFun]
  refine (congrArg (fun m ↦ L.act U m x) h).trans ?_
  exact L.act_sub U x _ _

/-- The maps `h : Y → M` are the automorphisms of `X` over `Y` which commute with `M`. -/
noncomputable def autEquiv (hL : L.Factors 1) : globalMaps (groupPower Y 1) M.module ≃ L.FibreAut :=
  Equiv.ofBijective fibreAut ⟨fibreAut_injective hL.1, fibreAut_surjective hL⟩

end Aut

/-- An admissible composition law on `X` (SGA 3 III 1.3.2). -/
structure AdmissibleLaw where
  /-- The composition law. -/
  op (U : Cᵒᵖ) : X.obj U → X.obj U → X.obj U
  map_op {U V : Cᵒᵖ} (φ : U ⟶ V) (x y : X.obj U) : X.map φ (op U x y) = op V (X.map φ x) (X.map φ y)
  p_op (U : Cᵒᵖ) (x y : X.obj U) : L.p U (op U x y) = L.p U x * L.p U y
  op_act (U : Cᵒᵖ) (m n : M.module.obj U) (x y : X.obj U) :
    op U (L.act U m x) (L.act U n y) = L.act U (m + L.p U x • n) (op U x y)

variable {L}

namespace AdmissibleLaw

@[ext]
lemma ext {P P' : L.AdmissibleLaw} (h : ∀ U x y, P.op U x y = P'.op U x y) : P = P' := by
  cases P; cases P'; congr; funext U x y; exact h U x y

variable (P P' : L.AdmissibleLaw)

lemma op_act_left (U : Cᵒᵖ) (m : M.module.obj U) (x y : X.obj U) : P.op U (L.act U m x) y = L.act U m (P.op U x y) := by
  have h := P.op_act U m 0 x y
  rwa [L.act_zero, smul_zero, add_zero] at h

lemma op_act_right (U : Cᵒᵖ) (n : M.module.obj U) (x y : X.obj U) :
    P.op U x (L.act U n y) = L.act U (L.p U x • n) (P.op U x y) := by
  have h := P.op_act U 0 n x y
  rwa [L.act_zero, zero_add] at h

/-- The law is associative. -/
def IsAssoc : Prop := ∀ (U : Cᵒᵖ) (x y z : X.obj U), P.op U x (P.op U y z) = P.op U (P.op U x y) z

lemma p_assoc (U : Cᵒᵖ) (x y z : X.obj U) : L.p U (P.op U (P.op U x y) z) = L.p U (P.op U x (P.op U y z)) := by
  simp only [P.p_op, _root_.mul_assoc]

lemma exists_assocDefect (hL : L.Factors 3) : ∃ ψ : globalMaps (groupPower Y 3) M.module,
    ∀ (U : Cᵒᵖ) (x : Fin 3 → X.obj U), ψ.1 U (fun i ↦ L.p U (x i)) = L.sub U _ _ (P.p_assoc U (x 0) (x 1) (x 2)) := by
  refine hL.2 (fun U x ↦ L.sub U _ _ (P.p_assoc U (x 0) (x 1) (x 2))) (fun U V f x ↦ ?_) (fun U m x ↦ ?_)
  · refine L.eq_sub _ ?_
    have h := congrArg (X.map f) (L.act_sub U _ _ (P.p_assoc U (x 0) (x 1) (x 2)))
    rw [L.map_act] at h
    simpa only [P.map_op] using h
  · refine (L.eq_sub _ ?_).symm
    simp only [P.op_act, P.p_op, smul_add, mul_smul, ← L.act_add]
    rw [add_comm, L.act_add, act_sub, add_assoc]

/-- The map `D P : Y³ → M` with `P(x, P(y, z)) = D P(p x, p y, p z) · P(P(x, y), z)`. -/
noncomputable def assocDefect (hL : L.Factors 3) : globalMaps (groupPower Y 3) M.module := (P.exists_assocDefect hL).choose

lemma act_assocDefect (hL : L.Factors 3) (U : Cᵒᵖ) (x y z : X.obj U) :
    L.act U ((P.assocDefect hL).1 U ![L.p U x, L.p U y, L.p U z]) (P.op U (P.op U x y) z) = P.op U x (P.op U y z) := by
  have h := (P.exists_assocDefect hL).choose_spec U ![x, y, z]
  rw [HomLiftingData.fin_three_eta fun i ↦ L.p U (![x, y, z] i)] at h
  exact (congrArg (fun m ↦ L.act U m _) h).trans (L.act_sub U _ _ _)

/-- Two maps `Yⁿ → M` are equal if they agree on the images of points of `X`. -/
lemma isAssoc_iff (hL : L.Factors 3) : P.IsAssoc ↔ P.assocDefect hL = 0 := by
  constructor
  · intro h
    refine hL.1 _ _ fun U x ↦ ?_
    rw [HomLiftingData.fin_three_eta fun i ↦ L.p U (x i)]
    refine L.act_injective U (P.op U (P.op U (x 0) (x 1)) (x 2)) ?_
    exact (P.act_assocDefect hL U _ _ _).trans ((h U _ _ _).trans (L.act_zero U _).symm)
  · intro h U x y z
    rw [← P.act_assocDefect hL, h]
    exact L.act_zero U _

lemma fin_four_eta {Z : Type*} (g : Fin 4 → Z) : g = ![g 0, g 1, g 2, g 3] := by
  ext i; fin_cases i <;> rfl

/-- The map `D P` is a cocycle. -/
lemma assocDefect_mem_cocycles (hL : L.Factors 3) (hL₄ : L.FactorsUnique 4) : P.assocDefect hL ∈ M.cocycles 3 := by
  refine M.mem_cocycles.mpr (hL₄ _ _ fun U g ↦ ?_)
  rw [fin_four_eta fun i ↦ L.p U (g i)]
  generalize g 0 = x, g 1 = y, g 2 = z, g 3 = r
  refine (GroupCochain.d_three_apply ((P.assocDefect hL).1 U) (L.p U x) (L.p U y) (L.p U z) (L.p U r)).trans ?_
  have e₁ : P.op U x (P.op U y (P.op U z r)) = L.act U
      ((P.assocDefect hL).1 U ![L.p U x, L.p U y, L.p U z * L.p U r] +
        (P.assocDefect hL).1 U ![L.p U x * L.p U y, L.p U z, L.p U r]) (P.op U (P.op U (P.op U x y) z) r) := by
    rw [L.act_add, ← P.p_op, ← P.p_op, act_assocDefect, act_assocDefect]
  have e₂ : P.op U x (P.op U y (P.op U z r)) = L.act U
      (L.p U x • (P.assocDefect hL).1 U ![L.p U y, L.p U z, L.p U r] +
        ((P.assocDefect hL).1 U ![L.p U x, L.p U y * L.p U z, L.p U r] +
          (P.assocDefect hL).1 U ![L.p U x, L.p U y, L.p U z])) (P.op U (P.op U (P.op U x y) z) r) := by
    rw [L.act_add, L.act_add, ← P.op_act_left, act_assocDefect, ← P.p_op, act_assocDefect, ← P.op_act_right, act_assocDefect]
  have h := L.act_injective U _ (e₁.symm.trans e₂)
  refine Eq.trans ?_ (show (0 : M.module.obj U) = _ from rfl)
  rw [← sub_eq_zero] at h
  rw [← neg_eq_zero, ← h]
  abel

/-- The law `c · P`, for a cochain `c` of degree 2. -/
def twist (c : globalMaps (groupPower Y 2) M.module) : L.AdmissibleLaw where
  op U x y := L.act U (c.1 U ![L.p U x, L.p U y]) (P.op U x y)
  map_op {U V} φ x y := by
    rw [L.map_act, P.map_op, c.2 φ, ← L.map_p, ← L.map_p]
    exact congrArg (fun z ↦ L.act V (c.1 V z) _) (HomLiftingData.fin_two_eta _)
  p_op U x y := by rw [L.p_act, P.p_op]
  op_act U m n x y := by rw [L.p_act, L.p_act, P.op_act, L.act_comm]

lemma twist_op (c : globalMaps (groupPower Y 2) M.module) (U : Cᵒᵖ) (x y : X.obj U) :
    (P.twist c).op U x y = L.act U (c.1 U ![L.p U x, L.p U y]) (P.op U x y) := rfl

lemma twist_zero : P.twist 0 = P := ext fun U _ _ ↦ L.act_zero U _

lemma twist_add (c c' : globalMaps (groupPower Y 2) M.module) : P.twist (c + c') = (P.twist c').twist c :=
  ext fun U _ _ ↦ L.act_add U _ _ _

lemma twist_injective (hL : L.FactorsUnique 2) {c c' : globalMaps (groupPower Y 2) M.module} (h : P.twist c = P.twist c') :
    c = c' := by
  refine hL _ _ fun U x ↦ ?_
  rw [HomLiftingData.fin_two_eta fun i ↦ L.p U (x i)]
  refine L.act_injective U (P.op U (x 0) (x 1)) ?_
  exact congrArg (fun P ↦ P.op U (x 0) (x 1)) h

lemma exists_twist_eq (hL : L.Factors 2) : ∃ c, P.twist c = P' := by
  have h₀ (U : Cᵒᵖ) (x y : X.obj U) : L.p U (P.op U x y) = L.p U (P'.op U x y) := by rw [P.p_op, P'.p_op]
  obtain ⟨c, hc⟩ := hL.2 (fun U x ↦ L.sub U _ _ (h₀ U (x 0) (x 1))) (fun U V f x ↦ by
      refine L.eq_sub _ ?_
      have h := congrArg (X.map f) (L.act_sub U _ _ (h₀ U (x 0) (x 1)))
      rw [L.map_act] at h
      simpa only [P.map_op, P'.map_op] using h) (fun U m x ↦ by
      refine (L.eq_sub _ ?_).symm
      rw [P.op_act, P'.op_act, L.act_comm, act_sub])
  refine ⟨c, ext fun U x y ↦ ?_⟩
  have h := hc U ![x, y]
  rw [HomLiftingData.fin_two_eta fun i ↦ L.p U (![x, y] i)] at h
  exact (congrArg (fun m ↦ L.act U m _) h).trans (L.act_sub U _ _ _)

/-- The difference of two admissible laws. The admissible laws are a principal homogeneous set under the cochains of degree 2. -/
noncomputable def diff (hL : L.Factors 2) : globalMaps (groupPower Y 2) M.module := (P.exists_twist_eq P' hL).choose

lemma twist_diff (hL : L.Factors 2) : P.twist (P.diff P' hL) = P' := (P.exists_twist_eq P' hL).choose_spec

lemma twist_eq_iff (hL : L.Factors 2) (c : globalMaps (groupPower Y 2) M.module) : P.twist c = P' ↔ c = P.diff P' hL :=
  ⟨fun h ↦ P.twist_injective hL.1 (h.trans (P.twist_diff P' hL).symm), fun h ↦ h ▸ P.twist_diff P' hL⟩

lemma diff_twist (hL : L.Factors 2) (c : globalMaps (groupPower Y 2) M.module) : P.diff (P.twist c) hL = c :=
  ((P.twist_eq_iff _ hL c).mp rfl).symm

lemma diff_add_diff (hL : L.Factors 2) (P'' : L.AdmissibleLaw) : P.diff P'' hL = P'.diff P'' hL + P.diff P' hL := by
  rw [eq_comm, ← twist_eq_iff, twist_add, twist_diff, twist_diff]

/-- The associativity defects of two laws differ by a coboundary. -/
lemma assocDefect_twist (hL : L.Factors 3) (c : globalMaps (groupPower Y 2) M.module) :
    (P.twist c).assocDefect hL = P.assocDefect hL + M.globalD 2 c := by
  refine hL.1 _ _ fun U g ↦ ?_
  rw [HomLiftingData.fin_three_eta fun i ↦ L.p U (g i)]
  generalize g 0 = x, g 1 = y, g 2 = z
  have h₁ : (P.assocDefect hL + M.globalD 2 c).1 U ![L.p U x, L.p U y, L.p U z] =
      (P.assocDefect hL).1 U ![L.p U x, L.p U y, L.p U z] +
        (L.p U x • c.1 U ![L.p U y, L.p U z] - c.1 U ![L.p U x * L.p U y, L.p U z] + c.1 U ![L.p U x, L.p U y * L.p U z] -
          c.1 U ![L.p U x, L.p U y]) :=
    congrArg (_ + ·) (GroupCochain.d_two_apply (c.1 U) (L.p U x) (L.p U y) (L.p U z))
  rw [h₁]
  refine L.act_injective U ((P.twist c).op U ((P.twist c).op U x y) z) ?_
  refine ((P.twist c).act_assocDefect hL U x y z).trans ?_
  simp only [twist_op, L.p_act, P.p_op, P.op_act_left, P.op_act_right]
  rw [← P.act_assocDefect hL, ← L.act_add, ← L.act_add, ← L.act_add, ← L.act_add]
  congr 1
  abel

/-- The law `c · P` is associative, for an associative law `P`, if and only if `c` is a cocycle. So the associative admissible laws
are a principal homogeneous set under `Z²(Y, M)`, if there are any. -/
lemma isAssoc_twist_iff (hL : L.Factors 3) (hP : P.IsAssoc) (c : globalMaps (groupPower Y 2) M.module) :
    (P.twist c).IsAssoc ↔ c ∈ M.cocycles 2 := by
  rw [isAssoc_iff _ hL, assocDefect_twist, (P.isAssoc_iff hL).mp hP, zero_add, M.mem_cocycles]

variable {P P'} in
lemma diff_mem_cocycles (hL₂ : L.Factors 2) (hL₃ : L.Factors 3) (hP : P.IsAssoc) (hP' : P'.IsAssoc) :
    P.diff P' hL₂ ∈ M.cocycles 2 := by
  rw [← P.isAssoc_twist_iff hL₃ hP, twist_diff]
  exact hP'

/-- The class in `H³(Y, M)` which is the obstruction to the existence of an associative admissible law. -/
noncomputable def obstruction (hL : L.Factors 3) (hL₄ : L.FactorsUnique 4) : (GModule.cohomology.{t} O Y 3).obj M :=
  M.toCohomology 2 ⟨P.assocDefect hL, P.assocDefect_mem_cocycles hL hL₄⟩

/-- The obstruction does not depend on the law. -/
theorem obstruction_eq (hL₂ : L.Factors 2) (hL : L.Factors 3) (hL₄ : L.FactorsUnique 4) :
    P.obstruction hL hL₄ = P'.obstruction hL hL₄ := by
  refine (M.toCohomology_eq_iff _ _).mpr ⟨P.diff P' hL₂, ?_⟩
  change P'.assocDefect hL = P.assocDefect hL + M.globalD 2 _
  rw [← assocDefect_twist, twist_diff]

/-- The obstruction is zero if and only if there is an associative admissible law. -/
theorem obstruction_eq_zero_iff (hL₂ : L.Factors 2) (hL : L.Factors 3) (hL₄ : L.FactorsUnique 4) :
    P.obstruction hL hL₄ = 0 ↔ ∃ P' : L.AdmissibleLaw, P'.IsAssoc := by
  constructor
  · intro h
    obtain ⟨c, hc⟩ := (M.toCohomology_eq_zero_iff _).mp h
    have hc' : M.globalD 2 c = P.assocDefect hL := hc
    refine ⟨P.twist (-c), (isAssoc_iff _ hL).mpr ?_⟩
    rw [assocDefect_twist, map_neg, hc', add_neg_cancel]
  · rintro ⟨P', hP'⟩
    rw [P.obstruction_eq P' hL₂ hL hL₄]
    refine (M.toCohomology_eq_zero_iff _).mpr ⟨0, ?_⟩
    rw [map_zero]
    exact ((isAssoc_iff _ hL).mp hP').symm

/-- The law deduced from `P` by the automorphism `u_h` (SGA 3 III 1.3.4): `P'(x, y) = u_h⁻¹(P(u_h(x), u_h(y)))`. -/
def transport (h : globalMaps (groupPower Y 1) M.module) : L.AdmissibleLaw := P.twist (M.globalD 1 h)

lemma transport_op (h : globalMaps (groupPower Y 1) M.module) (U : Cᵒᵖ) (x y : X.obj U) :
    (P.transport h).op U x y = (fibreAut (-h) : L.FibreAut).toFun U
      (P.op U ((fibreAut h : L.FibreAut).toFun U x) ((fibreAut h : L.FibreAut).toFun U y)) := by
  simp only [fibreAut_toFun, L.p_act, P.p_op, P.op_act, ← L.act_add]
  refine congrArg (fun m ↦ L.act U m _) ((GroupCochain.d_one_apply (h.1 U) _ _).trans ?_)
  change _ = -h.1 U ![L.p U x * L.p U y] + _
  abel

lemma fibreAut_transport_op (h : globalMaps (groupPower Y 1) M.module) (U : Cᵒᵖ) (x y : X.obj U) :
    (fibreAut h : L.FibreAut).toFun U ((P.transport h).op U x y) =
      P.op U ((fibreAut h : L.FibreAut).toFun U x) ((fibreAut h : L.FibreAut).toFun U y) := by
  have e := fibreAut_neg_fibreAut (L := L) (-h) U
    (P.op U ((fibreAut h : L.FibreAut).toFun U x) ((fibreAut h : L.FibreAut).toFun U y))
  rw [neg_neg] at e
  rw [transport_op, e]

/-- Two associative admissible laws have difference zero in `H²(Y, M)` if and only if they are equivalent (SGA 3 III 1.3.5). -/
theorem toCohomology_diff_eq_zero_iff (hL₂ : L.Factors 2) (hL₃ : L.Factors 3) {P P' : L.AdmissibleLaw} (hP : P.IsAssoc)
    (hP' : P'.IsAssoc) :
    M.toCohomology 1 ⟨P.diff P' hL₂, diff_mem_cocycles hL₂ hL₃ hP hP'⟩ = 0 ↔ ∃ h, P.transport h = P' := by
  rw [M.toCohomology_eq_zero_iff]
  exact exists_congr fun h ↦ (P.twist_eq_iff P' hL₂ _).symm

/-- Every class in `H²(Y, M)` is the difference of a given associative admissible law with another one. -/
theorem exists_toCohomology_diff (hL₂ : L.Factors 2) (hL₃ : L.Factors 3) {P : L.AdmissibleLaw} (hP : P.IsAssoc)
    (c : (GModule.cohomology.{t} O Y 2).obj M) : ∃ (P' : L.AdmissibleLaw) (hP' : P'.IsAssoc),
      M.toCohomology 1 ⟨P.diff P' hL₂, diff_mem_cocycles hL₂ hL₃ hP hP'⟩ = c := by
  obtain ⟨z, rfl⟩ := M.toCohomology_surjective 1 c
  refine ⟨P.twist z.1, (P.isAssoc_twist_iff hL₃ hP _).mpr z.2, congrArg _ (Subtype.ext ?_)⟩
  exact P.diff_twist hL₂ z.1

/-- Two associative admissible laws have the same difference in `H²(Y, M)` with a third one if and only if they are equivalent. -/
theorem toCohomology_diff_eq_iff (hL₂ : L.Factors 2) (hL₃ : L.Factors 3) {P P' P'' : L.AdmissibleLaw} (hP : P.IsAssoc)
    (hP' : P'.IsAssoc) (hP'' : P''.IsAssoc) :
    M.toCohomology 1 ⟨P.diff P' hL₂, diff_mem_cocycles hL₂ hL₃ hP hP'⟩ =
        M.toCohomology 1 ⟨P.diff P'' hL₂, diff_mem_cocycles hL₂ hL₃ hP hP''⟩ ↔ ∃ h, P'.transport h = P'' := by
  rw [← toCohomology_diff_eq_zero_iff hL₂ hL₃ hP' hP'']
  have h : (⟨P.diff P'' hL₂, diff_mem_cocycles hL₂ hL₃ hP hP''⟩ : M.cocycles 2) =
      ⟨P'.diff P'' hL₂, diff_mem_cocycles hL₂ hL₃ hP' hP''⟩ + ⟨P.diff P' hL₂, diff_mem_cocycles hL₂ hL₃ hP hP'⟩ :=
    Subtype.ext (P.diff_add_diff P' hL₂ P'')
  rw [h, map_add, right_eq_add]

end AdmissibleLaw

section GroupLaw

/-- Group laws on the functor `X`: a group structure on every `X(U)`, compatible with restriction. -/
structure GroupLaw (X : Cᵒᵖ ⥤ Type w) where
  /-- The group structures. -/
  grp (U : Cᵒᵖ) : Group (X.obj U)
  map_mul {U V : Cᵒᵖ} (φ : U ⟶ V) (x y : X.obj U) : X.map φ ((grp U).mul x y) = (grp V).mul (X.map φ x) (X.map φ y)

variable (L) in
/-- The group law is admissible. -/
def GroupLaw.IsAdmissible (A : GroupLaw X) : Prop :=
  (∀ (U : Cᵒᵖ) (x y : X.obj U), L.p U ((A.grp U).mul x y) = L.p U x * L.p U y) ∧
    ∀ (U : Cᵒᵖ) (m n : M.module.obj U) (x y : X.obj U),
      (A.grp U).mul (L.act U m x) (L.act U n y) = L.act U (m + L.p U x • n) ((A.grp U).mul x y)

/-- A group law is admissible if and only if the following conditions hold: `p` is a homomorphism; `i(m) = m · e` is an
isomorphism of `M` with the kernel of `p`; `m · x = i(m) x`; and the inner automorphisms of `X` act on the kernel by
`x i(m) x⁻¹ = i(p(x) m)` (SGA 3 III 1.3.3). That `i` is a bijection from `M` to the kernel of `p` follows from the other
conditions. -/
theorem GroupLaw.isAdmissible_iff (A : GroupLaw X) :
    A.IsAdmissible L ↔ ∀ U : Cᵒᵖ, letI := A.grp U
      (∀ x y : X.obj U, L.p U (x * y) = L.p U x * L.p U y) ∧
      (∀ m n : M.module.obj U, L.act U (m + n) 1 = L.act U m 1 * L.act U n 1) ∧
      (∀ x : X.obj U, L.p U x = 1 ↔ ∃ m, L.act U m 1 = x) ∧
      (∀ (m : M.module.obj U) (x : X.obj U), L.act U m x = L.act U m 1 * x) ∧
      ∀ (x : X.obj U) (m : M.module.obj U), x * L.act U m 1 * x⁻¹ = L.act U (L.p U x • m) 1 := by
  constructor
  · rintro ⟨h₁, h₂⟩ U
    let := A.grp U
    have h₁' (x y : X.obj U) : L.p U (x * y) = L.p U x * L.p U y := h₁ U x y
    have h₂' (m n : M.module.obj U) (x y : X.obj U) :
        L.act U m x * L.act U n y = L.act U (m + L.p U x • n) (x * y) := h₂ U m n x y
    have hp : L.p U 1 = 1 := by
      have h := h₁' 1 1
      rw [_root_.mul_one] at h
      exact left_eq_mul.mp h
    have hl (m : M.module.obj U) (x : X.obj U) : L.act U m x = L.act U m 1 * x := by
      have h := h₂' m 0 1 x
      rw [L.act_zero, smul_zero, add_zero, _root_.one_mul] at h
      exact h.symm
    refine ⟨h₁', fun m n ↦ ?_, fun x ↦ ⟨fun hx ↦ L.exists_act U 1 x (hp.trans hx.symm), ?_⟩, hl, fun x m ↦ ?_⟩
    · rw [h₂', hp, _root_.one_smul, _root_.mul_one]
    · rintro ⟨m, rfl⟩
      rw [L.p_act, hp]
    · rw [mul_inv_eq_iff_eq_mul, ← hl]
      have h := h₂' 0 m x 1
      rwa [L.act_zero, zero_add, _root_.mul_one] at h
  · intro h
    refine ⟨fun U ↦ (h U).1, fun U m n x y ↦ ?_⟩
    let := A.grp U
    obtain ⟨h₁, h₂, -, h₄, h₅⟩ := h U
    change L.act U m x * L.act U n y = L.act U (m + L.p U x • n) (x * y)
    rw [h₄ m x, h₄ n y, h₄ (m + _), h₂, ← h₅]
    simp only [_root_.mul_assoc, inv_mul_cancel_left]

/-- An admissible group law, as an admissible law. -/
def GroupLaw.toAdmissibleLaw (A : GroupLaw X) (hA : A.IsAdmissible L) : L.AdmissibleLaw where
  op U x y := (A.grp U).mul x y
  map_op φ x y := A.map_mul φ x y
  p_op := hA.1
  op_act := hA.2

lemma GroupLaw.isAssoc_toAdmissibleLaw (A : GroupLaw X) (hA : A.IsAdmissible L) : (A.toAdmissibleLaw hA).IsAssoc :=
  fun U x y z ↦ letI := A.grp U; (_root_.mul_assoc x y z).symm

/-- An associative admissible law is a group law, if `p` is surjective on points. -/
noncomputable def AdmissibleLaw.toGroupLaw (P : L.AdmissibleLaw) (hP : P.IsAssoc) (hp : ∀ U, Function.Surjective (L.p U)) :
    GroupLaw X where
  grp U := by
    -- a point over the unit, and the left unit
    let e' : X.obj U := (hp U 1).choose
    have he' : L.p U e' = 1 := (hp U 1).choose_spec
    have h₁ : L.p U e' = L.p U (P.op U e' e') := by rw [P.p_op, he', _root_.mul_one]
    let m : M.module.obj U := L.sub U e' (P.op U e' e') h₁
    have hm : P.op U e' e' = L.act U m e' := (L.act_sub U e' (P.op U e' e') h₁).symm
    let e : X.obj U := L.act U (-m) e'
    have he : L.p U e = 1 := (L.p_act U _ _).trans he'
    have hee : P.op U e e = e := by
      rw [P.op_act, he', _root_.one_smul, hm, ← L.act_add]
      congr 1
      abel
    have hl (x : X.obj U) : P.op U e x = x := by
      have hx : L.p U x = L.p U (P.op U e x) := by rw [P.p_op, he, _root_.one_mul]
      obtain ⟨n, hn⟩ := L.exists_act U x _ hx
      have h := hP U e e x
      rw [hee, ← hn, P.op_act_right, he, _root_.one_smul, ← hn, ← L.act_add] at h
      have h0 := L.act_injective U x h
      have h0' : n = 0 := by simpa using h0
      rw [← hn, h0', L.act_zero]
    have hr (x : X.obj U) : P.op U x e = x := by
      have hx : L.p U x = L.p U (P.op U x e) := by rw [P.p_op, he, _root_.mul_one]
      obtain ⟨n, hn⟩ := L.exists_act U x _ hx
      have h := hP U x e e
      rw [hee, ← hn, P.op_act_left, ← hn, ← L.act_add] at h
      have h0 := L.act_injective U x h
      have h0' : n = 0 := by simpa using h0
      rw [← hn, h0', L.act_zero]
    have hinv (x : X.obj U) : ∃ y, P.op U x y = e := by
      obtain ⟨y, hy⟩ := hp U (L.p U x)⁻¹
      have hxy : L.p U e = L.p U (P.op U x y) := by rw [P.p_op, hy, mul_inv_cancel, he]
      obtain ⟨n, hn⟩ := L.exists_act U e _ hxy
      refine ⟨L.act U ((L.p U x)⁻¹ • -n) y, ?_⟩
      rw [P.op_act_right, smul_inv_smul, ← hn, ← L.act_add, neg_add_cancel, L.act_zero]
    exact
      { mul := P.op U
        mul_assoc := fun x y z ↦ (hP U x y z).symm
        one := e
        one_mul := hl
        mul_one := hr
        inv := fun x ↦ (hinv x).choose
        inv_mul_cancel := fun x ↦ by
          let y := (hinv x).choose
          have hy : P.op U x y = e := (hinv x).choose_spec
          let z := (hinv y).choose
          have hz : P.op U y z = e := (hinv y).choose_spec
          change P.op U y x = e
          have hxz : x = z := by rw [← hr x, ← hz, hP, hy, hl]
          rw [hxz, hz] }
  map_mul φ x y := P.map_op φ x y

lemma AdmissibleLaw.toGroupLaw_mul (P : L.AdmissibleLaw) (hP : P.IsAssoc) (hp : ∀ U, Function.Surjective (L.p U)) (U : Cᵒᵖ)
    (x y : X.obj U) : ((P.toGroupLaw hP hp).grp U).mul x y = P.op U x y := rfl

/-- If `p` is surjective on points, the conditions `(+)ₙ` hold. -/
lemma factors_of_surjective (hp : ∀ U, Function.Surjective (L.p U)) (n : ℕ) : L.Factors n := by
  have lift (U : Cᵒᵖ) (y : Fin n → Y.obj U) : ∃ x : Fin n → X.obj U, (fun i ↦ L.p U (x i)) = y :=
    ⟨fun i ↦ (hp U (y i)).choose, funext fun i ↦ (hp U (y i)).choose_spec⟩
  refine ⟨fun ψ ψ' h ↦ Subtype.ext (funext fun U ↦ funext fun y ↦ ?_), fun φ hφ hφ' ↦ ?_⟩
  · obtain ⟨x, rfl⟩ := lift U y
    exact h U x
  · have key (U : Cᵒᵖ) (x x' : Fin n → X.obj U) (h : (fun i ↦ L.p U (x i)) = fun i ↦ L.p U (x' i)) : φ U x = φ U x' := by
      have hx (i : Fin n) : ∃ m, L.act U m (x i) = x' i := L.exists_act U _ _ (congrFun h i)
      have hx' : x' = fun i ↦ L.act U (hx i).choose (x i) := funext fun i ↦ (hx i).choose_spec.symm
      rw [hx', hφ']
    refine ⟨⟨fun U y ↦ φ U (lift U y).choose, fun U V f y ↦ ?_⟩, fun U x ↦ key U _ _ (lift U _).choose_spec⟩
    refine (hφ f _).trans (key V _ _ ?_)
    rw [(lift V ((groupPower Y n).map f y)).choose_spec]
    funext i
    rw [← L.map_p]
    exact congrArg (Y.map f).hom (congrFun (lift U y).choose_spec i)

end GroupLaw

end LawLiftingData

end CategoryTheory
