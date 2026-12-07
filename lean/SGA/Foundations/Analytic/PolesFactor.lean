/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Analytic.PolesEigenvalues
import SGA.Foundations.Analytic.ModulesExactness

/-!
# Powers of the ideal of the complement of an affine open

Let `X` be a noetherian scheme, `I`, `A` ideal sheaves and `J = I A`, such that the complements `V`,
`W` of the supports of `A` and `J` are affine. Then for every `n` there is `m ≥ n` such that the
inclusion `J^m ⊆ I^n` factors through a finite sum of powers of `A` (`exists_factor`). Over `V` the
powers of `A` are free, and `J^m = I^m`, so near the points of `V` the inclusion `I^m ⊆ I^n` factors
through a free module.

The reason: on the affine `W` the ideal `I^n` is the unit ideal, so `1 = ∑ c_j b_j` with functions
`c_j` on `W` and sections `b_j` of `I^n` on `V`. The `c_j` and `b_j` extend to maps from powers of
`J` and of `A`.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite TopologicalSpace AlgebraicGeometry
open Stacks.AlgebraicGeometry.IdealPowerColimit

namespace AlgebraicGeometry.CohomologyAux

variable {X : Scheme.{u}}

/-- If `W ⊆ V` are affine and `W` does not meet the support of `I`, then `1 = ∑ c_j b_j` on `W`,
with
`b_j ∈ I(V)^n`. -/
lemma exists_sum_mul_eq_one (I : X.IdealSheafData) (n : ℕ) {V W : X.Opens} (hV : IsAffineOpen V)
    (hW : IsAffineOpen W) (hWV : W ≤ V) (hWI : ∀ x ∈ W, x ∉ I.support) :
    ∃ (r : ℕ) (c : Fin r → Γ(X, W)) (b : Fin r → Γ(X, V)), (∀ j, b j ∈ I.ideal ⟨V, hV⟩ ^ n) ∧
      ∑ j, c j * X.presheaf.map (homOfLE hWV).op (b j) = 1 := by
  let s : Set Γ(X, W) := X.presheaf.map (homOfLE hWV).op '' (I.ideal ⟨V, hV⟩ ^ n : Ideal Γ(X, V))
  have hs : Ideal.span s = ⊤ := by
    rw [← hW.iSup_basicOpen_eq_self_iff]
    refine le_antisymm (iSup_le fun f ↦ X.basicOpen_le _) fun x hx ↦ ?_
    have h := hWI x hx
    rw [Scheme.IdealSheafData.mem_support_iff_of_mem (U := ⟨V, hV⟩) (hWV hx),
      Scheme.mem_zeroLocus_iff] at h
    push Not at h
    obtain ⟨g, hg, hgx⟩ := h
    refine Opens.mem_iSup.mpr ⟨⟨_, g ^ n, Ideal.pow_mem_pow hg n, rfl⟩, ?_⟩
    change x ∈ X.basicOpen (X.presheaf.map (homOfLE hWV).op (g ^ n))
    rw [Scheme.basicOpen_res]
    refine ⟨hx, ?_⟩
    have hV' := hWV hx
    exact (Scheme.mem_basicOpen X _ x hV').mpr (by
      rw [map_pow]
      exact ((Scheme.mem_basicOpen X _ x hV').mp hgx).pow n)
  have h1 : (1 : Γ(X, W)) ∈ Submodule.span Γ(X, W) s := by
    have : (1 : Γ(X, W)) ∈ Ideal.span s := hs ▸ Submodule.mem_top
    exact this
  obtain ⟨r, c, g, hg⟩ := Submodule.mem_span_set'.mp h1
  choose b hb hbg using fun j ↦ (g j).2
  exact ⟨r, c, b, hb, by
    rw [← hg]
    exact Finset.sum_congr rfl fun j _ ↦ congrArg (c j * ·) (hbg j)⟩

/-- The inclusion `I^n ⊆ 𝒪_X`. -/
abbrev powι (I : X.IdealSheafData) (n : ℕ) : idealPow I n ⟶ structureModule X :=
  submoduleι (Stacks.AlgebraicGeometry.IdealPower.idealPowerMultiple I n (structureModule X))

lemma idealPowerMultiple_le_of_le {J I : X.IdealSheafData} (h : J ≤ I) (m : ℕ) :
    Stacks.AlgebraicGeometry.IdealPower.idealPowerMultiple J m (structureModule X) ≤
      Stacks.AlgebraicGeometry.IdealPower.idealPowerMultiple I m (structureModule X) := by
  rw [Stacks.AlgebraicGeometry.IdealPower.idealPowerMultiple_le_iff]
  intro V
  exact (Submodule.smul_mono_left (Ideal.pow_right_mono (h V) m)).trans
    (Stacks.AlgebraicGeometry.IdealPower.le_idealPowerMultiple_obj I m (structureModule X) V)

/-- The inclusion `J^m ⊆ I^m`, for `J ⊆ I`. -/
def subPowMap {J I : X.IdealSheafData} (h : J ≤ I) (m : ℕ) : idealPow J m ⟶ idealPow I m :=
  submoduleHomOfLE (idealPowerMultiple_le_of_le h m)

lemma subPowMap_ι {J I : X.IdealSheafData} (h : J ≤ I) (m : ℕ) :
    subPowMap h m ≫ powι I m = powι J m :=
  submoduleHomOfLE_ι (idealPowerMultiple_le_of_le h m)

lemma idealPowMap_ι (I : X.IdealSheafData) {n m : ℕ} (h : n ≤ m) :
    idealPowMap I h ≫ powι I n = powι I m :=
  submoduleHomOfLE_ι (Stacks.AlgebraicGeometry.IdealPower.idealPowerMultiple_antitone I
    (structureModule X) h)

lemma idealPowMap_subPowMap {J I : X.IdealSheafData} (h : J ≤ I) {n m : ℕ} (hnm : n ≤ m) :
    idealPowMap J hnm ≫ subPowMap h n = subPowMap h m ≫ idealPowMap I hnm := by
  rw [← cancel_mono (powι I n), Category.assoc, Category.assoc, subPowMap_ι, idealPowMap_ι,
    idealPowMap_ι, subPowMap_ι]

variable [IsNoetherian X]

/-- **The inclusion `J^m ⊆ I^n` factors through a sum of powers of `A`**, for `m` large, if `J ⊆ I`,
the complements `W ⊆ V` of the supports of `J` and `A` are affine, and `W` does not meet the support
of `I`. (Take `J = I A`.) -/
theorem exists_factor {J I A : X.IdealSheafData} (hJI : J ≤ I)
    (hWV : (J.support.compl : X.Opens) ≤ A.support.compl)
    (hWI : ∀ x ∈ (J.support.compl : X.Opens), x ∉ I.support)
    (hV : IsAffineOpen (A.support.compl : X.Opens)) (hW : IsAffineOpen (J.support.compl : X.Opens))
    (n : ℕ) : ∃ (m : ℕ) (h : n ≤ m) (r : ℕ) (l : Fin r → ℕ)
      (α : idealPow J m ⟶ ⨁ fun j ↦ idealPow A (l j))
      (β : (⨁ fun j ↦ idealPow A (l j)) ⟶ idealPow I n),
      α ≫ β = subPowMap hJI m ≫ idealPowMap I h := by
  have hq := isQuasicoherent_idealPow I n
  obtain ⟨r, c, b, hb, hsum⟩ := exists_sum_mul_eq_one I n hV hW hWV hWI
  -- the `b_j` as sections of `I^n` over `V`
  let b' : ∀ j, Γ(idealPow I n, (A.support.compl : X.Opens)) := fun j ↦ ⟨b j, by
    have h := obj_idealPow_affineOpen I n ⟨A.support.compl, hV⟩
    exact h.ge (hb j)⟩
  choose l hl β hβ using fun j ↦ exists_hom_idealPow (I := A) (idealPow I n) (b' j) 0
  -- the `c_j` as sections of `A^{l j}` over `W`
  let c' : ∀ j, Γ(idealPow A (l j), (J.support.compl : X.Opens)) := fun j ↦
    c j • (idealPow A (l j)).presheaf.map (homOfLE hWV).op (oneSection A (l j))
  choose m hm η hη using fun j ↦
    have := isQuasicoherent_idealPow A (l j)
    exists_hom_idealPow (I := J) (idealPow A (l j)) (c' j) n
  -- a common power
  let M : ℕ := n + ∑ j, m j
  have hM : ∀ j, m j ≤ M := fun j ↦
    (Finset.single_le_sum (fun i _ ↦ Nat.zero_le (m i)) (Finset.mem_univ j)).trans
      (Nat.le_add_left _ _)
  let α : idealPow J M ⟶ ⨁ fun j ↦ idealPow A (l j) :=
    biproduct.lift fun j ↦ idealPowMap J (hM j) ≫ η j
  let β' : (⨁ fun j ↦ idealPow A (l j)) ⟶ idealPow I n := biproduct.desc β
  have hj : ∀ j, poleValue J ((idealPowMap J (hM j) ≫ η j) ≫ β j) =
      c j • (idealPow I n).presheaf.map (homOfLE hWV).op (b' j) := fun j ↦ by
    rw [poleValue_comp, poleValue_idealPowMap_comp, hη, Scheme.Modules.Hom.app_smul,
      ← app_naturality]
    exact congrArg (fun z ↦ c j • (idealPow I n).presheaf.map (homOfLE hWV).op z) (hβ j)
  have hval : poleValue J (α ≫ β') =
      poleValue J (subPowMap hJI M ≫ idealPowMap I (Nat.le_add_right n _)) := by
    have e : α ≫ β' = ∑ j, (idealPowMap J (hM j) ≫ η j) ≫ β j := biproduct.lift_desc
    have h₁ : poleValue J (α ≫ β') = ∑ j, poleValue J ((idealPowMap J (hM j) ≫ η j) ≫ β j) := by
      rw [e]
      let P : (idealPow J M ⟶ idealPow I n) →+ Γ(idealPow I n, (J.support.compl : X.Opens)) :=
        { toFun := fun φ ↦ poleValue J φ
          map_zero' := rfl
          map_add' := fun _ _ ↦ rfl }
      exact map_sum P _ _
    rw [h₁, Finset.sum_congr rfl fun j _ ↦ hj j]
    let v : Γ(idealPow I n, (J.support.compl : X.Opens)) →+ Γ(X, (J.support.compl : X.Opens)) :=
      { toFun := fun t ↦ (t.1 : Γ(X, (J.support.compl : X.Opens)))
        map_zero' := rfl
        map_add' := fun _ _ ↦ rfl }
    have hv : Function.Injective v := fun s t h ↦ Subtype.ext h
    apply hv
    rw [map_sum]
    exact hsum
  obtain ⟨k, hk, e⟩ := exists_idealPowMap_comp_eq (I := J) (F := idealPow I n) _ _ hval
  refine ⟨k, (Nat.le_add_right n _).trans hk, r, l, idealPowMap J hk ≫ α, β', ?_⟩
  rw [Category.assoc, e, ← Category.assoc, idealPowMap_subPowMap, Category.assoc, idealPowMap_comp]

end AlgebraicGeometry.CohomologyAux
