/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.Basic.Real.Basic
import SGA.SGA1.ExposeXI.FormGroup
import SGA.SGA1.ExposeXI.KummerCohomology

/-!
# SGA 1, Exposé XI.5.2: torsors under the orthogonal group are not always locally trivial

XI.5.2 says that torsors under the orthogonal group need not be locally trivial, already over a
field, because a quadratic form over a field need not be isomorphic to the standard form.

* `isometryTorsor`: let `F` and `F'` be two integer matrices which are isomorphic on the members of
  a covering. The matrices `M` with `M F Mᵀ = F'` form a torsor under the group that preserves `F`.
* `On S n`: the orthogonal group `T ↦ {M | M Mᵀ = 1}`.
* `exists_not_isLocallyTrivial_On`: for `n ≥ 1` there is a torsor under `O(n)` over `Spec ℝ` which
  is not locally trivial: the matrices `M` with `M Mᵀ = -1`. It compares the forms `∑ xᵢ²` and
  `-∑ xᵢ²`.
-/

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry Matrix

namespace SGA.SGA1.ExposeXI

section Isometry

variable (S : Scheme.{u}) {n : ℕ} (F F' : Matrix (Fin n) (Fin n) ℤ)

/-- The matrices `M ∈ GL_n(R)` with `M F Mᵀ = F'`: the isomorphisms between the forms `F` and
`F'`. -/
def IsIsometry {R : Type*} [CommRing R] (M : GL (Fin n) R) : Prop :=
  (M : Matrix (Fin n) (Fin n) R) * formOver F R * (M : Matrix (Fin n) (Fin n) R)ᵀ = formOver F' R

variable {S F F'}

lemma IsIsometry.map {T T' : Over S} (f : T' ⟶ T) {M : (GLn S n).obj (op T)}
    (hM : IsIsometry F F' (R := Γ(T.left, ⊤)) M) :
    IsIsometry F F' (R := Γ(T'.left, ⊤)) ((GLn S n).map f.op M) := by
  have h := congrArg (fun N : Matrix (Fin n) (Fin n) Γ(T.left, ⊤) ↦ N.map f.left.appTop.hom) hM
  simp only [map_mul_mul_transpose, formOver_map] at h
  exact h

lemma IsIsometry.mul {R : Type*} [CommRing R] {M g : GL (Fin n) R} (hM : IsIsometry F F' M)
    (hg : g ∈ formSubgroup F R) : IsIsometry F F' (M * g) := by
  have hg' := (mem_formSubgroup F g).1 hg
  unfold IsIsometry at hM ⊢
  rw [Units.val_mul, transpose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc _ _ (formOver F R),
    Matrix.mul_assoc _ (_ * formOver F R), hg', hM]

lemma IsIsometry.inv_mul_mem {R : Type*} [CommRing R] {M N : GL (Fin n) R}
    (hM : IsIsometry F F' M) (hN : IsIsometry F F' N) : N⁻¹ * M ∈ formSubgroup F R := by
  have h₁ : (↑N⁻¹ : Matrix (Fin n) (Fin n) R) * (N : Matrix (Fin n) (Fin n) R) = 1 := by
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  have h₂ : (N : Matrix (Fin n) (Fin n) R)ᵀ * (↑N⁻¹ : Matrix (Fin n) (Fin n) R)ᵀ = 1 := by
    rw [← transpose_mul, h₁, transpose_one]
  have hN' : formOver F R = (↑N⁻¹ : Matrix (Fin n) (Fin n) R) * formOver F' R *
      (↑N⁻¹ : Matrix (Fin n) (Fin n) R)ᵀ := by
    rw [← show _ = formOver F' R from hN, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h₁,
      Matrix.one_mul, Matrix.mul_assoc, h₂, Matrix.mul_one]
  rw [mem_formSubgroup, Units.val_mul, transpose_mul, ← Matrix.mul_assoc,
    Matrix.mul_assoc _ _ (formOver F R), Matrix.mul_assoc _ (_ * formOver F R),
    show _ = formOver F' R from hM, ← hN']

variable (S F F')

/-- Let `F` and `F'` be two integer matrices which are isomorphic on the members of a covering of
every `S`-scheme. The matrices `M` with `M F Mᵀ = F'` form an fpqc torsor under the group that
preserves `F`, which acts by `g • M = M g⁻¹`. -/
noncomputable def isometryTorsor
    (hloc : ∀ T : Over S, ∃ R ∈ fpqc S T, ∀ ⦃V : Over S⦄ (f : V ⟶ T), R f →
      ∃ M : GL (Fin n) Γ(V.left, ⊤), IsIsometry F F' M) :
    Torsor (fpqc S) (FormGroup S F) where
  obj :=
    { obj T := {M : GL (Fin n) Γ(T.unop.left, ⊤) // IsIsometry F F' M}
      map f := ↾fun M ↦ ⟨(GLn S n).map f M.1, M.2.map f.unop⟩
      map_id T := by
        ext M : 3
        exact Subtype.ext (congrArg (fun k ↦ k M.1) ((GLn S n).map_id T))
      map_comp f g := by
        ext M : 3
        exact Subtype.ext (congrArg (fun k ↦ k M.1) ((GLn S n).map_comp f g)) }
  isSheaf := by
    intro T R hR x hx
    let y : Presieve.FamilyOfElements (GLn S n ⋙ CategoryTheory.forget GrpCat) R :=
      fun V f hf ↦ (x f hf).1
    have hy : y.Compatible := fun Y₁ Y₂ Z g₁ g₂ f₁ f₂ h₁ h₂ w ↦
      congr_arg Subtype.val (hx g₁ g₂ h₁ h₂ w)
    obtain ⟨t, ht, ht'⟩ := isSheaf_GLn S n R hR y hy
    have hmem : IsIsometry F F' (show GL (Fin n) Γ(T.left, ⊤) from t) := by
      refine matrix_ext_of_covering S hR fun V f hf ↦ ?_
      have h₁ : (glVal (n := n) (T := T) t).map f.left.appTop.hom = glVal (T := V) (y f hf) :=
        congrArg (fun z : (GLn S n).obj (op V) ↦ glVal z) (ht f hf)
      change ((glVal (n := n) (T := T) t) * formOver F _ * (glVal (n := n) (T := T) t)ᵀ).map
        f.left.appTop.hom = (formOver F' _).map f.left.appTop.hom
      rw [map_mul_mul_transpose, formOver_map, formOver_map, h₁]
      exact (x f hf).2
    exact ⟨⟨t, hmem⟩, fun V f hf ↦ Subtype.ext (ht f hf),
      fun z hz ↦ Subtype.ext (ht' _ fun V f hf ↦ congr_arg Subtype.val (hz f hf))⟩
  smul T g M := ⟨M.1 * (show formSubgroup F Γ(T.unop.left, ⊤) from g).1⁻¹,
    M.2.mul ((formSubgroup F _).inv_mem (show formSubgroup F Γ(T.unop.left, ⊤) from g).2)⟩
  one_smul T M := Subtype.ext (by
    change M.1 * 1⁻¹ = M.1
    rw [inv_one, mul_one])
  mul_smul T g h M := Subtype.ext (by
    change M.1 * ((show formSubgroup F Γ(T.unop.left, ⊤) from g).1 *
      (show formSubgroup F Γ(T.unop.left, ⊤) from h).1)⁻¹ = _ * _ * _
    rw [_root_.mul_inv_rev, mul_assoc])
  map_smul {T T'} f g M := Subtype.ext (by
    let m : (GLn S n).obj T := M.1
    let k : (GLn S n).obj T := (show formSubgroup F Γ(T.unop.left, ⊤) from g).1
    change (GLn S n).map f (m * k⁻¹) = (GLn S n).map f m * ((GLn S n).map f k)⁻¹
    rw [_root_.map_mul, _root_.map_inv])
  existsUnique_smul T M N := by
    have h := IsIsometry.inv_mul_mem M.2 N.2
    refine ⟨(⟨N.1⁻¹ * M.1, h⟩ : formSubgroup F Γ(T.unop.left, ⊤)), Subtype.ext ?_, fun g hg ↦ ?_⟩
    · change M.1 * (N.1⁻¹ * M.1)⁻¹ = N.1
      group
    · refine Subtype.ext ?_
      have : M.1 * (show formSubgroup F Γ(T.unop.left, ⊤) from g).1⁻¹ = N.1 :=
        congrArg Subtype.val hg
      change (show formSubgroup F Γ(T.unop.left, ⊤) from g).1 = N.1⁻¹ * M.1
      rw [← this]
      group
  locallyNonempty T := by
    obtain ⟨R, hR, h⟩ := hloc T
    exact ⟨R, hR, fun V f hf ↦ ⟨⟨(h f hf).choose, (h f hf).choose_spec⟩⟩⟩

end Isometry

section Orthogonal

variable (S : Scheme.{u}) (n : ℕ)

/-- XI.5.2: the orthogonal group `O(n)`, `T ↦ {M ∈ GL_n(Γ(T, 𝒪_T)) | M Mᵀ = 1}`. It preserves the
quadratic form `∑ xᵢ²`. -/
noncomputable abbrev On : (Over S)ᵒᵖ ⥤ GrpCat.{u} := FormGroup S (1 : Matrix (Fin n) (Fin n) ℤ)

/-- On a covering of any scheme there is a matrix `M` with `M Mᵀ = -1`: take a square root of `-1`
times the unit matrix. -/
lemma exists_isIsometry_neg_one (T : Over S) :
    ∃ R ∈ fpqc S T, ∀ ⦃V : Over S⦄ (f : V ⟶ T), R f →
      ∃ M : GL (Fin n) Γ(V.left, ⊤), IsIsometry (1 : Matrix (Fin n) (Fin n) ℤ) (-1) M := by
  obtain ⟨R, hR, h⟩ := powGm_locallySurjective S 2 T
    (show (Gm S).obj (op T) from (-1 : (Γ(T.left, ⊤))ˣ))
  refine ⟨R, hR, fun V f hf ↦ ?_⟩
  obtain ⟨v, hv⟩ := h f hf
  let w : (Γ(V.left, ⊤))ˣ := v
  have hw : (w : Γ(V.left, ⊤)) * w = -1 := by
    have h₁ : w ^ 2 = Units.map f.left.appTop.hom.toMonoidHom (-1) := hv
    have h₂ := congrArg Units.val h₁
    rw [← pow_two, ← Units.val_pow_eq_pow_val, h₂]
    change f.left.appTop ((-1 : (Γ(T.left, ⊤))ˣ) : Γ(T.left, ⊤)) = -1
    rw [Units.val_neg, Units.val_one, map_neg, map_one]
  refine ⟨Units.map (Matrix.scalar (Fin n)).toMonoidHom w, ?_⟩
  change Matrix.scalar (Fin n) (w : Γ(V.left, ⊤)) * formOver 1 _ *
    (Matrix.scalar (Fin n) (w : Γ(V.left, ⊤)))ᵀ = formOver (-1) _
  ext i j
  have e : formOver (1 : Matrix (Fin n) (Fin n) ℤ) Γ(V.left, ⊤) = 1 :=
    Matrix.map_one _ (map_zero _) (map_one _)
  rw [e, Matrix.mul_one]
  by_cases hij : i = j
  · subst hij
    simp [hw]
  · simp [hij]

variable {n}

/-- XI.5.2 for the orthogonal group: SGA says that torsors under `O(n)` need not be locally trivial,
already over a field. Here the field is `ℝ` and `n ≥ 1`; the torsor is the one of the isomorphisms
between the forms `∑ xᵢ²` and `-∑ xᵢ²`. -/
theorem exists_not_isLocallyTrivial_On (hn : 0 < n) :
    ∃ Q : Torsor (fpqc (Spec (.of ℝ))) (On (Spec (.of ℝ)) n), ¬ IsLocallyTrivial Q := by
  refine ⟨isometryTorsor _ 1 (-1) (exists_isIsometry_neg_one _ n), fun h ↦ ?_⟩
  obtain ⟨U, hxU, ⟨M⟩⟩ := h (IsLocalRing.closedPoint ℝ)
  have hU : U = ⊤ := by
    refine eq_top_iff.2 fun p _ ↦ ?_
    rwa [show p = IsLocalRing.closedPoint ℝ from Subsingleton.elim (α := PrimeSpectrum ℝ) _ _]
  subst hU
  let e : Γ((⊤ : (Spec (.of ℝ)).Opens).toScheme, ⊤) →+* ℝ :=
    ((⊤ : (Spec (.of ℝ)).Opens).topIso.hom ≫ (Scheme.ΓSpecIso (.of ℝ)).hom).hom
  let M' : GL (Fin n) Γ((⊤ : (Spec (.of ℝ)).Opens).toScheme, ⊤) := M.1
  have hM : IsIsometry (1 : Matrix (Fin n) (Fin n) ℤ) (-1) M' := M.2
  let N : Matrix (Fin n) (Fin n) ℝ :=
    (M' : Matrix (Fin n) (Fin n) Γ((⊤ : (Spec (.of ℝ)).Opens).toScheme, ⊤)).map e
  have hN : N * Nᵀ = -1 := by
    have h₁ := congrArg (fun K : Matrix (Fin n) (Fin n) _ ↦ K.map e) hM
    simp only [map_mul_mul_transpose, formOver_map] at h₁
    have e₁ : formOver (1 : Matrix (Fin n) (Fin n) ℤ) ℝ = 1 :=
      Matrix.map_one _ (map_zero _) (map_one _)
    have e₂ : formOver (-1 : Matrix (Fin n) (Fin n) ℤ) ℝ = -1 := by
      ext i j
      by_cases hij : i = j
      · subst hij
        simp
      · simp [hij]
    rw [e₁, e₂, Matrix.mul_one] at h₁
    exact h₁
  have h₀ := congr_fun (congr_fun hN ⟨0, hn⟩) ⟨0, hn⟩
  rw [Matrix.mul_apply] at h₀
  simp only [transpose_apply, Matrix.neg_apply, Matrix.one_apply_eq] at h₀
  have : 0 ≤ ∑ j, N ⟨0, hn⟩ j * N ⟨0, hn⟩ j := Finset.sum_nonneg fun j _ ↦ mul_self_nonneg _
  linarith

end Orthogonal

end SGA.SGA1.ExposeXI
