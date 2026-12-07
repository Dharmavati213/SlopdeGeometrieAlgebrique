/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.LinearAlgebra.SymplecticGroup
import SGA.SGA1.ExposeXI.FormGroup
import SGA.SGA1.ExposeXI.SymplecticForms

/-!
# SGA 1, Exposé XI.5.2: torsors under the symplectic group are locally trivial

* `Sp S n`: the sheaf of groups `T ↦ Sp_{2n}(Γ(T, 𝒪_T))` on `S`-schemes. Its sections are mathlib's
  symplectic matrices (`mem_formSubgroup_symplectic_iff`).
* `isLocallyTrivial_Sp`: every fpqc torsor under `Sp S n` is locally trivial for the Zariski
  topology.
* `h1SpEquivZariski`: so `H¹(S, Sp_{2n}) ≅ H¹(S_Zar, Sp_{2n}(𝒪_S))`.

Proof. A torsor `Q` under `Sp_{2n}` gives a torsor under `GL_{2n}`, which has sections locally
(XI.5.1). Such a section gives an alternating matrix `Ω` (`exists_twistedForm`). Over the local
rings of `S` all these matrices are isomorphic to the standard one (`exists_symplectic_equiv`),
hence also near each point. Then `Q` has a section near that point.
-/

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry Matrix TopologicalSpace

namespace SGA.SGA1.ExposeXI

section Spreading

variable (X : Scheme.{u}) (x : X)

/-- Finitely many elements of the local ring at `x` come from sections over one open set. -/
lemma exists_sections_of_stalk {ι : Type*} [Finite ι] (a : ι → X.presheaf.stalk x) :
    ∃ (U : X.Opens) (hx : x ∈ U) (b : ι → Γ(X, U)), ∀ i, X.presheaf.germ U x hx (b i) = a i := by
  choose U hxU b hb using fun i ↦ X.presheaf.exists_germ_eq (a i)
  have hfin : x ∈ (⨅ i, U i : X.Opens) := by
    rw [← SetLike.mem_coe, Opens.coe_iInf]
    exact Set.mem_iInter.2 hxU
  refine ⟨⨅ i, U i, hfin, fun i ↦ X.presheaf.map (homOfLE (iInf_le U i)).op (b i), fun i ↦ ?_⟩
  exact (X.presheaf.germ_res_apply _ _ _ _).trans (hb i)

/-- Finitely many equalities of sections which hold in the local ring at `x` hold near `x`. -/
lemma exists_res_eq_of_germ_eq {ι : Type*} [Finite ι] {U : X.Opens} (hx : x ∈ U)
    (a b : ι → Γ(X, U))
    (h : ∀ i, X.presheaf.germ U x hx (a i) = X.presheaf.germ U x hx (b i)) :
    ∃ (V : X.Opens) (i : V ≤ U), x ∈ V ∧
      ∀ j, X.presheaf.map (homOfLE i).op (a j) = X.presheaf.map (homOfLE i).op (b j) := by
  choose V hxV i₁ i₂ hV using fun j ↦ X.presheaf.germ_eq x hx hx (a j) (b j) (h j)
  have hfin : x ∈ (U ⊓ ⨅ j, V j : X.Opens) := by
    refine ⟨hx, ?_⟩
    rw [Opens.coe_iInf]
    exact Set.mem_iInter.2 hxV
  refine ⟨U ⊓ ⨅ j, V j, inf_le_left, hfin, fun j ↦ ?_⟩
  have hj : U ⊓ ⨅ j, V j ≤ V j := inf_le_right.trans (iInf_le V j)
  have key (c : Γ(X, U)) : X.presheaf.map (homOfLE (inf_le_left : U ⊓ ⨅ j, V j ≤ U)).op c =
      X.presheaf.map (homOfLE hj).op (X.presheaf.map (i₁ j).op c) := by
    rw [← CategoryTheory.comp_apply, ← Functor.map_comp]
    rfl
  rw [key, key, hV j, Subsingleton.elim (i₂ j) (i₁ j)]

variable {X x} {n : ℕ} {F : Matrix (Fin n) (Fin n) ℤ}

/-- If a matrix `Ω` is isomorphic to `F` over the local ring at `x`, that is `H Ω Hᵀ = F`, then it
is isomorphic to `F` near `x`. -/
theorem exists_open_of_stalk_form (Ω : Matrix (Fin n) (Fin n) Γ(X, ⊤))
    (H : GL (Fin n) (X.presheaf.stalk x))
    (hH : (H : Matrix _ _ _) * Ω.map (X.presheaf.germ ⊤ x trivial).hom * (H : Matrix _ _ _)ᵀ =
      formOver F _) :
    ∃ W : X.Opens, x ∈ W ∧ ∃ h : GL (Fin n) Γ(W.toScheme, ⊤),
      (h : Matrix _ _ _) * Ω.map W.ι.appTop.hom * (h : Matrix _ _ _)ᵀ = formOver F _ := by
  obtain ⟨U, hx, b, hb⟩ := exists_sections_of_stalk X x
    (Sum.elim (fun p : Fin n × Fin n ↦ (H : Matrix (Fin n) (Fin n) (X.presheaf.stalk x)) p.1 p.2)
      (fun p : Fin n × Fin n ↦ (↑H⁻¹ : Matrix (Fin n) (Fin n) (X.presheaf.stalk x)) p.1 p.2))
  let γ : Γ(X, U) →+* X.presheaf.stalk x := (X.presheaf.germ U x hx).hom
  let M : Matrix (Fin n) (Fin n) Γ(X, U) := Matrix.of fun i j ↦ b (Sum.inl (i, j))
  let M' : Matrix (Fin n) (Fin n) Γ(X, U) := Matrix.of fun i j ↦ b (Sum.inr (i, j))
  let ΩU : Matrix (Fin n) (Fin n) Γ(X, U) := Ω.map (X.presheaf.map (homOfLE le_top).op).hom
  have hM : M.map γ = H := by
    ext i j
    exact hb (Sum.inl (i, j))
  have hM' : M'.map γ = (↑H⁻¹ : Matrix _ _ _) := by
    ext i j
    exact hb (Sum.inr (i, j))
  have hΩ : ΩU.map γ = Ω.map (X.presheaf.germ ⊤ x trivial).hom := by
    ext i j
    exact X.presheaf.germ_res_apply (homOfLE le_top) x hx (Ω i j)
  have h₁ : (M * M').map γ = (1 : Matrix (Fin n) (Fin n) Γ(X, U)).map γ := by
    rw [Matrix.map_mul, hM, hM', ← Units.val_mul, mul_inv_cancel, Units.val_one,
      Matrix.map_one _ (map_zero _) (map_one _)]
  have h₂ : (M * ΩU * Mᵀ).map γ = (formOver F Γ(X, U)).map γ := by
    rw [map_mul_mul_transpose, hM, hΩ, hH, formOver_map]
  obtain ⟨V, i, hxV, hV⟩ := exists_res_eq_of_germ_eq X x hx
    (Sum.elim (fun p : Fin n × Fin n ↦ (M * M') p.1 p.2)
      (fun p : Fin n × Fin n ↦ (M * ΩU * Mᵀ) p.1 p.2))
    (Sum.elim (fun p : Fin n × Fin n ↦ (1 : Matrix (Fin n) (Fin n) Γ(X, U)) p.1 p.2)
      (fun p : Fin n × Fin n ↦ formOver F Γ(X, U) p.1 p.2)) (by
      rintro (p | p)
      · exact congr_fun (congr_fun h₁ p.1) p.2
      · exact congr_fun (congr_fun h₂ p.1) p.2)
  let ρ : Γ(X, U) →+* Γ(V.toScheme, ⊤) :=
    (X.presheaf.map (homOfLE i).op ≫ V.topIso.inv).hom
  have hρ (N N' : Matrix (Fin n) (Fin n) Γ(X, U))
      (h : N.map (X.presheaf.map (homOfLE i).op) = N'.map (X.presheaf.map (homOfLE i).op)) :
      N.map ρ = N'.map ρ := by
    ext k l
    exact congrArg V.topIso.inv (congr_fun (congr_fun h k) l)
  have e₁ : (M * M').map ρ = (1 : Matrix (Fin n) (Fin n) Γ(X, U)).map ρ :=
    hρ _ _ (by ext k l; exact hV (Sum.inl (k, l)))
  have e₂ : (M * ΩU * Mᵀ).map ρ = (formOver F Γ(X, U)).map ρ :=
    hρ _ _ (by ext k l; exact hV (Sum.inr (k, l)))
  rw [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)] at e₁
  rw [map_mul_mul_transpose, formOver_map] at e₂
  have hΩ' : ΩU.map ρ = Ω.map V.ι.appTop.hom := by
    ext k l
    change (X.presheaf.map (homOfLE le_top).op ≫ X.presheaf.map (homOfLE i).op ≫ V.topIso.inv)
      (Ω k l) = V.ι.appTop (Ω k l)
    congr 2
    rw [← Category.assoc, Iso.comp_inv_eq, ← Functor.map_comp, Scheme.Opens.ι_appTop,
      Scheme.Opens.topIso_hom]
    erw [← Functor.map_comp]
    rfl
  exact ⟨V, hxV, ⟨M.map ρ, M'.map ρ, e₁, mul_eq_one_comm.1 e₁⟩, by rw [← hΩ']; exact e₂⟩

end Spreading

section Standard

variable (n : ℕ)

/-- The standard alternating form on `ℤⁿ × ℤⁿ`, as a matrix. -/
def symplecticMatrix : Matrix (Fin (n + n)) (Fin (n + n)) ℤ :=
  (-(J (Fin n) ℤ)).submatrix finSumFinEquiv.symm finSumFinEquiv.symm

variable {n} {R : Type*} [CommRing R]

lemma formOver_symplecticMatrix_apply (a b : Fin n ⊕ Fin n) :
    formOver (symplecticMatrix n) R (finSumFinEquiv a) (finSumFinEquiv b) = -(J (Fin n) R) a b := by
  rcases a with a | a <;> rcases b with b | b <;>
    simp [symplecticMatrix, Matrix.J, Matrix.one_apply, -finSumFinEquiv_apply_left,
      -finSumFinEquiv_apply_right, apply_ite (Int.cast : ℤ → R)]

/-- The matrices that preserve the standard alternating form are the symplectic matrices. -/
lemma mem_formSubgroup_symplectic_iff (M : GL (Fin (n + n)) R) :
    M ∈ formSubgroup (symplecticMatrix n) R ↔
      (M : Matrix (Fin (n + n)) (Fin (n + n)) R).submatrix finSumFinEquiv finSumFinEquiv ∈
        symplecticGroup (Fin n) R := by
  have hF : (formOver (symplecticMatrix n) R).submatrix finSumFinEquiv finSumFinEquiv =
      -(J (Fin n) R) := by
    ext i j
    exact formOver_symplecticMatrix_apply i j
  rw [mem_formSubgroup, SymplecticGroup.mem_iff,
    ← (Matrix.reindex (finSumFinEquiv (m := n) (n := n)).symm finSumFinEquiv.symm).injective.eq_iff]
  simp only [reindex_apply, Equiv.symm_symm]
  rw [← Matrix.submatrix_mul_equiv _ _ _ finSumFinEquiv _,
    ← Matrix.submatrix_mul_equiv _ _ _ finSumFinEquiv _, hF, transpose_submatrix]
  simp only [Matrix.mul_neg, Matrix.neg_mul, neg_inj]

/-- A vector with `n + n` entries, as two vectors with `n` entries. -/
def splitVec : (Fin (n + n) → R) ≃ₗ[R] (Fin n → R) × (Fin n → R) :=
  (LinearEquiv.funCongrLeft R R finSumFinEquiv).trans (LinearEquiv.sumArrowLequivProdArrow _ _ R R)

lemma dotProduct_symplecticMatrix (v w : Fin (n + n) → R) :
    v ⬝ᵥ formOver (symplecticMatrix n) R *ᵥ w =
      standardAlternating n (splitVec v) (splitVec w) := by
  simp only [dotProduct, mulVec]
  rw [← (finSumFinEquiv (m := n) (n := n)).sum_comp]
  simp only [← (finSumFinEquiv (m := n) (n := n)).sum_comp (fun j ↦ _ * w j),
    formOver_symplecticMatrix_apply, Fintype.sum_sum_type]
  have h₁ (i : Fin n) : (splitVec v).1 i = v (finSumFinEquiv (Sum.inl i)) := rfl
  have h₂ (i : Fin n) : (splitVec v).2 i = v (finSumFinEquiv (Sum.inr i)) := rfl
  have h₃ (i : Fin n) : (splitVec w).1 i = w (finSumFinEquiv (Sum.inl i)) := rfl
  have h₄ (i : Fin n) : (splitVec w).2 i = w (finSumFinEquiv (Sum.inr i)) := rfl
  rw [standardAlternating, Finset.sum_sub_distrib]
  simp only [h₁, h₂, h₃, h₄]
  simp [Matrix.J, Matrix.one_apply, sub_eq_add_neg, -finSumFinEquiv_apply_left,
    -finSumFinEquiv_apply_right]

lemma mul_mul_transpose_apply {m : ℕ} (A M : Matrix (Fin m) (Fin m) R) (i j : Fin m) :
    (A * M * Aᵀ) i j = A i ⬝ᵥ M *ᵥ A j := by
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  rfl

lemma standardAlternating_self (p : (Fin n → R) × (Fin n → R)) : standardAlternating n p p = 0 :=
  Finset.sum_eq_zero fun i _ ↦ by ring

lemma standardAlternating_neg (p q : (Fin n → R) × (Fin n → R)) :
    standardAlternating n p q = -standardAlternating n q p := by
  rw [standardAlternating, standardAlternating, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

lemma isUnit_det_symplecticMatrix : IsUnit (formOver (symplecticMatrix n) R).det := by
  have h : (formOver (symplecticMatrix n) R).det =
      Int.castRingHom R (symplecticMatrix n).det := (RingHom.map_det _ _).symm
  rw [h]
  refine IsUnit.map _ ?_
  rw [symplecticMatrix, det_submatrix_equiv_self, det_neg]
  exact (isUnit_one.neg.pow _).mul (isUnit_det_J _ _)

/-- The value `v Ω v` of an alternating matrix is `0`. -/
lemma dotProduct_self_eq_zero {m : ℕ} (Ω : Matrix (Fin m) (Fin m) R) (h₀ : ∀ i, Ω i i = 0)
    (h₁ : ∀ i j, Ω i j = -Ω j i) (v : Fin m → R) : v ⬝ᵥ Ω *ᵥ v = 0 := by
  simp only [dotProduct, mulVec, Finset.mul_sum]
  rw [← Finset.sum_product']
  refine Finset.sum_involution (fun p _ ↦ p.swap) (fun p _ ↦ ?_) (fun p _ hp h ↦ hp ?_)
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ ↦ Prod.swap_swap _)
  · rw [Prod.fst_swap, Prod.snd_swap, h₁ p.2 p.1]
    ring
  · have : p.1 = p.2 := (congrArg Prod.fst h).symm
    rw [this, h₀]
    ring

/-- XI.5.2, the fact about forms, with matrices: over a local ring, every invertible alternating
matrix `Ω` of size `2n` is isomorphic to the standard one. -/
theorem exists_symplectic_matrix [IsLocalRing R] (Ω : Matrix (Fin (n + n)) (Fin (n + n)) R)
    (h₀ : ∀ i, Ω i i = 0) (h₁ : ∀ i j, Ω i j = -Ω j i) (hu : IsUnit Ω.det) :
    ∃ H : GL (Fin (n + n)) R, (H : Matrix _ _ R) * Ω * (H : Matrix _ _ R)ᵀ =
      formOver (symplecticMatrix n) R := by
  let B : LinearMap.BilinForm R (Fin (n + n) → R) := Matrix.toBilin' Ω
  have hB (v w) : B v w = v ⬝ᵥ Ω *ᵥ w := Matrix.toBilin'_apply' Ω v w
  have halt : B.IsAlt := fun v ↦ (hB v v).trans (dotProduct_self_eq_zero Ω h₀ h₁ v)
  have hbij : Function.Bijective B := by
    have hdet : IsUnit Ω := (isUnit_iff_isUnit_det Ω).2 hu
    obtain ⟨U, rfl⟩ := hdet
    constructor
    · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro v hv
      have h : v ᵥ* (U : Matrix (Fin (n + n)) (Fin (n + n)) R) = 0 := by
        ext i
        have := LinearMap.congr_fun hv (Pi.single i 1)
        rw [hB, dotProduct_mulVec] at this
        simpa using this
      have h' := congrArg (fun w ↦ w ᵥ* (↑U⁻¹ : Matrix (Fin (n + n)) (Fin (n + n)) R)) h
      simpa [vecMul_vecMul, ← Units.val_mul] using h'
    · intro ψ
      refine ⟨(fun i ↦ ψ (Pi.single i 1)) ᵥ* (↑U⁻¹ : Matrix (Fin (n + n)) (Fin (n + n)) R), ?_⟩
      refine LinearMap.pi_ext' fun i ↦ LinearMap.ext_ring ?_
      change B _ (Pi.single i 1) = ψ (Pi.single i 1)
      rw [hB, dotProduct_mulVec, vecMul_vecMul, ← Units.val_mul, inv_mul_cancel, Units.val_one,
        vecMul_one]
      simp
  obtain ⟨k, φ, hφ⟩ := exists_symplectic_equiv (Module.finrank R (Fin (n + n) → R) + 1) B halt hbij
    (Nat.lt_succ_self _)
  have hk : k = n := by
    have := φ.finrank_eq
    simp only [Module.finrank_prod, Module.finrank_fin_fun] at this
    omega
  subst hk
  let h : Matrix (Fin (k + k)) (Fin (k + k)) R := Matrix.of fun i ↦ φ (splitVec (Pi.single i 1))
  have hh : h * Ω * hᵀ = formOver (symplecticMatrix k) R := by
    ext i j
    rw [mul_mul_transpose_apply, ← hB]
    change B (φ _) (φ _) = _
    rw [hφ, ← dotProduct_symplecticMatrix]
    simp
  have hdet : IsUnit h.det := by
    have := congrArg Matrix.det hh
    rw [det_mul, det_mul] at this
    refine isUnit_of_mul_isUnit_left (y := Ω.det * hᵀ.det) ?_
    rw [← mul_assoc, this]
    exact isUnit_det_symplecticMatrix
  exact ⟨((isUnit_iff_isUnit_det h).2 hdet).unit, hh⟩

end Standard

section Torsors

variable (S : Scheme.{u}) (n : ℕ)

/-- XI.5.2: the symplectic group `Sp_{2n}` as a sheaf of groups on `S`-schemes. Its sections over
`T` are the symplectic matrices with entries in `Γ(T, 𝒪_T)`, see
`mem_formSubgroup_symplectic_iff`. -/
noncomputable abbrev Sp : (Over S)ᵒᵖ ⥤ GrpCat.{u} := FormGroup S (symplecticMatrix n)

variable {S n}

/-- XI.5.2 for the symplectic group: every fpqc torsor under `Sp_{2n}` (in particular every
principal homogeneous bundle) is locally trivial for the Zariski topology. -/
theorem isLocallyTrivial_Sp (Q : Torsor (fpqc S) (Sp S n)) : IsLocallyTrivial Q := fun x ↦ by
  obtain ⟨U, hxU, ⟨s⟩⟩ := isLocallyTrivial_GLn (glTorsor Q) x
  let T : Over S := (opensToOver S).obj U
  obtain ⟨Ω, hΩ⟩ := exists_twistedForm (T := T) s
  have hloc {V : Over S} (f : V ⟶ T) (e : Q.obj.obj (op V)) (i j : Fin (n + n)) :
      f.left.appTop (Ω i j) = standardAlternating n
        (splitVec (glVal ((glTorsor Q).diff ((toGLTorsor Q).hom.app _ e)
          ((glTorsor Q).obj.map f.op s)) i))
        (splitVec (glVal ((glTorsor Q).diff ((toGLTorsor Q).hom.app _ e)
          ((glTorsor Q).obj.map f.op s)) j)) := by
    rw [← dotProduct_symplecticMatrix, ← mul_mul_transpose_apply]
    exact congr_fun (congr_fun (hΩ f e) i) j
  have hsep (a b : Γ(T.left, ⊤))
      (h : ∀ ⦃V : Over S⦄ (f : V ⟶ T), Nonempty (Q.obj.obj (op V)) →
        f.left.appTop a = f.left.appTop b) : a = b :=
    (isSheaf_ringPresheaf S _ (Q.nonemptySieve_mem T)).isSeparatedFor.ext fun V f hf ↦ h f hf
  have h₀ (i) : Ω i i = 0 := hsep _ _ fun V f ⟨e⟩ ↦ by
    rw [hloc f e, standardAlternating_self, map_zero]
  have h₁ (i j) : Ω i j = -Ω j i := hsep _ _ fun V f ⟨e⟩ ↦ by
    rw [map_neg, hloc f e, hloc f e, standardAlternating_neg]
  have hu : IsUnit Ω.det := by
    have hV {V : Over S} (f : V ⟶ T) (hf : Nonempty (Q.obj.obj (op V))) :
        IsUnit (f.left.appTop Ω.det) := by
      obtain ⟨e⟩ := hf
      have : f.left.appTop Ω.det = (Ω.map f.left.appTop).det := RingHom.map_det f.left.appTop.hom Ω
      rw [this, hΩ f e, localForm, det_mul, det_mul, det_transpose]
      have hg := (isUnit_iff_isUnit_det _).1 (Units.isUnit
        (show GL (Fin (n + n)) Γ(V.left, ⊤) from
          (glTorsor Q).diff ((toGLTorsor Q).hom.app _ e) ((glTorsor Q).obj.map f.op s)))
      exact (hg.mul isUnit_det_symplecticMatrix).mul hg
    obtain ⟨w, hw, -⟩ := isSheaf_Gm S _ (Q.nonemptySieve_mem T)
      (fun V f hf ↦ ((hV f hf).unit : (Γ(V.left, ⊤))ˣ)) (by
        intro V V' Z g g' f f' hf hf' w
        refine Units.ext ?_
        change g.left.appTop (f.left.appTop Ω.det) = g'.left.appTop (f'.left.appTop Ω.det)
        have e := congrArg (fun k : Z ⟶ T ↦ k.left.appTop Ω.det) w
        simpa only [Over.comp_left, Scheme.Hom.comp_appTop, CommRingCat.comp_apply] using e)
    have : ((show (Γ(T.left, ⊤))ˣ from w) : Γ(T.left, ⊤)) = Ω.det := hsep _ _ fun V f hf ↦
      congrArg (fun y : (Γ(V.left, ⊤))ˣ ↦ (y : Γ(V.left, ⊤))) (hw f hf)
    rw [← this]
    exact Units.isUnit _
  let x' : T.left := (⟨x, hxU⟩ : U)
  let γ := (T.left.presheaf.germ ⊤ x' trivial).hom
  obtain ⟨H, hH⟩ := exists_symplectic_matrix (R := T.left.presheaf.stalk x') (Ω.map γ)
    (fun i ↦ by rw [map_apply, h₀, map_zero]) (fun i j ↦ by rw [map_apply, map_apply, h₁, map_neg])
    (by
      have : (Ω.map γ).det = γ Ω.det := (RingHom.map_det γ Ω).symm
      rw [this]
      exact hu.map γ)
  obtain ⟨W, hxW, h, hh⟩ := exists_open_of_stalk_form Ω H hH
  let b : (W : Scheme.{u}) ⟶ S := W.ι ≫ U.ι
  have : IsOpenImmersion b :=
    inferInstanceAs (IsOpenImmersion ((show (U : Scheme.{u}).Opens from W).ι ≫ U.ι))
  obtain ⟨t⟩ := exists_section_of_twistedForm (T' := Over.mk b)
    (Over.homMk W.ι rfl : Over.mk b ⟶ T) s Ω hΩ h hh
  have hrange : Set.range b.opensRange.ι ⊆ Set.range b := by
    rw [Scheme.Opens.range_ι, Scheme.Hom.coe_opensRange]
  refine ⟨b.opensRange, ?_, ⟨Q.obj.map (Over.homMk (IsOpenImmersion.lift b b.opensRange.ι hrange)
    (IsOpenImmersion.lift_fac _ _ _) : (opensToOver S).obj b.opensRange ⟶ Over.mk b).op t⟩⟩
  rw [← SetLike.mem_coe, Scheme.Hom.coe_opensRange]
  exact ⟨⟨x', hxW⟩, rfl⟩

variable (S n) in
/-- XI.5.2 (with XI.5.3) for the symplectic group: `H¹(S, Sp_{2n}) ≅ H¹(S_Zar, Sp_{2n}(𝒪_S))`. -/
noncomputable def h1SpEquivZariski :
    H1 (fpqc S) (Sp S n) ≃ H1 (Opens.grothendieckTopology S) (zariskiSheaf (Sp S n)) :=
  h1EquivOfLocallyTrivial (isSheaf_FormGroup S _) isLocallyTrivial_Sp

end Torsors

end SGA.SGA1.ExposeXI
