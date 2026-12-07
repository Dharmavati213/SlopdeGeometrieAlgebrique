/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXI.GeneralLinearTorsors

/-!
# SGA 1, Exposé XI.5.2: the group of matrices that preserve a form

Let `F` be an `n × n` matrix with integer entries. We study the sheaf of groups
`T ↦ {M ∈ GL_n(Γ(T, 𝒪_T)) | M F Mᵀ = F}` on `S`-schemes (`FormGroup`). The symplectic group and the
orthogonal group are of this kind.

* `isSheaf_FormGroup`: it is an fpqc sheaf.
* `twistedForm`: let `Q` be a torsor under this group, and `s` a section of the `GL_n`-torsor made
  from `Q`. Then `s` gives a matrix `Ω`, a "twisted form" of `F`: if locally `s = g e` with `e` in
  `Q`, then `Ω = g F gᵀ`.
* `exists_section_of_twistedForm`: if `h Ω hᵀ = F` for some `h ∈ GL_n`, then `Q` has a section.

So `Q` is locally trivial as soon as its twisted forms are locally isomorphic to `F`.
-/

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry Matrix

namespace SGA.SGA1.ExposeXI

section Algebra

variable {n : ℕ} (F : Matrix (Fin n) (Fin n) ℤ)

/-- The form `F`, with entries in a ring `R`. -/
abbrev formOver (R : Type*) [CommRing R] : Matrix (Fin n) (Fin n) R := F.map (Int.castRingHom R)

lemma formOver_map {R R' : Type*} [CommRing R] [CommRing R'] (f : R →+* R') :
    (formOver F R).map f = formOver F R' := by
  ext i j
  simp

lemma map_mul_mul_transpose {R R' : Type*} [CommRing R] [CommRing R'] (f : R →+* R')
    (A M : Matrix (Fin n) (Fin n) R) :
    (A * M * Aᵀ).map f = A.map f * M.map f * (A.map f)ᵀ := by
  rw [Matrix.map_mul, Matrix.map_mul, transpose_map]

/-- The group of the invertible matrices `M` such that `M F Mᵀ = F`. -/
def formSubgroup (R : Type*) [CommRing R] : Subgroup (GL (Fin n) R) where
  carrier := {M | (M : Matrix (Fin n) (Fin n) R) * formOver F R *
    (M : Matrix (Fin n) (Fin n) R)ᵀ = formOver F R}
  one_mem' := by simp
  mul_mem' {M N} hM hN := by
    simp only [Set.mem_ofPred_eq] at hM hN ⊢
    rw [Units.val_mul, transpose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc _ _ (formOver F R),
      Matrix.mul_assoc _ (_ * formOver F R), hN, hM]
  inv_mem' {M} hM := by
    simp only [Set.mem_ofPred_eq] at hM ⊢
    have h₁ : (↑M⁻¹ : Matrix (Fin n) (Fin n) R) * (M : Matrix (Fin n) (Fin n) R) = 1 := by
      rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    have h₂ : (M : Matrix (Fin n) (Fin n) R)ᵀ * (↑M⁻¹ : Matrix (Fin n) (Fin n) R)ᵀ = 1 := by
      rw [← transpose_mul, h₁, transpose_one]
    conv_lhs => rw [← hM]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h₁, Matrix.one_mul, Matrix.mul_assoc, h₂,
      Matrix.mul_one]

lemma mem_formSubgroup {R : Type*} [CommRing R] (M : GL (Fin n) R) :
    M ∈ formSubgroup F R ↔
      (M : Matrix (Fin n) (Fin n) R) * formOver F R * (M : Matrix (Fin n) (Fin n) R)ᵀ =
        formOver F R :=
  Iff.rfl

end Algebra

section Sheaf

variable (S : Scheme.{u}) {n : ℕ} (F : Matrix (Fin n) (Fin n) ℤ)

lemma map_mem_formSubgroup {T T' : Over S} (f : T' ⟶ T) (M : GL (Fin n) Γ(T.left, ⊤))
    (hM : M ∈ formSubgroup F Γ(T.left, ⊤)) :
    Matrix.GeneralLinearGroup.map f.left.appTop.hom M ∈ formSubgroup F Γ(T'.left, ⊤) := by
  have h := congrArg (fun N : Matrix (Fin n) (Fin n) Γ(T.left, ⊤) ↦ N.map f.left.appTop.hom)
    ((mem_formSubgroup F M).1 hM)
  simp only [map_mul_mul_transpose, formOver_map] at h
  exact h

/-- The sheaf of groups `T ↦ {M ∈ GL_n(Γ(T, 𝒪_T)) | M F Mᵀ = F}` on `S`-schemes. -/
noncomputable def FormGroup : (Over S)ᵒᵖ ⥤ GrpCat.{u} where
  obj T := GrpCat.of (formSubgroup F Γ(T.unop.left, ⊤))
  map {T T'} f := GrpCat.ofHom
    ((((GLn S n).map f).hom.comp (formSubgroup F Γ(T.unop.left, ⊤)).subtype).codRestrict
      (formSubgroup F Γ(T'.unop.left, ⊤)) fun x ↦ map_mem_formSubgroup S F f.unop x.1 x.2)
  map_id T := by
    refine GrpCat.hom_ext (MonoidHom.ext fun x ↦ Subtype.ext ?_)
    change (GLn S n).map (𝟙 T) x.1 = x.1
    rw [(GLn S n).map_id]
    rfl
  map_comp f g := by
    refine GrpCat.hom_ext (MonoidHom.ext fun x ↦ Subtype.ext ?_)
    change (GLn S n).map (f ≫ g) x.1 = (GLn S n).map g ((GLn S n).map f x.1)
    rw [(GLn S n).map_comp]
    rfl

/-- The inclusion of the group that preserves `F` in `GL_n`. -/
noncomputable def formGroupι : FormGroup S F ⟶ GLn S n where
  app T := GrpCat.ofHom (formSubgroup F Γ(T.unop.left, ⊤)).subtype

/-- Two matrices over `T` which agree on the members of a covering are equal. -/
lemma matrix_ext_of_covering {T : Over S} {R : Sieve T} (hR : R ∈ fpqc S T)
    {M M' : Matrix (Fin n) (Fin n) Γ(T.left, ⊤)}
    (h : ∀ ⦃V : Over S⦄ (f : V ⟶ T), R f → M.map f.left.appTop = M'.map f.left.appTop) :
    M = M' := by
  ext i j
  exact (isSheaf_ringPresheaf S R hR).isSeparatedFor.ext fun V f hf ↦
    congr_fun (congr_fun (h f hf) i) j

/-- Matrices over the members of a covering which agree on overlaps glue. -/
lemma exists_matrix_of_covering {T : Over S} {R : Sieve T} (hR : R ∈ fpqc S T)
    (M : ∀ ⦃V : Over S⦄ (f : V ⟶ T), R f → Matrix (Fin n) (Fin n) Γ(V.left, ⊤))
    (hM : ∀ ⦃V V' Z : Over S⦄ (g : Z ⟶ V) (g' : Z ⟶ V') (f : V ⟶ T) (f' : V' ⟶ T) (hf : R f)
      (hf' : R f'), g ≫ f = g' ≫ f' →
        (M f hf).map g.left.appTop = (M f' hf').map g'.left.appTop) :
    ∃ Ω : Matrix (Fin n) (Fin n) Γ(T.left, ⊤),
      ∀ ⦃V : Over S⦄ (f : V ⟶ T) (hf : R f), Ω.map f.left.appTop = M f hf := by
  let val (i j : Fin n) :
      Presieve.FamilyOfElements (ringPresheaf S ⋙ CategoryTheory.forget CommRingCat) R :=
    fun V f hf ↦ M f hf i j
  have hval (i j : Fin n) : (val i j).Compatible := fun Y₁ Y₂ Z g₁ g₂ f₁ f₂ h₁ h₂ w ↦
    congr_fun (congr_fun (hM g₁ g₂ f₁ f₂ h₁ h₂ w) i) j
  choose a ha using fun i j ↦ (isSheaf_ringPresheaf S R hR (val i j) (hval i j)).exists
  exact ⟨Matrix.of a, fun V f hf ↦ by ext i j; exact ha i j f hf⟩

/-- The group that preserves `F` is an fpqc sheaf. -/
theorem isSheaf_FormGroup :
    Presieve.IsSheaf (fpqc S) (FormGroup S F ⋙ CategoryTheory.forget GrpCat) := by
  intro T R hR x hx
  let y : Presieve.FamilyOfElements (GLn S n ⋙ CategoryTheory.forget GrpCat) R :=
    fun V f hf ↦ (show formSubgroup F Γ(V.left, ⊤) from x f hf).1
  have hy : y.Compatible := fun Y₁ Y₂ Z g₁ g₂ f₁ f₂ h₁ h₂ w ↦
    congr_arg (fun z : formSubgroup F Γ(Z.left, ⊤) ↦ z.1) (hx g₁ g₂ h₁ h₂ w)
  obtain ⟨t, ht, ht'⟩ := isSheaf_GLn S n R hR y hy
  have hmem : (show GL (Fin n) Γ(T.left, ⊤) from t) ∈ formSubgroup F Γ(T.left, ⊤) := by
    rw [mem_formSubgroup]
    refine matrix_ext_of_covering S hR fun V f hf ↦ ?_
    have h₁ : (glVal (n := n) (T := T) t).map f.left.appTop.hom = glVal (T := V) (y f hf) :=
      congrArg (fun z : (GLn S n).obj (op V) ↦ glVal z) (ht f hf)
    have h₂ := (mem_formSubgroup F _).1 (show formSubgroup F Γ(V.left, ⊤) from x f hf).2
    change ((glVal (n := n) (T := T) t) * formOver F _ * (glVal (n := n) (T := T) t)ᵀ).map
      f.left.appTop.hom = (formOver F _).map f.left.appTop.hom
    rw [map_mul_mul_transpose, formOver_map, h₁]
    exact h₂
  refine ⟨(⟨t, hmem⟩ : formSubgroup F Γ(T.left, ⊤)), fun V f hf ↦ Subtype.ext (ht f hf),
    fun z hz ↦ Subtype.ext (ht' _ fun V f hf ↦ ?_)⟩
  exact congr_arg (fun z : formSubgroup F Γ(V.left, ⊤) ↦ z.1) (hz f hf)

end Sheaf

section TwistedForm

variable {S : Scheme.{u}} {n : ℕ} {F : Matrix (Fin n) (Fin n) ℤ}
  (Q : Torsor (fpqc S) (FormGroup S F))

/-- The `GL_n`-torsor made from a torsor under the group that preserves `F`. -/
noncomputable abbrev glTorsor : Torsor (fpqc S) (GLn S n) :=
  Q.changeGroup (formGroupι S F) (isSheaf_GLn S n)

/-- The map from `Q` to the `GL_n`-torsor made from `Q`. -/
noncomputable abbrev toGLTorsor : Torsor.HomOver (formGroupι S F) Q (glTorsor Q) :=
  Torsor.toChangeGroup (formGroupι S F) (isSheaf_GLn S n) Q

variable {Q}

/-- If `s = g e` with `e` in `Q` and `g ∈ GL_n`, this is the matrix `g F gᵀ`. -/
noncomputable def localForm {V : Over S} (e : Q.obj.obj (op V)) (s : (glTorsor Q).obj.obj (op V)) :
    Matrix (Fin n) (Fin n) Γ(V.left, ⊤) :=
  glVal ((glTorsor Q).diff ((toGLTorsor Q).hom.app _ e) s) * formOver F _ *
    (glVal ((glTorsor Q).diff ((toGLTorsor Q).hom.app _ e) s))ᵀ

lemma localForm_smul {V : Over S} (e : Q.obj.obj (op V)) (s : (glTorsor Q).obj.obj (op V))
    (g : (GLn S n).obj (op V)) :
    localForm e (g • s) = glVal g * localForm e s * (glVal g)ᵀ := by
  simp only [localForm, Torsor.diff_smul_right, glVal_mul, transpose_mul, Matrix.mul_assoc]

/-- The matrix does not depend on the choice of `e`. -/
lemma localForm_eq {V : Over S} (e e' : Q.obj.obj (op V)) (s : (glTorsor Q).obj.obj (op V)) :
    localForm e s = localForm e' s := by
  let k := Q.diff e e'
  let g := (glTorsor Q).diff ((toGLTorsor Q).hom.app _ e') s
  have he' : (toGLTorsor Q).hom.app _ e' =
      (formGroupι S F).app _ k • (toGLTorsor Q).hom.app _ e := by
    rw [← (toGLTorsor Q).map_smul, Torsor.diff_smul]
  have hd : (glTorsor Q).diff ((toGLTorsor Q).hom.app _ e) s = g * (formGroupι S F).app _ k :=
    (Torsor.diff_eq_iff _).2 (by rw [← smul_smul, ← he', Torsor.diff_smul])
  have hk := (mem_formSubgroup F _).1 (show formSubgroup F Γ(V.left, ⊤) from k).2
  have hk' : glVal ((formGroupι S F).app (op V) k) * formOver F _ *
      (glVal ((formGroupι S F).app (op V) k))ᵀ = formOver F _ := hk
  change glVal _ * _ * (glVal _)ᵀ = glVal g * _ * (glVal g)ᵀ
  rw [hd, glVal_mul, transpose_mul]
  calc glVal g * glVal ((formGroupι S F).app (op V) k) * formOver F _ *
        ((glVal ((formGroupι S F).app (op V) k))ᵀ * (glVal g)ᵀ)
      = glVal g * (glVal ((formGroupι S F).app (op V) k) * formOver F _ *
        (glVal ((formGroupι S F).app (op V) k))ᵀ) * (glVal g)ᵀ := by
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [hk']

lemma localForm_map {V V' : Over S} (f : V' ⟶ V) (e : Q.obj.obj (op V))
    (s : (glTorsor Q).obj.obj (op V)) :
    (localForm e s).map f.left.appTop =
      localForm (Q.obj.map f.op e) ((glTorsor Q).obj.map f.op s) := by
  have h : (glTorsor Q).diff ((toGLTorsor Q).hom.app _ (Q.obj.map f.op e))
      ((glTorsor Q).obj.map f.op s) =
      (GLn S n).map f.op ((glTorsor Q).diff ((toGLTorsor Q).hom.app _ e) s) := by
    rw [Torsor.map_diff, NatTrans.naturality_apply]
  rw [localForm, localForm, h, glVal_map]
  change (glVal ((glTorsor Q).diff ((toGLTorsor Q).hom.app _ e) s) * formOver F _ *
    (glVal ((glTorsor Q).diff ((toGLTorsor Q).hom.app _ e) s))ᵀ).map f.left.appTop.hom = _
  rw [map_mul_mul_transpose, formOver_map]

/-- If the matrix of `s` with respect to `e` is `F`, then `s` comes from `Q`. -/
lemma exists_of_localForm_eq {V : Over S} (e : Q.obj.obj (op V))
    (s : (glTorsor Q).obj.obj (op V)) (h : localForm e s = formOver F _) :
    ∃ q, (toGLTorsor Q).hom.app _ q = s := by
  let g := (glTorsor Q).diff ((toGLTorsor Q).hom.app _ e) s
  let k : formSubgroup F Γ(V.left, ⊤) := ⟨g, (mem_formSubgroup F _).2 h⟩
  refine ⟨(show (FormGroup S F).obj (op V) from k) • e, ?_⟩
  rw [(toGLTorsor Q).map_smul]
  exact (glTorsor Q).diff_smul _ s

lemma toGLTorsor_injective (V : Over S) :
    Function.Injective ((toGLTorsor Q).hom.app (op V)) := by
  intro x y hxy
  rw [← Q.diff_smul x y, (toGLTorsor Q).map_smul] at hxy
  have h := (glTorsor Q).eq_one_of_smul_eq hxy.symm
  have h' : Q.diff x y = 1 := Subtype.ext h
  rw [← Q.diff_smul x y, h', one_smul]

/-- A section `s` of the `GL_n`-torsor made from `Q` gives a matrix `Ω`, a "twisted form" of `F`. On
every `V` where `Q` has a section `e`, with `s = g e`, it is `g F gᵀ`. -/
theorem exists_twistedForm {T : Over S} (s : (glTorsor Q).obj.obj (op T)) :
    ∃ Ω : Matrix (Fin n) (Fin n) Γ(T.left, ⊤), ∀ ⦃V : Over S⦄ (f : V ⟶ T) (e : Q.obj.obj (op V)),
      Ω.map f.left.appTop = localForm e ((glTorsor Q).obj.map f.op s) := by
  obtain ⟨Ω, hΩ⟩ := exists_matrix_of_covering S (Q.nonemptySieve_mem T)
    (fun V f hf ↦ localForm (Nonempty.some hf) ((glTorsor Q).obj.map f.op s)) (by
      intro V V' Z g g' f f' hf hf' w
      rw [localForm_map, localForm_map, ← Functor.map_comp_apply, ← Functor.map_comp_apply,
        ← op_comp, ← op_comp, w]
      exact localForm_eq _ _ _)
  exact ⟨Ω, fun V f e ↦ (hΩ f ⟨e⟩).trans (localForm_eq _ _ _)⟩

/-- If the twisted form of `s` is `F`, then `s` comes from `Q`. -/
theorem exists_of_twistedForm_eq {T : Over S} (s : (glTorsor Q).obj.obj (op T))
    (h : ∀ ⦃V : Over S⦄ (f : V ⟶ T) (e : Q.obj.obj (op V)),
      localForm e ((glTorsor Q).obj.map f.op s) = formOver F _) :
    Nonempty (Q.obj.obj (op T)) := by
  have hloc : ∀ ⦃V : Over S⦄ (f : V ⟶ T) (_ : Q.nonemptySieve T f),
      ∃ q, (toGLTorsor Q).hom.app _ q = (glTorsor Q).obj.map f.op s :=
    fun V f hf ↦ exists_of_localForm_eq (Nonempty.some hf) _ (h f _)
  choose q hq using hloc
  obtain ⟨t, -, -⟩ := Q.isSheaf _ (Q.nonemptySieve_mem T) (fun V f hf ↦ q f hf) (by
    intro V V' Z g g' f f' hf hf' w
    apply toGLTorsor_injective
    rw [NatTrans.naturality_apply, NatTrans.naturality_apply, hq, hq, ← Functor.map_comp_apply,
      ← Functor.map_comp_apply, ← op_comp, ← op_comp, w])
  exact ⟨t⟩

/-- If the twisted form `Ω` of `s` is isomorphic to `F` over a `T`-scheme `T'`, that is
`h Ω hᵀ = F` with `h ∈ GL_n`, then `Q` has a section over `T'`. -/
theorem exists_section_of_twistedForm {T T' : Over S} (p : T' ⟶ T)
    (s : (glTorsor Q).obj.obj (op T)) (Ω : Matrix (Fin n) (Fin n) Γ(T.left, ⊤))
    (hΩ : ∀ ⦃V : Over S⦄ (f : V ⟶ T) (e : Q.obj.obj (op V)),
      Ω.map f.left.appTop = localForm e ((glTorsor Q).obj.map f.op s))
    (h : GL (Fin n) Γ(T'.left, ⊤))
    (hh : (h : Matrix _ _ _) * Ω.map p.left.appTop.hom * (h : Matrix _ _ _)ᵀ = formOver F _) :
    Nonempty (Q.obj.obj (op T')) := by
  refine exists_of_twistedForm_eq
    ((show (GLn S n).obj (op T') from h) • (glTorsor Q).obj.map p.op s) fun V f e ↦ ?_
  rw [Torsor.map_smul', localForm_smul, ← Functor.map_comp_apply, ← op_comp, ← hΩ (f ≫ p) e,
    glVal_map]
  have h₂ := congrArg (fun N : Matrix (Fin n) (Fin n) Γ(T'.left, ⊤) ↦ N.map f.left.appTop.hom) hh
  simp only [map_mul_mul_transpose, formOver_map] at h₂
  have h₃ : Ω.map (f ≫ p).left.appTop = (Ω.map p.left.appTop.hom).map f.left.appTop.hom := by
    ext i j
    change (f.left ≫ p.left).appTop (Ω i j) = f.left.appTop (p.left.appTop (Ω i j))
    rw [Scheme.Hom.comp_appTop]
    rfl
  rw [h₃]
  exact h₂

end TwistedForm

end SGA.SGA1.ExposeXI
