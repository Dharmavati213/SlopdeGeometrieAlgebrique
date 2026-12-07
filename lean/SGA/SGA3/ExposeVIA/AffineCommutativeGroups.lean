/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.CategoryTheory.Abelian.Basic
import SGA.SGA3.ExposeIX.Quotients
import SGA.SGA3.ExposeVIB.AffineQuotients

/-!
# SGA 3, Exposé VI_A, 5.4.3: commutative affine groups over a field

* `AffineCommGrp k ft`: the category of commutative affine group schemes over a field `k`. If `ft` is true, they are
  also of finite type.
* 5.4.3: `abelianAffineCommGrp`: this category is abelian, with or without "of finite type".

The kernel of a homomorphism is a closed subgroup. The image is a closed subgroup, and it is the quotient by the kernel
(VI_A 6.7 for affine groups). The cokernel is the quotient by the image (VI_B 11.17).
-/

set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open MonObj GroupScheme SGA.SGA3.ExposeIX

namespace SGA.SGA3.ExposeVIA

variable {k : Type u} [Field k]

/-- Commutative affine group schemes over `k`, of finite type if `ft` is true. -/
def affineCommGrp (k : Type u) [Field k] (ft : Prop) : ObjectProperty (Grp (Over (Spec (.of k)))) := fun G ↦
  IsAffineHom G.X.hom ∧ IsCommMonObj G.X ∧ (ft → LocallyOfFiniteType G.X.hom)

/-- The category of commutative affine group schemes over `k`, of finite type if `ft` is true. -/
abbrev AffineCommGrp (k : Type u) [Field k] (ft : Prop) := (affineCommGrp k ft).FullSubcategory

variable {ft : Prop} {A B C : AffineCommGrp k ft}

lemma isCommMonObj_affineCommGrp (A : AffineCommGrp k ft) : IsCommMonObj A.obj.X := A.property.2.1

attribute [local instance] isCommMonObj_affineCommGrp

section Closure

/-- A closed subgroup of a commutative affine group is a commutative affine group. -/
lemma affineCommGrp_of_isClosedImmersion {G K : Grp (Over (Spec (.of k)))} (hG : affineCommGrp k ft G) (i : K ⟶ G)
    [IsClosedImmersion i.hom.hom.left] : affineCommGrp k ft K := by
  have h₁ := hG.1
  have h₂ := hG.2.1
  have e : i.hom.hom.left ≫ G.X.hom = K.X.hom := Over.w i.hom.hom
  refine ⟨by rw [← e]; infer_instance, ?_, fun h ↦ ?_⟩
  · have : Mono i.hom.hom := (Over.forget _).mono_of_mono_map (inferInstanceAs (Mono i.hom.hom.left))
    refine (isCommMonObj_iff_isMulCommutative K.X).mpr fun T ↦ ⟨⟨fun x y ↦ ?_⟩⟩
    rw [← cancel_mono i.hom.hom, MonObj.mul_comp, MonObj.mul_comp, mul_comm]
  · have := hG.2.2 h
    rw [← e]
    infer_instance

/-- The target of a faithfully flat homomorphism from a commutative group is commutative. -/
lemma isCommMonObj_of_fpqc {G Q : Grp (Over (Spec (.of k)))} [IsCommMonObj G.X] (q : G ⟶ Q) [Flat q.hom.hom.left]
    [Surjective q.hom.hom.left] [QuasiCompact q.hom.hom.left] : IsCommMonObj Q.X := by
  refine (isCommMonObj_iff_isMulCommutative Q.X).mpr fun T ↦ ⟨⟨fun x y ↦ ?_⟩⟩
  obtain ⟨T₁, k₁, x₁, _, _, _, h₁⟩ := exists_lift_fpqc q.hom.hom x
  obtain ⟨T₂, k₂, y₂, _, _, _, h₂⟩ := exists_lift_fpqc q.hom.hom (k₁ ≫ y)
  have e₁ := epi_of_fpqc k₁
  have e₂ := epi_of_fpqc k₂
  rw [← cancel_epi k₁, ← cancel_epi k₂, MonObj.comp_mul, MonObj.comp_mul, MonObj.comp_mul, MonObj.comp_mul, ← h₂, ← h₁,
    ← Category.assoc, ← MonObj.mul_comp, ← MonObj.mul_comp, mul_comm]

/-- The quotient of a commutative affine group by a closed subgroup. -/
lemma exists_quotient_of_affineCommGrp {G N : Grp (Over (Spec (.of k)))} (hG : affineCommGrp k ft G) (i : N ⟶ G)
    [IsClosedImmersion i.hom.hom.left] : ∃ (Q : Grp (Over (Spec (.of k)))) (q : G ⟶ Q), affineCommGrp k ft Q ∧
      Flat q.hom.hom.left ∧ Surjective q.hom.hom.left ∧ QuasiCompact q.hom.hom.left ∧ IsKernel i q := by
  have h₁ := hG.1
  have h₂ := hG.2.1
  have hN : (ExposeVIII.rangeFunctor i.hom.hom).IsNormal := fun T ↦ ⟨fun x hx (g : T.unop ⟶ G.X) ↦ by
    change T.unop ⟶ G.X at x
    have : g * x * g⁻¹ = x := by rw [mul_comm g x, mul_inv_cancel_right]
    change g * x * g⁻¹ ∈ _
    rwa [this]⟩
  have key : ∃ (Q : Grp (Over (Spec (.of k)))) (q : G ⟶ Q), IsAffineHom Q.X.hom ∧ (ft → LocallyOfFiniteType Q.X.hom) ∧
      Flat q.hom.hom.left ∧ Surjective q.hom.hom.left ∧ IsPullback i.hom.hom (toUnit N.X) q.hom.hom η[Q.X] := by
    by_cases h : ft
    · have := hG.2.2 h
      obtain ⟨Q, q, a, b, -, c, d, -, e, -⟩ := ExposeVIB.exists_affine_quotient_finiteType i hN
      exact ⟨Q, q, a, fun _ ↦ b, c, d, e⟩
    · obtain ⟨Q, q, a, b, c, d, -⟩ := exists_affine_quotient i hN
      exact ⟨Q, q, a, fun h' ↦ absurd h' h, b, c, d⟩
  obtain ⟨Q, q, a, b, c, d, e⟩ := key
  have i₁ : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  have i₂ : IsAffine Q.X.left := isAffine_of_isAffineHom Q.X.hom
  have hq : QuasiCompact q.hom.hom.left := inferInstance
  exact ⟨Q, q, ⟨a, isCommMonObj_of_fpqc q, b⟩, c, d, hq, e⟩

end Closure

/-- Homomorphisms, as elements of a commutative group (written multiplicatively). -/
noncomputable def affineCommHomEquiv (A B : AffineCommGrp k ft) : (A ⟶ B) ≃ Additive (A.obj ⟶ B.obj) where
  toFun f := Additive.ofMul f.hom
  invFun f := (affineCommGrp k ft).homMk f.toMul
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable instance (A B : AffineCommGrp k ft) : AddCommGroup (A ⟶ B) := (affineCommHomEquiv A B).addCommGroup

lemma affineComm_hom_ext {f g : A ⟶ B} (h : f.hom.hom.hom = g.hom.hom.hom) : f = g :=
  (affineCommGrp k ft).hom_ext (Grp.hom_ext _ _ h)

lemma affineComm_add (f g : A ⟶ B) : (f + g).hom.hom.hom = f.hom.hom.hom * g.hom.hom.hom := rfl

lemma affineComm_zero : (0 : A ⟶ B).hom.hom.hom = 1 := rfl

noncomputable instance : Preadditive (AffineCommGrp k ft) where
  homGroup A B := inferInstance
  add_comp A B C f g h := affineComm_hom_ext (by
    rw [affineComm_add]
    exact MonObj.mul_comp f.hom.hom.hom g.hom.hom.hom h.hom.hom.hom)
  comp_add A B C f g h := affineComm_hom_ext (by
    rw [affineComm_add]
    exact MonObj.comp_mul f.hom.hom.hom g.hom.hom.hom h.hom.hom.hom)

/-- The trivial group. -/
noncomputable def affineCommTerminal (k : Type u) [Field k] (ft : Prop) : AffineCommGrp k ft :=
  ⟨Grp.trivial _, inferInstanceAs (IsAffineHom (𝟙 _)),
    (isCommMonObj_iff_isMulCommutative _).mpr fun _ ↦ ⟨⟨fun _ _ ↦ toUnit_unique _ _⟩⟩,
    fun _ ↦ inferInstanceAs (LocallyOfFiniteType (𝟙 _))⟩

noncomputable instance : HasTerminal (AffineCommGrp k ft) := by
  have key (A : AffineCommGrp k ft) : Nonempty (Unique (A ⟶ affineCommTerminal k ft)) :=
    ⟨⟨⟨0⟩, fun f ↦ affineComm_hom_ext (toUnit_unique _ _)⟩⟩
  have := fun A : AffineCommGrp k ft ↦ (key A).some
  exact hasTerminal_of_unique (affineCommTerminal k ft)

noncomputable instance : HasBinaryProducts (AffineCommGrp k ft) := by
  have key (A B : AffineCommGrp k ft) : HasBinaryProduct A B := by
    let P : Grp (Over (Spec (.of k))) := A.obj ⨯ B.obj
    let p : P ⟶ A.obj := prod.fst
    let q : P ⟶ B.obj := prod.snd
    let hl : IsLimit (BinaryFan.mk p.hom.hom q.hom.hom) :=
      mapIsLimitOfPreservesOfIsLimit (Grp.forget (Over (Spec (.of k)))) p q (prodIsProd A.obj B.obj)
    have hP : IsPullback p.hom.hom.left q.hom.hom.left A.obj.X.hom B.obj.X.hom :=
      Over.isPullback_of_binaryFan_isLimit _ hl
    have hA := A.property.1
    have hB := B.property.1
    have e : q.hom.hom.left ≫ B.obj.X.hom = P.X.hom := Over.w q.hom.hom
    have haff : IsAffineHom q.hom.hom.left := MorphismProperty.of_isPullback hP hA
    have hprop : affineCommGrp k ft P := by
      refine ⟨by rw [← e]; infer_instance, ?_, fun h ↦ ?_⟩
      · refine (isCommMonObj_iff_isMulCommutative P.X).mpr fun T ↦ ⟨⟨fun x y ↦ ?_⟩⟩
        refine BinaryFan.IsLimit.hom_ext hl ?_ ?_
        · change (x * y) ≫ p.hom.hom = (y * x) ≫ p.hom.hom
          rw [MonObj.mul_comp, MonObj.mul_comp, mul_comm]
        · change (x * y) ≫ q.hom.hom = (y * x) ≫ q.hom.hom
          rw [MonObj.mul_comp, MonObj.mul_comp, mul_comm]
      · have h₁ := A.property.2.2 h
        have h₂ := B.property.2.2 h
        have : LocallyOfFiniteType q.hom.hom.left := MorphismProperty.of_isPullback hP h₁
        rw [← e]
        infer_instance
    let P' : AffineCommGrp k ft := ⟨P, hprop⟩
    let p' : P' ⟶ A := (affineCommGrp k ft).homMk p
    let q' : P' ⟶ B := (affineCommGrp k ft).homMk q
    refine ⟨⟨⟨BinaryFan.mk p' q', BinaryFan.IsLimit.mk _ (fun f g ↦ (affineCommGrp k ft).homMk (prod.lift f.hom g.hom))
      (fun f g ↦ (affineCommGrp k ft).hom_ext (prod.lift_fst _ _))
      (fun f g ↦ (affineCommGrp k ft).hom_ext (prod.lift_snd _ _)) fun f g m hm1 hm2 ↦
        (affineCommGrp k ft).hom_ext ?_⟩⟩⟩
    refine Limits.prod.hom_ext ?_ ?_
    · exact (congrArg (fun w : _ ⟶ A ↦ w.hom) hm1).trans (prod.lift_fst f.hom g.hom).symm
    · exact (congrArg (fun w : _ ⟶ B ↦ w.hom) hm2).trans (prod.lift_snd f.hom g.hom).symm
  exact hasBinaryProducts_of_hasLimit_pair _

noncomputable instance : HasFiniteProducts (AffineCommGrp k ft) := hasFiniteProducts_of_has_binary_and_terminal

/-- Kernel, cokernel and image of a homomorphism of commutative affine groups. -/
lemma nonempty_abelianStruct_affineCommGrp (f : A ⟶ B) : Nonempty (Abelian.AbelianStruct f) := by
  have hA := A.property.1
  have hB := B.property.1
  obtain ⟨K, i₀, hk⟩ := exists_isKernel f.hom
  let j : K ⟶ A.obj := i₀
  have hkc : IsClosedImmersion j.hom.hom.left := isClosedImmersion_of_isKernel hk
  obtain ⟨I, p₀, i₁, hp₀, hi₁, hpi₀, -, hic, hpf, hps, -⟩ := exists_quotient_by_kernel_of_affine f.hom.hom.hom hk
  let p : A.obj ⟶ I := Grp.ofHom p₀
  let i : I ⟶ B.obj := Grp.ofHom i₁
  have hi' : IsClosedImmersion i.hom.hom.left := hic
  have hI := affineCommGrp_of_isClosedImmersion B.property i
  obtain ⟨C, q, hC, hqf, hqs, hqq, hi⟩ := exists_quotient_of_affineCommGrp B.property i
  have hpf' : Flat p.hom.hom.left := hpf
  have hps' : Surjective p.hom.hom.left := hps
  have hIa := hI.1
  have a₁ : IsAffine A.obj.X.left := isAffine_of_isAffineHom A.obj.X.hom
  have a₂ : IsAffine I.X.left := isAffine_of_isAffineHom I.X.hom
  have hpq : QuasiCompact p.hom.hom.left := inferInstance
  have hpi : p ≫ i = f.hom := Grp.hom_ext _ _ hpi₀
  let K' : AffineCommGrp k ft := ⟨K, affineCommGrp_of_isClosedImmersion A.property j⟩
  let I' : AffineCommGrp k ft := ⟨I, hI⟩
  let C' : AffineCommGrp k ft := ⟨C, hC⟩
  let k' : K' ⟶ A := (affineCommGrp k ft).homMk j
  let p' : A ⟶ I' := (affineCommGrp k ft).homMk p
  let i' : I' ⟶ B := (affineCommGrp k ft).homMk i
  let q' : B ⟶ C' := (affineCommGrp k ft).homMk q
  have hpi' : p' ≫ i' = f := (affineCommGrp k ft).hom_ext hpi
  have := hi.mono_hom
  have := hk.mono_hom
  have hkp : IsKernel j p := isKernel_comp_iff.mp (by rw [hpi]; exact hk)
  have e1 : k' ≫ f = 0 := affineComm_hom_ext (by
    have := hk.comp_eq_one (𝟙 K.X)
    rwa [Category.id_comp] at this)
  have e2 : i' ≫ q' = 0 := affineComm_hom_ext (by
    have := hi.comp_eq_one (𝟙 I.X)
    rwa [Category.id_comp] at this)
  have e3 : k' ≫ p' = 0 := affineComm_hom_ext (by
    have := hkp.comp_eq_one (𝟙 K.X)
    rwa [Category.id_comp] at this)
  have e4 : f ≫ q' = 0 := by rw [← hpi', Category.assoc, e2, comp_zero]
  have mk' : Mono k' := ⟨fun a b hab ↦
    affineComm_hom_ext ((cancel_mono j.hom.hom).mp (congrArg (fun w : _ ⟶ A ↦ w.hom.hom.hom) hab))⟩
  have mi' : Mono i' := ⟨fun a b hab ↦
    affineComm_hom_ext ((cancel_mono i.hom.hom).mp (congrArg (fun w : _ ⟶ B ↦ w.hom.hom.hom) hab))⟩
  have ep : Epi p.hom.hom := epi_of_fpqc p.hom.hom
  have eq : Epi q.hom.hom := epi_of_fpqc q.hom.hom
  have ep' : Epi p' := ⟨fun a b hab ↦
    affineComm_hom_ext ((cancel_epi p.hom.hom).mp (congrArg (fun w : A ⟶ _ ↦ w.hom.hom.hom) hab))⟩
  have eq' : Epi q' := ⟨fun a b hab ↦
    affineComm_hom_ext ((cancel_epi q.hom.hom).mp (congrArg (fun w : B ⟶ _ ↦ w.hom.hom.hom) hab))⟩
  have l1 {D : AffineCommGrp k ft} (g : D ⟶ A) (hg : g ≫ f = 0) : ∃ w : D ⟶ K', w ≫ k' = g := by
    obtain ⟨w, hw⟩ := hk.exists_hom_fac g.hom (congrArg (fun w : D ⟶ B ↦ w.hom.hom.hom) hg)
    exact ⟨(affineCommGrp k ft).homMk w, (affineCommGrp k ft).hom_ext hw⟩
  have l2 {D : AffineCommGrp k ft} (g : D ⟶ B) (hg : g ≫ q' = 0) : ∃ w : D ⟶ I', w ≫ i' = g := by
    obtain ⟨w, hw⟩ := hi.exists_hom_fac g.hom (congrArg (fun w : D ⟶ C' ↦ w.hom.hom.hom) hg)
    exact ⟨(affineCommGrp k ft).homMk w, (affineCommGrp k ft).hom_ext hw⟩
  have l3 {D : AffineCommGrp k ft} (g : A ⟶ D) (hg : k' ≫ g = 0) : ∃ w : I' ⟶ D, p' ≫ w = g := by
    have hkg : j.hom.hom ≫ g.hom.hom.hom = 1 := congrArg (fun w : K' ⟶ D ↦ w.hom.hom.hom) hg
    obtain ⟨w, hw⟩ := exists_desc_of_fpqc p g.hom fun T x hx ↦ by
      obtain ⟨y, rfl⟩ := hkp.exists_fac x hx
      rw [Category.assoc, hkg, MonObj.comp_one]
    exact ⟨(affineCommGrp k ft).homMk w, (affineCommGrp k ft).hom_ext hw⟩
  have l4 {D : AffineCommGrp k ft} (g : B ⟶ D) (hg : f ≫ g = 0) : ∃ w : C' ⟶ D, q' ≫ w = g := by
    have hpg : p' ≫ i' ≫ g = p' ≫ 0 := by rw [← Category.assoc, hpi', hg, comp_zero]
    have hig : i.hom.hom ≫ g.hom.hom.hom = 1 := congrArg (fun w : I' ⟶ D ↦ w.hom.hom.hom) ((cancel_epi p').mp hpg)
    obtain ⟨w, hw⟩ := exists_desc_of_fpqc q g.hom fun T x hx ↦ by
      obtain ⟨y, rfl⟩ := hi.exists_fac x hx
      rw [Category.assoc, hig, MonObj.comp_one]
    exact ⟨(affineCommGrp k ft).homMk w, (affineCommGrp k ft).hom_ext hw⟩
  exact ⟨{
    kernelFork := KernelFork.ofι k' e1
    isLimitKernelFork := KernelFork.IsLimit.ofι k' e1 (fun g hg ↦ (l1 g hg).choose) (fun g hg ↦ (l1 g hg).choose_spec)
      fun g hg m hm ↦ by rw [← cancel_mono k', hm, (l1 g hg).choose_spec]
    cokernelCofork := CokernelCofork.ofπ q' e4
    isColimitCokernelCofork := CokernelCofork.IsColimit.ofπ q' e4 (fun g hg ↦ (l4 g hg).choose)
      (fun g hg ↦ (l4 g hg).choose_spec) fun g hg m hm ↦ by rw [← cancel_epi q', hm, (l4 g hg).choose_spec]
    image := I'
    imageπ := p'
    ι_imageπ := e3
    imageIsCokernel := CokernelCofork.IsColimit.ofπ p' e3 (fun g hg ↦ (l3 g hg).choose)
      (fun g hg ↦ (l3 g hg).choose_spec) fun g hg m hm ↦ by rw [← cancel_epi p', hm, (l3 g hg).choose_spec]
    imageι := i'
    imageι_π := e2
    imageIsKernel := KernelFork.IsLimit.ofι i' e2 (fun g hg ↦ (l2 g hg).choose) (fun g hg ↦ (l2 g hg).choose_spec)
      fun g hg m hm ↦ by rw [← cancel_mono i', hm, (l2 g hg).choose_spec]
    fac := hpi' }⟩

/-- VI_A 5.4.3: the commutative affine groups over a field form an abelian category. With `ft = True` these are the
groups of finite type, as in SGA 5.4.3; with `ft = False` all commutative affine groups, as in the text after it. -/
noncomputable instance abelianAffineCommGrp (k : Type u) [Field k] (ft : Prop) : Abelian (AffineCommGrp k ft) :=
  Abelian.mk' fun _ _ f ↦ nonempty_abelianStruct_affineCommGrp f

end SGA.SGA3.ExposeVIA
