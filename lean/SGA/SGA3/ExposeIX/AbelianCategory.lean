/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.CategoryTheory.Abelian.Basic
import SGA.SGA3.ExposeIX.Quotients

/-!
# SGA 3, Exposé IX, 2.8 a): the abelian category of groups of multiplicative type and of finite type

* `isMultiplicativeType_of_isProd`: the product of two groups of multiplicative type is of multiplicative type.
* 2.8 a): `abelianFTMult`: the groups of multiplicative type and of finite type over `S` form an abelian category.
-/

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open MonObj SGA.SGA3.ExposeVIII GroupScheme SGA.SGA3.ExposeX

namespace SGA.SGA3.ExposeIX

variable {S : Scheme.{u}} {G H P : Grp (Over S)}

section Product

/-- The homomorphisms `p : P ⟶ G` and `q : P ⟶ H` make `P` a product of the group schemes `G` and `H`. -/
def IsProd (p : P ⟶ G) (q : P ⟶ H) : Prop :=
  ∀ T : Over S, Function.Bijective fun x : T ⟶ P.X ↦ (x ≫ p.hom.hom, x ≫ q.hom.hom)

variable {p : P ⟶ G} {q : P ⟶ H}

lemma IsProd.baseChange (h : IsProd p q) {T : Scheme.{u}} (f : T ⟶ S) :
    IsProd ((GroupScheme.baseChange f).map p) ((GroupScheme.baseChange f).map q) := fun Y ↦ by
  have hp (x : Y ⟶ ((GroupScheme.baseChange f).obj P).X) : GroupScheme.pointsMulEquiv f G.X Y
      (x ≫ ((GroupScheme.baseChange f).map p).hom.hom) = GroupScheme.pointsMulEquiv f P.X Y x ≫ p.hom.hom :=
    GroupScheme.pointsMulEquiv_comp_map f p x
  have hq (x : Y ⟶ ((GroupScheme.baseChange f).obj P).X) : GroupScheme.pointsMulEquiv f H.X Y
      (x ≫ ((GroupScheme.baseChange f).map q).hom.hom) = GroupScheme.pointsMulEquiv f P.X Y x ≫ q.hom.hom :=
    GroupScheme.pointsMulEquiv_comp_map f q x
  constructor
  · intro x x' hx
    refine (GroupScheme.pointsMulEquiv f P.X Y).injective ((h _).1 (Prod.ext ?_ ?_))
    · exact (hp x).symm.trans ((congrArg (GroupScheme.pointsMulEquiv f G.X Y) (congrArg Prod.fst hx)).trans (hp x'))
    · exact (hq x).symm.trans ((congrArg (GroupScheme.pointsMulEquiv f H.X Y) (congrArg Prod.snd hx)).trans (hq x'))
  · rintro ⟨y, z⟩
    obtain ⟨w, hw⟩ := (h _).2 (GroupScheme.pointsMulEquiv f G.X Y y, GroupScheme.pointsMulEquiv f H.X Y z)
    have hw1 : w ≫ p.hom.hom = GroupScheme.pointsMulEquiv f G.X Y y := congrArg Prod.fst hw
    have hw2 : w ≫ q.hom.hom = GroupScheme.pointsMulEquiv f H.X Y z := congrArg Prod.snd hw
    have hs : GroupScheme.pointsMulEquiv f P.X Y ((GroupScheme.pointsMulEquiv f P.X Y).symm w) = w := MulEquiv.apply_symm_apply _ _
    refine ⟨(GroupScheme.pointsMulEquiv f P.X Y).symm w, Prod.ext ?_ ?_⟩
    · exact (GroupScheme.pointsMulEquiv f G.X Y).injective ((hp _).trans ((congrArg (· ≫ p.hom.hom) hs).trans hw1))
    · exact (GroupScheme.pointsMulEquiv f H.X Y).injective ((hq _).trans ((congrArg (· ≫ q.hom.hom) hs).trans hw2))

/-- The product of `D(M)` and `D(N)` is `D(M × N)`. -/
lemma IsProd.isSplitBy (h : IsProd p q) {M N : Type u} [CommGroup M] [CommGroup N] (hM : IsSplitBy G M) (hN : IsSplitBy H N) :
    IsSplitBy P (M × N) := by
  obtain ⟨e⟩ := hM
  obtain ⟨e'⟩ := hN
  let a (T : Over S) : (T ⟶ G.X) ≃* (M →* Γ(T.left, ⊤)ˣ) := (postcompMulEquiv e T).trans (diagonalizableGroupPoints T)
  let b (T : Over S) : (T ⟶ H.X) ≃* (N →* Γ(T.left, ⊤)ˣ) := (postcompMulEquiv e' T).trans (diagonalizableGroupPoints T)
  have ha {T T' : Over S} (g : T' ⟶ T) (x : T ⟶ G.X) : a T' (g ≫ x) =
      (Units.map (g.left.appTop.hom : Γ(T.left, ⊤) →* Γ(T'.left, ⊤))).comp (a T x) := by
    refine Eq.trans ?_ (diagonalizableGroupPoints_comp g (x ≫ e.hom.hom.hom))
    exact congrArg (diagonalizableGroupPoints T') (Category.assoc g x e.hom.hom.hom)
  have hb {T T' : Over S} (g : T' ⟶ T) (x : T ⟶ H.X) : b T' (g ≫ x) =
      (Units.map (g.left.appTop.hom : Γ(T.left, ⊤) →* Γ(T'.left, ⊤))).comp (b T x) := by
    refine Eq.trans ?_ (diagonalizableGroupPoints_comp g (x ≫ e'.hom.hom.hom))
    exact congrArg (diagonalizableGroupPoints T') (Category.assoc g x e'.hom.hom.hom)
  let E (T : Over S) : (T ⟶ P.X) →* (M × N →* Γ(T.left, ⊤)ˣ) := MonoidHom.mk' (M := T ⟶ P.X) (G := M × N →* Γ(T.left, ⊤)ˣ)
    (fun x ↦ MonoidHom.coprod (a T (x ≫ p.hom.hom)) (b T (x ≫ q.hom.hom))) fun x y ↦ by
      rw [MonObj.mul_comp, MonObj.mul_comp, map_mul, map_mul]
      refine MonoidHom.ext fun mn ↦ ?_
      exact mul_mul_mul_comm _ _ _ _
  have hE (T : Over S) (x : T ⟶ P.X) : E T x = MonoidHom.coprod (a T (x ≫ p.hom.hom)) (b T (x ≫ q.hom.hom)) := rfl
  have hbij (T : Over S) : Function.Bijective (E T) := by
    constructor
    · intro x y hxy
      rw [hE, hE] at hxy
      refine (h T).1 (Prod.ext ((a T).injective ?_) ((b T).injective ?_))
      · have := congrArg (fun c ↦ MonoidHom.comp c (MonoidHom.inl M N)) hxy
        simpa using this
      · have := congrArg (fun c ↦ MonoidHom.comp c (MonoidHom.inr M N)) hxy
        simpa using this
    · intro χ
      obtain ⟨x, hx⟩ := (h T).2 ((a T).symm (χ.comp (MonoidHom.inl M N)), (b T).symm (χ.comp (MonoidHom.inr M N)))
      have hx1 : x ≫ p.hom.hom = (a T).symm (χ.comp (MonoidHom.inl M N)) := congrArg Prod.fst hx
      have hx2 : x ≫ q.hom.hom = (b T).symm (χ.comp (MonoidHom.inr M N)) := congrArg Prod.snd hx
      refine ⟨x, ?_⟩
      rw [hE, hx1, hx2, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply, ← MonoidHom.comp_coprod, MonoidHom.coprod_inl_inr,
        MonoidHom.comp_id]
  let ε : yonedaGrpObj P.X ≅ characterFunctor S (M × N) :=
    NatIso.ofComponents (fun T ↦ (MulEquiv.ofBijective (E T.unop) (hbij T.unop)).toGrpIso) fun {T T'} g ↦ by
      ext x
      let y : T.unop ⟶ P.X := x
      change E T'.unop (g.unop ≫ y) = (Units.map (g.unop.left.appTop.hom : _ →* _)).comp (E T.unop y)
      rw [hE, hE, Category.assoc, Category.assoc, ha, hb, MonoidHom.comp_coprod]
  exact ⟨yonedaGrpFullyFaithful.preimageIso (X := P) (Y := Grp.mk (diagonalizableGroup S (M × N)))
    (ε ≪≫ (yonedaGrpDiagonalizableGroupIso S (M × N)).symm)⟩

/-- The product of two groups of multiplicative type (and of finite type) is of multiplicative type (and of finite type). -/
theorem isMultiplicativeType_of_isProd (h : IsProd p q) (hG : IsMultiplicativeType G) (hH : IsMultiplicativeType H) :
    IsMultiplicativeType P ∧ (LocallyOfFiniteType G.X.hom → LocallyOfFiniteType H.X.hom → LocallyOfFiniteType P.X.hom) := by
  have key (s : S) : ∃ (U : S.Opens) (S' : Scheme.{u}) (f : S' ⟶ U) (M N : Type u) (_ : CommGroup M) (_ : CommGroup N), s ∈ U ∧ Flat f ∧
      Surjective f ∧ QuasiCompact f ∧ IsSplitBy ((GroupScheme.baseChange (f ≫ U.ι)).obj G) M ∧
        IsSplitBy ((GroupScheme.baseChange (f ≫ U.ι)).obj H) N ∧ IsSplitBy ((GroupScheme.baseChange (f ≫ U.ι)).obj P) (M × N) := by
    obtain ⟨U, S', f, M, N, _, _, hs, h1, h2, h3, hM, hN⟩ := hG.exists_common_splitting hH s
    exact ⟨U, S', f, M, N, inferInstance, inferInstance, hs, h1, h2, h3, hM, hN, (h.baseChange (f ≫ U.ι)).isSplitBy hM hN⟩
  have hP : IsMultiplicativeType P := fun s ↦ by
    obtain ⟨U, S', f, M, N, _, _, hs, h1, h2, h3, -, -, h4⟩ := key s
    exact ⟨U, S', f, hs, h1, h2, h3, h4.isDiagonalizable⟩
  refine ⟨hP, fun _ _ ↦ hP.locallyOfFiniteType_iff.mpr fun s L _ hL ↦ ?_⟩
  obtain ⟨U, S', f, M, N, _, _, hs, h1, h2, h3, hM, hN, h4⟩ := key s
  obtain ⟨y, hy⟩ := f.surjective ⟨s, hs⟩
  have : Nonempty S' := ⟨y⟩
  have := hM.fg
  have := hN.fg
  have h5 := h4.hasType y
  rw [Scheme.Hom.comp_apply, hy] at h5
  obtain ⟨e⟩ := HasType.unique h5 hL
  have hfg : Group.FG (M × N) := by
    rw [GroupFG.iff_add_fg]
    have a1 : AddGroup.FG (Additive M) := GroupFG.iff_add_fg.mp inferInstance
    have a2 : AddGroup.FG (Additive N) := GroupFG.iff_add_fg.mp inferInstance
    have b1 : Module.Finite ℤ (Additive M) := Module.Finite.iff_addGroup_fg.mpr a1
    have b2 : Module.Finite ℤ (Additive N) := Module.Finite.iff_addGroup_fg.mpr a2
    have b3 : Module.Finite ℤ (Additive M × Additive N) := inferInstance
    have e₂ : (Additive M × Additive N) ≃ₗ[ℤ] Additive (M × N) := (AddEquiv.prodAdditive M N).symm.toIntLinearEquiv
    exact Module.Finite.iff_addGroup_fg.mp (Module.Finite.equiv e₂)
  exact Group.fg_of_surjective (f := e.toMonoidHom) e.surjective

end Product

section Abelian

attribute [local instance] isCommMonObj_ftMult

variable {A B C : FTMult S}

/-- Homomorphisms, as elements of a commutative group (written multiplicatively). -/
noncomputable def ftHomEquiv (A B : FTMult S) : (A ⟶ B) ≃ Additive (A.obj ⟶ B.obj) where
  toFun f := Additive.ofMul f.hom
  invFun f := (ftMultiplicativeGroups S).homMk f.toMul
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable instance (A B : FTMult S) : AddCommGroup (A ⟶ B) := (ftHomEquiv A B).addCommGroup

lemma ftMult_hom_ext {f g : A ⟶ B} (h : f.hom.hom.hom = g.hom.hom.hom) : f = g :=
  (ftMultiplicativeGroups S).hom_ext (Grp.hom_ext _ _ h)

lemma ftMult_add (f g : A ⟶ B) : (f + g).hom.hom.hom = f.hom.hom.hom * g.hom.hom.hom := rfl

lemma ftMult_zero : (0 : A ⟶ B).hom.hom.hom = 1 := rfl

noncomputable instance : Preadditive (FTMult S) where
  homGroup A B := inferInstance
  add_comp A B C f g h := ftMult_hom_ext (by
    rw [ftMult_add]
    exact MonObj.mul_comp f.hom.hom.hom g.hom.hom.hom h.hom.hom.hom)
  comp_add A B C f g h := ftMult_hom_ext (by
    rw [ftMult_add]
    exact MonObj.comp_mul f.hom.hom.hom g.hom.hom.hom h.hom.hom.hom)

/-- The trivial group is a zero object. -/
noncomputable def ftMultTerminal (S : Scheme.{u}) : FTMult S :=
  ⟨Grp.mk (diagonalizableGroup S PUnit.{u + 1}), isMultiplicativeType_diagonalizableGroup S _,
    inferInstanceAs (LocallyOfFiniteType (diagonalizableGroup S PUnit.{u + 1}).hom)⟩

noncomputable instance : HasTerminal (FTMult S) := by
  have key (A : FTMult S) : Nonempty (Unique (A ⟶ ftMultTerminal S)) := by
    refine ⟨⟨⟨0⟩, fun f ↦ ftMult_hom_ext ?_⟩⟩
    refine (diagonalizableGroupPoints (M := PUnit.{u + 1}) A.obj.X).injective (MonoidHom.ext fun m ↦ ?_)
    rw [Subsingleton.elim m 1, map_one, map_one]
  have := fun A : FTMult S ↦ (key A).some
  exact hasTerminal_of_unique (ftMultTerminal S)

/-- Products of two groups of multiplicative type and of finite type. -/
noncomputable instance : HasBinaryProducts (FTMult S) := by
  have key (A B : FTMult S) : HasBinaryProduct A B := by
    let P : Grp (Over S) := A.obj ⨯ B.obj
    let p : P ⟶ A.obj := prod.fst
    let q : P ⟶ B.obj := prod.snd
    have hP : IsProd p q := fun T ↦ by
      let hl : IsLimit (BinaryFan.mk p.hom.hom q.hom.hom) :=
        mapIsLimitOfPreservesOfIsLimit (Grp.forget (Over S)) p q (prodIsProd A.obj B.obj)
      constructor
      · intro x y hxy
        refine BinaryFan.IsLimit.hom_ext hl ?_ ?_
        · exact congrArg Prod.fst hxy
        · exact congrArg Prod.snd hxy
      · rintro ⟨x, y⟩
        exact ⟨hl.lift (BinaryFan.mk x y), Prod.ext (hl.fac _ ⟨.left⟩) (hl.fac _ ⟨.right⟩)⟩
    obtain ⟨h1, h2⟩ := isMultiplicativeType_of_isProd hP A.property.1 B.property.1
    let P' : FTMult S := ⟨P, h1, h2 A.property.2 B.property.2⟩
    let p' : P' ⟶ A := (ftMultiplicativeGroups S).homMk p
    let q' : P' ⟶ B := (ftMultiplicativeGroups S).homMk q
    refine ⟨⟨⟨BinaryFan.mk p' q', BinaryFan.IsLimit.mk _ (fun f g ↦ (ftMultiplicativeGroups S).homMk (prod.lift f.hom g.hom))
      (fun f g ↦ (ftMultiplicativeGroups S).hom_ext (prod.lift_fst _ _))
      (fun f g ↦ (ftMultiplicativeGroups S).hom_ext (prod.lift_snd _ _)) fun f g m hm1 hm2 ↦ (ftMultiplicativeGroups S).hom_ext ?_⟩⟩⟩
    refine Limits.prod.hom_ext ?_ ?_
    · exact (congrArg (fun w : _ ⟶ A ↦ w.hom) hm1).trans (prod.lift_fst f.hom g.hom).symm
    · exact (congrArg (fun w : _ ⟶ B ↦ w.hom) hm2).trans (prod.lift_snd f.hom g.hom).symm
  exact hasBinaryProducts_of_hasLimit_pair _

noncomputable instance : HasFiniteProducts (FTMult S) := hasFiniteProducts_of_has_binary_and_terminal

set_option backward.isDefEq.respectTransparency.types false in
/-- Kernel, cokernel and image of a homomorphism. -/
lemma nonempty_abelianStruct (f : A ⟶ B) : Nonempty (Abelian.AbelianStruct f) := by
  have := A.property.2
  have := B.property.2
  obtain ⟨I, C, p, i, q, hpi, hi, hI, hC, hIft, hCft, p1, p2, p3, q1, q2, q3⟩ :=
    exists_image_cokernel A.property.1 B.property.1 f.hom
  obtain ⟨K, k, hk⟩ := exists_isKernel f.hom
  let K' : FTMult S := ⟨K, A.property.1.of_isKernel B.property.1 hk, B.property.1.locallyOfFiniteType_of_isKernel hk⟩
  let I' : FTMult S := ⟨I, hI, hIft⟩
  let C' : FTMult S := ⟨C, hC, hCft⟩
  let k' : K' ⟶ A := (ftMultiplicativeGroups S).homMk k
  let p' : A ⟶ I' := (ftMultiplicativeGroups S).homMk p
  let i' : I' ⟶ B := (ftMultiplicativeGroups S).homMk i
  let q' : B ⟶ C' := (ftMultiplicativeGroups S).homMk q
  have hpi' : p' ≫ i' = f := (ftMultiplicativeGroups S).hom_ext hpi
  have := hi.mono_hom
  have := hk.mono_hom
  have hkp : IsKernel k p := isKernel_comp_iff.mp (by rw [hpi]; exact hk)
  have e1 : k' ≫ f = 0 := ftMult_hom_ext (by
    have := hk.comp_eq_one (𝟙 K.X)
    rwa [Category.id_comp] at this)
  have e2 : i' ≫ q' = 0 := ftMult_hom_ext (by
    have := hi.comp_eq_one (𝟙 I.X)
    rwa [Category.id_comp] at this)
  have e3 : k' ≫ p' = 0 := ftMult_hom_ext (by
    have := hkp.comp_eq_one (𝟙 K.X)
    rwa [Category.id_comp] at this)
  have e4 : f ≫ q' = 0 := by rw [← hpi', Category.assoc, e2, comp_zero]
  have mk' : Mono k' := ⟨fun a b hab ↦ ftMult_hom_ext ((cancel_mono k.hom.hom).mp (congrArg (fun w : _ ⟶ A ↦ w.hom.hom.hom) hab))⟩
  have mi' : Mono i' := ⟨fun a b hab ↦ ftMult_hom_ext ((cancel_mono i.hom.hom).mp (congrArg (fun w : _ ⟶ B ↦ w.hom.hom.hom) hab))⟩
  have ep : Epi p.hom.hom := epi_of_fpqc p.hom.hom
  have eq : Epi q.hom.hom := epi_of_fpqc q.hom.hom
  have ep' : Epi p' := ⟨fun a b hab ↦ ftMult_hom_ext ((cancel_epi p.hom.hom).mp (congrArg (fun w : A ⟶ _ ↦ w.hom.hom.hom) hab))⟩
  have eq' : Epi q' := ⟨fun a b hab ↦ ftMult_hom_ext ((cancel_epi q.hom.hom).mp (congrArg (fun w : B ⟶ _ ↦ w.hom.hom.hom) hab))⟩
  have l1 {D : FTMult S} (g : D ⟶ A) (hg : g ≫ f = 0) : ∃ w : D ⟶ K', w ≫ k' = g := by
    obtain ⟨w, hw⟩ := hk.exists_hom_fac g.hom (congrArg (fun w : D ⟶ B ↦ w.hom.hom.hom) hg)
    exact ⟨(ftMultiplicativeGroups S).homMk w, (ftMultiplicativeGroups S).hom_ext hw⟩
  have l2 {D : FTMult S} (g : D ⟶ B) (hg : g ≫ q' = 0) : ∃ w : D ⟶ I', w ≫ i' = g := by
    obtain ⟨w, hw⟩ := hi.exists_hom_fac g.hom (congrArg (fun w : D ⟶ C' ↦ w.hom.hom.hom) hg)
    exact ⟨(ftMultiplicativeGroups S).homMk w, (ftMultiplicativeGroups S).hom_ext hw⟩
  have l3 {D : FTMult S} (g : A ⟶ D) (hg : k' ≫ g = 0) : ∃ w : I' ⟶ D, p' ≫ w = g := by
    have hkg : k.hom.hom ≫ g.hom.hom.hom = 1 := congrArg (fun w : K' ⟶ D ↦ w.hom.hom.hom) hg
    obtain ⟨w, hw⟩ := exists_desc_of_fpqc p g.hom fun T x hx ↦ by
      obtain ⟨y, rfl⟩ := hkp.exists_fac x hx
      rw [Category.assoc, hkg, MonObj.comp_one]
    exact ⟨(ftMultiplicativeGroups S).homMk w, (ftMultiplicativeGroups S).hom_ext hw⟩
  have l4 {D : FTMult S} (g : B ⟶ D) (hg : f ≫ g = 0) : ∃ w : C' ⟶ D, q' ≫ w = g := by
    have hpg : p' ≫ i' ≫ g = p' ≫ 0 := by rw [← Category.assoc, hpi', hg, comp_zero]
    have hig : i.hom.hom ≫ g.hom.hom.hom = 1 := congrArg (fun w : I' ⟶ D ↦ w.hom.hom.hom) ((cancel_epi p').mp hpg)
    obtain ⟨w, hw⟩ := exists_desc_of_fpqc q g.hom fun T x hx ↦ by
      obtain ⟨y, rfl⟩ := hi.exists_fac x hx
      rw [Category.assoc, hig, MonObj.comp_one]
    exact ⟨(ftMultiplicativeGroups S).homMk w, (ftMultiplicativeGroups S).hom_ext hw⟩
  exact ⟨{
    kernelFork := KernelFork.ofι k' e1
    isLimitKernelFork := KernelFork.IsLimit.ofι k' e1 (fun g hg ↦ (l1 g hg).choose) (fun g hg ↦ (l1 g hg).choose_spec)
      fun g hg m hm ↦ by rw [← cancel_mono k', hm, (l1 g hg).choose_spec]
    cokernelCofork := CokernelCofork.ofπ q' e4
    isColimitCokernelCofork := CokernelCofork.IsColimit.ofπ q' e4 (fun g hg ↦ (l4 g hg).choose) (fun g hg ↦ (l4 g hg).choose_spec)
      fun g hg m hm ↦ by rw [← cancel_epi q', hm, (l4 g hg).choose_spec]
    image := I'
    imageπ := p'
    ι_imageπ := e3
    imageIsCokernel := CokernelCofork.IsColimit.ofπ p' e3 (fun g hg ↦ (l3 g hg).choose) (fun g hg ↦ (l3 g hg).choose_spec)
      fun g hg m hm ↦ by rw [← cancel_epi p', hm, (l3 g hg).choose_spec]
    imageι := i'
    imageι_π := e2
    imageIsKernel := KernelFork.IsLimit.ofι i' e2 (fun g hg ↦ (l2 g hg).choose) (fun g hg ↦ (l2 g hg).choose_spec)
      fun g hg m hm ↦ by rw [← cancel_mono i', hm, (l2 g hg).choose_spec]
    fac := hpi' }⟩

/-- IX.2.8 a): the groups of multiplicative type and of finite type over `S` form an abelian category. -/
noncomputable instance abelianFTMult (S : Scheme.{u}) : Abelian (FTMult S) := Abelian.mk' fun _ _ f ↦ nonempty_abelianStruct f

end Abelian

end SGA.SGA3.ExposeIX
