/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.GroupScheme.GroupFunctorAction
import SGA.SGA3.ExposeI.SliceFunctors

/-!
# SGA 3, Exposé I, 1.7, 2.1 and 2.3: the functors `Isom` and `Aut`, and actions

* 1.7, 2.1: the functors `Isom(F, G)` and `Aut(F)`, for presheaves with values in any category. With
  values in groups, they are the functors `Isom_gr` and `Aut_gr` of 2.1.
* 1.7.3: an isomorphism is a pair of inverse morphisms.
* 2.3.1: an action of `G` on `E` is the same thing as a homomorphism `G ⟶ Aut(E)`.
* 2.3.5 a): an action of `G` on a group `H` is the same thing as a homomorphism `G ⟶ Aut_gr(H)`.
* 2.3.3.1: the stabilizer of a point is representable by a fibre product.
* 2.3.8: a group `W` over `G` with a section is the product of the kernel and of `G`.
-/

universe w v u v' u'

open CategoryTheory Opposite Limits MonoidalCategory CartesianMonoidalCategory MonObj

namespace SGA.SGA3.ExposeI

variable {C : Type u} [Category.{v} C] {A : Type u'} [Category.{v'} A]

section Isom

variable {F G : Cᵒᵖ ⥤ A}

/-- Restriction along the identity is the identity. -/
lemma whiskerLeft_map_id {U : C} (φ : (Over.forget U).op ⋙ F ⟶ (Over.forget U).op ⋙ G) :
    (Functor.whiskerLeft (Over.map (𝟙 U)).op φ :
      (Over.forget U).op ⋙ F ⟶ (Over.forget U).op ⋙ G) = φ :=
  types_congr_hom ((presheafHom F G).map_id (op U)) φ

/-- Restriction along a composite. -/
lemma whiskerLeft_map_comp {U V W : C} (f : V ⟶ U) (g : W ⟶ V)
    (φ : (Over.forget U).op ⋙ F ⟶ (Over.forget U).op ⋙ G) :
    (Functor.whiskerLeft (Over.map (g ≫ f)).op φ :
      (Over.forget W).op ⋙ F ⟶ (Over.forget W).op ⋙ G) =
    Functor.whiskerLeft (Over.map g).op (Functor.whiskerLeft (Over.map f).op φ :
      (Over.forget V).op ⋙ F ⟶ (Over.forget V).op ⋙ G) :=
  types_congr_hom ((presheafHom F G).map_comp f.op g.op) φ

variable (F G)

/-- I.1.7, I.2.1: the functor `Isom(F, G)`. Its sections over `S` are the isomorphisms `F_S ≅ G_S`. For
presheaves of groups, these are the isomorphisms of presheaves of groups. -/
def isomPresheaf : Cᵒᵖ ⥤ Type (max u v v') where
  obj U := (Over.forget U.unop).op ⋙ F ≅ (Over.forget U.unop).op ⋙ G
  map f := ↾fun φ ↦ Functor.isoWhiskerLeft (Over.map f.unop).op φ
  map_id U := ConcreteCategory.hom_ext _ _ fun φ ↦ by
    let ψ : (Over.forget U.unop).op ⋙ F ≅ (Over.forget U.unop).op ⋙ G :=
      Functor.isoWhiskerLeft (Over.map (𝟙 U.unop)).op φ
    exact (show ψ = φ from Iso.ext (whiskerLeft_map_id φ.hom))
  map_comp {U V W} f g := ConcreteCategory.hom_ext _ _ fun φ ↦ by
    let ψ : (Over.forget W.unop).op ⋙ F ≅ (Over.forget W.unop).op ⋙ G :=
      Functor.isoWhiskerLeft (Over.map (g.unop ≫ f.unop)).op φ
    let ψ' : (Over.forget W.unop).op ⋙ F ≅ (Over.forget W.unop).op ⋙ G :=
      Functor.isoWhiskerLeft (Over.map g.unop).op (Functor.isoWhiskerLeft (Over.map f.unop).op φ :
        (Over.forget V.unop).op ⋙ F ≅ (Over.forget V.unop).op ⋙ G)
    exact (show ψ = ψ' from Iso.ext (whiskerLeft_map_comp f.unop g.unop φ.hom))

/-- I.1.7: `Isom(F, G)` is a subobject of `Hom(F, G)`. -/
def isomToHom : isomPresheaf F G ⟶ presheafHom F G where
  app U := ↾fun φ ↦ φ.hom
  naturality _ _ _ := rfl

/-- I.1.7: `Isom(F, G)` is a subobject of `Hom(F, G)`. -/
theorem isomToHom_injective (U : Cᵒᵖ) : Function.Injective ((isomToHom F G).app U) :=
  fun _ _ h ↦ Iso.ext h

/-- I.1.7: `Γ(Isom(F, G))` is the set of isomorphisms `F ≅ G`. -/
def isomPresheafSectionsEquiv : (isomPresheaf F G).sections ≃ (F ≅ G) where
  toFun s :=
    { hom := presheafHomSectionsEquiv F G
        ⟨fun U ↦ (s.1 U).hom, fun f ↦ congrArg Iso.hom (s.2 f)⟩
      inv := presheafHomSectionsEquiv G F
        ⟨fun U ↦ (s.1 U).inv, fun f ↦ congrArg Iso.inv (s.2 f)⟩
      hom_inv_id := NatTrans.ext (funext fun U ↦ (s.1 U).hom_inv_id_app _)
      inv_hom_id := NatTrans.ext (funext fun U ↦ (s.1 U).inv_hom_id_app _) }
  invFun e := ⟨fun U ↦ Functor.isoWhiskerLeft (Over.forget U.unop).op e, fun _ ↦ rfl⟩
  left_inv s := Subtype.ext (funext fun U ↦ Iso.ext
    (congrFun (congrArg Subtype.val ((presheafHomSectionsEquiv F G).symm_apply_apply
      ⟨fun U ↦ (s.1 U).hom, fun f ↦ congrArg Iso.hom (s.2 f)⟩)) U))
  right_inv e := rfl

/-- I.1.7: `Isom(F, G) ≅ Isom(G, F)`. -/
def isomPresheafSymm : isomPresheaf F G ≅ isomPresheaf G F :=
  NatIso.ofComponents (fun U ↦ Equiv.toIso ⟨Iso.symm, Iso.symm, fun _ ↦ rfl, fun _ ↦ rfl⟩)
    (fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl)

/-- I.1.7.3: a section of `Isom(F, G)` is a pair of sections of `Hom(F, G)` and `Hom(G, F)` whose two
composites are the identity. -/
def isomPresheafEquivPairs (U : Cᵒᵖ) : (isomPresheaf F G).obj U ≃
    {p : ((Over.forget U.unop).op ⋙ F ⟶ (Over.forget U.unop).op ⋙ G) ×
      ((Over.forget U.unop).op ⋙ G ⟶ (Over.forget U.unop).op ⋙ F) //
      p.1 ≫ p.2 = 𝟙 _ ∧ p.2 ≫ p.1 = 𝟙 _} where
  toFun φ := ⟨(φ.hom, φ.inv), φ.hom_inv_id, φ.inv_hom_id⟩
  invFun p := ⟨p.1.1, p.1.2, p.2.1, p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable {F G} in
/-- Two morphisms over `T` are equal if they agree after the two changes of slices. -/
lemma whiskerLeft_forward_backward {S : C} (T : Over S)
    (φ : (Over.forget T).op ⋙ (Over.forget S).op ⋙ F ⟶ (Over.forget T).op ⋙ (Over.forget S).op ⋙ G) :
    Functor.whiskerLeft T.iteratedSliceForward.op (show (Over.forget T.left).op ⋙ F ⟶
      (Over.forget T.left).op ⋙ G from Functor.whiskerLeft T.iteratedSliceBackward.op φ) = φ := by
  refine NatTrans.ext (funext fun Z ↦ ?_)
  let g : (T.iteratedSliceBackward.obj (T.iteratedSliceForward.obj Z.unop)) ⟶ Z.unop :=
    T.iteratedSliceEquiv.unitIso.inv.app Z.unop
  have h := φ.naturality g.op
  have hg : ((Over.forget T).op ⋙ (Over.forget S).op).map g.op = 𝟙 _ := rfl
  have hF : ((Over.forget T).op ⋙ (Over.forget S).op ⋙ F).map g.op = 𝟙 _ :=
    (congrArg F.map hg).trans (F.map_id _)
  have hG : ((Over.forget T).op ⋙ (Over.forget S).op ⋙ G).map g.op = 𝟙 _ :=
    (congrArg G.map hg).trans (G.map_id _)
  rw [hF, hG] at h
  exact (Category.id_comp _).symm.trans (h.trans (Category.comp_id _))

/-- I.1.7: `Isom(F, G)` commutes with base change. Over an object `T` of `C/S`, the functor
`Isom(F_S, G_S)` has the same sections as `Isom(F, G)`. -/
def isomPresheafOverEquiv {S : C} (T : Over S) :
    (isomPresheaf ((Over.forget S).op ⋙ F) ((Over.forget S).op ⋙ G)).obj (op T) ≃
      (isomPresheaf F G).obj (op T.left) where
  toFun φ := Functor.isoWhiskerLeft T.iteratedSliceBackward.op φ
  invFun φ := Functor.isoWhiskerLeft T.iteratedSliceForward.op φ
  left_inv φ := Iso.ext (whiskerLeft_forward_backward T φ.hom)
  right_inv φ := rfl

/-- I.1.7, I.2.1: the group functor `Aut(F)`. Its sections over `S` are the automorphisms of `F_S`. -/
def autPresheaf : Cᵒᵖ ⥤ GrpCat.{max u v v'} where
  obj U := GrpCat.of (Aut ((Over.forget U.unop).op ⋙ F))
  map f := GrpCat.ofHom
    { toFun φ := Functor.isoWhiskerLeft (Over.map f.unop).op φ
      map_one' := rfl
      map_mul' _ _ := rfl }
  map_id U := GrpCat.hom_ext (MonoidHom.ext fun φ ↦ Iso.ext (whiskerLeft_map_id φ.hom))
  map_comp f g := GrpCat.hom_ext (MonoidHom.ext fun φ ↦
    Iso.ext (whiskerLeft_map_comp f.unop g.unop φ.hom))

end Isom

section Actions

variable {G : Cᵒᵖ ⥤ GrpCat.{w}}

/-- A homomorphism of group functors `G ⟶ Aut(F)`, as a family of homomorphisms. (The values of the
two group functors may be in different universes.) -/
structure HomToAut (G : Cᵒᵖ ⥤ GrpCat.{w}) (F : Cᵒᵖ ⥤ A) where
  /-- The homomorphism `G(S) → Aut(F_S)`. -/
  app (U : Cᵒᵖ) : G.obj U →* Aut ((Over.forget U.unop).op ⋙ F)
  naturality {U V : Cᵒᵖ} (f : U ⟶ V) (g : G.obj U) :
    ((autPresheaf F).map f).hom (app U g) = app V ((G.map f).hom g)

/-- If the universes agree, `HomToAut G F` is the set of homomorphisms `G ⟶ Aut(F)`. -/
def homToAutEquiv (G : Cᵒᵖ ⥤ GrpCat.{max u v v'}) (F : Cᵒᵖ ⥤ A) :
    HomToAut G F ≃ (G ⟶ autPresheaf F) where
  toFun ρ :=
    { app U := GrpCat.ofHom (ρ.app U)
      naturality U V f := GrpCat.hom_ext (MonoidHom.ext fun g ↦ (ρ.naturality f g).symm) }
  invFun ρ :=
    { app U := (ρ.app U).hom
      naturality f g := congr($(ρ.naturality f).hom g).symm }
  left_inv _ := rfl
  right_inv _ := rfl

variable {E : Cᵒᵖ ⥤ Type w}

/-- The automorphism `ρ(g)` of `E_S` defined by `g` in `G(S)`, for an action of `G` on `E`. -/
def actionAut (a : PresheafAction G E) (U : Cᵒᵖ) :
    G.obj U →* Aut ((Over.forget U.unop).op ⋙ E) :=
  MonoidHom.mk' (fun g ↦
    NatIso.ofComponents (fun T ↦ Equiv.toIso
      { toFun := a.smul (op T.unop.left) ((G.map T.unop.hom.op).hom g)
        invFun := a.smul (op T.unop.left) ((G.map T.unop.hom.op).hom g)⁻¹
        left_inv := a.inv_smul_smul _ _
        right_inv := a.smul_inv_smul _ _ })
      (fun {T T'} h ↦ ConcreteCategory.hom_ext _ _ fun x ↦ by
        have hg : (G.map T'.unop.hom.op).hom g =
            (G.map h.unop.left.op).hom ((G.map T.unop.hom.op).hom g) := by
          rw [← GrpCat.comp_apply, ← G.map_comp, ← op_comp, Over.w]
        change a.smul _ ((G.map T'.unop.hom.op).hom g) (E.map h.unop.left.op x) =
          E.map h.unop.left.op (a.smul _ ((G.map T.unop.hom.op).hom g) x)
        rw [a.map_smul, hg]))
    (fun g g' ↦ Iso.ext (NatTrans.ext (funext fun T ↦ ConcreteCategory.hom_ext _ _ fun x ↦ by
      change a.smul _ ((G.map T.unop.hom.op).hom (g * g')) x = a.smul _ _ (a.smul _ _ x)
      rw [map_mul, a.mul_smul]
      rfl)))

/-- I.2.3.1: an action of a group functor `G` on `E` is the same thing as a homomorphism of group
functors `G ⟶ Aut(E)`. -/
def actionEquivHomToAut : PresheafAction G E ≃ HomToAut G E where
  toFun a :=
    { app := actionAut a
      naturality {U V} f g := Iso.ext (NatTrans.ext (funext fun T ↦
        ConcreteCategory.hom_ext _ _ fun x ↦ by
          change a.smul (op T.unop.left) ((G.map (T.unop.hom ≫ f.unop).op).hom g) x =
            a.smul (op T.unop.left) ((G.map T.unop.hom.op).hom ((G.map f).hom g)) x
          rw [op_comp, G.map_comp]
          rfl)) }
  invFun ρ :=
    { smul U g := (ρ.app U g).hom.app (op (Over.mk (𝟙 U.unop)))
      one_smul U x := by
        rw [map_one]
        rfl
      mul_smul U g h x := by
        rw [map_mul]
        rfl
      map_smul {U V} f g x := by
        rw [← ρ.naturality]
        let i : (Over.map f.unop).obj (Over.mk (𝟙 V.unop)) ⟶ Over.mk (𝟙 U.unop) :=
          Over.homMk f.unop (by simp)
        exact congr($((ρ.app U g).hom.naturality i.op) x).symm }
  left_inv a := by
    obtain ⟨s, _, _, _⟩ := a
    refine (PresheafAction.mk.injEq ..).mpr ?_
    funext U g x
    change s U ((G.map (𝟙 U)).hom g) x = s U g x
    rw [G.map_id]
    rfl
  right_inv ρ := by
    obtain ⟨app, nat⟩ := ρ
    refine (HomToAut.mk.injEq ..).mpr ?_
    funext U
    refine MonoidHom.ext fun g ↦ Iso.ext (NatTrans.ext (funext fun T ↦
      ConcreteCategory.hom_ext _ _ fun x ↦ ?_))
    change (app (op T.unop.left) ((G.map T.unop.hom.op).hom g)).hom.app
      (op (Over.mk (𝟙 T.unop.left))) x = (app U g).hom.app T x
    rw [← nat]
    let i : (Over.map T.unop.hom).obj (Over.mk (𝟙 T.unop.left)) ⟶ T.unop :=
      Over.homMk (𝟙 _) (by simp)
    have h := congr($((app U g).hom.naturality i.op) x)
    have hE (y) : (((Over.forget U.unop).op ⋙ E).map i.op) y = y := Functor.map_id_apply E _ y
    exact (congrArg _ (hE x)).symm.trans (h.trans (hE _))

variable {H : Cᵒᵖ ⥤ GrpCat.{w}}

/-- I.2.3.5 a): the group functor `G` operates on the group functor `H` iff every `ρ(g)` is an
automorphism of groups. -/
theorem exists_groupAction_iff (a : PresheafAction G (H ⋙ forget GrpCat)) :
    (∃ b : PresheafGroupAction H G, ∀ (U : Cᵒᵖ) (g : G.obj U) (x : H.obj U),
      b.toMulAut U g x = a.smul U g x) ↔
    ∀ (U : Cᵒᵖ) (g : G.obj U) (x y : H.obj U),
      a.smul U g (x * y : H.obj U) = (a.smul U g x * a.smul U g y : H.obj U) := by
  refine ⟨fun ⟨b, hb⟩ U g x y ↦ by rw [← hb, ← hb, ← hb, map_mul], fun h ↦ ⟨?_, ?_⟩⟩
  · exact
      { toMulAut U := MonoidHom.mk' (fun g ↦
          { toFun := a.smul U g
            invFun := a.smul U g⁻¹
            left_inv := a.inv_smul_smul U g
            right_inv := a.smul_inv_smul U g
            map_mul' := h U g })
          (fun g g' ↦ MulEquiv.ext fun x ↦ a.mul_smul U g g' x)
        map_toMulAut f g x := a.map_smul f g x }
  · exact fun U g x ↦ rfl

/-- I.2.3.5 a): an action of `G` on the group functor `H` by group automorphisms defines a
homomorphism `G ⟶ Aut_gr(H)`. -/
def groupActionAut (b : PresheafGroupAction H G) : HomToAut G H where
  app U := MonoidHom.mk' (fun g ↦
    NatIso.ofComponents (fun T ↦ (b.toMulAut (op T.unop.left) ((G.map T.unop.hom.op).hom g)).toGrpIso)
      (fun {T T'} h ↦ GrpCat.hom_ext (MonoidHom.ext fun x ↦ by
        have hg : (G.map T'.unop.hom.op).hom g =
            (G.map h.unop.left.op).hom ((G.map T.unop.hom.op).hom g) := by
          rw [← GrpCat.comp_apply, ← G.map_comp, ← op_comp, Over.w]
        change b.toMulAut _ ((G.map T'.unop.hom.op).hom g) ((H.map h.unop.left.op).hom x) =
          (H.map h.unop.left.op).hom (b.toMulAut _ ((G.map T.unop.hom.op).hom g) x)
        rw [b.map_toMulAut, hg])))
    (fun g g' ↦ Iso.ext (NatTrans.ext (funext fun T ↦ GrpCat.hom_ext (MonoidHom.ext fun x ↦ by
      change b.toMulAut _ ((G.map T.unop.hom.op).hom (g * g')) x =
        b.toMulAut _ _ (b.toMulAut _ _ x)
      rw [map_mul, map_mul]
      rfl))))
  naturality {U V} f g := Iso.ext (NatTrans.ext (funext fun T ↦
    GrpCat.hom_ext (MonoidHom.ext fun x ↦ by
      change b.toMulAut (op T.unop.left) ((G.map (T.unop.hom ≫ f.unop).op).hom g) x =
        b.toMulAut (op T.unop.left) ((G.map T.unop.hom.op).hom ((G.map f).hom g)) x
      rw [op_comp, G.map_comp]
      rfl)))

end Actions

section Representable

variable [CartesianMonoidalCategory C]

/-- I.2.3.3.1: let the group `G` operate on `E`, and let `x` be a point of `E` (a morphism from the final
object). The stabilizer of `x` is representable by the fibre product of `x` and of the morphism
`G ⟶ E`, `g ↦ g x`. -/
noncomputable def stabilizerRepresentableBy {G E : C} [GrpObj G]
    (a : PresheafAction (yonedaGrpObj G) (yoneda.obj E)) (x : 𝟙_ C ⟶ E)
    [HasPullback (a.smul (op G) (𝟙 G) (toUnit G ≫ x) : G ⟶ E) x] :
    ((a.stabilizer (fun U ↦ (toUnit U.unop ≫ x : U.unop ⟶ E)) (fun U V f ↦ by
      change f.unop ≫ toUnit _ ≫ x = toUnit _ ≫ x
      rw [← Category.assoc, toUnit_unique (f.unop ≫ toUnit _) (toUnit _)])).toPresheaf ⋙
        forget GrpCat).RepresentableBy
      (pullback (a.smul (op G) (𝟙 G) (toUnit G ≫ x) : G ⟶ E) x) := by
  have key : ∀ {X : C} (g : X ⟶ G), (g ≫ (a.smul (op G) (𝟙 G) (toUnit G ≫ x) : G ⟶ E) : X ⟶ E) =
      a.smul (op X) (g : X ⟶ G) (toUnit X ≫ x : X ⟶ E) := by
    intro X g
    refine (a.map_smul g.op (𝟙 G) (toUnit G ≫ x)).trans ?_
    change a.smul (op X) (g ≫ 𝟙 G : X ⟶ G) (g ≫ toUnit G ≫ x : X ⟶ E) = _
    rw [Category.comp_id, ← Category.assoc, toUnit_unique (g ≫ toUnit G) (toUnit X)]
  exact
    { homEquiv := fun {X} ↦
        { toFun p := ⟨p ≫ pullback.fst _ _, by
            change a.smul (op X) (p ≫ pullback.fst _ _ : X ⟶ G) (toUnit X ≫ x : X ⟶ E) = _
            rw [← key, Category.assoc, pullback.condition, ← Category.assoc,
              toUnit_unique (p ≫ pullback.snd _ _) (toUnit X)]⟩
          invFun g := pullback.lift g.1 (toUnit X) ((key g.1).trans g.2)
          left_inv p := by
            apply pullback.hom_ext
            · exact pullback.lift_fst _ _ _
            · exact toUnit_unique _ _
          right_inv g := Subtype.ext (pullback.lift_fst _ _ _) }
      homEquiv_comp := fun f p ↦ Subtype.ext (Category.assoc f p _) }

variable {H W G : C} [GrpObj W] [GrpObj G] (i : H ⟶ W) (f : W ⟶ G) (u : G ⟶ W) [IsMonHom f]

/-- I.2.3.8: let `H(S)` be the kernel of `W(S) → G(S)` for every `S`, and let `u` be a section of
`W ⟶ G`. Every point of `W` is a unique product `i(h) u(g)`. (SGA also asks that `H` is a group and
that `i` and `u` are homomorphisms. This is not needed here.) -/
theorem exists_unique_mul_of_section (hu : u ≫ f = 𝟙 G)
    (hi : ∀ (X : C) (w : X ⟶ W), w ≫ f = 1 ↔ ∃ h : X ⟶ H, h ≫ i = w) [Mono i] {X : C}
    (w : X ⟶ W) : ∃! p : (X ⟶ H) × (X ⟶ G), (p.1 ≫ i) * (p.2 ≫ u) = w := by
  have hif : ∀ {Y : C} (h : Y ⟶ H), (h ≫ i) ≫ f = 1 := fun h ↦ (hi _ _).mpr ⟨h, rfl⟩
  obtain ⟨h, hh⟩ := (hi X (w * ((w ≫ f) ≫ u)⁻¹)).mp (by
    rw [MonObj.mul_comp, GrpObj.inv_comp, Category.assoc, Category.assoc, hu, Category.comp_id,
      mul_inv_cancel])
  refine ⟨(h, w ≫ f), ?_, ?_⟩
  · change (h ≫ i) * ((w ≫ f) ≫ u) = w
    rw [hh, inv_mul_cancel_right]
  · rintro ⟨h', g'⟩ e
    change (h' ≫ i) * (g' ≫ u) = w at e
    have hg : g' = w ≫ f := by
      rw [← e, MonObj.mul_comp, hif, _root_.one_mul, Category.assoc, hu, Category.comp_id]
    subst hg
    refine Prod.ext ((cancel_mono i).mp ?_) rfl
    change h' ≫ i = h ≫ i
    rw [hh, eq_mul_inv_iff_mul_eq]
    exact e

/-- I.2.3.8: in this situation the morphism `H × G ⟶ W`, `(h, g) ↦ i(h) u(g)`, is an isomorphism. -/
theorem isIso_mul_of_section (hu : u ≫ f = 𝟙 G)
    (hi : ∀ (X : C) (w : X ⟶ W), w ≫ f = 1 ↔ ∃ h : X ⟶ H, h ≫ i = w) [Mono i] :
    IsIso ((fst H G ≫ i) * (snd H G ≫ u) : H ⊗ G ⟶ W) := by
  refine (isIso_iff_of_reflects_iso _ yoneda).mp ?_
  refine (NatTrans.isIso_iff_isIso_app _).mpr fun X ↦ (isIso_iff_bijective _).mpr ?_
  have key : ∀ p : X.unop ⟶ H ⊗ G, p ≫ ((fst H G ≫ i) * (snd H G ≫ u)) =
      ((p ≫ fst H G) ≫ i) * ((p ≫ snd H G) ≫ u) := fun p ↦ by
    rw [MonObj.comp_mul, Category.assoc, Category.assoc]
  refine ⟨fun p q e ↦ ?_, fun w ↦ ?_⟩
  · change p ≫ ((fst H G ≫ i) * (snd H G ≫ u)) = q ≫ ((fst H G ≫ i) * (snd H G ≫ u)) at e
    rw [key, key] at e
    obtain ⟨_, _, h⟩ := exists_unique_mul_of_section i f u hu hi
      (((q ≫ fst H G) ≫ i) * ((q ≫ snd H G) ≫ u))
    have h' := (h (p ≫ fst H G, p ≫ snd H G) e).trans (h (q ≫ fst H G, q ≫ snd H G) rfl).symm
    exact CartesianMonoidalCategory.hom_ext _ _ congr(($h').1) congr(($h').2)
  · obtain ⟨⟨h, g⟩, e, _⟩ := exists_unique_mul_of_section i f u hu hi w
    refine ⟨lift h g, ?_⟩
    change lift h g ≫ ((fst H G ≫ i) * (snd H G ≫ u)) = w
    rw [key, lift_fst, lift_snd]
    exact e

/-- I.2.3.8: the operation of `G` on `H`. For points `g` of `G` and `h` of `H` there is exactly one point
`h'` of `H` with `i(h') = u(g) i(h) u(g)⁻¹`. -/
theorem exists_unique_conj_of_section
    (hi : ∀ (X : C) (w : X ⟶ W), w ≫ f = 1 ↔ ∃ h : X ⟶ H, h ≫ i = w) [Mono i] {X : C}
    (g : X ⟶ G) (h : X ⟶ H) : ∃! h' : X ⟶ H, h' ≫ i = (g ≫ u) * (h ≫ i) * (g ≫ u)⁻¹ := by
  have hif : (h ≫ i) ≫ f = 1 := (hi _ _).mpr ⟨h, rfl⟩
  obtain ⟨h', hh'⟩ := (hi X ((g ≫ u) * (h ≫ i) * (g ≫ u)⁻¹)).mp (by
    rw [MonObj.mul_comp, MonObj.mul_comp, GrpObj.inv_comp, hif, _root_.mul_one, mul_inv_cancel])
  exact ⟨h', hh', fun h'' e ↦ by rw [← cancel_mono i, e, hh']⟩

end Representable

end SGA.SGA3.ExposeI
