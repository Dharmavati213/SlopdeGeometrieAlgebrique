/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.CategoryTheory.Yoneda
import Mathlib.CategoryTheory.Limits.Shapes.FunctorToTypes
import Mathlib.CategoryTheory.Sites.SheafHom

/-!
# SGA 3, Exposé I, 1.5–1.7: functors on slices, and the functors `Hom`, `Isom`, `End`

* 1.4–1.5: for `H : F ⟶ h_S`, the functor `α_S(H)` on `C/S` whose value at `f : T ⟶ S` is the
  fibre of `F(T) ⟶ h_S(T)` over `f` (`fibrePresheaf`). It has the same sections as `F` over `h_S`.
* 1.5.1: `α_S(H)` is representable iff `F` is.
* 1.6.1: the restriction of `h_X` to `C/S` is representable iff the product `X × S` exists.
* 1.7: `Γ(F_S) = F(S)`; `Hom(e, G) = G`; `Hom(F, G)` is a bifunctor and commutes with base change;
  composition of the functors `Hom`; `Isom(F, G)`.
* 1.7.1 b), 1.7.2 and 1.7.3.

The functor `Hom(F, G)` is mathlib's `presheafHom`. If `F` and `G` have values in `Type w`, its values
are in `Type (max u v w)`. So in 1.7.1 b) the functors have values in `Type (max u v w)`.
-/

universe w v u

open CategoryTheory Opposite Limits

namespace SGA.SGA3.ExposeI

variable {C : Type u} [Category.{v} C]

section Fibre

variable {S : C} {F : Cᵒᵖ ⥤ Type v} (H : F ⟶ yoneda.obj S)

/-- I.1.4 (i): the functor `α_S(H)` on `C/S`, for `H : F ⟶ h_S`. Its value at `f : T ⟶ S` is the set
of the elements of `F(T)` over `f`. -/
def fibrePresheaf : (Over S)ᵒᵖ ⥤ Type v where
  obj f := {x : F.obj (op f.unop.left) // H.app _ x = f.unop.hom}
  map {f g} u := ↾fun x ↦ ⟨F.map u.unop.left.op x.1, by
    have h := congr($(H.naturality u.unop.left.op) x.1)
    refine h.trans ?_
    change u.unop.left ≫ H.app _ x.1 = _
    rw [x.2, Over.w]⟩
  map_id f := by
    exact ConcreteCategory.hom_ext _ _ fun x ↦ Subtype.ext (Functor.map_id_apply F _ x.1)
  map_comp f g := by
    exact ConcreteCategory.hom_ext _ _ fun x ↦ Subtype.ext 
      (Functor.map_comp_apply F f.unop.left.op g.unop.left.op x.1)

/-- I.1.5: `Γ(α_S(H))` is the set of sections of `H : F ⟶ h_S`. -/
def fibrePresheafSectionsEquiv :
    (fibrePresheaf H).sections ≃ {s : yoneda.obj S ⟶ F // s ≫ H = 𝟙 _} where
  toFun s := ⟨yonedaEquiv.symm (s.1 (op (Over.mk (𝟙 S)))).1, yonedaEquiv.injective (by
    rw [yonedaEquiv_comp, Equiv.apply_symm_apply]
    exact (s.1 (op (Over.mk (𝟙 S)))).2)⟩
  invFun s := ⟨fun f ↦ ⟨s.1.app _ f.unop.hom, congr(($(s.2)).app (op f.unop.left) f.unop.hom)⟩,
    fun {f g} u ↦ Subtype.ext (by
      have h := congr($(s.1.naturality u.unop.left.op) f.unop.hom)
      refine h.symm.trans ?_
      change s.1.app (op g.unop.left) (u.unop.left ≫ f.unop.hom : g.unop.left ⟶ S) = _
      rw [Over.w])⟩
  left_inv s := Subtype.ext (funext fun f ↦ Subtype.ext (by
    have h := congrArg Subtype.val (s.2 (Quiver.Hom.op (Over.homMk f.unop.hom (by simp) :
      f.unop ⟶ Over.mk (𝟙 S))))
    exact h))
  right_inv s := Subtype.ext (yonedaEquiv.injective (by
    rw [Equiv.apply_symm_apply]
    rfl))

variable {H}

/-- I.1.5.1: if `F` is representable by `T`, then `α_S(H)` is representable by the object `T ⟶ S` of
`C/S`, where `T ⟶ S` is the image of `H` under `F ≃ h_T`. -/
def fibrePresheafRepresentableBy {T : C} (r : F.RepresentableBy T) :
    (fibrePresheaf H).RepresentableBy (Over.mk (H.app _ (r.homEquiv (𝟙 T)) : T ⟶ S)) where
  homEquiv {f} :=
    { toFun g := ⟨r.homEquiv g.left, by
        have h := congr($(H.naturality g.left.op) (r.homEquiv (𝟙 T)))
        have h' : r.homEquiv g.left = F.map g.left.op (r.homEquiv (𝟙 T)) :=
          (congrArg r.homEquiv (Category.comp_id g.left).symm).trans (r.homEquiv_comp _ _)
        rw [h']
        exact h.trans (Over.w g)⟩
      invFun x := Over.homMk (r.homEquiv.symm x.1) (by
        have h := congr($(H.naturality (r.homEquiv.symm x.1).op) (r.homEquiv (𝟙 T)))
        refine h.symm.trans ?_
        change H.app _ (F.map (r.homEquiv.symm x.1).op (r.homEquiv (𝟙 T))) = _
        rw [← r.homEquiv_comp, Category.comp_id, Equiv.apply_symm_apply]
        exact x.2)
      left_inv g := by
        ext
        exact r.homEquiv.symm_apply_apply _
      right_inv x := Subtype.ext (r.homEquiv.apply_symm_apply _) }
  homEquiv_comp f g := Subtype.ext (r.homEquiv_comp _ _)

/-- I.1.5.1, the other direction: an object of `C/S` that represents `α_S(H)` represents `F`. -/
def representableByOfFibrePresheaf {Y : Over S} (r : (fibrePresheaf H).RepresentableBy Y) :
    F.RepresentableBy Y.left where
  homEquiv {X} :=
    { toFun g := (r.homEquiv (Over.homMk g : Over.mk (g ≫ Y.hom) ⟶ Y)).1
      invFun x := (r.homEquiv.symm (⟨x, rfl⟩ :
        (fibrePresheaf H).obj (op (Over.mk (H.app _ x : X ⟶ S))))).left
      left_inv g := by
        beta_reduce
        generalize hy : r.homEquiv (Over.homMk g : Over.mk (g ≫ Y.hom) ⟶ Y) = y
        obtain ⟨y, hy'⟩ := y
        change H.app _ y = g ≫ Y.hom at hy'
        change (r.homEquiv.symm (⟨y, rfl⟩ :
          (fibrePresheaf H).obj (op (Over.mk (H.app _ y : X ⟶ S))))).left = g
        have key : ∀ (p : X ⟶ S) (hp : H.app _ y = p),
            (r.homEquiv.symm (⟨y, rfl⟩ :
              (fibrePresheaf H).obj (op (Over.mk (H.app _ y : X ⟶ S))))).left =
            (r.homEquiv.symm (⟨y, hp⟩ : (fibrePresheaf H).obj (op (Over.mk p)))).left := by
          rintro p rfl
          rfl
        rw [key _ hy', ← hy, Equiv.symm_apply_apply]
        rfl
      right_inv x := by
        beta_reduce
        generalize hg : r.homEquiv.symm (⟨x, rfl⟩ :
          (fibrePresheaf H).obj (op (Over.mk (H.app _ x : X ⟶ S)))) = g
        have hw : g.left ≫ Y.hom = H.app _ x := Over.w g
        have key : ∀ (p : X ⟶ S) (hp : p = g.left ≫ Y.hom),
            (r.homEquiv (Over.homMk g.left : Over.mk (g.left ≫ Y.hom) ⟶ Y)).1 =
            (r.homEquiv (Over.homMk g.left hp.symm : Over.mk p ⟶ Y)).1 := by
          rintro p rfl
          rfl
        change (r.homEquiv (Over.homMk g.left : Over.mk (g.left ≫ Y.hom) ⟶ Y)).1 = x
        rw [key _ hw.symm]
        have : (Over.homMk g.left hw : Over.mk (H.app _ x : X ⟶ S) ⟶ Y) = g := by
          ext
          rfl
        rw [this, ← hg]
        exact congrArg Subtype.val (r.homEquiv.apply_symm_apply _) }
  homEquiv_comp {X X'} f g := by
    have h := congrArg Subtype.val (r.homEquiv_comp
      (Over.homMk f (by simp) : Over.mk ((f ≫ g) ≫ Y.hom) ⟶ Over.mk (g ≫ Y.hom))
      (Over.homMk g : Over.mk (g ≫ Y.hom) ⟶ Y))
    refine Eq.trans (congrArg (fun t ↦ (r.homEquiv t).1) ?_) h
    ext
    rfl

variable (H) in
/-- I.1.5.1: `α_S(H)` is representable iff `F` is representable. -/
theorem isRepresentable_fibrePresheaf_iff :
    (fibrePresheaf H).IsRepresentable ↔ F.IsRepresentable :=
  ⟨fun ⟨_, ⟨r⟩⟩ ↦ (representableByOfFibrePresheaf r).isRepresentable,
    fun ⟨_, ⟨r⟩⟩ ↦ (fibrePresheafRepresentableBy r).isRepresentable⟩

/-- I.1.5 (transitivity of `α_S` in `S`): let `H : F ⟶ h_T` and `f : T ⟶ S`. Over an object `g : U ⟶ T`
of `C/T`, the functors `α_T(H)` and `α_S(F ⟶ h_T ⟶ h_S)` are related as follows: the elements of `F(U)`
over `g` are the elements over `g ≫ f` whose image in `h_T(U)` is `g`. -/
def fibrePresheafTransEquiv {T : C} (f : T ⟶ S) {F : Cᵒᵖ ⥤ Type v} (H : F ⟶ yoneda.obj T)
    (g : Over T) :
    (fibrePresheaf H).obj (op g) ≃
      {x : (fibrePresheaf (H ≫ yoneda.map f)).obj (op ((Over.map f).obj g)) //
        H.app _ x.1 = g.hom} where
  toFun x := ⟨⟨x.1, congrArg (· ≫ f) x.2⟩, x.2⟩
  invFun x := ⟨x.1.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

end Fibre

section Restriction

variable {X S : C}

/-- I.1.6.1: if the restriction of `h_X` to `C/S` is representable by `Y ⟶ S`, then `Y` is a product
of `X` and `S`. -/
def isLimitOfRestrictionRepresentableBy {Y : Over S}
    (r : ((Over.forget S).op ⋙ yoneda.obj X).RepresentableBy Y) :
    IsLimit (BinaryFan.mk (r.homEquiv (𝟙 Y) : Y.left ⟶ X) Y.hom) :=
  BinaryFan.IsLimit.mk _
    (fun {T} a b ↦ ((r.homEquiv (X := Over.mk b)).symm a).left)
    (fun {T} a b ↦ by
      have h := r.homEquiv_comp ((r.homEquiv (X := Over.mk b)).symm a) (𝟙 Y)
      rw [Category.comp_id, Equiv.apply_symm_apply] at h
      exact h.symm)
    (fun {T} a b ↦ Over.w ((r.homEquiv (X := Over.mk b)).symm a))
    (fun {T} a b m h₁ h₂ ↦ by
      let m' : Over.mk b ⟶ Y := Over.homMk m h₂
      have h := r.homEquiv_comp m' (𝟙 Y)
      rw [Category.comp_id] at h
      have h' : m' = (r.homEquiv (X := Over.mk b)).symm a :=
        (r.homEquiv.eq_symm_apply).mpr (h.trans h₁)
      exact congrArg CommaMorphism.left h')

/-- I.1.6.1: a product `P` of `X` and `S`, with its projection to `S`, represents the restriction of
`h_X` to `C/S`. -/
def restrictionRepresentableBy {P : C} {p : P ⟶ X} {q : P ⟶ S} (h : IsLimit (BinaryFan.mk p q)) :
    ((Over.forget S).op ⋙ yoneda.obj X).RepresentableBy (Over.mk q) where
  homEquiv {T} :=
    { toFun g := (g.left ≫ p : T.left ⟶ X)
      invFun a := Over.homMk (BinaryFan.IsLimit.lift' h a T.hom).1
        (BinaryFan.IsLimit.lift' h a T.hom).2.2
      left_inv g := by
        ext
        refine BinaryFan.IsLimit.hom_ext h ?_ ?_
        · exact (BinaryFan.IsLimit.lift' h (g.left ≫ p) T.hom).2.1
        · exact (BinaryFan.IsLimit.lift' h (g.left ≫ p) T.hom).2.2.trans (Over.w g).symm
      right_inv a := (BinaryFan.IsLimit.lift' h a T.hom).2.1 }
  homEquiv_comp f g := Category.assoc _ _ _

/-- I.1.6.1: the restriction of `h_X` to `C/S` is representable iff the product `X × S` exists. -/
theorem isRepresentable_restriction_iff :
    ((Over.forget S).op ⋙ yoneda.obj X).IsRepresentable ↔ HasBinaryProduct X S :=
  ⟨fun ⟨_, ⟨r⟩⟩ ↦ ⟨⟨⟨_, isLimitOfRestrictionRepresentableBy r⟩⟩⟩, fun _ ↦
    (restrictionRepresentableBy (prodIsProd X S)).isRepresentable⟩

/-- I.1.6: `Γ(F_S) = F(S)`. -/
def restrictionSectionsEquiv (F : Cᵒᵖ ⥤ Type w) (S : C) :
    ((Over.forget S).op ⋙ F).sections ≃ F.obj (op S) where
  toFun s := s.1 (op (Over.mk (𝟙 S)))
  invFun x := ⟨fun T ↦ F.map T.unop.hom.op x, fun {T T'} u ↦ by
    change F.map u.unop.left.op (F.map T.unop.hom.op x) = F.map T'.unop.hom.op x
    rw [← Functor.map_comp_apply, ← op_comp, Over.w]⟩
  left_inv s := Subtype.ext (funext fun T ↦
    s.2 (Quiver.Hom.op (Over.homMk T.unop.hom (by simp) : T.unop ⟶ Over.mk (𝟙 S))))
  right_inv x := Functor.map_id_apply F _ x

/-- I.1.6: `Γ(X_S) = Hom(S, X)`. -/
def restrictionYonedaSectionsEquiv (X S : C) :
    ((Over.forget S).op ⋙ yoneda.obj X).sections ≃ (S ⟶ X) :=
  restrictionSectionsEquiv (yoneda.obj X) S

end Restriction

section Hom

variable {E F F' G G' K : Cᵒᵖ ⥤ Type w}

/-- I.1.7 (i): `Hom(e, G) = G`, where `e` is the functor with one-point values. -/
def homPresheafPointEquiv (G : Cᵒᵖ ⥤ Type w) (U : Cᵒᵖ) :
    (presheafHom ((Functor.const _).obj PUnit.{w + 1}) G).obj U ≃ G.obj U where
  toFun φ := φ.app (op (Over.mk (𝟙 U.unop))) PUnit.unit
  invFun x :=
    { app T := ↾fun _ ↦ G.map T.unop.hom.op x
      naturality {T T'} h := by
        ext
        change G.map T'.unop.hom.op x = G.map h.unop.left.op (G.map T.unop.hom.op x)
        rw [← Functor.map_comp_apply, ← op_comp, Over.w] }
  left_inv φ := by
    refine NatTrans.ext (funext fun T ↦ ?_)
    ext ⟨⟩
    let g : T.unop ⟶ Over.mk (𝟙 U.unop) := Over.homMk T.unop.hom (by simp)
    exact congr($(φ.naturality g.op) PUnit.unit).symm
  right_inv x := Functor.map_id_apply G _ _

/-- I.1.7 (i): the bijections `Hom(e, G)(S) = G(S)` are functorial in `S`. -/
theorem homPresheafPointEquiv_map (G : Cᵒᵖ ⥤ Type w) {U V : Cᵒᵖ} (f : U ⟶ V)
    (φ : (presheafHom ((Functor.const _).obj PUnit.{w + 1}) G).obj U) :
    homPresheafPointEquiv G V ((presheafHom _ G).map f φ) =
      G.map f (homPresheafPointEquiv G U φ) := by
  let g : (Over.map f.unop).obj (Over.mk (𝟙 V.unop)) ⟶ Over.mk (𝟙 U.unop) :=
    Over.homMk f.unop (by simp)
  exact congr($(φ.naturality g.op) PUnit.unit)

/-- I.1.7 (iii): `Hom(F, G)` is covariant in `G` and contravariant in `F`. -/
def homPresheafMap (a : F' ⟶ F) (b : G ⟶ G') : presheafHom F G ⟶ presheafHom F' G' where
  app U := ↾fun φ ↦ Functor.whiskerLeft _ a ≫ φ ≫ Functor.whiskerLeft _ b
  naturality U V f := by
    ext φ
    rfl

/-- I.1.7 (iii): the identity. -/
theorem homPresheafMap_id : homPresheafMap (𝟙 F) (𝟙 G) = 𝟙 _ := by
  refine NatTrans.ext (funext fun U ↦ ?_)
  ext φ
  refine NatTrans.ext (funext fun T ↦ ?_)
  ext x
  rfl

/-- I.1.7 (iii): composites. -/
theorem homPresheafMap_comp {F'' G'' : Cᵒᵖ ⥤ Type w} (a : F' ⟶ F) (a' : F'' ⟶ F') (b : G ⟶ G')
    (b' : G' ⟶ G'') :
    homPresheafMap (a' ≫ a) (b ≫ b') = homPresheafMap a b ≫ homPresheafMap a' b' := by
  refine NatTrans.ext (funext fun U ↦ ?_)
  ext φ
  refine NatTrans.ext (funext fun T ↦ ?_)
  ext x
  rfl

/-- I.1.7 (ii): `Hom(F, G)` commutes with base change: over an object `T` of `C/S`, the functor
`Hom(F_S, G_S)` has the same sections as `Hom(F, G)`. -/
def homPresheafOverEquiv (F G : Cᵒᵖ ⥤ Type w) {S : C} (T : Over S) :
    (presheafHom ((Over.forget S).op ⋙ F) ((Over.forget S).op ⋙ G)).obj (op T) ≃
      (presheafHom F G).obj (op T.left) where
  toFun φ :=
    { app Z := ↾fun x ↦ φ.app (op (Over.mk (Over.homMk Z.unop.hom :
          Over.mk (Z.unop.hom ≫ T.hom) ⟶ T))) x
      naturality {Z Z'} g := by
        ext x
        let g' : Over.mk (Over.homMk Z'.unop.hom : Over.mk (Z'.unop.hom ≫ T.hom) ⟶ T) ⟶
            Over.mk (Over.homMk Z.unop.hom : Over.mk (Z.unop.hom ≫ T.hom) ⟶ T) :=
          Over.homMk (Over.homMk g.unop.left
            ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ T.hom) (Over.w g.unop)))) (by
            ext
            exact Over.w g.unop)
        exact congr($(φ.naturality g'.op) x) }
  invFun φ :=
    { app Z := ↾fun x ↦ φ.app (op (Over.mk Z.unop.hom.left)) x
      naturality {Z Z'} g := by
        ext x
        let g' : Over.mk Z'.unop.hom.left ⟶ Over.mk Z.unop.hom.left :=
          Over.homMk g.unop.left.left (by
            rw [← Over.w g.unop]
            rfl)
        exact congr($(φ.naturality g'.op) x) }
  left_inv φ := by
    refine NatTrans.ext (funext fun Z ↦ ?_)
    ext x
    let g' : Over.mk (Over.homMk Z.unop.hom.left :
        Over.mk (Z.unop.hom.left ≫ T.hom) ⟶ T) ⟶ Z.unop :=
      Over.homMk (Over.homMk (𝟙 _) (by
        have := Over.w Z.unop.hom
        simp)) (by
        ext
        exact Category.id_comp _)
    have h := congr($(φ.naturality g'.op) x)
    have hF : (((Over.forget T).op ⋙ (Over.forget S).op ⋙ F).map g'.op) x = x :=
      Functor.map_id_apply F _ x
    have hG (y) : (((Over.forget T).op ⋙ (Over.forget S).op ⋙ G).map g'.op) y = y :=
      Functor.map_id_apply G _ y
    exact (congrArg _ hF).symm.trans (h.trans (hG _))
  right_inv φ := by
    refine NatTrans.ext (funext fun Z ↦ ?_)
    ext x
    rfl

/-- I.1.7.2: composition of morphisms, as a morphism `Hom(F, G) × Hom(G, K) ⟶ Hom(F, K)`. -/
def homPresheafComp (F G K : Cᵒᵖ ⥤ Type w) :
    FunctorToTypes.prod (presheafHom F G) (presheafHom G K) ⟶ presheafHom F K where
  app U := ↾fun p ↦ (p.1 ≫ p.2 :)
  naturality U V f := by
    ext p
    rfl

end Hom

section Adjunction

variable (E F G : Cᵒᵖ ⥤ Type (max u v w))

/-- I.1.7.1 b): the bijection `Hom(E, Hom(F, G))(S) ≃ Hom(E × F, G)(S)`. -/
def homHomEquiv (U : Cᵒᵖ) :
    (presheafHom E (presheafHom F G)).obj U ≃ (presheafHom (FunctorToTypes.prod E F) G).obj U where
  toFun φ :=
    { app T := ↾fun p ↦ (φ.app T p.1).app (op (Over.mk (𝟙 T.unop.left))) p.2
      naturality {T T'} h := by
        ext ⟨e, x⟩
        have h₁ := congr($(φ.naturality h) e)
        let g : (Over.map h.unop.left).obj (Over.mk (𝟙 T'.unop.left)) ⟶
          Over.mk (𝟙 T.unop.left) := Over.homMk h.unop.left (by simp)
        have h₂ := congr($((φ.app T e).naturality g.op) x)
        change (φ.app T' (E.map h.unop.left.op e)).app (op (Over.mk (𝟙 T'.unop.left)))
          (F.map h.unop.left.op x) = G.map h.unop.left.op
            ((φ.app T e).app (op (Over.mk (𝟙 T.unop.left))) x)
        refine Eq.trans ?_ h₂
        exact congr(($h₁).app (op (Over.mk (𝟙 T'.unop.left))) (F.map h.unop.left.op x)) }
  invFun ψ :=
    { app T := ↾fun e ↦
        { app Z := ↾fun x ↦ ψ.app (op ((Over.map T.unop.hom).obj Z.unop))
            (E.map Z.unop.hom.op e, x)
          naturality {Z Z'} h := by
            ext x
            have h₁ := congr($(ψ.naturality ((Over.map T.unop.hom).map h.unop).op)
              (E.map Z.unop.hom.op e, x))
            refine Eq.trans (congrArg (fun y : E.obj (op Z'.unop.left) ↦
              ψ.app (op ((Over.map T.unop.hom).obj Z'.unop)) ((y, F.map h.unop.left.op x) :
                (FunctorToTypes.prod E F).obj (op Z'.unop.left))) ?_) h₁
            change E.map Z'.unop.hom.op e = E.map h.unop.left.op (E.map Z.unop.hom.op e)
            rw [← Functor.map_comp_apply, ← op_comp, Over.w] }
      naturality {T T'} h := by
        ext e
        refine NatTrans.ext (funext fun Z ↦ ?_)
        ext x
        let g : (Over.map T'.unop.hom).obj Z.unop ⟶
            (Over.map T.unop.hom).obj ((Over.map h.unop.left).obj Z.unop) :=
          Over.homMk (𝟙 _) (by simp)
        have h₁ := congr($(ψ.naturality g.op) (E.map (Z.unop.hom ≫ h.unop.left).op e, x))
        have hG (y) : (((Over.forget U.unop).op ⋙ G).map g.op) y = y := Functor.map_id_apply G _ y
        have hE : (((Over.forget U.unop).op ⋙ FunctorToTypes.prod E F).map g.op)
            (E.map (Z.unop.hom ≫ h.unop.left).op e, x) =
            (E.map Z.unop.hom.op (E.map h.unop.left.op e), x) := by
          refine Prod.ext ?_ (by exact Functor.map_id_apply F (op Z.unop.left) x)
          refine Eq.trans (by exact Functor.map_id_apply E (op Z.unop.left) _) ?_
          change E.map (Z.unop.hom ≫ h.unop.left).op e = E.map Z.unop.hom.op (E.map h.unop.left.op e)
          rw [← Functor.map_comp_apply, op_comp]
        exact (congrArg _ hE).symm.trans (h₁.trans (hG _)) }
  left_inv φ := by
    refine NatTrans.ext (funext fun T ↦ ?_)
    ext e
    refine NatTrans.ext (funext fun Z ↦ ?_)
    ext x
    let h : (Over.map T.unop.hom).obj Z.unop ⟶ T.unop := Over.homMk Z.unop.hom (by simp)
    have h₁ := congr($(φ.naturality h.op) e)
    change (φ.app (op ((Over.map T.unop.hom).obj Z.unop)) (E.map Z.unop.hom.op e)).app
      (op (Over.mk (𝟙 Z.unop.left))) x = (φ.app T e).app Z x
    refine Eq.trans congr(($h₁).app (op (Over.mk (𝟙 Z.unop.left))) x) ?_
    change (φ.app T e).app (op (Over.mk (𝟙 Z.unop.left ≫ Z.unop.hom))) x = _
    let g : Over.mk (𝟙 Z.unop.left ≫ Z.unop.hom) ⟶ Z.unop := Over.homMk (𝟙 _) (by simp)
    have h₂ := congr($((φ.app T e).naturality g.op) x)
    have hF : (((Over.forget T.unop.left).op ⋙ F).map g.op) x = x := Functor.map_id_apply F _ x
    have hG (y) : (((Over.forget T.unop.left).op ⋙ G).map g.op) y = y :=
      Functor.map_id_apply G _ y
    exact (congrArg _ hF).symm.trans (h₂.trans (hG _))
  right_inv ψ := by
    refine NatTrans.ext (funext fun T ↦ ?_)
    ext ⟨e, x⟩
    let g : (Over.map T.unop.hom).obj (Over.mk (𝟙 T.unop.left)) ⟶ T.unop :=
      Over.homMk (𝟙 _) (by simp)
    have h₁ := congr($(ψ.naturality g.op) (e, x))
    have hG (y) : (((Over.forget U.unop).op ⋙ G).map g.op) y = y := Functor.map_id_apply G _ y
    have hE : (((Over.forget U.unop).op ⋙ FunctorToTypes.prod E F).map g.op) (e, x) =
        (E.map (𝟙 T.unop.left).op e, x) :=
      Prod.ext rfl (by exact Functor.map_id_apply F (op T.unop.left) x)
    exact (congrArg _ hE).symm.trans (h₁.trans (hG _))

/-- I.1.7.1 b): `Hom(E, Hom(F, G)) ≅ Hom(E × F, G)`. -/
def homHomIso : presheafHom E (presheafHom F G) ≅ presheafHom (FunctorToTypes.prod E F) G :=
  NatIso.ofComponents (fun U ↦ (homHomEquiv.{w} E F G U).toIso) (fun {U V} f ↦ by
    ext φ
    rfl)

/-- The exchange of the factors of a product of presheaves. -/
def prodSwapIso : FunctorToTypes.prod E F ≅ FunctorToTypes.prod F E :=
  NatIso.ofComponents (fun U ↦ (Equiv.prodComm (E.obj U) (F.obj U)).toIso) (fun {U V} f ↦
    ConcreteCategory.hom_ext _ _ fun _ ↦ rfl)

/-- I.1.7.2: `Hom(E, Hom(F, G)) ≅ Hom(F, Hom(E, G))`. -/
def homHomSwapIso : presheafHom E (presheafHom F G) ≅ presheafHom F (presheafHom E G) :=
  homHomIso.{w} E F G ≪≫
    { hom := homPresheafMap (prodSwapIso.{w} E F).inv (𝟙 G)
      inv := homPresheafMap (prodSwapIso.{w} E F).hom (𝟙 G)
      hom_inv_id := by
        rw [← homPresheafMap_comp, Iso.hom_inv_id, Category.comp_id, homPresheafMap_id]
      inv_hom_id := by
        rw [← homPresheafMap_comp, Iso.inv_hom_id, Category.comp_id, homPresheafMap_id] } ≪≫
    (homHomIso.{w} F E G).symm

end Adjunction

end SGA.SGA3.ExposeI
