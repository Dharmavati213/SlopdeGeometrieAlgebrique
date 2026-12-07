/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.CategoryTheory.Limits.Types.Pullbacks
import Mathlib.CategoryTheory.SingleObj
import SGA.SGA4.ExposeI.SlicesOfPresheaves

/-!
# SGA 4, Exposé I, 5.13 and 5.14: `u_!` on presheaves over a presheaf

Let `u : C → C'` be a functor between small categories.

* 5.13: for a presheaf `H` on `C`, the functor `u/H : C/H → C'/u_!H` (`sliceMap`). On presheaves
  over `H`, the functor `u_!` is `(u/H)_!` (`lanOverIso`, which is the diagram 5.13.3).
* 5.14: suppose that `u` is faithful, and that `C/X → C'/uX` is fully faithful for every object `X`
  of `C` (SGA's condition PPF). Then `u/H` is fully faithful for every `H`
  (`fullyFaithful_sliceMap`), `u_!` is faithful, and the squares of the arrows `H → u^* u_! H` are
  cartesian (`isPullback_lanUnit`).

SGA does not ask that `u` is faithful, and says that this follows from PPF. This is not true:
take for `C` a group `G ≠ 1`, seen as a category with one object, and for `C'` a point. Then 5.14 is
false. See `exists_ppf_not_faithful`.
-/

universe w v u

open CategoryTheory Limits Opposite

namespace SGA.SGA4.ExposeI

variable {C : Type w} [SmallCategory C] {C' : Type w} [SmallCategory C'] (f : C ⥤ C')

section Slices

variable (H : Cᵒᵖ ⥤ Type w)

/-- I.5.13: the functor `u/H` from the objects over `H` to the objects over `u_! H`. -/
noncomputable def sliceMap :CostructuredArrow yoneda H ⥤ CostructuredArrow yoneda (f.op.lan.obj H) where
  obj s := CostructuredArrow.mk
    (yonedaEquiv.symm ((f.op.lanUnit.app H).app (op s.left) (yonedaEquiv s.hom)))
  map {s t} g := CostructuredArrow.homMk (f.map g.left) (by
    refine (yonedaEquiv_symm_naturality_left _ _ _).trans (congrArg yonedaEquiv.symm ?_)
    have h := ConcreteCategory.congr_hom ((f.op.lanUnit.app H).naturality g.left.op)
      (yonedaEquiv t.hom)
    refine h.symm.trans (congrArg ((f.op.lanUnit.app H).app (op s.left)) ?_)
    exact (yonedaEquiv_naturality _ _).trans (congrArg yonedaEquiv (CostructuredArrow.w g)))

theorem yonedaEquiv_sliceMap (s : CostructuredArrow yoneda H) :
    yonedaEquiv ((sliceMap f H).obj s).hom =
      (f.op.lanUnit.app H).app (op s.left) (yonedaEquiv s.hom) :=
  Equiv.apply_symm_apply yonedaEquiv _

/-- I.5.13.1: the functor `u/H` agrees with `u`. -/
theorem sliceMap_comp_proj : sliceMap f H ⋙ CostructuredArrow.proj yoneda (f.op.lan.obj H) =
    CostructuredArrow.proj yoneda H ⋙ f := rfl

/-- In a cartesian square of presheaves, the sections of the upper left corner over a section `s` of
the lower left one are the sections of the upper right corner over the image of `s`. -/
theorem bijective_of_isPullback {P Z A B : Cᵒᵖ ⥤ Type w} {a : P ⟶ Z} {b : P ⟶ A} {p : Z ⟶ B}
    {q : A ⟶ B} (h : IsPullback a b p q) {X : C} (s : yoneda.obj X ⟶ A) :
    Function.Bijective fun x : OverPresheafAux.OverArrows b s =>
      (⟨a.app _ x.val, ⟨by
        have h' := congrArg (fun c : P ⟶ B => c.app (op X) x.val) h.w
        refine h'.trans ((congrArg (q.app (op X)) x.app_val).trans ?_)
        exact (yonedaEquiv_comp s q).symm⟩⟩ : OverPresheafAux.OverArrows p (s ≫ q)) := by
  have h' := h.app (op X)
  constructor
  · rintro x y hxy
    refine OverPresheafAux.OverArrows.ext (Types.ext_of_isPullback h' ?_ ?_)
    · exact congrArg Subtype.val hxy
    · exact x.app_val.trans y.app_val.symm
  · intro z
    obtain ⟨x, hx₁, hx₂⟩ := Types.exists_of_isPullback h' z.val (yonedaEquiv s)
      ((OverPresheafAux.OverArrows.app_val z).trans (yonedaEquiv_comp s q))
    exact ⟨⟨x, ⟨hx₂⟩⟩, OverPresheafAux.OverArrows.ext hx₁⟩

/-- The right adjoints of the two sides of 5.13.3 agree: the arrow. -/
noncomputable def overRestrictionHom :
    Over.post (X := f.op.lan.obj H) ((Functor.whiskeringLeft Cᵒᵖ C'ᵒᵖ (Type w)).obj f.op) ⋙
        Over.pullback ((f.op.lanAdjunction (Type w)).unit.app H) ⋙
          (overEquivPresheafCostructuredArrow H).functor ⟶
      (overEquivPresheafCostructuredArrow (f.op.lan.obj H)).functor ⋙
        (Functor.whiskeringLeft _ _ (Type w)).obj (sliceMap f H).op where
  app Z :=
    { app := fun s => ↾fun x : OverPresheafAux.OverArrows
          (pullback.snd (Functor.whiskerLeft f.op Z.hom) (f.op.lanUnit.app H)) s.unop.hom =>
        (⟨(pullback.fst (Functor.whiskerLeft f.op Z.hom) (f.op.lanUnit.app H)).app _ x.val, ⟨by
          have h' := congrArg (fun c : pullback (Functor.whiskerLeft f.op Z.hom)
            (f.op.lanUnit.app H) ⟶ f.op ⋙ f.op.lan.obj H => c.app (op s.unop.left) x.val)
            (pullback.condition (f := Functor.whiskerLeft f.op Z.hom) (g := f.op.lanUnit.app H))
          refine h'.trans ((congrArg ((f.op.lanUnit.app H).app (op s.unop.left))
            x.app_val).trans ?_)
          exact (yonedaEquiv_sliceMap f H s.unop).symm⟩⟩ : OverPresheafAux.OverArrows Z.hom
            ((sliceMap f H).obj s.unop).hom)
      naturality := fun s t g => by
        ext x
        exact OverPresheafAux.OverArrows.ext (congrArg (fun a => a x.val)
          ((pullback.fst (Functor.whiskerLeft f.op Z.hom) (f.op.lanUnit.app H)).naturality
            g.unop.left.op)) }
  naturality Z Z' a := by
    ext s x
    refine OverPresheafAux.OverArrows.ext ?_
    have h : ((Over.pullback (f.op.lanUnit.app H)).map ((Over.post
          ((Functor.whiskeringLeft Cᵒᵖ C'ᵒᵖ (Type w)).obj f.op)).map a)).left ≫
        pullback.fst (Functor.whiskerLeft f.op Z'.hom) (f.op.lanUnit.app H) =
        pullback.fst (Functor.whiskerLeft f.op Z.hom) (f.op.lanUnit.app H) ≫
          Functor.whiskerLeft f.op a.left := by
      refine (congrArg (· ≫ pullback.fst (Functor.whiskerLeft f.op Z'.hom) (f.op.lanUnit.app H))
        (Over.pullback_map_left _ _)).trans ?_
      exact pullback.lift_fst _ _ _
    exact congrArg (fun b => b x.val) (congrArg (fun b => b.app (op s.unop.left)) h)

theorem isIso_overRestrictionHom : IsIso (overRestrictionHom f H) := by
  have (Z : Over (f.op.lan.obj H)) (s : (CostructuredArrow yoneda H)ᵒᵖ) :
      IsIso (((overRestrictionHom f H).app Z).app s) := by
    rw [isIso_iff_bijective]
    have h := bijective_of_isPullback (IsPullback.of_hasPullback
      (Functor.whiskerLeft f.op Z.hom) (f.op.lanUnit.app H)) s.unop.hom
    constructor
    · intro x y hxy
      have hxy' : OverPresheafAux.OverArrows.val (((overRestrictionHom f H).app Z).app s x) =
          OverPresheafAux.OverArrows.val (((overRestrictionHom f H).app Z).app s y) :=
        congrArg OverPresheafAux.OverArrows.val hxy
      exact h.1 (OverPresheafAux.OverArrows.ext hxy')
    · intro (z : OverPresheafAux.OverArrows Z.hom ((sliceMap f H).obj s.unop).hom)
      obtain ⟨x, hx⟩ := h.2 ⟨z.val, ⟨z.app_val.trans
          ((yonedaEquiv_sliceMap f H s.unop).trans (yonedaEquiv_comp _ _).symm)⟩⟩
      have hx' := congrArg OverPresheafAux.OverArrows.val hx
      exact ⟨x, OverPresheafAux.OverArrows.ext hx'⟩
  have (Z : Over (f.op.lan.obj H)) : IsIso ((overRestrictionHom f H).app Z) :=
    NatIso.isIso_of_isIso_app _
  exact NatIso.isIso_of_isIso_app _

/-- I.5.13.3: on presheaves over `H`, the functor `u_!` is `(u/H)_!`. -/
noncomputable def lanOverIso :
    (overEquivPresheafCostructuredArrow H).inverse ⋙ Over.post (X := H) f.op.lan ≅
      (sliceMap f H).op.lan ⋙ (overEquivPresheafCostructuredArrow (f.op.lan.obj H)).inverse :=
  have := isIso_overRestrictionHom f H
  (((overEquivPresheafCostructuredArrow H).symm.toAdjunction.comp
      (Over.postAdjunctionLeft (f.op.lanAdjunction (Type w)))).ofNatIsoRight
        (Functor.associator _ _ _ ≪≫ asIso (overRestrictionHom f H))).leftAdjointUniq
    (((sliceMap f H).op.lanAdjunction (Type w)).comp
      (overEquivPresheafCostructuredArrow (f.op.lan.obj H)).symm.toAdjunction)

/-- I.5.13: the functor `(u/H)_!` sends the final presheaf to the final presheaf. -/
theorem nonempty_isTerminal_lan_sliceMap {T : (CostructuredArrow yoneda H)ᵒᵖ ⥤ Type w}
    (hT : IsTerminal T) : Nonempty (IsTerminal ((sliceMap f H).op.lan.obj T)) := by
  let e := overEquivPresheafCostructuredArrow H
  let e' := overEquivPresheafCostructuredArrow (f.op.lan.obj H)
  have h₁ : IsTerminal (e.inverse.obj T) := hT.isTerminalObj e.inverse T
  let i : e.inverse.obj T ≅ Over.mk (𝟙 H) := h₁.uniqueUpToIso Over.mkIdTerminal
  let j : (Over.post (X := H) f.op.lan).obj (Over.mk (𝟙 H)) ≅ Over.mk (𝟙 (f.op.lan.obj H)) :=
    Over.isoMk (Iso.refl _) (by
      refine (Category.id_comp _).trans ?_
      exact (f.op.lan.map_id H).symm)
  let k : e'.inverse.obj ((sliceMap f H).op.lan.obj T) ≅ Over.mk (𝟙 (f.op.lan.obj H)) :=
    ((lanOverIso f H).app T).symm ≪≫ (Over.post (X := H) f.op.lan).mapIso i ≪≫ j
  have h₂ : IsTerminal (e'.inverse.obj ((sliceMap f H).op.lan.obj T)) :=
    Over.mkIdTerminal.ofIso k.symm
  exact ⟨(h₂.isTerminalObj e'.functor _).ofIso (e'.counitIso.app _)⟩

end Slices

section Faithful

/-- SGA's condition (PPF) of I.5.14: for every object `X` of `C`, the functor `C/X → C'/uX` is fully
faithful. -/
def FullyFaithfulOnSlices : Prop :=
  ∀ X : C, (Over.post (X := X) f).Full ∧ (Over.post (X := X) f).Faithful

variable {f}

theorem FullyFaithfulOnSlices.exists_map_eq (h : FullyFaithfulOnSlices f) {W X Z : C}
    (a : X ⟶ Z) (q : W ⟶ Z) (m : f.obj W ⟶ f.obj X) (hm : m ≫ f.map a = f.map q) :
    ∃ p : W ⟶ X, f.map p = m := by
  have := (h Z).1
  let b : (Over.post (X := Z) f).obj (Over.mk q) ⟶ (Over.post (X := Z) f).obj (Over.mk a) :=
    Over.homMk m hm
  obtain ⟨p, hp⟩ := (Over.post (X := Z) f).map_surjective b
  exact ⟨p.left, congrArg (fun c => c.left) hp⟩

variable (f)

/-- Every section of `u_! F` on `Y` comes from an arrow `m : Y → uX` and a section of `F` on `X`. -/
theorem exists_lan_section (F : Cᵒᵖ ⥤ Type w) {Y : C'} (t : (f.op.lan.obj F).obj (op Y)) :
    ∃ (X : C) (m : Y ⟶ f.obj X) (x : F.obj (op X)),
      (f.op.lan.obj F).map m.op ((f.op.lanUnit.app F).app (op X) x) = t := by
  obtain ⟨g, x, hx⟩ := Types.jointly_surjective_of_isColimit
    (Functor.isPointwiseLeftKanExtensionLeftKanExtensionUnit f.op F (op Y)) t
  exact ⟨g.left.unop, g.hom.unop, x, hx⟩

theorem lan_map_lanUnit (F : Cᵒᵖ ⥤ Type w) {X Z : C} (a : X ⟶ Z) (z : F.obj (op Z)) :
    (f.op.lan.obj F).map (f.map a).op ((f.op.lanUnit.app F).app (op Z) z) =
      (f.op.lanUnit.app F).app (op X) (F.map a.op z) :=
  (ConcreteCategory.congr_hom ((f.op.lanUnit.app F).naturality a.op) z).symm

variable {f}

open Classical in
/-- If `u` is faithful and satisfies PPF, then there is a map from the sections of `u_! F` on `uW`
to the sections of `F` on `W`, with one more value `none`. It is `none` on the sections which do not
come from `F(W)`. -/
theorem exists_lan_retraction [f.Faithful] (h : FullyFaithfulOnSlices f) (F : Cᵒᵖ ⥤ Type w)
    (W : C) : ∃ r : (f.op.lan.obj F).obj (op (f.obj W)) → Option (F.obj (op W)),
      ∀ (X : C) (m : f.obj W ⟶ f.obj X) (x : F.obj (op X)),
        r ((f.op.lan.obj F).map m.op ((f.op.lanUnit.app F).app (op X) x)) =
          if hm : ∃ p : W ⟶ X, f.map p = m then some (F.map hm.choose.op x) else none := by
  let c : Cocone (CostructuredArrow.proj f.op (op (f.obj W)) ⋙ F) :=
    { pt := Option (F.obj (op W))
      ι :=
        { app := fun g => ↾fun x : F.obj g.left =>
            if hm : ∃ p : W ⟶ g.left.unop, f.map p = g.hom.unop then
              some (F.map hm.choose.op x) else none
          naturality := fun g g' a => by
            ext (x : F.obj g.left)
            have hw : g'.hom.unop ≫ f.map a.left.unop = g.hom.unop :=
              congrArg Quiver.Hom.unop (CostructuredArrow.w a)
            change (if hm : ∃ p : W ⟶ g'.left.unop, f.map p = g'.hom.unop then
                some (F.map hm.choose.op (F.map a.left x)) else none) =
              if hm : ∃ p : W ⟶ g.left.unop, f.map p = g.hom.unop then
                some (F.map hm.choose.op x) else none
            by_cases h₁ : ∃ p : W ⟶ g'.left.unop, f.map p = g'.hom.unop
            · have h₂ : ∃ p : W ⟶ g.left.unop, f.map p = g.hom.unop :=
                ⟨h₁.choose ≫ a.left.unop, by rw [f.map_comp, h₁.choose_spec, hw]⟩
              rw [dite_eq_left h₁, dite_eq_left h₂]
              have e : h₂.choose = h₁.choose ≫ a.left.unop := f.map_injective (by
                rw [h₂.choose_spec, f.map_comp, h₁.choose_spec, hw])
              rw [e, op_comp, F.map_comp]
              rfl
            · have h₂ : ¬ ∃ p : W ⟶ g.left.unop, f.map p = g.hom.unop := by
                rintro ⟨q, hq⟩
                exact h₁ (h.exists_map_eq a.left.unop q _ (hw.trans hq.symm))
              rw [dite_eq_right h₁, dite_eq_right h₂] } }
  let hc := Functor.isPointwiseLeftKanExtensionLeftKanExtensionUnit f.op F (op (f.obj W))
  refine ⟨hc.desc c, fun X m x => ?_⟩
  exact ConcreteCategory.congr_hom (hc.fac c (CostructuredArrow.mk (Y := op X) m.op)) x

theorem lanUnit_app_injective [f.Faithful] (h : FullyFaithfulOnSlices f) (F : Cᵒᵖ ⥤ Type w)
    (W : C) : Function.Injective ((f.op.lanUnit.app F).app (op W)) := by
  obtain ⟨r, hr⟩ := exists_lan_retraction h F W
  have key (x : F.obj (op W)) : r ((f.op.lanUnit.app F).app (op W) x) = some x := by
    have hm : ∃ p : W ⟶ W, f.map p = 𝟙 _ := ⟨𝟙 W, f.map_id W⟩
    have h' := hr W (𝟙 _) x
    rw [dite_eq_left hm] at h'
    have e : hm.choose = 𝟙 W := f.map_injective (hm.choose_spec.trans (f.map_id W).symm)
    rw [e] at h'
    simpa using h'
  intro x y hxy
  exact Option.some_injective _ ((key x).symm.trans ((congrArg r hxy).trans (key y)))

/-- If a section of `u_! F` on `uW` is the image of a section of `F` on `X` by an arrow `m`, and if
its image in `u_! K` comes from `K(W)`, then `m` comes from an arrow `W → X`. -/
theorem exists_map_eq_of_lanUnit [f.Faithful] (h : FullyFaithfulOnSlices f) (K : Cᵒᵖ ⥤ Type w)
    {W X : C} (m : f.obj W ⟶ f.obj X) (x : K.obj (op X)) (k : K.obj (op W))
    (hk : (f.op.lan.obj K).map m.op ((f.op.lanUnit.app K).app (op X) x) =
      (f.op.lanUnit.app K).app (op W) k) : ∃ p : W ⟶ X, f.map p = m ∧ K.map p.op x = k := by
  obtain ⟨r, hr⟩ := exists_lan_retraction h K W
  have h₁ := hr X m x
  have hm' : ∃ p : W ⟶ W, f.map p = 𝟙 _ := ⟨𝟙 W, f.map_id W⟩
  have h₂ := hr W (𝟙 _) k
  rw [dite_eq_left hm', op_id, (f.op.lan.obj K).map_id] at h₂
  have h₃ := (congrArg r hk).symm.trans h₁
  by_cases hm : ∃ p : W ⟶ X, f.map p = m
  · refine ⟨hm.choose, hm.choose_spec, lanUnit_app_injective h K W ?_⟩
    rw [← hk, ← lan_map_lanUnit, hm.choose_spec]
  · rw [dite_eq_right hm] at h₃
    exact absurd (h₂.symm.trans h₃) (Option.some_ne_none _)

/-- I.5.14 (1), for every presheaf `H` in place of the final one: if `u` is faithful and satisfies
PPF, then the functor `u/H` is fully faithful. SGA does not say "`u` is faithful", see
`exists_ppf_not_faithful`. -/
theorem fullyFaithful_sliceMap [f.Faithful] (h : FullyFaithfulOnSlices f) (H : Cᵒᵖ ⥤ Type w) :
    (sliceMap f H).Full ∧ (sliceMap f H).Faithful := by
  refine ⟨⟨fun {s t} g => ?_⟩, ⟨fun {s t a b} hab => ?_⟩⟩
  · have hg := congrArg yonedaEquiv (CostructuredArrow.w g)
    have hg' : (f.op.lan.obj H).map g.left.op
        ((f.op.lanUnit.app H).app (op t.left) (yonedaEquiv t.hom)) =
        (f.op.lanUnit.app H).app (op s.left) (yonedaEquiv s.hom) := by
      refine Eq.trans ?_ (hg.trans (yonedaEquiv_sliceMap f H s))
      refine Eq.trans ?_ (yonedaEquiv_naturality _ _)
      exact congrArg ((f.op.lan.obj H).map g.left.op) (yonedaEquiv_sliceMap f H t).symm
    obtain ⟨p, hp, hp'⟩ := exists_map_eq_of_lanUnit h H g.left _ _ hg'
    refine ⟨CostructuredArrow.homMk p ?_, CostructuredArrow.hom_ext _ _ hp⟩
    refine yonedaEquiv.injective ((yonedaEquiv_naturality _ _).symm.trans hp')
  · exact CostructuredArrow.hom_ext _ _ (f.map_injective (congrArg (fun c => c.left) hab))

/-- I.5.14 (2): the functor `u_!` is the composite of the fully faithful functor `(u/H)_!`, an
equivalence, and the functor which forgets the arrow to `u_! H`. Here are the first of these facts;
the composite is `lanOverIso`, and it is `u_!` on the presheaves over `H`. (SGA: `H` is the final
presheaf.) -/
theorem nonempty_fullyFaithful_lan_sliceMap [f.Faithful] (h : FullyFaithfulOnSlices f)
    (H : Cᵒᵖ ⥤ Type w) : Nonempty ((sliceMap f H).op.lan :
      ((CostructuredArrow yoneda H)ᵒᵖ ⥤ Type w) ⥤ _).FullyFaithful := by
  obtain ⟨_, _⟩ := fullyFaithful_sliceMap h H
  exact (isIso_lanAdjunction_unit_of_fullyFaithful (sliceMap f H) (Type w)).2

/-- I.5.14 (2): `u_!` is fully faithful on presheaves over `H`, with the arrow to `u_! H` kept. -/
theorem nonempty_fullyFaithful_post_lan [f.Faithful] (h : FullyFaithfulOnSlices f)
    (H : Cᵒᵖ ⥤ Type w) : Nonempty (Over.post (X := H) f.op.lan :
      Over H ⥤ Over (f.op.lan.obj H)).FullyFaithful := by
  obtain ⟨h₁⟩ := nonempty_fullyFaithful_lan_sliceMap h H
  let e := overEquivPresheafCostructuredArrow H
  let h₂ := h₁.comp
    (overEquivPresheafCostructuredArrow (f.op.lan.obj H)).fullyFaithfulInverse
  let h₃ : (e.inverse ⋙ Over.post (X := H) f.op.lan).FullyFaithful := h₂.ofIso (lanOverIso f H).symm
  let i : e.functor ⋙ e.inverse ⋙ Over.post (X := H) f.op.lan ≅ Over.post (X := H) f.op.lan :=
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight e.unitIso.symm _ ≪≫
      Functor.leftUnitor _
  exact ⟨(e.fullyFaithfulFunctor.comp h₃).ofIso i⟩

/-- I.5.14 (3): the arrows `H → u^* u_! H` are monomorphisms. -/
theorem mono_lanUnit_app [f.Faithful] (h : FullyFaithfulOnSlices f) (H : Cᵒᵖ ⥤ Type w) :
    Mono ((f.op.lanAdjunction (Type w)).unit.app H) := by
  have (W : Cᵒᵖ) : Mono (((f.op.lanAdjunction (Type w)).unit.app H).app W) := by
    rw [mono_iff_injective]
    exact lanUnit_app_injective h H W.unop
  exact NatTrans.mono_of_mono_app _

/-- I.5.14 (3): the functor `u_!` is faithful. -/
theorem faithful_lan [f.Faithful] (h : FullyFaithfulOnSlices f) :
    (f.op.lan : (Cᵒᵖ ⥤ Type w) ⥤ (C'ᵒᵖ ⥤ Type w)).Faithful :=
  have := mono_lanUnit_app h
  (f.op.lanAdjunction (Type w)).faithful_L_of_mono_unit_app

/-- I.5.14 (3): for an arrow of presheaves `a : H → K`, the square of the arrows `H → u^* u_! H` and
`K → u^* u_! K` is cartesian. -/
theorem isPullback_lanUnit [f.Faithful] (h : FullyFaithfulOnSlices f) {H K : Cᵒᵖ ⥤ Type w}
    (a : H ⟶ K) : IsPullback ((f.op.lanAdjunction (Type w)).unit.app H) a
      (((Functor.whiskeringLeft Cᵒᵖ C'ᵒᵖ (Type w)).obj f.op).map (f.op.lan.map a))
      ((f.op.lanAdjunction (Type w)).unit.app K) := by
  refine IsPullback.of_forall_isPullback_app fun W => ?_
  rw [Types.isPullback_iff]
  refine ⟨?_, fun x y hxy => lanUnit_app_injective h H W.unop hxy.1, fun t k htk => ?_⟩
  · exact (congrArg (fun b => b.app W) ((f.op.lanAdjunction (Type w)).unit.naturality a)).symm
  · obtain ⟨X, m, x, rfl⟩ := exists_lan_section f H (Y := f.obj W.unop) t
    have hn (X : C) (x : H.obj (op X)) : (f.op.lan.map a).app (op (f.obj X))
        ((f.op.lanUnit.app H).app (op X) x) = (f.op.lanUnit.app K).app (op X) (a.app (op X) x) :=
      (congrArg (fun b : H ⟶ f.op ⋙ f.op.lan.obj K => b.app (op X) x)
        ((f.op.lanAdjunction (Type w)).unit.naturality a)).symm
    have hk : (f.op.lan.obj K).map m.op ((f.op.lanUnit.app K).app (op X) (a.app (op X) x)) =
        (f.op.lanUnit.app K).app W k := by
      rw [← hn]
      refine Eq.trans ?_ htk
      exact (ConcreteCategory.congr_hom ((f.op.lan.map a).naturality m.op) _).symm
    obtain ⟨p, rfl, hp⟩ := exists_map_eq_of_lanUnit h K m (a.app (op X) x) k hk
    refine ⟨H.map p.op x, (lan_map_lanUnit f H p x).symm, ?_⟩
    rw [← hp]
    exact ConcreteCategory.congr_hom (a.naturality p.op) x

end Faithful

section Counterexample

/-- The functor from a group (as a category with one object) to a point satisfies PPF. -/
theorem fullyFaithfulOnSlices_singleObj (G : Type) [Group G] :
    FullyFaithfulOnSlices ((Functor.const (SingleObj G)).obj (Discrete.mk PUnit.unit)) := by
  refine fun X => ⟨⟨fun {a b} g => ?_⟩, ⟨fun {a b} g g' _ => ?_⟩⟩
  · refine ⟨Over.homMk (a.hom ≫ inv b.hom) (by simp), Over.OverMorphism.ext ?_⟩
    exact Subsingleton.elim _ _
  · refine Over.OverMorphism.ext ?_
    rw [← cancel_mono b.hom, Over.w, Over.w]

/-- If `u_!` is faithful on presheaves of sets, then so is `u`. -/
theorem faithful_of_faithful_lan
    (h : (f.op.lan : (Cᵒᵖ ⥤ Type w) ⥤ (C'ᵒᵖ ⥤ Type w)).Faithful) : f.Faithful := by
  have : (f ⋙ (yoneda : C' ⥤ C'ᵒᵖ ⥤ Type w)).Faithful :=
    Functor.Faithful.of_iso (yonedaCompLanIso f)
  exact Functor.Faithful.of_comp f yoneda

/-- I.5.14 is false as printed: there is a functor `u` between small categories, which satisfies
PPF, such that neither `u` nor `u_!` is faithful. (Also `u/f` is not faithful then, since `u` is
`u/f` followed by another functor.) In the example, `u` is the functor from the group with two
elements to a point. -/
theorem exists_ppf_not_faithful : ∃ (C C' : Type) (_ : SmallCategory C) (_ : SmallCategory C')
    (u : C ⥤ C'), FullyFaithfulOnSlices u ∧ ¬ u.Faithful ∧
      ¬ (u.op.lan : (Cᵒᵖ ⥤ Type) ⥤ (C'ᵒᵖ ⥤ Type)).Faithful := by
  let u : SingleObj (ℤˣ) ⥤ Discrete PUnit.{1} :=
    (Functor.const (SingleObj (ℤˣ))).obj (Discrete.mk PUnit.unit)
  have hu : ¬ u.Faithful := fun h => by
    have h' : (1 : ℤˣ) = -1 :=
      u.map_injective (X := SingleObj.star (ℤˣ)) (Y := SingleObj.star (ℤˣ)) rfl
    exact absurd h' (by decide)
  exact ⟨SingleObj (ℤˣ), Discrete PUnit.{1}, inferInstance, inferInstance, u,
    fullyFaithfulOnSlices_singleObj (ℤˣ), hu, fun h => hu (faithful_of_faithful_lan u h)⟩

end Counterexample

end SGA.SGA4.ExposeI
