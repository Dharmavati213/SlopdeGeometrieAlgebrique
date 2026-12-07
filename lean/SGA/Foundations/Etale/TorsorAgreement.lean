/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Etale.TorsorHomSheafQuotient

/-!
# Where two sections of a quotient `Q/F` agree

Let `φ : F ⟶ G` be an injective map of sheaves of groups, `Q` a torsor under `G`, `A = Q/F`, and `x`, `y` two global sections of
`A`. They define two torsors `P`, `P'` under `F`, both contained in `Q`.

* `agreementSheaf`: the sheaf `D` that has exactly one section over `U` if `x = y` over `U`, and none otherwise.
* `Torsor.exists_isLimit_fork_agreementSheaf`: `D` is the equalizer of two maps `Hom(P, P') ⇉ Hom(Q, Q)`. Indeed `x = y` means
  that some map `P ⟶ P'` induces the identity of `Q`.
* `exists_globalSection`: a map from a locally nonempty presheaf to a sheaf, whose values do not depend on the section, defines a
  global section.

## References

* [J. Giraud, *Cohomologie non abélienne*, III 3.2][giraud1971]
-/

universe w v u

open CategoryTheory Opposite Limits

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

/-- A map from a locally nonempty presheaf to a sheaf, whose values do not depend on the section, defines a global section. -/
theorem exists_globalSection {E A : Cᵒᵖ ⥤ Type w} (hA : Presieve.IsSheaf J A)
    (hE : ∀ U : C, ∃ S ∈ J U, ∀ ⦃V : C⦄ (f : V ⟶ U), S f → Nonempty (E.obj (op V))) (τ : E ⟶ A)
    (h : ∀ (U : C) (e e' : E.obj (op U)), τ.app _ e = τ.app _ e') :
    ∃ s : ∀ U, A.obj U, (∀ ⦃U V : Cᵒᵖ⦄ (f : U ⟶ V), A.map f (s U) = s V) ∧
      ∀ (U : Cᵒᵖ) (e : E.obj U), τ.app U e = s U := by
  let B : Cᵒᵖ ⥤ Type w := (Functor.const _).obj PUnit
  let κ : E ⟶ B := { app := fun U ↦ ↾fun _ ↦ PUnit.unit, naturality := fun _ _ _ ↦ rfl }
  obtain ⟨δ, hδ⟩ := exists_desc_of_locally_surjective hA κ (fun U b ↦ by
    obtain ⟨S, hS, hSe⟩ := hE U
    exact ⟨S, hS, fun V f hf ↦ ⟨(hSe f hf).some, rfl⟩⟩) τ fun U e e' _ ↦ h U e e'
  refine ⟨fun U ↦ δ.app U PUnit.unit, fun U V f ↦ ?_, fun U e ↦ (hδ U.unop e).symm⟩
  exact (NatTrans.naturality_apply δ f PUnit.unit).symm

section Agreement

variable {A : Sheaf J (Type w)} (x y : ∀ U, A.obj.obj U)
  (hx : ∀ ⦃U V : Cᵒᵖ⦄ (f : U ⟶ V), A.obj.map f (x U) = x V) (hy : ∀ ⦃U V : Cᵒᵖ⦄ (f : U ⟶ V), A.obj.map f (y U) = y V)

/-- The sheaf that has exactly one section over `U` if `x = y` over `U`, and none otherwise. -/
def agreementSheaf : Sheaf J (Type w) where
  obj :=
    { obj U := ULift.{w} (PLift (x U = y U))
      map {U V} f := ↾fun d : ULift.{w} (PLift (x U = y U)) ↦
        (⟨⟨by rw [← hx f, ← hy f, d.down.down]⟩⟩ : ULift.{w} (PLift (x V = y V)))
      map_id U := rfl
      map_comp f g := rfl }
  property := by
    rw [isSheaf_iff_isSheaf_of_type]
    intro U R hR a _
    have h : x (op U) = y (op U) :=
      ((isSheaf_iff_isSheaf_of_type _ _).1 A.property R hR).isSeparatedFor.ext fun V f hf ↦ by
        rw [hx, hy]
        exact (a f hf).down.down
    exact ⟨⟨⟨h⟩⟩, fun V f hf ↦ rfl, fun t ht ↦ rfl⟩

instance subsingleton_agreementSheaf (U : Cᵒᵖ) : Subsingleton ((agreementSheaf x y hx hy).obj.obj U) :=
  inferInstanceAs (Subsingleton (ULift.{w} (PLift (x U = y U))))

lemma nonempty_agreementSheaf_iff (U : Cᵒᵖ) : Nonempty ((agreementSheaf x y hx hy).obj.obj U) ↔ x U = y U :=
  ⟨fun ⟨d⟩ ↦ d.down.down, fun h ↦ ⟨⟨⟨h⟩⟩⟩⟩

end Agreement

namespace Torsor

variable {F G : Cᵒᵖ ⥤ GrpCat.{w}} {φ : F ⟶ G} (hφ : ∀ U, Function.Injective (φ.app U)) {Q : Torsor J G}
  {A : Sheaf J (Type w)} {π : Q.obj ⟶ A.obj} (hA : IsQuotient φ Q A π) (x y : ∀ U, A.obj.obj U)
  (hx : ∀ ⦃U V : Cᵒᵖ⦄ (f : U ⟶ V), A.obj.map f (x U) = x V) (hy : ∀ ⦃U V : Cᵒᵖ⦄ (f : U ⟶ V), A.obj.map f (y U) = y V)

/-- Where `x = y`, the torsors defined by `x` and `y` are equal. -/
def fiberOverHom (U : C) (h : x (op U) = y (op U)) :
    (hA.fiberTorsor hφ x hx).over U ⟶ (hA.fiberTorsor hφ y hy).over U where
  hom :=
    { app Y := ↾fun p : {q : Q.obj.obj (op Y.unop.left) // π.app _ q = x _} ↦
        (⟨p.1, p.2.trans (by rw [← hx Y.unop.hom.op, ← hy Y.unop.hom.op, h])⟩ :
          {q : Q.obj.obj (op Y.unop.left) // π.app _ q = y _})
      naturality _ _ _ := rfl }
  map_smul _ _ _ := rfl

variable [∀ T : C, Small.{w} ((hA.fiberTorsor hφ x hx).over T ⟶ (hA.fiberTorsor hφ y hy).over T)]
  [∀ T : C, Small.{w} (Q.over T ⟶ Q.over T)]

/-- The sheaf where `x = y` is the equalizer of two maps `Hom(P, P') ⇉ Hom(Q, Q)`, where `P` and `P'` are the torsors under `F`
defined by `x` and `y`: the map that extends `P ⟶ P'` to `Q`, and the constant map with value the identity. -/
theorem exists_isLimit_fork_agreementSheaf :
    ∃ (i : agreementSheaf x y hx hy ⟶ homSheaf (hA.fiberTorsor hφ x hx) (hA.fiberTorsor hφ y hy))
      (a b : homSheaf (hA.fiberTorsor hφ x hx) (hA.fiberTorsor hφ y hy) ⟶ homSheaf Q Q) (w : i ≫ a = i ≫ b),
      Nonempty (IsLimit (Fork.ofι i w)) := by
  let P := hA.fiberTorsor hφ x hx
  let P' := hA.fiberTorsor hφ y hy
  let ι : HomOver φ P Q := hA.fiberTorsorHomOver hφ x hx
  let ι' : HomOver φ P' Q := hA.fiberTorsorHomOver hφ y hy
  have hAs := (isSheaf_iff_isSheaf_of_type _ _).1 A.property
  have hQs := (isSheaf_iff_isSheaf_of_type _ _).1 (homSheaf Q Q).property
  let idP : HomOver (𝟙 F) P P := HomOver.ofHom (𝟙 P)
  let κ₀ := pairToHom idP (Q' := P')
  let κ := pairToHom ι (Q' := Q)
  have hκ₀ {T : C} (p p' : P.obj.obj (op T)) (q q' : P'.obj.obj (op T)) :
      κ₀.app (op T) (p, q) = κ₀.app (op T) (p', q') ↔ q' = P.diff p p' • q := pairToHom_eq_iff idP p p' q q'
  have hκ {T : C} (p p' : P.obj.obj (op T)) (q q' : Q.obj.obj (op T)) :
      κ.app (op T) (p, q) = κ.app (op T) (p', q') ↔ q' = φ.app _ (P.diff p p') • q := pairToHom_eq_iff ι p p' q q'
  -- the map that extends `P ⟶ P'` to `Q`
  let τ₀ : pairPresheaf P.obj P'.obj ⟶ (homSheaf Q Q).obj :=
    { app := fun U ↦ ↾fun x : P.obj.obj U × P'.obj.obj U ↦
        κ.app U ((x.1, ι'.hom.app U x.2) : P.obj.obj U × Q.obj.obj U)
      naturality := fun U V f ↦ ConcreteCategory.hom_ext _ _ fun (x : P.obj.obj U × P'.obj.obj U) ↦ by
        have h₁ : ι'.hom.app V (P'.obj.map f x.2) = Q.obj.map f (ι'.hom.app U x.2) := NatTrans.naturality_apply ι'.hom f x.2
        have h₂ := NatTrans.naturality_apply κ f ((x.1, ι'.hom.app U x.2) : P.obj.obj U × Q.obj.obj U)
        refine Eq.trans ?_ h₂
        exact congrArg (fun r ↦ κ.app V ((P.obj.map f x.1, r) : P.obj.obj V × Q.obj.obj V)) h₁ }
  obtain ⟨a₀, ha₀⟩ := exists_desc_of_locally_surjective hQs κ₀ (pairToHom_locally_surjective idP) τ₀ fun U e e' h ↦ by
    have h₁ := (hκ₀ e.1 e'.1 e.2 e'.2).1 h
    change κ.app (op U) (e.1, ι'.hom.app _ e.2) = κ.app (op U) (e'.1, ι'.hom.app _ e'.2)
    rw [hκ, ← ι'.map_smul, h₁]
  let a : homSheaf P P' ⟶ homSheaf Q Q := ObjectProperty.homMk (P := Presheaf.IsSheaf _) a₀
  -- the identity of `Q`
  let idQ (U : Cᵒᵖ) : (homSheaf Q Q).obj.obj U := homShrink Q Q U.unop (𝟙 _)
  have hidQ ⦃U V : Cᵒᵖ⦄ (f : U ⟶ V) : (homSheaf Q Q).obj.map f (idQ U) = idQ V := by
    refine (homPresheaf_map Q Q f.unop _).trans (congrArg (homShrink Q Q V.unop) ?_)
    exact (overMapFunctor J G f.unop).map_id _
  have hidκ {T : C} (p : P.obj.obj (op T)) : κ.app (op T) (p, ι.hom.app _ p) = idQ (op T) := by
    refine congrArg (homShrink Q Q T) (over_hom_ext (ι.hom.app _ p) ?_)
    rw [homEvalAt_homOfSections]
    rfl
  let b : homSheaf P P' ⟶ homSheaf Q Q := ObjectProperty.homMk (P := Presheaf.IsSheaf _)
    { app := fun U ↦ ↾fun _ ↦ idQ U
      naturality := fun U V f ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ (hidQ f).symm }
  -- the map `D ⟶ Hom(P, P')`
  let i : agreementSheaf x y hx hy ⟶ homSheaf P P' := ObjectProperty.homMk (P := Presheaf.IsSheaf _)
    { app := fun U ↦ ↾fun d : ULift.{w} (PLift (x U = y U)) ↦
        homShrink P P' U.unop (fiberOverHom hφ hA x y hx hy U.unop d.down.down)
      naturality := fun U V f ↦ ConcreteCategory.hom_ext _ _ fun (d : ULift.{w} (PLift (x U = y U))) ↦
        (homPresheaf_map P P' f.unop (fiberOverHom hφ hA x y hx hy U.unop d.down.down)).symm }
  have hi {U : C} (d : (agreementSheaf x y hx hy).obj.obj (op U)) (p : P.obj.obj (op U)) :
      i.hom.app (op U) d = κ₀.app (op U) (p, ⟨p.1, p.2.trans (ULift.down d).down⟩) := by
    refine congrArg (homShrink P P' U) (over_hom_ext p ?_)
    refine Eq.trans ?_ (homEvalAt_homOfSections p _).symm
    rfl
  have hw : i ≫ a = i ≫ b := by
    refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun U ↦ ConcreteCategory.hom_ext _ _ fun d ↦ ?_))
    change a₀.app U (i.hom.app U d) = idQ U
    refine (hQs _ (P.nonemptySieve_mem U.unop)).isSeparatedFor.ext fun V f ⟨p⟩ ↦ ?_
    have h₁ : (homSheaf Q Q).obj.map f.op (a₀.app U (i.hom.app U d)) =
        a₀.app _ (i.hom.app _ ((agreementSheaf x y hx hy).obj.map f.op d)) := by
      rw [NatTrans.naturality_apply i.hom, NatTrans.naturality_apply a₀]
    refine h₁.trans ((congrArg (a₀.app (op V)) (hi _ p)).trans ((ha₀ V _).trans ?_))
    exact (hidκ p).trans (hidQ f.op).symm
  refine ⟨i, a, b, hw, nonempty_isLimit_fork_of_sections i a b hw (fun U d d' _ ↦ Subsingleton.elim _ _) fun U u hu ↦ ?_⟩
  have hxy : x (op U) = y (op U) := by
    obtain ⟨S, hS, hSe⟩ := pairToHom_locally_surjective idP (Q' := P') U u
    refine (hAs S hS).isSeparatedFor.ext fun V f hf ↦ ?_
    obtain ⟨⟨p, q⟩, he⟩ := hSe f hf
    have h₁ : κ.app (op V) (p, ι'.hom.app _ q) = idQ (op V) := by
      have h₂ : a₀.app _ (κ₀.app (op V) (p, q)) = κ.app (op V) (p, ι'.hom.app _ q) := ha₀ V (p, q)
      have h₃ : a₀.app _ ((homSheaf P P').obj.map f.op u) = idQ (op V) := by
        rw [NatTrans.naturality_apply a₀]
        exact (congrArg ((homSheaf Q Q).obj.map f.op) hu).trans (hidQ f.op)
      rw [← h₂]
      exact (congrArg (a₀.app (op V)) he).trans h₃
    rw [← hidκ p, hκ, P.diff_self, map_one, _root_.one_smul] at h₁
    rw [hx, hy, ← p.2, ← q.2]
    exact congrArg (π.app (op V)) h₁
  refine ⟨⟨⟨hxy⟩⟩, ?_⟩
  -- two sections of `Hom(P, P')` that both induce the identity are equal
  have hPs := (isSheaf_iff_isSheaf_of_type _ _).1 (homSheaf P P').property
  obtain ⟨S, hS, hSe⟩ := pairToHom_locally_surjective idP (Q' := P') U u
  refine (hPs S hS).isSeparatedFor.ext fun V f hf ↦ ?_
  obtain ⟨⟨p, q⟩, he⟩ := hSe f hf
  have h₀ : κ.app (op V) (p, ι'.hom.app _ q) = idQ (op V) := by
    have h₂ : a₀.app _ (κ₀.app (op V) (p, q)) = κ.app (op V) (p, ι'.hom.app _ q) := ha₀ V (p, q)
    have h₃ : a₀.app _ ((homSheaf P P').obj.map f.op u) = idQ (op V) := by
      rw [NatTrans.naturality_apply a₀]
      exact (congrArg ((homSheaf Q Q).obj.map f.op) hu).trans (hidQ f.op)
    rw [← h₂]
    exact (congrArg (a₀.app (op V)) he).trans h₃
  rw [← hidκ p, hκ, P.diff_self, map_one, _root_.one_smul] at h₀
  have h₁ (d : (agreementSheaf x y hx hy).obj.obj (op U)) : (homSheaf P P').obj.map f.op (i.hom.app (op U) d) =
      i.hom.app _ ((agreementSheaf x y hx hy).obj.map f.op d) := by
    rw [NatTrans.naturality_apply i.hom]
  refine ((h₁ _).trans (hi _ p)).trans (Eq.trans ?_ he)
  refine congrArg (fun r : P'.obj.obj (op V) ↦ κ₀.app (op V) (p, r)) (Subtype.ext ?_)
  exact h₀

end Torsor

end CategoryTheory
