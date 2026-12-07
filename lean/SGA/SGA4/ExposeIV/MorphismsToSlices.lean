/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Topos.MorphismOfTopoi
import SGA.SGA4.ExposeIV.InducedMorphisms

/-!
# SGA 4, Exposé IV, 5.12 and 6.7.2; Exposé VIII, 7.9.2: morphisms to a slice

Let `E` and `E'` be topoi and `X` an object of `E`. SGA's 5.12 says: a morphism of topoi `E' → E/X` is the
same as a morphism `f : E' → E` with an element of `Γ(E', f^* X)`, as an equivalence of categories. Here
this is stated in two parts.

* Objects: every pair `(f, u)` comes from a morphism `E' → E/X` (`morphismToSlice`,
  `morphismToSliceStarIso`, `morphismToSlice_diagonal`), and every morphism `E' → E/X` is isomorphic to
  the one of its pair (`nonempty_sliceMorphismIso`).
* Arrows: an arrow between two morphisms `E' → E/X` is the same as an arrow between the two morphisms
  `E' → E` that is compatible with the elements (`existsUnique_whisker_star`).

For `E' = Type`, this is 6.7.2: the points of `E/X` are the pairs of a point of `E` and an element of its
fibre at `X`. VIII.7.9.2 says the same for fibre functors.

The inverse image of `E/X → E` is the functor `Over.star X`, which sends `Y` to `X × Y → X`. A functor
`h` on `E/X` gives the functor `Over.star X ⋙ h` on `E`, and the element `h(δ)`, where `δ : X → X × X` is
the diagonal (`diagonalArrow`).
-/

universe w v v' u u'

open CategoryTheory Limits

namespace SGA.SGA4.ExposeIV

section Functors

variable {E : Type u} [Category.{v} E] [HasFiniteLimits E] {D : Type u'} [Category.{v'} D]

/-- The arrow `(a, 1) : A → X × A` over `X`, for an object `a : A → X` of `E/X`. -/
noncomputable def graphArrow {X : E} (A : Over X) : A ⟶ (Over.star X).obj A.left :=
  (Over.forgetAdjStar X).unit.app A

/-- The diagonal `X → X × X`, as an arrow of `E/X` from the final object. -/
noncomputable def diagonalArrow (X : E) : Over.mk (𝟙 X) ⟶ (Over.star X).obj X :=
  graphArrow (Over.mk (𝟙 X))

/-- The arrow from an object `a : A → X` to the final object of `E/X`. -/
def toFinal {X : E} (A : Over X) : A ⟶ Over.mk (𝟙 X) := Over.homMk A.hom (Category.comp_id _)

theorem graphArrow_naturality {X : E} {A B : Over X} (f : A ⟶ B) :
    f ≫ graphArrow B = graphArrow A ≫ (Over.star X).map f.left :=
  (Over.forgetAdjStar X).unit.naturality f

theorem graphArrow_retract {X : E} (Y : E) : graphArrow ((Over.star X).obj Y) ≫
    (Over.star X).map ((Over.forgetAdjStar X).counit.app Y) = 𝟙 _ :=
  (Over.forgetAdjStar X).right_triangle_components Y

theorem graphArrow_left_snd {X : E} (A : Over X) :
    (graphArrow A).left ≫ (prod.snd : X ⨯ A.left ⟶ A.left) = 𝟙 _ :=
  (congrArg (· ≫ (prod.snd : X ⨯ A.left ⟶ A.left))
    (Over.forgetAdjStar_unit_app_left X A)).trans (prod.lift_snd _ _)

omit [HasFiniteLimits E] in
/-- Two arrows of `E/X` with the same image in `E` are equal. -/
theorem overHom_ext {X : E} {A B : Over X} {f g : A ⟶ B} (h : f.left = g.left) : f = g :=
  Over.OverMorphism.ext h

/-- An object `A → X` of `E/X` is the fibre product of `X × A` and of the final object over `X × X`. -/
theorem isPullback_graphArrow {X : E} (A : Over X) : IsPullback (graphArrow A) (toFinal A)
    ((Over.star X).map A.hom) (diagonalArrow X) := by
  refine ⟨⟨(graphArrow_naturality (toFinal A)).symm⟩, ⟨PullbackCone.isLimitAux' _ fun s => ?_⟩⟩
  let p : s.pt.left ⟶ X ⨯ A.left := s.fst.left
  let q : s.pt.left ⟶ X := s.snd.left
  let g : A.left ⟶ X ⨯ A.left := (graphArrow A).left
  let d : X ⟶ X ⨯ X := (diagonalArrow X).left
  have hg : g = prod.lift A.hom (𝟙 A.left) := Over.forgetAdjStar_unit_app_left X A
  have hd : d = prod.lift (𝟙 X) (𝟙 X) := Over.forgetAdjStar_unit_app_left X (Over.mk (𝟙 X))
  -- the arrow `s.pt → X × A` is determined by its second component
  have h₁ : p ≫ prod.fst = s.pt.hom :=
    (congrArg (p ≫ ·) (star_hom X A.left)).symm.trans (Over.w s.fst)
  have h₂ : q = s.pt.hom := (Category.comp_id _).symm.trans (Over.w s.snd)
  have h₃ : p ≫ prod.map (𝟙 X) A.hom = q ≫ d :=
    (congrArg (p ≫ ·) (Over.star_map_left X A.hom)).symm.trans
      (congrArg CommaMorphism.left s.condition)
  let l₀ : s.pt.left ⟶ A.left := p ≫ prod.snd
  have hw : l₀ ≫ A.hom = s.pt.hom := by
    have h₄ : p ≫ prod.map (𝟙 X) A.hom ≫ prod.snd = q := by
      rw [← Category.assoc, h₃, hd, Category.assoc, prod.lift_snd, Category.comp_id]
    rw [prod.map_snd] at h₄
    rw [← h₂, ← h₄, Category.assoc]
  let l : s.pt ⟶ A := Over.homMk l₀ hw
  have hl₀ : l₀ ≫ g = p := by
    rw [hg]
    refine Limits.prod.hom_ext ?_ ?_
    · rw [Category.assoc, prod.lift_fst, hw, h₁]
    · rw [Category.assoc, prod.lift_snd, Category.comp_id]
  refine ⟨l, overHom_ext hl₀, overHom_ext (hw.trans h₂.symm), fun {m} hm _ => overHom_ext ?_⟩
  let m₀ : s.pt.left ⟶ A.left := m.left
  have h₆ : m₀ ≫ g = p := congrArg CommaMorphism.left hm
  have h₇ : m₀ = l₀ := by
    have h₈ := congrArg (· ≫ prod.snd) h₆
    simp only [hg, Category.assoc, prod.lift_snd, Category.comp_id] at h₈
    exact h₈
  exact h₇

/-- IV.5.12, arrows: let `h` and `h'` be functors on `E/X` that keep fibre products, where `h'` keeps the
final object. A map from `Over.star X ⋙ h` to `Over.star X ⋙ h'` that is compatible with the elements
`h(δ)` and `h'(δ)` comes from exactly one map from `h` to `h'`. -/
theorem existsUnique_whisker_star {X : E} (h h' : Over X ⥤ D)
    [PreservesLimitsOfShape WalkingCospan h'] (hT : IsTerminal (h'.obj (Over.mk (𝟙 X))))
    (b : Over.star X ⋙ h ⟶ Over.star X ⋙ h')
    (hb : h.map (diagonalArrow X) ≫ b.app X = hT.from _ ≫ h'.map (diagonalArrow X)) :
    ∃! a : h ⟶ h', Functor.whiskerLeft (Over.star X) a = b := by
  have sq (A : Over X) := (isPullback_graphArrow A).map h'
  have hw (A : Over X) : (h.map (graphArrow A) ≫ b.app A.left) ≫ h'.map ((Over.star X).map A.hom) =
      hT.from _ ≫ h'.map (diagonalArrow X) := by
    have n : h.map ((Over.star X).map A.hom) ≫ b.app X =
        b.app A.left ≫ h'.map ((Over.star X).map A.hom) := b.naturality A.hom
    have g : graphArrow A ≫ (Over.star X).map A.hom = toFinal A ≫ diagonalArrow X :=
      (graphArrow_naturality (toFinal A)).symm
    rw [Category.assoc, ← n, ← Category.assoc, ← h.map_comp, g, h.map_comp, Category.assoc, hb,
      ← Category.assoc]
    exact congrArg (· ≫ _) (hT.hom_ext _ _)
  let a₀ (A : Over X) : h.obj A ⟶ h'.obj A := (sq A).lift _ _ (hw A)
  have ha₀ (A : Over X) : a₀ A ≫ h'.map (graphArrow A) = h.map (graphArrow A) ≫ b.app A.left :=
    (sq A).lift_fst _ _ _
  let a : h ⟶ h' :=
    { app := a₀
      naturality := fun A B f => by
        refine (sq B).hom_ext ?_ (hT.hom_ext _ _)
        have n : h.map ((Over.star X).map f.left) ≫ b.app B.left =
            b.app A.left ≫ h'.map ((Over.star X).map f.left) := b.naturality f.left
        rw [Category.assoc, ha₀, ← Category.assoc, ← h.map_comp, graphArrow_naturality, h.map_comp,
          Category.assoc, n, ← Category.assoc, ← ha₀, Category.assoc, Category.assoc,
          ← h'.map_comp, ← h'.map_comp, graphArrow_naturality] }
  refine ⟨a, ?_, fun a' ha' => ?_⟩
  · ext Y
    let r := h'.map ((Over.star X).map ((Over.forgetAdjStar X).counit.app Y))
    have hr : h'.map (graphArrow ((Over.star X).obj Y)) ≫ r = 𝟙 _ := by
      rw [← h'.map_comp, graphArrow_retract, h'.map_id]
    have n : h.map ((Over.star X).map ((Over.forgetAdjStar X).counit.app Y)) ≫ b.app Y =
        b.app _ ≫ r := b.naturality ((Over.forgetAdjStar X).counit.app Y)
    change a₀ ((Over.star X).obj Y) = b.app Y
    have e := congrArg (· ≫ r) (ha₀ ((Over.star X).obj Y))
    have e' : a₀ ((Over.star X).obj Y) ≫ h'.map (graphArrow ((Over.star X).obj Y)) ≫ r =
        h.map (graphArrow ((Over.star X).obj Y)) ≫ b.app _ ≫ r :=
      (Category.assoc _ _ _).symm.trans (e.trans (Category.assoc _ _ _))
    rw [hr, Category.comp_id] at e'
    have e'' : h.map (graphArrow ((Over.star X).obj Y)) ≫
        h.map ((Over.star X).map ((Over.forgetAdjStar X).counit.app Y)) = 𝟙 _ := by
      rw [← h.map_comp, graphArrow_retract, h.map_id]
    exact e'.trans ((congrArg (h.map (graphArrow ((Over.star X).obj Y)) ≫ ·) n.symm).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ b.app Y) e'').trans (Category.id_comp _))))
  · ext A
    refine (sq A).hom_ext ?_ (hT.hom_ext _ _)
    change a'.app A ≫ h'.map (graphArrow A) = a₀ A ≫ h'.map (graphArrow A)
    rw [ha₀, ← ha']
    exact (a'.naturality (graphArrow A)).symm

end Functors

section Objects

variable {E : Type u} [Category.{w} E] [IsTopos E] {E' : Type u'} [Category.{w} E'] [IsTopos E']

/-- IV.5.12: the morphism `E' → E/X` given by a morphism of topoi `f : E' → E` and an element `u` of
`Γ(E', f^* X)`. It sends `A → X` to the base change of `f^* A → f^* X` along `u`. -/
noncomputable def morphismToSlice (f : MorphismOfTopoi E' E) {X : E}
    (u : ⊤_ E' ⟶ f.inverseImage.obj X) : MorphismOfTopoi E' (Over X) where
  pushforward := (Over.equivalenceOfIsTerminal terminalIsTerminal).inverse ⋙
    (inducedMorphismOfHom f u).pushforward
  inverseImage := (inducedMorphismOfHom f u).inverseImage ⋙
    (Over.equivalenceOfIsTerminal terminalIsTerminal).functor
  adj := (inducedMorphismOfHom f u).adj.comp
    (Over.equivalenceOfIsTerminal terminalIsTerminal).toAdjunction
  preservesFiniteLimits :=
    have := (inducedMorphismOfHom f u).preservesFiniteLimits
    comp_preservesFiniteLimits _ _

/-- The value of the inverse image of `morphismToSlice f u` on `A → X`. -/
theorem morphismToSlice_obj (f : MorphismOfTopoi E' E) {X : E} (u : ⊤_ E' ⟶ f.inverseImage.obj X)
    (A : Over X) : (morphismToSlice f u).inverseImage.obj A =
      pullback (f.inverseImage.map A.hom) u := rfl

theorem isIso_morphismToSlice_star (f : MorphismOfTopoi E' E) {X : E}
    (u : ⊤_ E' ⟶ f.inverseImage.obj X) (Y : E) :
    IsIso (pullback.fst (f.inverseImage.map ((Over.star X).obj Y).hom) u ≫
      f.inverseImage.map (prod.snd : X ⨯ Y ⟶ Y)) := by
  have := f.preservesFiniteLimits
  let F := f.inverseImage
  have hX : F.map ((Over.star X).obj Y).hom = F.map (prod.fst : X ⨯ Y ⟶ X) :=
    congrArg F.map (star_hom X Y)
  -- `F(X × Y)` is the product of `F(X)` and `F(Y)`
  have hlim : IsLimit (BinaryFan.mk (F.map (prod.fst : X ⨯ Y ⟶ X)) (F.map (prod.snd : X ⨯ Y ⟶ Y))) :=
    mapIsLimitOfPreservesOfIsLimit F _ _ (prodIsProd X Y)
  have hsq := IsPullback.of_hasPullback (F.map ((Over.star X).obj Y).hom) u
  let s : F.obj Y ⟶ F.obj (X ⨯ Y) := BinaryFan.IsLimit.lift' hlim
    (terminal.from (F.obj Y) ≫ u) (𝟙 _) |>.1
  have hs₁ : s ≫ F.map prod.fst = terminal.from (F.obj Y) ≫ u :=
    (BinaryFan.IsLimit.lift' hlim (terminal.from (F.obj Y) ≫ u) (𝟙 _)).2.1
  have hs₂ : s ≫ F.map prod.snd = 𝟙 _ :=
    (BinaryFan.IsLimit.lift' hlim (terminal.from (F.obj Y) ≫ u) (𝟙 _)).2.2
  have hsw : s ≫ F.map ((Over.star X).obj Y).hom = terminal.from (F.obj Y) ≫ u :=
    (congrArg (s ≫ ·) hX).trans hs₁
  let l : F.obj Y ⟶ pullback (F.map ((Over.star X).obj Y).hom) u := hsq.lift s _ hsw
  have hl : l ≫ pullback.fst _ _ = s := hsq.lift_fst _ _ _
  refine ⟨l, ?_, ?_⟩
  · refine hsq.hom_ext ?_ (Subsingleton.elim _ _)
    rw [Category.assoc, hl, Category.id_comp]
    refine BinaryFan.IsLimit.hom_ext hlim ?_ ?_
    · change ((pullback.fst _ _ ≫ F.map prod.snd) ≫ s) ≫ F.map prod.fst = pullback.fst _ _ ≫
        F.map prod.fst
      rw [Category.assoc, hs₁, ← hX]
      refine Eq.trans ?_ pullback.condition.symm
      rw [← Category.assoc]
      exact congrArg (· ≫ u) (Subsingleton.elim _ _)
    · change ((pullback.fst _ _ ≫ F.map prod.snd) ≫ s) ≫ F.map prod.snd = pullback.fst _ _ ≫
        F.map prod.snd
      rw [Category.assoc, hs₂, Category.comp_id]
  · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ F.map (prod.snd : X ⨯ Y ⟶ Y)) hl).trans hs₂)

/-- IV.5.12, objects: the composite of `morphismToSlice f u` with `E/X → E` is `f`, on the inverse
images. -/
noncomputable def morphismToSliceStarIso (f : MorphismOfTopoi E' E) {X : E}
    (u : ⊤_ E' ⟶ f.inverseImage.obj X) :
    (localizationMorphism X).inverseImage ⋙ (morphismToSlice f u).inverseImage ≅ f.inverseImage :=
  NatIso.ofComponents (fun Y => @asIso _ _ _ _ _ (isIso_morphismToSlice_star f u Y)) (fun {Y Z} t => by
    let F := f.inverseImage
    have h₁ : ((morphismToSlice f u).inverseImage.map ((Over.star X).map t)) ≫
        pullback.fst (F.map ((Over.star X).obj Z).hom) u =
        pullback.fst (F.map ((Over.star X).obj Y).hom) u ≫ F.map ((Over.star X).map t).left :=
      pullback_map_left_fst u ((Over.post F).map ((Over.star X).map t))
    have h₂ : F.map ((Over.star X).map t).left ≫ F.map (prod.snd : X ⨯ Z ⟶ Z) =
        F.map (prod.snd : X ⨯ Y ⟶ Y) ≫ F.map t :=
      (congrArg (F.map · ≫ F.map (prod.snd : X ⨯ Z ⟶ Z)) (Over.star_map_left X t)).trans
        ((F.map_comp _ _).symm.trans ((congrArg F.map (prod.map_snd _ _)).trans (F.map_comp _ _)))
    change (morphismToSlice f u).inverseImage.map ((Over.star X).map t) ≫
        pullback.fst (F.map ((Over.star X).obj Z).hom) u ≫ F.map (prod.snd : X ⨯ Z ⟶ Z) =
      (pullback.fst (F.map ((Over.star X).obj Y).hom) u ≫ F.map (prod.snd : X ⨯ Y ⟶ Y)) ≫ F.map t
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ F.map (prod.snd : X ⨯ Z ⟶ Z)) h₁).trans
      ((Category.assoc _ _ _).trans ((congrArg (pullback.fst _ u ≫ ·) h₂).trans
        (Category.assoc _ _ _).symm))))

/-- IV.5.12, objects: the element of `morphismToSlice f u` is `u`. The source of the element is the value
on the final object `X → X` of `E/X`, which is a final object. -/
theorem morphismToSlice_diagonal (f : MorphismOfTopoi E' E) {X : E}
    (u : ⊤_ E' ⟶ f.inverseImage.obj X) :
    (morphismToSlice f u).inverseImage.map (diagonalArrow X) ≫
      (morphismToSliceStarIso f u).hom.app X = terminal.from _ ≫ u := by
  let F := f.inverseImage
  have h₁ : (morphismToSlice f u).inverseImage.map (diagonalArrow X) ≫
      pullback.fst (F.map ((Over.star X).obj X).hom) u =
      pullback.fst (F.map (𝟙 X)) u ≫ F.map (diagonalArrow X).left :=
    pullback_map_left_fst u ((Over.post F).map (diagonalArrow X))
  have h₂ : F.map (diagonalArrow X).left ≫ F.map (prod.snd : X ⨯ X ⟶ X) = 𝟙 _ :=
    (F.map_comp _ _).symm.trans
      ((congrArg F.map (graphArrow_left_snd (Over.mk (𝟙 X)))).trans (F.map_id X))
  have h₃ : pullback.fst (F.map (𝟙 X)) u = pullback.snd (F.map (𝟙 X)) u ≫ u :=
    (Category.comp_id _).symm.trans
      ((congrArg (pullback.fst (F.map (𝟙 X)) u ≫ ·) (F.map_id X)).symm.trans pullback.condition)
  have h₄ : (morphismToSlice f u).inverseImage.map (diagonalArrow X) ≫
      pullback.fst (F.map ((Over.star X).obj X).hom) u ≫ F.map (prod.snd : X ⨯ X ⟶ X) =
      pullback.fst (F.map (𝟙 X)) u :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ F.map (prod.snd : X ⨯ X ⟶ X)) h₁).trans
      ((Category.assoc _ _ _).trans ((congrArg (pullback.fst (F.map (𝟙 X)) u ≫ ·) h₂).trans
        (Category.comp_id _))))
  exact h₄.trans (h₃.trans (congrArg (· ≫ u) (Subsingleton.elim _ _)))

/-- The element of `Γ(E', f^* X)` of a morphism `h : E' → E/X`, where `f` is the composite of `h` with
`E/X → E`. It is the image of the diagonal of `X`. -/
noncomputable def sliceElement {X : E} (h : MorphismOfTopoi E' (Over X)) :
    ⊤_ E' ⟶ (h.inverseImage).obj ((Over.star X).obj X) :=
  have := h.preservesFiniteLimits
  (Over.mkIdTerminal.isTerminalObj h.inverseImage _).from (⊤_ E') ≫
    h.inverseImage.map (diagonalArrow X)

/-- The composite of `h : E' → E/X` with `E/X → E`. -/
noncomputable def sliceComposite {X : E} (h : MorphismOfTopoi E' (Over X)) : MorphismOfTopoi E' E where
  pushforward := h.pushforward ⋙ (localizationMorphism X).pushforward
  inverseImage := (localizationMorphism X).inverseImage ⋙ h.inverseImage
  adj := (localizationMorphism X).adj.comp h.adj
  preservesFiniteLimits :=
    have := h.preservesFiniteLimits
    have := (localizationMorphism X).preservesFiniteLimits
    comp_preservesFiniteLimits _ _

/-- IV.5.12, objects: every morphism `h : E' → E/X` is isomorphic, on the inverse images, to the morphism
given by its pair. With `E' = Type` this is 6.7.2: every point of `E/X` is given by a point of `E` and an
element of its fibre at `X`. -/
theorem nonempty_sliceMorphismIso {X : E} (h : MorphismOfTopoi E' (Over X)) :
    Nonempty ((morphismToSlice (sliceComposite h) (sliceElement h)).inverseImage ≅ h.inverseImage) := by
  let f := sliceComposite h
  let u := sliceElement h
  let h' := morphismToSlice f u
  have := h.preservesFiniteLimits
  have := h'.preservesFiniteLimits
  have hT : IsTerminal (h.inverseImage.obj (Over.mk (𝟙 X))) :=
    Over.mkIdTerminal.isTerminalObj h.inverseImage _
  have hT' : IsTerminal (h'.inverseImage.obj (Over.mk (𝟙 X))) :=
    Over.mkIdTerminal.isTerminalObj h'.inverseImage _
  let i : Over.star X ⋙ h'.inverseImage ≅ Over.star X ⋙ h.inverseImage := morphismToSliceStarIso f u
  have hi : h'.inverseImage.map (diagonalArrow X) ≫ i.hom.app X =
      hT.from _ ≫ h.inverseImage.map (diagonalArrow X) := by
    refine (morphismToSlice_diagonal f u).trans ?_
    refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (hT.hom_ext _ _))
  have hi' : h.inverseImage.map (diagonalArrow X) ≫ i.inv.app X =
      hT'.from _ ≫ h'.inverseImage.map (diagonalArrow X) := by
    have e : hT'.from (h.inverseImage.obj (Over.mk (𝟙 X))) ≫ hT.from _ = 𝟙 _ := hT.hom_ext _ _
    have e' : hT'.from (h.inverseImage.obj (Over.mk (𝟙 X))) ≫
        h'.inverseImage.map (diagonalArrow X) ≫ i.hom.app X = h.inverseImage.map (diagonalArrow X) := by
      rw [hi, ← Category.assoc, e, Category.id_comp]
    rw [← e', Category.assoc, Category.assoc, Iso.hom_inv_id_app]
    exact congrArg (_ ≫ ·) (Category.comp_id _)
  obtain ⟨a, ha, -⟩ := existsUnique_whisker_star h'.inverseImage h.inverseImage hT i.hom hi
  obtain ⟨b, hb, -⟩ := existsUnique_whisker_star h.inverseImage h'.inverseImage hT' i.inv hi'
  have hab : a ≫ b = 𝟙 _ := by
    have hu := existsUnique_whisker_star h'.inverseImage h'.inverseImage hT' (𝟙 _) (by
      rw [NatTrans.id_app, hT'.hom_ext (hT'.from (h'.inverseImage.obj (Over.mk (𝟙 X)))) (𝟙 _),
        Category.id_comp]
      exact Category.comp_id _)
    refine hu.unique ?_ (Functor.whiskerLeft_id' _)
    rw [Functor.whiskerLeft_comp, ha, hb, Iso.hom_inv_id]
  have hba : b ≫ a = 𝟙 _ := by
    have hu := existsUnique_whisker_star h.inverseImage h.inverseImage hT (𝟙 _) (by
      rw [NatTrans.id_app, hT.hom_ext (hT.from (h.inverseImage.obj (Over.mk (𝟙 X)))) (𝟙 _),
        Category.id_comp]
      exact Category.comp_id _)
    refine hu.unique ?_ (Functor.whiskerLeft_id' _)
    rw [Functor.whiskerLeft_comp, hb, ha, Iso.inv_hom_id]
  exact ⟨⟨a, b, hab, hba⟩⟩

end Objects

end SGA.SGA4.ExposeIV
