/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA4.ExposeIV.MorphismsToSlices

/-!
# SGA 4, Exposé IV, 5.11: the localization square is a fibre product

Let `f : E' → E` be a morphism of topoi and `X` an object of `E`. Put `X' = f^* X`. SGA's 5.11 says that `E'/X'` is the fibre product (in the sense of
2-categories) of `E'` and `E/X` over `E`. In detail: for every topos `F`, the morphisms `F → E'/X'` are the triples of a morphism `g : F → E'`, a morphism
`h : F → E/X`, and an isomorphism of the two morphisms `F → E`. SGA states it as an equivalence of categories (`LocalizationSquareEquivalence`). Here it has two
parts, on inverse images:

* objects: every triple comes from a morphism `k : F → E'/X'` (`exists_morphism_of_localizationSquare`);
* arrows: an arrow `k → k'` is the same as two arrows between the composites which are compatible (`existsUnique_of_localizationSquare`).

In the second part one can take for `k^*` and `k'^*` any functors which keep finite limits.

The first part of 9.2.5 follows: the inverse image of an open subtopos is an open subtopos (`mono_terminal_from_inverseImage`,
`exists_factorization_inverseImage_iff`).
-/

universe w v v' u u' u''

open CategoryTheory Limits

namespace SGA.SGA4.ExposeIV

section Isomorphisms

variable {E : Type u} [Category.{v} E] [HasFiniteLimits E] {D : Type u'} [Category.{v'} D]

/-- Let `h` and `h'` be functors on `E/X` which keep fibre products and the final object. An isomorphism from `Over.star X ⋙ h` to `Over.star X ⋙ h'` which
is compatible with the elements `h(δ)` and `h'(δ)` comes from an isomorphism from `h` to `h'`. -/
theorem exists_iso_whisker_star {X : E} (h h' : Over X ⥤ D) [PreservesLimitsOfShape WalkingCospan h] [PreservesLimitsOfShape WalkingCospan h']
    (hT : IsTerminal (h.obj (Over.mk (𝟙 X)))) (hT' : IsTerminal (h'.obj (Over.mk (𝟙 X)))) (i : Over.star X ⋙ h ≅ Over.star X ⋙ h')
    (hi : h.map (diagonalArrow X) ≫ i.hom.app X = hT'.from _ ≫ h'.map (diagonalArrow X)) :
    ∃ a : h ≅ h', Functor.whiskerLeft (Over.star X) a.hom = i.hom := by
  have hi' : h'.map (diagonalArrow X) ≫ i.inv.app X = hT.from _ ≫ h.map (diagonalArrow X) := by
    have e : hT.from (h'.obj (Over.mk (𝟙 X))) ≫ hT'.from _ = 𝟙 _ := hT'.hom_ext _ _
    have e' : hT.from (h'.obj (Over.mk (𝟙 X))) ≫ h.map (diagonalArrow X) ≫ i.hom.app X = h'.map (diagonalArrow X) := by
      rw [hi, ← Category.assoc, e, Category.id_comp]
    rw [← e', Category.assoc, Category.assoc, Iso.hom_inv_id_app]
    exact congrArg (_ ≫ ·) (Category.comp_id _)
  obtain ⟨a, ha, -⟩ := existsUnique_whisker_star h h' hT' i.hom hi
  obtain ⟨b, hb, -⟩ := existsUnique_whisker_star h' h hT i.inv hi'
  have hid (l : Over X ⥤ D) [PreservesLimitsOfShape WalkingCospan l] (hl : IsTerminal (l.obj (Over.mk (𝟙 X)))) (c : l ⟶ l)
      (hc : Functor.whiskerLeft (Over.star X) c = 𝟙 _) : c = 𝟙 _ := by
    refine (existsUnique_whisker_star l l hl (𝟙 _) ?_).unique hc (Functor.whiskerLeft_id' _)
    rw [NatTrans.id_app, hl.hom_ext (hl.from (l.obj (Over.mk (𝟙 X)))) (𝟙 _), Category.id_comp]
    exact Category.comp_id _
  refine ⟨⟨a, b, hid h hT _ ?_, hid h' hT' _ ?_⟩, ha⟩
  · rw [Functor.whiskerLeft_comp, ha, hb, Iso.hom_inv_id]
  · rw [Functor.whiskerLeft_comp, hb, ha, Iso.inv_hom_id]

end Isomorphisms

variable {E : Type u} [Category.{w} E] [IsTopos E] {E' : Type u'} [Category.{w} E'] [IsTopos E']

/-- The functor `E/X → E'/f^*X` sends the diagonal of `X` to the diagonal of `f^*X`. -/
theorem post_diagonalArrow (f : MorphismOfTopoi E' E) (X : E) :
    (Over.post (X := X) f.inverseImage).map (diagonalArrow X) ≫ (inducedMorphismSquare f X).hom.app X =
      toFinal ((Over.post f.inverseImage).obj (Over.mk (𝟙 X))) ≫ diagonalArrow (f.inverseImage.obj X) := by
  have := f.preservesFiniteLimits
  let F := f.inverseImage
  have h₁ : (diagonalArrow X).left = prod.lift (𝟙 X) (𝟙 X) := Over.forgetAdjStar_unit_app_left X (Over.mk (𝟙 X))
  have h₂ : (diagonalArrow (F.obj X)).left = prod.lift (𝟙 (F.obj X)) (𝟙 (F.obj X)) := Over.forgetAdjStar_unit_app_left _ (Over.mk (𝟙 (F.obj X)))
  refine overHom_ext ?_
  have h₃ : F.map (prod.lift (𝟙 X) (𝟙 X)) ≫ prodComparison F X X = F.map (𝟙 X) ≫ prod.lift (𝟙 (F.obj X)) (𝟙 (F.obj X)) := by
    refine prod.hom_ext ?_ ?_
    · rw [Category.assoc, prodComparison_fst, ← F.map_comp, prod.lift_fst, Category.assoc, prod.lift_fst, Category.comp_id]
    · rw [Category.assoc, prodComparison_snd, ← F.map_comp, prod.lift_snd, Category.assoc, prod.lift_snd, Category.comp_id]
  exact (congrArg (fun t ↦ F.map t ≫ prodComparison F X X) h₁).trans (h₃.trans (congrArg (F.map (𝟙 X) ≫ ·) h₂.symm))

/-- IV.5.11, objects: let `f : E' → E` be a morphism of topoi, and `X` an object of `E`. Let `g : F → E'` and `h : F → E/X` be morphisms of topoi, with an
isomorphism `α` between the two composites `F → E` (on the inverse images). Then there is a morphism `k : F → E'/f^*X` whose composites with
`E'/f^*X → E'` and `E'/f^*X → E/X` are isomorphic to `g` and `h`, and these isomorphisms are compatible with `α`. -/
theorem exists_morphism_of_localizationSquare (f : MorphismOfTopoi E' E) (X : E) {F : Type u''} [Category.{w} F] [IsTopos F]
    (g : MorphismOfTopoi F E') (h : MorphismOfTopoi F (Over X)) (α : f.inverseImage ⋙ g.inverseImage ≅ Over.star X ⋙ h.inverseImage) :
    ∃ (k : MorphismOfTopoi F (Over (f.inverseImage.obj X))) (a : Over.star (f.inverseImage.obj X) ⋙ k.inverseImage ≅ g.inverseImage)
      (b : Over.post f.inverseImage ⋙ k.inverseImage ≅ h.inverseImage), ∀ Y : E, b.hom.app ((Over.star X).obj Y) =
        k.inverseImage.map ((inducedMorphismSquare f X).hom.app Y) ≫ a.hom.app (f.inverseImage.obj Y) ≫ α.hom.app Y := by
  have := h.preservesFiniteLimits
  have hT : IsTerminal (h.inverseImage.obj (Over.mk (𝟙 X))) := Over.mkIdTerminal.isTerminalObj h.inverseImage _
  let u : ⊤_ F ⟶ g.inverseImage.obj (f.inverseImage.obj X) := (hT.from (⊤_ F) ≫ h.inverseImage.map (diagonalArrow X)) ≫ α.inv.app X
  let k := morphismToSlice g u
  let a : Over.star (f.inverseImage.obj X) ⋙ k.inverseImage ≅ g.inverseImage := morphismToSliceStarIso g u
  have := k.preservesFiniteLimits
  have := preservesFiniteLimits_post f.inverseImage X
  have hPk : PreservesFiniteLimits (Over.post (X := X) f.inverseImage ⋙ k.inverseImage) := comp_preservesFiniteLimits _ _
  have hT' : IsTerminal ((Over.post (X := X) f.inverseImage ⋙ k.inverseImage).obj (Over.mk (𝟙 X))) :=
    Over.mkIdTerminal.isTerminalObj (Over.post (X := X) f.inverseImage ⋙ k.inverseImage) _
  let i : Over.star X ⋙ Over.post f.inverseImage ⋙ k.inverseImage ≅ Over.star X ⋙ h.inverseImage :=
    NatIso.ofComponents (fun Y ↦ k.inverseImage.mapIso ((inducedMorphismSquare f X).app Y) ≪≫ a.app (f.inverseImage.obj Y) ≪≫ α.app Y) (fun {Y Z} t ↦ by
      have n₁ := congrArg k.inverseImage.map ((inducedMorphismSquare f X).hom.naturality t)
      rw [k.inverseImage.map_comp, k.inverseImage.map_comp] at n₁
      have n₂ := a.hom.naturality (f.inverseImage.map t)
      have n₃ := α.hom.naturality t
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ a.hom.app (f.inverseImage.obj Z) ≫ α.hom.app Z) n₁).trans ?_)
      refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
      refine congrArg (k.inverseImage.map ((inducedMorphismSquare f X).hom.app Y) ≫ ·) ?_
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ α.hom.app Z) n₂).trans ?_)
      exact (Category.assoc _ _ _).trans ((congrArg (a.hom.app (f.inverseImage.obj Y) ≫ ·) n₃).trans (Category.assoc _ _ _).symm))
  have hi : (Over.post (X := X) f.inverseImage ⋙ k.inverseImage).map (diagonalArrow X) ≫ i.hom.app X = hT.from _ ≫ h.inverseImage.map (diagonalArrow X) := by
    have e₁ : k.inverseImage.map ((Over.post (X := X) f.inverseImage).map (diagonalArrow X)) ≫
        k.inverseImage.map ((inducedMorphismSquare f X).hom.app X) =
        k.inverseImage.map (toFinal ((Over.post f.inverseImage).obj (Over.mk (𝟙 X)))) ≫ k.inverseImage.map (diagonalArrow (f.inverseImage.obj X)) :=
      (k.inverseImage.map_comp _ _).symm.trans ((congrArg k.inverseImage.map (post_diagonalArrow f X)).trans (k.inverseImage.map_comp _ _))
    have e₂ : k.inverseImage.map (diagonalArrow (f.inverseImage.obj X)) ≫ a.hom.app (f.inverseImage.obj X) = terminal.from _ ≫ u :=
      morphismToSlice_diagonal g u
    have e₃ : u ≫ α.hom.app X = hT.from (⊤_ F) ≫ h.inverseImage.map (diagonalArrow X) := by
      refine (Category.assoc _ _ _).trans ?_
      rw [Iso.inv_hom_id_app]
      exact Category.comp_id _
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ a.hom.app (f.inverseImage.obj X) ≫ α.hom.app X) e₁).trans ?_)
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (k.inverseImage.map (toFinal _) ≫ ·) ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ α.hom.app X) e₂))).trans ?_
    rw [Category.assoc, e₃, ← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ h.inverseImage.map (diagonalArrow X)) (hT.hom_ext _ _)
  obtain ⟨b, hb⟩ := exists_iso_whisker_star (Over.post (X := X) f.inverseImage ⋙ k.inverseImage) h.inverseImage hT' hT i hi
  exact ⟨k, a, b, fun Y ↦ NatTrans.congr_app hb Y⟩

/-- IV.5.11, arrows: let `k` and `k'` be functors on `E'/f^*X` which keep finite limits (for example the inverse images of two morphisms `F → E'/f^*X`).
Let `p` be an arrow between their composites with `E' → E'/f^*X`, and `q` an arrow between their composites with `E/X → E'/f^*X`. If `p` and `q` agree on
`E`, they come from exactly one arrow `k → k'`. -/
theorem existsUnique_of_localizationSquare (f : MorphismOfTopoi E' E) (X : E) {D : Type u''} [Category.{v} D]
    (k k' : Over (f.inverseImage.obj X) ⥤ D) [PreservesFiniteLimits k] [PreservesFiniteLimits k']
    (p : Over.star (f.inverseImage.obj X) ⋙ k ⟶ Over.star (f.inverseImage.obj X) ⋙ k') (q : Over.post f.inverseImage ⋙ k ⟶ Over.post f.inverseImage ⋙ k')
    (hpq : ∀ Y : E, q.app ((Over.star X).obj Y) ≫ k'.map ((inducedMorphismSquare f X).hom.app Y) =
      k.map ((inducedMorphismSquare f X).hom.app Y) ≫ p.app (f.inverseImage.obj Y)) :
    ∃! a : k ⟶ k', Functor.whiskerLeft (Over.star (f.inverseImage.obj X)) a = p ∧ Functor.whiskerLeft (Over.post f.inverseImage) a = q := by
  have := f.preservesFiniteLimits
  have := preservesFiniteLimits_post f.inverseImage X
  let P : Over X ⥤ Over (f.inverseImage.obj X) := Over.post f.inverseImage
  have hPk' : PreservesFiniteLimits (P ⋙ k') := comp_preservesFiniteLimits _ _
  have hT : IsTerminal (k'.obj (Over.mk (𝟙 (f.inverseImage.obj X)))) := Over.mkIdTerminal.isTerminalObj k' _
  have hT' : IsTerminal ((P ⋙ k').obj (Over.mk (𝟙 X))) := Over.mkIdTerminal.isTerminalObj (P ⋙ k') _
  have hiso : IsIso (toFinal (P.obj (Over.mk (𝟙 X)))) := by
    have h₁ : IsTerminal (P.obj (Over.mk (𝟙 X))) := Over.mkIdTerminal.isTerminalObj P _
    exact isIso_of_isTerminal h₁ Over.mkIdTerminal _
  -- `p` is compatible with the elements
  have hp : k.map (diagonalArrow (f.inverseImage.obj X)) ≫ p.app (f.inverseImage.obj X) = hT.from _ ≫ k'.map (diagonalArrow (f.inverseImage.obj X)) := by
    have e₀ (l : Over (f.inverseImage.obj X) ⥤ D) : l.map (P.map (diagonalArrow X)) ≫ l.map ((inducedMorphismSquare f X).hom.app X) =
        l.map (toFinal (P.obj (Over.mk (𝟙 X)))) ≫ l.map (diagonalArrow (f.inverseImage.obj X)) :=
      (l.map_comp _ _).symm.trans ((congrArg l.map (post_diagonalArrow f X)).trans (l.map_comp _ _))
    have e := e₀ k
    have e' := e₀ k'
    have : Epi (k.map (toFinal (P.obj (Over.mk (𝟙 X))))) := inferInstance
    refine (cancel_epi (k.map (toFinal (P.obj (Over.mk (𝟙 X)))))).1 ?_
    have n := q.naturality (diagonalArrow X)
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ p.app (f.inverseImage.obj X)) e.symm).trans ?_)
    refine (Category.assoc _ _ _).trans ((congrArg (k.map (P.map (diagonalArrow X)) ≫ ·) (hpq X).symm).trans ?_)
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ k'.map ((inducedMorphismSquare f X).hom.app X)) n).trans ?_)
    refine (Category.assoc _ _ _).trans ((congrArg (q.app (Over.mk (𝟙 X)) ≫ ·) e').trans ?_)
    refine (Category.assoc _ _ _).symm.trans (Eq.trans ?_ (Category.assoc _ _ _))
    exact congrArg (· ≫ k'.map (diagonalArrow (f.inverseImage.obj X))) (hT.hom_ext _ _)
  obtain ⟨a, ha, hu⟩ := existsUnique_whisker_star k k' hT p hp
  refine ⟨a, ⟨ha, ?_⟩, fun b hb ↦ hu b hb.1⟩
  -- both arrows `P ⋙ k ⟶ P ⋙ k'` agree after `Over.star X`
  have hs : Functor.whiskerLeft (Over.star X) (Functor.whiskerLeft P a) = Functor.whiskerLeft (Over.star X) q := by
    ext Y
    have h₁ : Epi (k'.map ((inducedMorphismSquare f X).hom.app Y)) := inferInstance
    have h₂ : Mono (k'.map ((inducedMorphismSquare f X).hom.app Y)) := inferInstance
    refine (cancel_mono (k'.map ((inducedMorphismSquare f X).hom.app Y))).1 ?_
    refine Eq.trans ?_ (hpq Y).symm
    refine (a.naturality ((inducedMorphismSquare f X).hom.app Y)).symm.trans ?_
    exact congrArg (k.map ((inducedMorphismSquare f X).hom.app Y) ≫ ·) (NatTrans.congr_app ha (f.inverseImage.obj Y))
  have hq : (P ⋙ k).map (diagonalArrow X) ≫ (Functor.whiskerLeft (Over.star X) q).app X = hT'.from _ ≫ (P ⋙ k').map (diagonalArrow X) := by
    refine (q.naturality (diagonalArrow X)).trans ?_
    exact congrArg (· ≫ (P ⋙ k').map (diagonalArrow X)) (hT'.hom_ext _ _)
  exact (existsUnique_whisker_star (P ⋙ k) (P ⋙ k') hT' (Functor.whiskerLeft (Over.star X) q) hq).unique hs rfl

/-- IV.9.2.5, first part: the inverse image `g^*(U)` of an open `U` (a subobject of the final object) is an open. -/
theorem mono_terminal_from_inverseImage (g : MorphismOfTopoi E' E) (U : E) [Mono (terminal.from U)] :
    Mono (terminal.from (g.inverseImage.obj U)) := by
  have := g.preservesFiniteLimits
  have hT : IsTerminal (g.inverseImage.obj (⊤_ E)) := terminalIsTerminal.isTerminalObj g.inverseImage _
  have h : Mono (g.inverseImage.map (terminal.from U)) := inferInstance
  have e : terminal.from (g.inverseImage.obj U) = g.inverseImage.map (terminal.from U) ≫ (hT.uniqueUpToIso terminalIsTerminal).hom :=
    Subsingleton.elim _ _
  rw [e]
  infer_instance

/-- IV.9.2.5, first part (for any object `X` of `E`): a morphism `h : F → E'` factors through `E'/g^*(X)` if and only if its composite with `g : E' → E`
factors through `E/X`. For `X` an open, this says that the inverse image by `g` of an open subtopos is the open subtopos of `g^*(X)`. -/
theorem exists_factorization_inverseImage_iff (g : MorphismOfTopoi E' E) (X : E) {F : Type u''} [Category.{w} F] [IsTopos F]
    (h : MorphismOfTopoi F E') :
    (∃ k : MorphismOfTopoi F (Over (g.inverseImage.obj X)), Nonempty (Over.star (g.inverseImage.obj X) ⋙ k.inverseImage ≅ h.inverseImage)) ↔
      ∃ l : MorphismOfTopoi F (Over X), Nonempty (Over.star X ⋙ l.inverseImage ≅ g.inverseImage ⋙ h.inverseImage) := by
  constructor
  · rintro ⟨k, ⟨a⟩⟩
    have := k.preservesFiniteLimits
    have := (inducedMorphism g X).preservesFiniteLimits
    refine ⟨{ pushforward := k.pushforward ⋙ (inducedMorphism g X).pushforward
              inverseImage := (inducedMorphism g X).inverseImage ⋙ k.inverseImage
              adj := (inducedMorphism g X).adj.comp k.adj
              preservesFiniteLimits := comp_preservesFiniteLimits _ _ }, ⟨?_⟩⟩
    exact (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight (inducedMorphismSquare g X) k.inverseImage ≪≫ Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft g.inverseImage a
  · rintro ⟨l, ⟨α⟩⟩
    obtain ⟨k, a, -, -⟩ := exists_morphism_of_localizationSquare g X h l α.symm
    exact ⟨k, ⟨a⟩⟩

end SGA.SGA4.ExposeIV
