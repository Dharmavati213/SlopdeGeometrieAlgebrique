/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.CategoryTheory.Comma.Over.Pullback
import StacksFrontier.CategoryTheory.Sites.Topos.PresheafLocalization
import SGA.SGA4.ExposeIV.Topoi

/-!
# SGA 4 III 5.2–5.5: the site `C/X` for a presheaf `X`

`C` is a small category with a topology `J`, and `X` is a presheaf of sets on `C`. The objects of
`C/X` are the maps from objects of `C` to `X`. In Lean `C/X` is `CostructuredArrow yoneda X`, and
`j_X : C/X → C` is `CostructuredArrow.proj yoneda X`. The topology of `C/X` is
`j_X.restrictedTopology J`. The associated sheaf of `X` is `aX`.

* `mem_localized_iff`: 5.2 (1).
* `localized_isContinuous`, `localized_isCocontinuous`: 5.2 (2).
* `mem_localized_map_iff`: 5.2 (3).
* `localizedEquivalence`, `localizedShriekAdjunction`, `restrictionIso`: 5.4 and 5.5 (3).
* `localizedInverseIso`, `localizedSheafificationIso`: 5.5 (1).

SGA has sites that are not small. 5.5 (2) is not here.
-/

universe w

open CategoryTheory Limits Opposite

namespace SGA.SGA4.ExposeIII

variable {C : Type w} [SmallCategory C] (J : GrothendieckTopology C) (X : Cᵒᵖ ⥤ Type w)

/-- The functor `j_X : C/X → C`. -/
abbrev localizedForget : CostructuredArrow (yoneda (C := C)) X ⥤ C :=
  CostructuredArrow.proj yoneda X

/-- The topology of `C/X`. -/
abbrev localizedTopology : GrothendieckTopology (CostructuredArrow (yoneda (C := C)) X) :=
  (localizedForget X).restrictedTopology J

/-- III.5.2 (1): a sieve of `C/X` is covering if and only if its image in `C` is covering. -/
theorem mem_localized_iff (Z : CostructuredArrow (yoneda (C := C)) X) (S : Sieve Z) :
    S ∈ localizedTopology J X Z ↔ S.functorPushforward (localizedForget X) ∈ J Z.left :=
  Stacks.Sites.PresheafLocalization.mem_restrictedTopology_iff X J Z S

/-- III.5.2 (3): let `m : Y → X` be a map of presheaves. The topology of `C/Y` is also induced by
the functor `j_m : C/Y → C/X`: a sieve of `C/Y` is covering if and only if its image in `C/X` is. -/
theorem mem_localized_map_iff {Y : Cᵒᵖ ⥤ Type w} (m : Y ⟶ X)
    (Z : CostructuredArrow (yoneda (C := C)) Y) (S : Sieve Z) :
    S ∈ localizedTopology J Y Z ↔ S.functorPushforward (CostructuredArrow.map m) ∈
      localizedTopology J X ((CostructuredArrow.map m).obj Z) := by
  rw [mem_localized_iff, mem_localized_iff]
  exact Iff.of_eq (congrArg (· ∈ J Z.left) (Sieve.functorPushforward_comp
    (CostructuredArrow.map m) (localizedForget X) S))

/-- The associated sheaf of `X`. -/
noncomputable abbrev assocSheaf : Sheaf J (Type w) := (presheafToSheaf J (Type w)).obj X

/-- The functor `C/X → C/aX`. -/
noncomputable abbrev localizedUnit : CostructuredArrow (yoneda (C := C)) X ⥤
    CostructuredArrow (yoneda (C := C)) (assocSheaf J X).obj :=
  CostructuredArrow.map (toSheafify J X)

/-- III.5.2 (2): the functor `j_X` is continuous. -/
instance localized_isContinuous : (localizedForget X).IsContinuous (localizedTopology J X) J := by
  obtain ⟨-, -, h, -⟩ :=
    (assocSheaf J X).property.exists_sheafEquivalence_costructuredArrow_yoneda
  have h' : (localizedUnit J X).IsContinuous (localizedTopology J X)
      (localizedTopology J (assocSheaf J X).obj) := inferInstance
  exact Functor.isContinuous_comp (localizedUnit J X) (localizedForget (assocSheaf J X).obj)
    (localizedTopology J X) (localizedTopology J (assocSheaf J X).obj) J

/-- III.5.2 (2): the functor `j_X` is cocontinuous. -/
instance localized_isCocontinuous :
    (localizedForget X).IsCocontinuous (localizedTopology J X) J := by
  obtain ⟨-, -, -, h, -⟩ :=
    (assocSheaf J X).property.exists_sheafEquivalence_costructuredArrow_yoneda
  have h' : (localizedUnit J X).IsCocontinuous (localizedTopology J X)
      (localizedTopology J (assocSheaf J X).obj) := inferInstance
  exact isCocontinuous_comp (localizedUnit J X) (localizedForget (assocSheaf J X).obj)
    (localizedTopology J X) (localizedTopology J (assocSheaf J X).obj)

/-- III.5.4: the sheaves on `C/X` are equivalent to the sheaves on `C` with a map to `aX`. -/
noncomputable def localizedEquivalence :
    Sheaf (localizedTopology J X) (Type w) ≌ Over (assocSheaf J X) :=
  (Stacks.Sites.PresheafLocalization.sheafEquiv J (toSheafify J X) (Type w)).trans
    (assocSheaf J X).property.sheafEquivalenceCostructuredArrowYoneda.equivalence

/-- The restriction `j_X^*` of sheaves on `C` to `C/X`. -/
noncomputable abbrev localizedRestriction :
    Sheaf J (Type w) ⥤ Sheaf (localizedTopology J X) (Type w) :=
  (localizedForget X).sheafPushforwardContinuous (Type w) (localizedTopology J X) J

/-- III.5.4 and III.5.5 (3): the equivalence, followed by the functor that forgets the map to `aX`,
is left adjoint to the restriction `j_X^*`. So it is `j_{X!}`. -/
noncomputable def localizedShriekAdjunction :
    (localizedEquivalence J X).functor ⋙ Over.forget (assocSheaf J X) ⊣ localizedRestriction J X :=
  (Stacks.Sites.PresheafLocalization.sheafEquiv J (toSheafify J X) (Type w)).toAdjunction.comp
    (assocSheaf J X).property.sheafEquivalenceCostructuredArrowYoneda.shriek

/-- III.5.4, last assertion, and III.5.5 (3): the restriction to `C/X`, followed by the equivalence,
is the functor `F ↦ (F × aX → aX)`. -/
noncomputable def restrictionIso : localizedRestriction J X ⋙ (localizedEquivalence J X).functor ≅
    toOver (assocSheaf J X) :=
  (((localizedEquivalence J X).symm.toAdjunction.comp (localizedShriekAdjunction J X)).ofNatIsoLeft
    ((Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (localizedEquivalence J X).counitIso _ ≪≫
      Functor.leftUnitor _)).rightAdjointUniq (forgetAdjToOver (assocSheaf J X))

/-- Let `m : X → Y` be a map of presheaves, and `T → Y` another one. A section over `(U, s)`,
`s ∈ X(U)`, of the base change of `T → Y` along `m` gives a section over `(U, m(s))` of `T → Y`. -/
noncomputable def pullbackRestrictionHom {X Y : Cᵒᵖ ⥤ Type w} (m : X ⟶ Y) :
    Over.pullback m ⋙ (overEquivPresheafCostructuredArrow X).functor ⟶
      (overEquivPresheafCostructuredArrow Y).functor ⋙
        (Functor.whiskeringLeft _ _ (Type w)).obj (CostructuredArrow.map m).op where
  app T :=
    { app := fun s ↦ ↾fun (p : OverPresheafAux.OverArrows (pullback.snd T.hom m) s.unop.hom) ↦
        (⟨(pullback.fst T.hom m).app _ p.val, ⟨by
          have h₁ := congr_arg (fun t : pullback T.hom m ⟶ Y ↦ t.app (op s.unop.left) p.val)
            (pullback.condition (f := T.hom) (g := m))
          have h₂ := p.app_val
          refine h₁.trans ?_
          change m.app _ ((pullback.snd T.hom m).app _ p.val) = _
          rw [h₂, yonedaEquiv_comp]⟩⟩ : OverPresheafAux.OverArrows T.hom (s.unop.hom ≫ m))
      naturality := fun s s' f ↦ by
        ext p
        refine OverPresheafAux.OverArrows.ext ?_
        exact congr_arg (fun t : (pullback T.hom m).obj (op s.unop.left) ⟶
          T.left.obj (op s'.unop.left) ↦ t p.val)
          ((pullback.fst T.hom m).naturality f.unop.left.op) }
  naturality T T' f := by
    ext s p
    refine OverPresheafAux.OverArrows.ext ?_
    exact congr_arg (fun t : pullback T.hom m ⟶ T'.left ↦ t.app (op s.unop.left) p.val)
      (pullback.lift_fst (f := T'.hom) (g := m) (pullback.fst T.hom m ≫ f.left)
        (pullback.snd T.hom m) (by rw [Category.assoc, Over.w, pullback.condition]))

/-- The map `pullbackRestrictionHom` is an isomorphism: the sections over `(U, s)` of the base
change are the sections over `(U, m(s))` of `T → Y`. -/
noncomputable def pullbackRestrictionIso {X Y : Cᵒᵖ ⥤ Type w} (m : X ⟶ Y) :
    Over.pullback m ⋙ (overEquivPresheafCostructuredArrow X).functor ≅
      (overEquivPresheafCostructuredArrow Y).functor ⋙
        (Functor.whiskeringLeft _ _ (Type w)).obj (CostructuredArrow.map m).op :=
  have h (T : Over Y) (s : (CostructuredArrow yoneda X)ᵒᵖ) :
      IsIso (((pullbackRestrictionHom m).app T).app s) := by
    rw [isIso_iff_bijective]
    have hp := (IsPullback.of_hasPullback T.hom m).map ((evaluation _ _).obj (op s.unop.left))
    have hp' := (Types.isPullback_iff _ _ _ _).1 hp
    constructor
    · intro p q hpq
      refine OverPresheafAux.OverArrows.ext (hp'.2.1 _ _ ⟨?_, ?_⟩)
      · exact congrArg OverPresheafAux.OverArrows.val hpq
      · exact p.app_val.trans q.app_val.symm
    · intro t
      obtain ⟨p, hp₁, hp₂⟩ := hp'.2.2 t.val (yonedaEquiv s.unop.hom) (by
        refine t.app_val.trans ?_
        exact yonedaEquiv_comp _ _)
      exact ⟨(⟨p, ⟨hp₂⟩⟩ : OverPresheafAux.OverArrows (pullback.snd T.hom m) s.unop.hom),
        OverPresheafAux.OverArrows.ext hp₁⟩
  have h' (T : Over Y) : IsIso ((pullbackRestrictionHom m).app T) := NatIso.isIso_of_isIso_app _
  have : IsIso (pullbackRestrictionHom m) := NatIso.isIso_of_isIso_app _
  asIso (pullbackRestrictionHom m)

/-- III.5.5 (1): the equivalence and the inclusions of sheaves in presheaves. The presheaf on `C/X`
of a sheaf `F → aX` is the presheaf of the base change of `F → aX` along `X → aX`. -/
noncomputable def localizedInverseIso :
    (localizedEquivalence J X).inverse ⋙ sheafToPresheaf (localizedTopology J X) (Type w) ≅
      Over.post (X := assocSheaf J X) (sheafToPresheaf J (Type w)) ⋙
        Over.pullback (toSheafify J X) ⋙ (overEquivPresheafCostructuredArrow X).functor :=
  Functor.isoWhiskerRight
      (assocSheaf J X).property.sheafEquivalenceCostructuredArrowYoneda.fibers
      ((Functor.whiskeringLeft _ _ (Type w)).obj (localizedUnit J X).op) ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (pullbackRestrictionIso (toSheafify J X)).symm

/-- III.5.5 (1): the equivalences on presheaves and on sheaves commute with the associated sheaf
functors of `C/X` and of `C`. -/
noncomputable def localizedSheafificationIso :
    presheafToSheaf (localizedTopology J X) (Type w) ⋙ (localizedEquivalence J X).functor ≅
      (overEquivPresheafCostructuredArrow X).inverse ⋙
        Over.post (X := X) (presheafToSheaf J (Type w)) :=
  let adj₁ : presheafToSheaf (localizedTopology J X) (Type w) ⋙ (localizedEquivalence J X).functor ⊣
      (localizedEquivalence J X).inverse ⋙ sheafToPresheaf (localizedTopology J X) (Type w) :=
    (sheafificationAdjunction (localizedTopology J X) (Type w)).comp
      (localizedEquivalence J X).toAdjunction
  let adj₂ : Over.post (X := X) (presheafToSheaf J (Type w)) ⊣
      Over.post (X := assocSheaf J X) (sheafToPresheaf J (Type w)) ⋙
        Over.pullback (toSheafify J X) :=
    Over.postAdjunctionLeft (sheafificationAdjunction J (Type w))
  let adj₃ : (overEquivPresheafCostructuredArrow X).inverse ⋙
      Over.post (X := X) (presheafToSheaf J (Type w)) ⊣
      (Over.post (X := assocSheaf J X) (sheafToPresheaf J (Type w)) ⋙
        Over.pullback (toSheafify J X)) ⋙ (overEquivPresheafCostructuredArrow X).functor :=
    (overEquivPresheafCostructuredArrow X).symm.toAdjunction.comp adj₂
  adj₁.leftAdjointUniq (adj₃.ofNatIsoRight
    (Functor.associator _ _ _ ≪≫ (localizedInverseIso J X).symm))

end SGA.SGA4.ExposeIII
