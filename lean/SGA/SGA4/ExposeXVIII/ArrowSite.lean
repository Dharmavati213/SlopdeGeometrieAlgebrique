/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.CategoryTheory.Sites.DenseSubsite.SheafEquiv
import Mathlib.CategoryTheory.Sites.CoverLifting
import Mathlib.CategoryTheory.Adjunction.Restrict
import Mathlib.CategoryTheory.Comma.Basic
import Mathlib.CategoryTheory.Limits.Shapes.FiniteLimits

/-!
# SGA 4, Exposé XVIII, 3.1.15: the site of arrows of a morphism of sites

Let `F : D ⥤ C` be the functor `f^*` of a morphism of sites `f` from `C` to `D`. The category `Γ(f)` has as objects
the triples `(U, V, φ)`, where `U` is in `C`, `V` is in `D`, and `φ : U ⟶ F V`. In mathlib this is
`Comma (𝟭 C) F`. A sieve on `(U, V, φ)` is covering if its image in `C` covers `U` (`arrowTopology`).

* 3.1.15.1: the functor `(U, V, φ) ↦ U` gives an equivalence of topoi (`arrowSheafEquiv`).
* 3.1.15.2: `(U, V, φ) ↦ V` has a right adjoint `V ↦ (F V, V, 𝟙)` (`arrowAdjunction`). The first functor is
  cocontinuous, the second one is continuous, and the composite `D ⥤ Γ(f) ⥤ C` is `F`.
* 3.1.15.4: the sheaf `f^* 𝓕` is the sheaf associated to the presheaf `(U, V, φ) ↦ 𝓕(V)`
  (`nonempty_inverseImageArrowIso`).

SGA works with any morphism of sites. Here `D` has finite limits, and `F` respects them.
-/

universe w v₁ v₂ u₁ u₂

open CategoryTheory Limits Opposite

namespace SGA.SGA4.ExposeXVIII

section Site

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D] (F : D ⥤ C)

/-- An object of `Γ(f)`, from an arrow `φ : U ⟶ F V`. -/
abbrev arrowObj {U : C} {V : D} (φ : U ⟶ F.obj V) : Comma (𝟭 C) F := { left := U, right := V, hom := φ }

/-- The image in `C` of the restriction of a sieve is contained in the restriction of the image. -/
theorem functorPushforward_pullback_le {X Y : Comma (𝟭 C) F} (g : Y ⟶ X) (S : Sieve X) :
    (S.pullback g).functorPushforward (Comma.fst (𝟭 C) F) ≤
      (S.functorPushforward (Comma.fst (𝟭 C) F)).pullback g.left := by
  rintro W _ ⟨Z, h, a, hh, rfl⟩
  exact ⟨Z, h ≫ g, a, hh, by simp⟩

variable [HasFiniteLimits D] [PreservesFiniteLimits F]

/-- Let `g : Z ⟶ X` and `f : Y ⟶ X` be arrows of `Γ(f)`. If `w : W ⟶ Y` in `C` and `a : W ⟶ Z` in `C` have the same composite
to `X`, then `w` lifts to an arrow of `Γ(f)` whose composite with `f` factors through `g`. -/
theorem exists_arrow_lift {X Y Z : Comma (𝟭 C) F} (f : Y ⟶ X) (g : Z ⟶ X) {W : C} (w : W ⟶ Y.left) (a : W ⟶ Z.left)
    (h : w ≫ f.left = a ≫ g.left) :
    ∃ (W' : Comma (𝟭 C) F) (b : W' ⟶ Y) (c : W' ⟶ Z) (e : W'.left = W), b.left = eqToHom e ≫ w ∧ b ≫ f = c ≫ g := by
  have hw : (w ≫ Y.hom) ≫ F.map f.right = (a ≫ Z.hom) ≫ F.map g.right := by
    have h1 : f.left ≫ X.hom = Y.hom ≫ F.map f.right := f.w
    have h2 : g.left ≫ X.hom = Z.hom ≫ F.map g.right := g.w
    rw [Category.assoc, ← h1, reassoc_of% h, h2, Category.assoc]
  let sq := (IsPullback.of_hasPullback f.right g.right).map F
  let φ : W ⟶ F.obj (pullback f.right g.right) := sq.lift (w ≫ Y.hom) (a ≫ Z.hom) hw
  let W' : Comma (𝟭 C) F := arrowObj F φ
  let b : W' ⟶ Y :=
    { left := w
      right := pullback.fst f.right g.right
      w := (sq.lift_fst _ _ hw).symm }
  let c : W' ⟶ Z :=
    { left := a
      right := pullback.snd f.right g.right
      w := (sq.lift_snd _ _ hw).symm }
  exact ⟨W', b, c, rfl, (Category.id_comp w).symm, Comma.hom_ext _ _ h pullback.condition⟩

variable (J : GrothendieckTopology C)

/-- XVIII.3.1.15: the topology of `Γ(f)`. A sieve covers `(U, V, φ)` if its image in `C` covers `U`. -/
def arrowTopology : GrothendieckTopology (Comma (𝟭 C) F) where
  sieves X := {S | S.functorPushforward (Comma.fst (𝟭 C) F) ∈ J X.left}
  top_mem' X := by
    have h : (⊤ : Sieve X).functorPushforward (Comma.fst (𝟭 C) F) = ⊤ := Sieve.functorPushforward_top _ _
    show _ ∈ J X.left
    rw [h]
    exact J.top_mem _
  pullback_stable' {X Y} S f hS := by
    refine J.superset_covering ?_ (J.pullback_stable f.left hS)
    rintro W w ⟨Z, g, a, hg, h⟩
    obtain ⟨W', b, c, rfl, hb, hbc⟩ := exists_arrow_lift F f g w a h
    refine ⟨W', b, 𝟙 _, ?_, by simpa using hb.symm⟩
    show S (b ≫ f)
    rw [hbc]
    exact S.downward_closed hg c
  transitive' {X} S hS R hR := by
    refine J.transitive hS _ ?_
    rintro W _ ⟨Z, g, a, hg, rfl⟩
    rw [Sieve.pullback_comp]
    refine J.pullback_stable a (J.superset_covering ?_ (hR hg))
    exact functorPushforward_pullback_le F g R

theorem mem_arrowTopology_iff {X : Comma (𝟭 C) F} (S : Sieve X) :
    S ∈ arrowTopology F J X ↔ S.functorPushforward (Comma.fst (𝟭 C) F) ∈ J X.left := Iff.rfl

/-- XVIII.3.1.15.1, in terms of sites: the functor `(U, V, φ) ↦ U` makes `Γ(f)` a dense subsite of `C`. -/
instance isDenseSubsite_fst : (Comma.fst (𝟭 C) F).IsDenseSubsite (arrowTopology F J) J where
  isCoverDense' := ⟨fun U => by
    have hT : IsTerminal (F.obj (⊤_ D)) := IsTerminal.isTerminalObj F _ terminalIsTerminal
    have h : Sieve.coverByImage (Comma.fst (𝟭 C) F) U = ⊤ := by
      refine (Sieve.id_mem_iff_eq_top).1 ⟨⟨arrowObj F (hT.from U), 𝟙 U, 𝟙 U, Category.id_comp _⟩⟩
    rw [h]
    exact J.top_mem _⟩
  isLocallyFull' := ⟨fun {X Y} u => by
    have h : ((Comma.fst (𝟭 C) F).imageSieve u).functorPushforward (Comma.fst (𝟭 C) F) = ⊤ := by
      let T : Comma (𝟭 C) F := arrowObj F ((IsTerminal.isTerminalObj F _ terminalIsTerminal).from (F.obj (⊤_ D)))
      refine Sieve.id_mem_iff_eq_top.1 ?_
      let sq := (IsPullback.of_hasBinaryProduct' X.right Y.right).map F
      let φ : X.left ⟶ F.obj (X.right ⨯ Y.right) := sq.lift X.hom (u ≫ Y.hom)
        ((IsTerminal.isTerminalObj F _ terminalIsTerminal).hom_ext _ _)
      let Z : Comma (𝟭 C) F := arrowObj F φ
      let b : Z ⟶ X :=
        { left := 𝟙 _
          right := prod.fst
          w := (Category.id_comp _).trans (sq.lift_fst _ _ _).symm }
      let c : Z ⟶ Y :=
        { left := u
          right := prod.snd
          w := (sq.lift_snd _ _ _).symm }
      exact ⟨Z, b, 𝟙 _, ⟨c, (Category.id_comp u).symm⟩, (Category.id_comp _).symm⟩
    rw [h]
    exact J.top_mem _⟩
  isLocallyFaithful' := ⟨fun {X Y} f g hfg => by
    have h : (Sieve.equalizer f g).functorPushforward (Comma.fst (𝟭 C) F) = ⊤ := by
      refine Sieve.id_mem_iff_eq_top.1 ?_
      have hl : f.left = g.left := hfg
      have hw : X.hom ≫ F.map f.right = X.hom ≫ F.map g.right := by
        have h1 : f.left ≫ Y.hom = X.hom ≫ F.map f.right := f.w
        have h2 : g.left ≫ Y.hom = X.hom ≫ F.map g.right := g.w
        rw [← h1, ← h2, hl]
      let lim := isLimitForkMapOfIsLimit F (equalizer.condition f.right g.right) (equalizerIsEqualizer f.right g.right)
      let φ : X.left ⟶ F.obj (equalizer f.right g.right) := Fork.IsLimit.lift lim X.hom hw
      have hφ : φ ≫ F.map (equalizer.ι f.right g.right) = X.hom := Fork.IsLimit.lift_ι' lim X.hom hw
      let Z : Comma (𝟭 C) F := arrowObj F φ
      let b : Z ⟶ X :=
        { left := 𝟙 _
          right := equalizer.ι f.right g.right
          w := (Category.id_comp _).trans hφ.symm }
      refine ⟨Z, b, 𝟙 _, ?_, (Category.id_comp _).symm⟩
      exact Comma.hom_ext _ _ (congrArg (fun r => 𝟙 X.left ≫ r) hl) (equalizer.condition _ _)
    rw [h]
    exact J.top_mem _⟩
  functorPushforward_mem_iff := Iff.rfl

omit [HasFiniteLimits D] [PreservesFiniteLimits F] in
/-- XVIII.3.1.15.2: the functor `V ↦ (F V, V, 𝟙)`. -/
def arrowInverseImage : D ⥤ Comma (𝟭 C) F where
  obj V := arrowObj F (𝟙 (F.obj V))
  map g :=
    { left := F.map g
      right := g
      w := (Category.comp_id _).trans (Category.id_comp _).symm }

omit [HasFiniteLimits D] [PreservesFiniteLimits F] in
/-- XVIII.3.1.15.2: the functor `(U, V, φ) ↦ V` is left adjoint to `V ↦ (F V, V, 𝟙)`. -/
def arrowAdjunction : Comma.snd (𝟭 C) F ⊣ arrowInverseImage F :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun X V =>
        { toFun := fun v =>
            { left := X.hom ≫ F.map v
              right := v
              w := Category.comp_id _ }
          invFun := fun g => g.right
          left_inv := fun _ => rfl
          right_inv := fun g => Comma.hom_ext _ _ (by
            have h : g.left ≫ 𝟙 _ = X.hom ≫ F.map g.right := g.w
            exact h.symm.trans (Category.comp_id _)) rfl }
      homEquiv_naturality_left_symm := fun _ _ => rfl
      homEquiv_naturality_right := fun {X V V'} v v' => Comma.hom_ext _ _ (by
        show X.hom ≫ F.map (v ≫ v') = (X.hom ≫ F.map v) ≫ F.map v'
        rw [Functor.map_comp, Category.assoc]) rfl }

omit [HasFiniteLimits D] [PreservesFiniteLimits F] in
/-- XVIII.3.1.15.3: the composite `D ⥤ Γ(f) ⥤ C` is `F`. -/
theorem arrowInverseImage_comp_fst : arrowInverseImage F ⋙ Comma.fst (𝟭 C) F = F := rfl

variable {J} {K : GrothendieckTopology D}

/-- XVIII.3.1.15.2: `V ↦ (F V, V, 𝟙)` sends covering sieves to covering sieves. -/
theorem coverPreserving_arrowInverseImage (hF : CoverPreserving K J F) :
    CoverPreserving K (arrowTopology F J) (arrowInverseImage F) where
  cover_preserve {V} S hS := by
    show _ ∈ J _
    rw [← Sieve.functorPushforward_comp]
    exact hF.cover_preserve hS

/-- XVIII.3.1.15.2: `(U, V, φ) ↦ V` is cocontinuous ("a comorphism of sites"). -/
theorem isCocontinuous_snd (hF : CoverPreserving K J F) :
    (Comma.snd (𝟭 C) F).IsCocontinuous (arrowTopology F J) K :=
  ((arrowAdjunction F).isCocontinuous_iff_coverPreserving _ _).2 (coverPreserving_arrowInverseImage F hF)

/-- XVIII.3.1.15.2: `V ↦ (F V, V, 𝟙)` is continuous. -/
theorem isContinuous_arrowInverseImage (hF : CoverPreserving K J F) :
    (arrowInverseImage F).IsContinuous K (arrowTopology F J) :=
  have := isCocontinuous_snd F hF
  (arrowAdjunction F).isContinuous_of_isCocontinuous _ _

end Site

section Sheaves

variable {C D : Type w} [SmallCategory C] [SmallCategory D] (F : D ⥤ C) [HasFiniteLimits D]
  [PreservesFiniteLimits F] (J : GrothendieckTopology C) {K : GrothendieckTopology D}

/-- XVIII.3.1.15.1: the sheaves on `Γ(f)` are the same as the sheaves on `C`. A sheaf `G` on `C` goes to the sheaf
`(U, V, φ) ↦ G(U)`. -/
noncomputable def arrowSheafEquiv : Sheaf J (Type w) ≌ Sheaf (arrowTopology F J) (Type w) :=
  (Functor.IsDenseSubsite.sheafEquiv (arrowTopology F J) J (Comma.fst (𝟭 C) F) (Type w)).symm

/-- The value of the equivalence 3.1.15.1 at an object `(U, V, φ)`. -/
theorem arrowSheafEquiv_functor_obj (G : Sheaf J (Type w)) (X : (Comma (𝟭 C) F)ᵒᵖ) :
    ((arrowSheafEquiv F J).functor.obj G).obj.obj X = G.obj.obj (op X.unop.left) := rfl

variable {J}

/-- The functor that sends a sheaf `𝓕` on `D` to the sheaf associated to the presheaf `(U, V, φ) ↦ 𝓕(V)` on `Γ(f)`. -/
noncomputable def arrowInverseImageSheaf : Sheaf K (Type w) ⥤ Sheaf (arrowTopology F J) (Type w) :=
  sheafToPresheaf K (Type w) ⋙ (Functor.whiskeringLeft _ _ (Type w)).obj (Comma.snd (𝟭 C) F).op ⋙
    presheafToSheaf (arrowTopology F J) (Type w)

/-- The functor `arrowInverseImageSheaf` is left adjoint to the direct image along `V ↦ (F V, V, 𝟙)`. -/
noncomputable def arrowInverseImageSheafAdj (hF : CoverPreserving K J F) :
    letI := isContinuous_arrowInverseImage F hF
    arrowInverseImageSheaf F (J := J) (K := K) ⊣
      (arrowInverseImage F).sheafPushforwardContinuous (Type w) K (arrowTopology F J) :=
  letI := isContinuous_arrowInverseImage F hF
  (((arrowAdjunction F).op.whiskerLeft (Type w)).comp
    (sheafificationAdjunction (arrowTopology F J) (Type w))).restrictFullyFaithful
      (iC := sheafToPresheaf K (Type w)) (iD := 𝟭 (Sheaf (arrowTopology F J) (Type w)))
      (fullyFaithfulSheafToPresheaf K (Type w)) (Functor.FullyFaithful.id _) (Iso.refl _) (Iso.refl _)

/-- XVIII.3.1.15.4: let `fL` be the inverse image functor `f^*`, that is, a left adjoint of the direct image. For a sheaf `𝓕` on `D`,
the sheaf `(U, V, φ) ↦ (f^* 𝓕)(U)` is the sheaf associated to the presheaf `(U, V, φ) ↦ 𝓕(V)`. The isomorphism is natural
in `𝓕`. The sites are small, and the sheaves are sheaves of sets. -/
theorem nonempty_inverseImageArrowIso (hF : CoverPreserving K J F) [F.IsContinuous K J]
    {fL : Sheaf K (Type w) ⥤ Sheaf J (Type w)} (adj : fL ⊣ F.sheafPushforwardContinuous (Type w) K J) :
    Nonempty (fL ⋙ (arrowSheafEquiv F J).functor ≅ arrowInverseImageSheaf F (J := J) (K := K)) := by
  have := isContinuous_arrowInverseImage F hF
  let E := arrowSheafEquiv F J
  -- the direct image of `f` is the equivalence, followed by the direct image along `V ↦ (F V, V, 𝟙)`
  let i : F.sheafPushforwardContinuous (Type w) K J ≅
      E.functor ⋙ (arrowInverseImage F).sheafPushforwardContinuous (Type w) K (arrowTopology F J) :=
    Iso.refl _
  let a : arrowInverseImageSheaf F (J := J) (K := K) ⋙ E.inverse ⊣ F.sheafPushforwardContinuous (Type w) K J :=
    ((arrowInverseImageSheafAdj F hF).comp E.symm.toAdjunction).ofNatIsoRight i.symm
  exact ⟨Functor.isoWhiskerRight (adj.leftAdjointUniq a) E.functor ≪≫ Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ E.counitIso ≪≫ Functor.rightUnitor _⟩

end Sheaves

end SGA.SGA4.ExposeXVIII
