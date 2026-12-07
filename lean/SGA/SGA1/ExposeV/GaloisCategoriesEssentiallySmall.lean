/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeV.GaloisCategories
import SGA.SGA1.ExposeV.GaloisEquivalence

/-!
# SGA 1, Exposé V, §5: essentially small Galois categories

`SGA.SGA1.ExposeV.GaloisCategories` states V.5.9 and the constructions of V.5.11 involving the
fundamental pro-group `Π` for a *small* Galois category `D` (`D : Type u₂` with morphisms in
`Type u₂`, fibre functor with values in `FintypeCat.{u₂}`): the fundamental pro-object `P_F` and
`Π` are the pro-objects corresponding (V.5.2) to the profinite `π`-spaces `π = Aut F` with the
regular and the conjugation action, and `Aut F` is a profinite space of the universe `u₂` of the
morphisms only if the objects of `D` lie in `Type u₂` too.

SGA's Galois categories are the categories equivalent to `𝒞(π)` for a profinite group `π` of the
universe, so they are essentially small, but not small (`FEt S` is not). Here the restriction is
removed: for a Galois category `C : Type u₁` with morphisms in `Type u₂` which is essentially
small (`[EssentiallySmall.{u₂} C]`) and a fibre functor `F : C ⥤ FintypeCat.{u₂}`:

* the small model `SmallModel C` of mathlib is a small Galois category
  (`galoisCategory_smallModel`) with the fibre functor `smallModelFiberFunctor F`, to which V.5.9
  and V.5.11 apply verbatim; `π_F` is unchanged (`autSmallModelFiberFunctorEquiv`), the
  fundamental groupoids are equivalent (`fiberFunctorsSmallModelEquivalence`) and so are the
  categories of pro-objects (`proSmallModelEquivalence`);
* V.5.1, V.5.11 for `C` itself: the fundamental pro-object `fundamentalProObjectOfEssentiallySmall`
  pro-representing `F`, the fundamental pro-group `fundamentalProGroupOfEssentiallySmall` (a
  pro-group of `C`: `fundamentalProGroupOfEssentiallySmallRepresentableBy`), its action on the
  pro-objects of `C`, and `F(Π) ≅ π_F` (`fundamentalProGroupOfEssentiallySmallFiberMulEquiv`);
* V.5.9 for `C` itself: `Pro C` is equivalent to the category of profinite local systems on the
  fundamental groupoid of `C` (`proEquivalenceProfiniteLocalSystemsAt`).

The remaining statements of V.5.11 (Galois objects and open normal subgroups, principal
homogeneous objects, the objects `E_C`) were already proved for arbitrary Galois categories.

Essential smallness cannot be dropped in mathlib's universe-polymorphic setting: for a profinite
group `π : Type u₁` with more than `u₂`-many open subgroups (e.g. `(ℤ/2)^I`, `I : Type u₁` not
`u₂`-small), `ContAction FintypeCat.{u₂} π` is a `GaloisCategory` whose forgetful fibre functor
is not pro-representable by a pro-object indexed by a `u₂`-small category (a connected object
would be a quotient of a connected component of one of its `u₂`-many terms, and there are
`u₁`-many non-isomorphic connected objects), so it has no fundamental pro-object. Such
categories do not occur in SGA.

Not transported (it holds for the small model): the functoriality of `F(Π) ≅ π_F` in `F`
(`fundamentalProGroupFiberIso`).
-/

universe u₁ u₂ w

namespace SGA.SGA1.ExposeV

open CategoryTheory Limits PreGaloisCategory Functor Opposite ContAction
open scoped FintypeCatDiscrete

/-- Being a fibre functor is invariant under isomorphism of functors. -/
instance isClosedUnderIsomorphisms_fiberFunctor {C : Type u₁} [Category.{u₂} C]
    [PreGaloisCategory C] :
    ObjectProperty.IsClosedUnderIsomorphisms (fun G : C ⥤ FintypeCat.{w} ↦ FiberFunctor G) where
  of_iso e h := @fiberFunctor_of_natIso _ _ _ _ _ h e

variable {C : Type u₁} [Category.{u₂} C] [GaloisCategory C] [EssentiallySmall.{u₂} C]

/-- V.5.1: the small model of an essentially small Galois category is a (small) Galois
category. -/
instance galoisCategory_smallModel : GaloisCategory (SmallModel.{u₂} C) :=
  galoisCategory_of_equiv (equivSmallModel.{u₂} C).symm

section FiberFunctor

variable (F : C ⥤ FintypeCat.{w})

/-- The fibre functor of the small model of `C` induced by a fibre functor `F` of `C`. -/
noncomputable def smallModelFiberFunctor : SmallModel.{u₂} C ⥤ FintypeCat.{w} :=
  (equivSmallModel.{u₂} C).inverse ⋙ F

instance fiberFunctor_smallModelFiberFunctor [FiberFunctor F] :
    FiberFunctor (smallModelFiberFunctor F) :=
  fiberFunctor_comp_equivalence (equivSmallModel.{u₂} C).symm F

/-- `F` is the composite of `C ≌ SmallModel C` and the fibre functor induced by `F`. -/
noncomputable def equivSmallModelCompSmallModelFiberFunctorIso :
    (equivSmallModel.{u₂} C).functor ⋙ smallModelFiberFunctor F ≅ F :=
  (equivSmallModel.{u₂} C).funInvIdAssoc F

/-- The fundamental group `π_F` of an essentially small Galois category at `F` is the fundamental
group of its small model at the induced fibre functor, as a topological group. -/
noncomputable def autSmallModelFiberFunctorEquiv [FiberFunctor F] :
    Aut F ≃ₜ* Aut (smallModelFiberFunctor F) :=
  autContinuousMulEquiv (equivSmallModel.{u₂} C).inverse (Iso.refl _)

lemma autSmallModelFiberFunctorEquiv_hom [FiberFunctor F] (σ : Aut F) :
    (autSmallModelFiberFunctorEquiv F σ).hom =
      Functor.whiskerLeft (equivSmallModel.{u₂} C).inverse σ.hom := by
  ext X : 2
  change 𝟙 _ ≫ σ.hom.app _ ≫ 𝟙 _ = σ.hom.app _
  simp

variable (C) in
/-- After V.5.7: the fundamental groupoid of an essentially small Galois category is equivalent
to that of its small model, by `F ↦ smallModelFiberFunctor F`. -/
noncomputable def fiberFunctorsSmallModelEquivalence :
    FiberFunctors.{u₁, u₂, w} C ≌ FiberFunctors.{u₂, u₂, w} (SmallModel.{u₂} C) :=
  (equivSmallModel.{u₂} C).congrLeft.congrFullSubcategory (by
    ext G
    refine ⟨fun (h : FiberFunctor (smallModelFiberFunctor G)) ↦ ?_, fun (h : FiberFunctor G) ↦
      (inferInstance : FiberFunctor (smallModelFiberFunctor G))⟩
    have := fiberFunctor_comp_equivalence (equivSmallModel.{u₂} C) (smallModelFiberFunctor G)
    exact fiberFunctor_of_natIso (equivSmallModelCompSmallModelFiberFunctorIso G))

lemma fiberFunctorsSmallModelEquivalence_functor_obj (G : FiberFunctors.{u₁, u₂, w} C) :
    ((fiberFunctorsSmallModelEquivalence C).functor.obj G).obj = smallModelFiberFunctor G.obj :=
  rfl

end FiberFunctor

/-! ### V.5.1, V.5.11: the fundamental pro-object and pro-group -/

section ProObjects

variable (F : C ⥤ FintypeCat.{u₂}) [FiberFunctor F]

variable (C) in
/-- The pro-objects of an essentially small category are those of its small model. -/
noncomputable abbrev proSmallModelEquivalence : Pro C ≌ Pro (SmallModel.{u₂} C) :=
  Pro.congr (equivSmallModel.{u₂} C)

/-- V.5.1: the fundamental pro-object `P_F` of a fibre functor `F` of an essentially small Galois
category `C`: the pro-object of `C` corresponding to the fundamental pro-object
(`fundamentalProObject`) of the small model of `C`. -/
noncomputable def fundamentalProObjectOfEssentiallySmall : Pro C :=
  (proSmallModelEquivalence C).inverse.obj (fundamentalProObject (smallModelFiberFunctor F))

/-- V.5.1: `P_F` pro-represents `F`. -/
noncomputable def fundamentalProObjectOfEssentiallySmallIso :
    F ⋙ FintypeCat.incl ≅
      (Pro.coyoneda C).obj (op (fundamentalProObjectOfEssentiallySmall F)) :=
  (Functor.isoWhiskerRight (equivSmallModelCompSmallModelFiberFunctorIso F)
      FintypeCat.incl).symm ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (equivSmallModel.{u₂} C).functor
      (fundamentalProObjectIso (smallModelFiberFunctor F)) ≪≫
    (Pro.coyonedaObjCongrInverseObjIso (equivSmallModel.{u₂} C) _).symm

lemma isFundamentalProObject_fundamentalProObjectOfEssentiallySmall :
    IsFundamentalProObject (fundamentalProObjectOfEssentiallySmall F) :=
  ⟨F, inferInstance, ⟨fundamentalProObjectOfEssentiallySmallIso F⟩⟩

/-- V.5.11: the fundamental pro-group `Π` of an essentially small Galois category `C`, the
pro-object of `C` corresponding to the fundamental pro-group (`fundamentalProGroup`) of the small
model of `C`. -/
noncomputable def fundamentalProGroupOfEssentiallySmall : Pro C :=
  (proSmallModelEquivalence C).inverse.obj (fundamentalProGroup (smallModelFiberFunctor F))

/-- V.5.11: the group structure of the fundamental pro-group: the groups `Hom(Q, Π)`, natural in
the pro-object `Q` of `C`. -/
noncomputable def fundamentalProGroupGrpOfEssentiallySmall : (Pro C)ᵒᵖ ⥤ GrpCat.{u₂} :=
  (proSmallModelEquivalence C).functor.op ⋙ fundamentalProGroupGrp (smallModelFiberFunctor F)

/-- V.5.11: `Π` is a pro-group of `C`: it represents the group-valued functor
`fundamentalProGroupGrpOfEssentiallySmall F`. -/
noncomputable def fundamentalProGroupOfEssentiallySmallRepresentableBy :
    (fundamentalProGroupGrpOfEssentiallySmall F ⋙ forget _).RepresentableBy
      (fundamentalProGroupOfEssentiallySmall F) where
  homEquiv := ((proSmallModelEquivalence C).toAdjunction.homEquiv _ _).symm.trans
    (fundamentalProGroupRepresentableBy (smallModelFiberFunctor F)).homEquiv
  homEquiv_comp f g :=
    (congrArg (fundamentalProGroupRepresentableBy (smallModelFiberFunctor F)).homEquiv
      ((proSmallModelEquivalence C).toAdjunction.homEquiv_naturality_left_symm f g)).trans
      ((fundamentalProGroupRepresentableBy (smallModelFiberFunctor F)).homEquiv_comp _ _)

/-- V.5.11: `F(Π) ≅ π_F`: the group `Hom(P_F, Π)` is isomorphic to `π_F = Aut F`. -/
noncomputable def fundamentalProGroupOfEssentiallySmallFiberMulEquiv :
    (fundamentalProGroupGrpOfEssentiallySmall F).obj
      (op (fundamentalProObjectOfEssentiallySmall F)) ≃* Aut F :=
  (((fundamentalProGroupGrp (smallModelFiberFunctor F)).mapIso
    ((proSmallModelEquivalence C).counitIso.app
      (fundamentalProObject (smallModelFiberFunctor F))).op).groupIsoToMulEquiv.symm.trans
    (fundamentalProGroupFiberMulEquiv (smallModelFiberFunctor F))).trans
      (autSmallModelFiberFunctorEquiv F).symm.toMulEquiv

/-- V.5.11: the fundamental pro-group acts on every pro-object `X` of `C`, in terms of points:
for every pro-object `Q`, the group `Hom(Q, Π)` acts on `Hom(Q, X)`. It is the action
`fundamentalProGroupAction` for the small model, transported along `Pro C ≌ Pro (SmallModel C)`
(`functor_map_fundamentalProGroupActionOfEssentiallySmall_smul`). -/
noncomputable instance fundamentalProGroupActionOfEssentiallySmall (Q X : Pro C) :
    MulAction ((fundamentalProGroupGrpOfEssentiallySmall F).obj (op Q)) (Q ⟶ X) :=
  letI : MulAction ((fundamentalProGroupGrpOfEssentiallySmall F).obj (op Q))
      ((proSmallModelEquivalence C).functor.obj Q ⟶ (proSmallModelEquivalence C).functor.obj X) :=
    fundamentalProGroupAction (smallModelFiberFunctor F) _ _
  (proSmallModelEquivalence C).fullyFaithfulFunctor.homEquiv.mulAction _

lemma functor_map_fundamentalProGroupActionOfEssentiallySmall_smul {Q X : Pro C}
    (f : (fundamentalProGroupGrpOfEssentiallySmall F).obj (op Q)) (u : Q ⟶ X) :
    (proSmallModelEquivalence C).functor.map (f • u) =
      (show (fundamentalProGroupGrp (smallModelFiberFunctor F)).obj
        (op ((proSmallModelEquivalence C).functor.obj Q)) from f) •
        (proSmallModelEquivalence C).functor.map u :=
  (proSmallModelEquivalence C).fullyFaithfulFunctor.homEquiv.apply_symm_apply _

/-- V.5.11: the action `Π × X → X` is natural in the pro-object `Q` of points. -/
lemma comp_fundamentalProGroupActionOfEssentiallySmall_smul {Q Q' X : Pro C} (φ : Q' ⟶ Q)
    (f : (fundamentalProGroupGrpOfEssentiallySmall F).obj (op Q)) (u : Q ⟶ X) :
    φ ≫ (f • u) = ((fundamentalProGroupGrpOfEssentiallySmall F).map φ.op f) • (φ ≫ u) :=
  (proSmallModelEquivalence C).functor.map_injective (by
    rw [Functor.map_comp, functor_map_fundamentalProGroupActionOfEssentiallySmall_smul,
      functor_map_fundamentalProGroupActionOfEssentiallySmall_smul, Functor.map_comp]
    exact comp_fundamentalProGroupAction_smul (smallModelFiberFunctor F) _ _ _)

/-- V.5.11: for every morphism `g : X ⟶ Y` of pro-objects of `C`, the square formed by the
actions `Π × X → X`, `Π × Y → Y` commutes. -/
lemma fundamentalProGroupActionOfEssentiallySmall_smul_comp {Q X Y : Pro C}
    (f : (fundamentalProGroupGrpOfEssentiallySmall F).obj (op Q)) (u : Q ⟶ X) (g : X ⟶ Y) :
    (f • u) ≫ g = f • (u ≫ g) :=
  (proSmallModelEquivalence C).functor.map_injective (by
    rw [Functor.map_comp, functor_map_fundamentalProGroupActionOfEssentiallySmall_smul,
      functor_map_fundamentalProGroupActionOfEssentiallySmall_smul, Functor.map_comp]
    exact fundamentalProGroupAction_smul_comp (smallModelFiberFunctor F) _ _ _)

end ProObjects

/-! ### V.5.9: pro-objects as profinite local systems -/

section ProLocalSystems

variable (F : C ⥤ FintypeCat.{u₂}) [FiberFunctor F]

/-- V.5.9 for an essentially small Galois category `C`: the category of pro-objects of `C` is
equivalent to the category of profinite local systems on the fundamental groupoid of the small
model of `C`, which is equivalent to the fundamental groupoid of `C`
(`fiberFunctorsSmallModelEquivalence`). -/
noncomputable def proEquivalenceProfiniteLocalSystemsSmallModel :
    Pro C ≌ ProfiniteLocalSystems (SmallModel.{u₂} C) (smallModelFiberFunctor F) :=
  (proSmallModelEquivalence C).trans
    (toProfiniteLocalSystems (smallModelFiberFunctor F)).asEquivalence

/-- V.5.9: a local system `ξ` of topological spaces on the fundamental groupoid of a Galois
category `C` is profinite (at the fibre functor `F`) if `ξ(F)` is compact, Hausdorff and totally
disconnected and the operation `π_F × ξ(F) → ξ(F)` is continuous. For a small category this is
`IsProfiniteLocalSystem` (`isProfiniteLocalSystem_iff`). -/
def IsProfiniteLocalSystemAt (ξ : FiberFunctors.{u₁, u₂, u₂} C ⥤ TopCat.{u₂}) : Prop :=
  CompactSpace (ξ.obj ⟨F, inferInstance⟩) ∧ T2Space (ξ.obj ⟨F, inferInstance⟩) ∧
    TotallyDisconnectedSpace (ξ.obj ⟨F, inferInstance⟩) ∧
    Continuous fun p : Aut F × ξ.obj ⟨F, inferInstance⟩ ↦
      ξ.map (ObjectProperty.homMk p.1.hom : (⟨F, inferInstance⟩ : FiberFunctors C) ⟶
        ⟨F, inferInstance⟩) p.2

omit [EssentiallySmall.{u₂} C] in
lemma isProfiniteLocalSystem_iff {D : Type u₂} [SmallCategory D] [GaloisCategory D]
    (F : D ⥤ FintypeCat.{u₂}) [FiberFunctor F]
    (ξ : FiberFunctors.{u₂, u₂, u₂} D ⥤ TopCat.{u₂}) :
    IsProfiniteLocalSystem D F ξ ↔ IsProfiniteLocalSystemAt F ξ :=
  and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl
    ⟨fun h ↦ @ContinuousSMul.continuous_smul _ _
        (topGroupoidAction ξ (baseFiberFunctor D F)).toSMul _ _ h,
      fun h ↦ @ContinuousSMul.mk _ _ (topGroupoidAction ξ (baseFiberFunctor D F)).toSMul _ _ h⟩))

omit [EssentiallySmall.{u₂} C] in
instance isClosedUnderIsomorphisms_isProfiniteLocalSystemAt :
    ObjectProperty.IsClosedUnderIsomorphisms (IsProfiniteLocalSystemAt F) where
  of_iso {ξ ξ'} θ := by
    rintro ⟨h₁, h₂, h₃, h₄⟩
    let B : FiberFunctors.{u₁, u₂, u₂} C := ⟨F, inferInstance⟩
    let h : ξ.obj B ≃ₜ ξ'.obj B := TopCat.homeoOfIso (θ.app B)
    refine ⟨h.compactSpace, h.symm.isEmbedding.t2Space, h.totallyDisconnectedSpace, ?_⟩
    have key (p : Aut F × ξ'.obj B) :
        ξ'.map (ObjectProperty.homMk p.1.hom : B ⟶ B) p.2 =
          h (ξ.map (ObjectProperty.homMk p.1.hom : B ⟶ B) (h.symm p.2)) := by
      have := congrArg (fun k ↦ k (h.symm p.2))
        (θ.hom.naturality (ObjectProperty.homMk p.1.hom : B ⟶ B))
      simp only [ConcreteCategory.comp_apply] at this
      rw [show h (ξ.map (ObjectProperty.homMk p.1.hom : B ⟶ B) (h.symm p.2)) = _ from this]
      exact congrArg _ (h.apply_symm_apply p.2).symm
    exact (continuous_congr key).mpr
      (h.continuous.comp (h₄.comp (continuous_fst.prodMk (h.symm.continuous.comp continuous_snd))))

/-- V.5.9: the category of profinite local systems on the fundamental groupoid of `C`. -/
abbrev ProfiniteLocalSystemsAt : Type _ :=
  ObjectProperty.FullSubcategory (IsProfiniteLocalSystemAt F)

/-- The profinite local systems on the fundamental groupoid of an essentially small Galois
category `C` are those on the (equivalent) fundamental groupoid of its small model, by
composition with `fiberFunctorsSmallModelEquivalence C`. -/
noncomputable def profiniteLocalSystemsSmallModelEquivalence :
    ProfiniteLocalSystems (SmallModel.{u₂} C) (smallModelFiberFunctor F) ≌
      ProfiniteLocalSystemsAt F :=
  (fiberFunctorsSmallModelEquivalence.{u₁, u₂, u₂} C).symm.congrLeft.congrFullSubcategory (by
    ext η
    rw [isProfiniteLocalSystem_iff]
    refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl ?_))
    let B' : FiberFunctors.{u₂, u₂, u₂} (SmallModel.{u₂} C) :=
      ⟨smallModelFiberFunctor F, inferInstance⟩
    let α := autSmallModelFiberFunctorEquiv F
    have key (σ : Aut F) (x : η.obj B') :
        η.map ((fiberFunctorsSmallModelEquivalence.{u₁, u₂, u₂} C).functor.map
          (ObjectProperty.homMk σ.hom : (⟨F, inferInstance⟩ : FiberFunctors C) ⟶
            ⟨F, inferInstance⟩)) x =
        η.map (ObjectProperty.homMk (α σ).hom : B' ⟶ B') x := by
      rw [autSmallModelFiberFunctorEquiv_hom]
      rfl
    have e₁ : (fun p : Aut F × η.obj B' ↦
        η.map ((fiberFunctorsSmallModelEquivalence.{u₁, u₂, u₂} C).functor.map
          (ObjectProperty.homMk p.1.hom : (⟨F, inferInstance⟩ : FiberFunctors C) ⟶
            ⟨F, inferInstance⟩)) p.2) =
        (fun q : Aut (smallModelFiberFunctor F) × η.obj B' ↦
          η.map (ObjectProperty.homMk q.1.hom : B' ⟶ B') q.2) ∘
          (α.toHomeomorph.prodCongr (Homeomorph.refl _)) :=
      funext fun p ↦ key p.1 p.2
    change Continuous (fun p : Aut F × η.obj B' ↦
      η.map ((fiberFunctorsSmallModelEquivalence.{u₁, u₂, u₂} C).functor.map
        (ObjectProperty.homMk p.1.hom : (⟨F, inferInstance⟩ : FiberFunctors C) ⟶
          ⟨F, inferInstance⟩)) p.2) ↔
      Continuous (fun q : Aut (smallModelFiberFunctor F) × η.obj B' ↦
        η.map (ObjectProperty.homMk q.1.hom : B' ⟶ B') q.2)
    rw [e₁]
    exact (α.toHomeomorph.prodCongr (Homeomorph.refl _)).comp_continuous_iff')

/-- V.5.9 for an essentially small Galois category `C` (SGA's Galois categories are essentially
small): the category of pro-objects of `C` is equivalent to the category of profinite local
systems on the fundamental groupoid of `C`. The equivalence is the one of the small model
(`toProfiniteLocalSystems`), transported along `Pro C ≌ Pro (SmallModel C)` and along the
equivalence of the fundamental groupoids. As there, profiniteness is imposed at one fibre
functor. -/
noncomputable def proEquivalenceProfiniteLocalSystemsAt : Pro C ≌ ProfiniteLocalSystemsAt F :=
  (proEquivalenceProfiniteLocalSystemsSmallModel F).trans
    (profiniteLocalSystemsSmallModelEquivalence F)

/-- The local system attached to a pro-object `P` of `C` is `G ↦ E_{P'}(G')`, where `P'` and `G'`
are the pro-object and the fibre functor of the small model corresponding to `P` and `G`. -/
lemma proEquivalenceProfiniteLocalSystemsAt_functor_obj (P : Pro C) :
    ((proEquivalenceProfiniteLocalSystemsAt F).functor.obj P).obj =
      (fiberFunctorsSmallModelEquivalence.{u₁, u₂, u₂} C).functor ⋙
        proLocalSystemObj (smallModelFiberFunctor F)
          ((proSmallModelEquivalence C).functor.obj P) :=
  rfl

end ProLocalSystems

end SGA.SGA1.ExposeV
