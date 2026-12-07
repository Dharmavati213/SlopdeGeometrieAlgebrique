/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import SGA.Foundations.Etale.Representable
import SGA.SGA4.ExposeVII.Cohomology
import SGA.SGA4.ExposeVII.RestrictedSite
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ComparingBigSmall.CohomologicalDescent

/-!
# SGA 4, Exposé VII, 2.1 and 4.1 (ii)

* 2.1: the functor `φ_X` from the schemes over `X` to the sheaves on the étale site of `X`
  (`representedSheaf`).
* 2.1, first claim: `φ_X` does not commute with base change. For every point `x` of `X` there are a
  morphism `f : Y → X` and a scheme `Z` over `X` such that `f^* φ_X(Z)` is not isomorphic to
  `φ_Y(Z ×_X Y)` (`isEmpty_iso_representedSheaf`).
* 2.1, second claim: `φ_X` is not faithful if `X` is not empty (`not_faithful_representedSheaf`).
* 4.1 (ii), second formula: `H^q(X_ét, G) ≅ H^q((Sch)/X, u^* G)` (`sheafHBigInverseImageAddEquiv`).
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite

namespace SGA.SGA4.ExposeVII

section Represented

variable (X : Scheme.{u})

/-- VII.2.1: the functor `φ_X` that sends a scheme `Z` over `X` to the sheaf `X' ↦ Hom_X(X', Z)` on the
étale site of `X`. -/
noncomputable def representedSheaf : Over X ⥤ Sheaf X.smallEtaleTopology (Type u) :=
  (Scheme.etaleTopology.over X).yoneda ⋙
    (Scheme.Etale.forget X).sheafPushforwardContinuous (Type u) X.smallEtaleTopology
      (Scheme.etaleTopology.over X)

variable {X}

/-- The sections of `φ_X(Z)` over `U` are the maps from `U` to `Z` over `X`. -/
theorem representedSheaf_obj (Z : Over X) (U : X.Etale) :
    ((representedSheaf X).obj Z).obj.obj (op U) = ((Scheme.Etale.forget X).obj U ⟶ Z) := rfl

theorem representedSheaf_map {Z Z' : Over X} (g : Z ⟶ Z') (U : X.Etale)
    (s : (Scheme.Etale.forget X).obj U ⟶ Z) :
    ((representedSheaf X).map g).hom.app (op U) s = s ≫ g := rfl

/-- The spectrum of the field of rational functions over the residue field of `x`, as a scheme over
`X`. -/
noncomputable def transcendentalPoint (x : X) : Over X :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap (X.residueField x)
    (RatFunc (X.residueField x)))) ≫ X.fromSpecResidueField x)

/-- A non-empty étale scheme over `X` has no map to the spectrum of the field of rational functions over
the residue field of a point, because its residue fields are algebraic. -/
theorem isEmpty_of_hom_transcendentalPoint (x : X) (U : X.Etale)
    (s : (Scheme.Etale.forget X).obj U ⟶ transcendentalPoint x) : IsEmpty U.left := by
  by_contra hU
  rw [not_isEmpty_iff] at hU
  obtain ⟨p⟩ := hU
  let h : U.left ⟶ X := U.hom
  let g : U.left ⟶ Spec (.of (RatFunc (X.residueField x))) := s.left
  have hw : g ≫ Spec.map (CommRingCat.ofHom (algebraMap (X.residueField x)
      (RatFunc (X.residueField x)))) ≫ X.fromSpecResidueField x = h := Over.w s
  have hx : h p = x := by
    rw [← hw, ← Category.assoc, Scheme.Hom.comp_apply]
    exact X.fromSpecResidueField_apply x _
  clear_value g
  subst hx
  have hh : Etale h := U.prop
  let j : CommRingCat.of (RatFunc (X.residueField (h p))) ⟶ U.left.residueField p :=
    Spec.preimage (U.left.fromSpecResidueField p ≫ g)
  have hj : Spec.map j = U.left.fromSpecResidueField p ≫ g := Spec.map_preimage _
  have key : CommRingCat.ofHom (algebraMap (X.residueField (h p))
      (RatFunc (X.residueField (h p)))) ≫ j = h.residueFieldMap p := by
    rw [← Spec.map_inj, Spec.map_comp, hj, ← cancel_mono (X.fromSpecResidueField (h p)),
      Category.assoc, Category.assoc, hw]
    exact (h.SpecMap_residueFieldMap_fromSpecResidueField p).symm
  algebraize [(h.residueFieldMap p).hom]
  have hsep : Algebra.IsSeparable (X.residueField (h p)) (U.left.residueField p) :=
    inferInstanceAs (letI : Algebra (X.residueField (h.base p)) (U.left.residueField p) :=
      (h.residueFieldMap p).hom.toAlgebra
      Algebra.IsSeparable (X.residueField (h.base p)) (U.left.residueField p))
  have halg : IsAlgebraic (X.residueField (h p)) (j.hom RatFunc.X) :=
    (Algebra.IsSeparable.isAlgebraic _ _).isAlgebraic _
  obtain ⟨q, hq, hq'⟩ := halg
  refine RatFunc.transcendental_X (K := X.residueField (h p)) ⟨q, hq, ?_⟩
  refine j.hom.injective ?_
  rw [map_zero, ← hq', Polynomial.aeval_def, Polynomial.hom_eval₂, Polynomial.aeval_def]
  congr 1
  exact congrArg CommRingCat.Hom.hom key

/-- The two inclusions of a non-empty scheme in the sum of two copies of it are different. -/
theorem inl_ne_inr (Y : Scheme.{u}) [hY : Nonempty Y] :
    (coprod.inl : Y ⟶ Y ⨿ Y) ≠ coprod.inr := by
  intro h
  obtain ⟨y⟩ := hY
  have hd := (isCompl_range_inl_inr Y Y).disjoint
  refine Set.disjoint_left.1 hd ⟨y, rfl⟩ ⟨y, ?_⟩
  rw [h]

/-- VII.2.1: the functor `φ_X` is not faithful if `X` is not empty. -/
theorem not_faithful_representedSheaf [Nonempty X] : ¬ (representedSheaf X).Faithful := by
  intro hF
  obtain ⟨x⟩ := ‹Nonempty X›
  let Z := transcendentalPoint x
  let W : Over X := Over.mk (coprod.desc Z.hom Z.hom)
  let a : Z ⟶ W := Over.homMk coprod.inl (coprod.inl_desc _ _)
  let b : Z ⟶ W := Over.homMk coprod.inr (coprod.inr_desc _ _)
  have hab : (representedSheaf X).map a = (representedSheaf X).map b := by
    refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun U => ?_))
    ext s
    have hU : IsEmpty U.unop.left := isEmpty_of_hom_transcendentalPoint x U.unop s
    have hI : IsInitial U.unop.left := isInitialOfIsEmpty
    exact Over.OverMorphism.ext (hI.hom_ext _ _)
  have h : (coprod.inl : Z.left ⟶ Z.left ⨿ Z.left) = coprod.inr :=
    congrArg CommaMorphism.left (hF.map_injective hab)
  have : Nonempty Z.left := inferInstanceAs (Nonempty (Spec (.of (RatFunc (X.residueField x)))))
  exact inl_ne_inr _ h

end Represented

section BaseChange

/-- VII.2.1: the functor `φ_X` does not commute with base change. For every scheme `X` and every point
`x` of `X` there are a morphism `f : Y → X` and a scheme `Z` over `X` such that `f^* φ_X(Z)` is not
isomorphic to `φ_Y(Z ×_X Y)`; in particular the canonical map from the first to the second is not an
isomorphism. Here `Y = Z` is the spectrum of the field of rational functions over the residue field of
`x`. -/
theorem isEmpty_iso_representedSheaf {X : Scheme.{u}} (x : X) :
    IsEmpty ((Scheme.etalePullback (transcendentalPoint x).hom).obj
        ((representedSheaf X).obj (transcendentalPoint x)) ≅
      (representedSheaf (transcendentalPoint x).left).obj
        ((Over.pullback (transcendentalPoint x).hom).obj (transcendentalPoint x))) := by
  refine ⟨fun e => ?_⟩
  let Z := transcendentalPoint x
  let Y : Scheme.{u} := Z.left
  let f : Y ⟶ X := Z.hom
  let V := (Over.pullback f).obj Z
  let W : Over Y := Over.mk (coprod.desc (𝟙 Y) (𝟙 Y))
  let i : V ⟶ Over.mk (𝟙 Y) := Over.homMk V.hom (Category.comp_id _)
  let a : Over.mk (𝟙 Y) ⟶ W := Over.homMk coprod.inl (coprod.inl_desc _ _)
  let b : Over.mk (𝟙 Y) ⟶ W := Over.homMk coprod.inr (coprod.inr_desc _ _)
  -- a sheaf of the form `f^* φ_X(Z)` has only one map to each sheaf
  have hsub : ∀ {G : Sheaf Y.smallEtaleTopology (Type u)}
      (s t : (Scheme.etalePullback f).obj ((representedSheaf X).obj Z) ⟶ G), s = t := by
    intro G s t
    refine ((Scheme.etaleAdjunction f).homEquiv _ _).injective ?_
    refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun U => ?_))
    ext c
    have hU : IsEmpty U.unop.left := isEmpty_of_hom_transcendentalPoint x U.unop c
    -- the sections over an empty scheme form a set with one element
    have hF := (isSheaf_iff_isSheaf_of_type _ _).1 ((Scheme.etalePushforward f).obj G).property
    have hb := hF (⊥ : Sieve (U.unop : X.Etale)) (Scheme.mem_smallEtaleTopology_of_isEmpty _ _)
    exact hb.isSeparatedFor.ext fun _ _ h => h.elim
  have h : (representedSheaf Y).map (i ≫ a) = (representedSheaf Y).map (i ≫ b) := by
    rw [← cancel_epi e.hom]
    exact hsub _ _
  -- the diagonal is a section of `φ_Y(Z ×_X Y)` on `Y`
  let U : Y.Etale := Scheme.Etale.mk (𝟙 Y)
  let d : (Scheme.Etale.forget Y).obj U ⟶ V :=
    Over.homMk (pullback.lift (𝟙 Y) (𝟙 Y) rfl) (pullback.lift_snd _ _ _)
  have h₁ := congrFun (congrArg (fun t => t.hom.app (op U)) h) d
  have h₂ : d ≫ i ≫ a = d ≫ i ≫ b := h₁
  let c : Y ⟶ Y := (d ≫ i).left
  have h₃ : c = 𝟙 Y := pullback.lift_snd _ _ _
  have h₄ : c ≫ (coprod.inl : Y ⟶ Y ⨿ Y) = c ≫ coprod.inr := congrArg CommaMorphism.left h₂
  rw [h₃, Category.id_comp, Category.id_comp] at h₄
  have : Nonempty Y := inferInstanceAs (Nonempty (Spec (.of (RatFunc (X.residueField x)))))
  exact inl_ne_inr _ h₄

end BaseChange

section Cohomology

open AlgebraicGeometry.SmallEtale

/-- VII.4.1 (ii), second formula: for an abelian sheaf `G` on the small étale site of `X`, the cohomology
of `G` is that of its inverse image `u^* G` on the big étale site. The big site is the one of the Stacks
library, cut out of a big étale site `B`; `G` is first carried to the small site cut out of `B`. -/
noncomputable def sheafHBigInverseImageAddEquiv (B : BigEtaleSite.{u}) {X : Scheme.{u}}
    (hX : B.Contains X) [HasSheafify (BigEtaleOver.topology B X hX) AddCommGrpCat.{u + 1}]
    [HasExt.{u + 1} (Sheaf (BigEtaleOver.topology B X hX) AddCommGrpCat.{u + 1})]
    (G : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}) (p : ℕ) :
    Sheaf.H.{u + 1} G p ≃+ Sheaf.H.{u + 1} ((projectionInverseImage.{u, 0} B X hX).obj
      ((SmallEtale.sheafRestrictionAb B hX).obj G)) p := by
  let i := SmallEtale.inclusion B X hX
  let J := SmallEtale.topology B X hX
  let K := BigEtaleOver.topology B X hX
  let A := AddCommGrpCat.{u + 1}
  have : i.IsCocontinuous J K := smallEtaleInclusion_isCocontinuous B X hX
  have hcont : i.IsContinuous J K := (smallEtaleInclusion_isMorphismOfSites B X hX).toIsContinuous
  have : ∀ F : (SmallEtale B X hX)ᵒᵖ ⥤ A, i.op.HasPointwiseRightKanExtension F := fun F =>
    inferInstance
  have hη : IsIso (i.sheafAdjunctionContinuous A J K).unit :=
    Functor.isIso_unit_of_sheafPushforwardContinuous i A J K (i.sheafAdjunctionContinuous A J K)
  let G' := (SmallEtale.sheafRestrictionAb B hX).obj G
  let e : G' ≅ (i.sheafPushforwardContinuous A J K).obj ((i.sheafPullback A J K).obj G') :=
    asIso ((i.sheafAdjunctionContinuous A J K).unit.app G')
  let e' : G ≅ (SmallEtale.sheafEquiv B X hX A).functor.obj
      ((i.sheafPushforwardContinuous A J K).obj ((i.sheafPullback A J K).obj G')) :=
    ((SmallEtale.sheafEquiv B X hX A).counitIso.app G).symm ≪≫
      (SmallEtale.sheafEquiv B X hX A).functor.mapIso e
  exact ((Sheaf.functorH.{u + 1, u + 1} X.smallEtaleTopology p).mapIso e').addCommGroupIsoToAddEquiv.trans
    (sheafHBigEtaleAddEquiv B hX ((i.sheafPullback A J K).obj G') p).symm

end Cohomology

end SGA.SGA4.ExposeVII
