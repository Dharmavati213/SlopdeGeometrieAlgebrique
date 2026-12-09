/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeXIX.SmoothConnectedFibres
import SGA.SGA3.ExposeXIX.TorusCentralizerBase
import SGA.SGA3.ExposeXII.ConnectedCentralizers


/-!
# SGA 3, Exposé XIX, 2.2: centralizers of tori in groups with connected fibres

* `exists_centralizer_of_fibres`: **2.2**. Let `G` be affine and smooth over `S` with connected
  fibres, and `K` a subtorus. The centralizer of `K` is a closed subgroup scheme, smooth, with
  connected fibres.
* `connectedSpace_baseChange_of_fibres`: if the fibres of `G` are connected, so is `G_K` for every
  field `K` over `S` (through `GeometricallyIrreducible`, XIX 2.1).
* `connectedSpace_fiber_of_geomPointOver`: connected geometric fibres give connected fibres.
-/

set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open MonObj SGA.SGA3.ExposeVIII SGA.SGA3.ExposeIX SGA.SGA3.ExposeXI SGA.SGA3.ExposeXII

namespace SGA.SGA3.ExposeXIX

variable {S : Scheme.{u}} {G : Grp (Over S)}

/-- If the fibres of `G` are connected (and `G` is locally of finite type), then `G_K` is connected
for every field `K` over `S`. -/
lemma connectedSpace_baseChange_of_fibres [LocallyOfFiniteType G.X.hom]
    (h : ∀ s, ConnectedSpace (G.X.hom.fiber s)) (K : Type u) [Field K] (q : Spec (.of K) ⟶ S) :
    ConnectedSpace ((GroupScheme.baseChange q).obj G).X.left := by
  have := geometricallyIrreducible_of_fibres G h
  have hgi : geometrically (fun X ↦ IrreducibleSpace X) G.X.hom :=
    (geometricallyIrreducible_iff _).1 this
  have : IrreducibleSpace ↥(Limits.pullback G.X.hom q) := pullback_of_geometrically hgi K q
  exact inferInstanceAs (ConnectedSpace ↥(Limits.pullback G.X.hom q))

/-- If the geometric fibres of `C` are connected, so are its fibres. -/
lemma connectedSpace_fiber_of_geomPointOver (C : Grp (Over S))
    (h : ∀ s, ConnectedSpace ((GroupScheme.baseChange (geomPointOver s)).obj C).X.left) (s : S) :
    ConnectedSpace (C.X.hom.fiber s) := by
  let φ : Spec (.of (AlgebraicClosure (S.residueField s))) ⟶ Spec (S.residueField s) :=
    Spec.map (CommRingCat.ofHom
      (algebraMap (S.residueField s) (AlgebraicClosure (S.residueField s))))
  let g := S.fromSpecResidueField s
  let m : Limits.pullback C.X.hom (φ ≫ g) ⟶ Limits.pullback C.X.hom g :=
    pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ φ) (by simp [pullback.condition])
  have hsq : IsPullback m (pullback.snd C.X.hom (φ ≫ g)) (pullback.snd C.X.hom g) φ := by
    refine .of_right (h₁₂ := pullback.fst C.X.hom g) ?_ (pullback.lift_snd _ _ _)
      (IsPullback.of_hasPullback C.X.hom g)
    have e : m ≫ pullback.fst C.X.hom g = pullback.fst _ _ := pullback.lift_fst _ _ _
    rw [e]
    exact IsPullback.of_hasPullback C.X.hom (φ ≫ g)
  have : Surjective φ :=
    ⟨fun x ↦ ⟨IsLocalRing.closedPoint _, Subsingleton.elim (α := PrimeSpectrum _) _ _⟩⟩
  have hs := MorphismProperty.of_isPullback (P := @Surjective) hsq.flip this
  have : ConnectedSpace ↥(Limits.pullback C.X.hom (φ ≫ g)) := h s
  exact hs.surj.connectedSpace (Scheme.Hom.continuous _)

/-- **XIX 2.2**: let `G` be affine and smooth over `S` with connected fibres (2.1), and `K` a
subtorus of `G`. The centralizer of `K` is a closed subgroup scheme `c : C ⟶ G` (its points are
the points of `G` that centralize `K`), smooth over `S`, with connected fibres: `C` again
satisfies 2.1. Over a geometric point, `C` is the centralizer of a torus in a smooth connected
affine group (XII 1.0). SGA also says that `C` is of finite presentation; it is affine and smooth
here. -/
theorem exists_centralizer_of_fibres [IsAffineHom G.X.hom] [Smooth G.X.hom]
    (hconn : ∀ s, ConnectedSpace (G.X.hom.fiber s))
    {K : SubgroupSections G (Over.mk (𝟙 S))} (hK : IsTorusSubgroup K) :
    ∃ (C : Grp (Over S)) (c : C ⟶ G), IsClosedImmersion c.hom.hom.left ∧
      rangeSections c (Over.mk (𝟙 S)) = centralizerSections K ∧ IsAffineHom C.X.hom ∧
      Smooth C.X.hom ∧ ∀ s, ConnectedSpace (C.X.hom.fiber s) := by
  obtain ⟨C, c, hc, hs, e⟩ := exists_centralizerScheme hK.1
  let C' : Grp (Over S) := C
  let c₁ : C' ⟶ G := c ≫ (GroupScheme.baseChangeId G).hom
  have e₁ : rangeSections c₁ (Over.mk (𝟙 S)) = centralizerSections K :=
    (image_eq_rangeSections c).symm.trans e
  have hc₁ : IsClosedImmersion c₁.hom.hom.left := by
    have : IsIso (GroupScheme.baseChangeId G).hom.hom.hom.left :=
      inferInstanceAs (IsIso ((Over.forget _).map
        ((Grp.forget _).mapIso (GroupScheme.baseChangeId G)).hom))
    have hc' : IsClosedImmersion c.hom.hom.left := hc
    exact inferInstanceAs
      (IsClosedImmersion (c.hom.hom.left ≫ (GroupScheme.baseChangeId G).hom.hom.hom.left))
  have hs' : Smooth C'.X.hom := hs
  have ha : IsAffineHom C'.X.hom := by
    rw [← Over.w c₁.hom.hom]
    infer_instance
  refine ⟨C', c₁, hc₁, e₁, ha, hs', connectedSpace_fiber_of_geomPointOver C' fun s ↦ ?_⟩
  let q := geomPointOver s
  have : IsAffineHom ((GroupScheme.baseChange q).obj G).X.hom :=
    isAffineHom_baseChange q inferInstance
  have : Smooth ((GroupScheme.baseChange q).obj G).X.hom := smooth_baseChange q inferInstance
  have : ConnectedSpace ((GroupScheme.baseChange q).obj G).X.left :=
    connectedSpace_baseChange_of_fibres hconn _ q
  have : IsClosedImmersion ((GroupScheme.baseChange q).map c₁).hom.hom.left :=
    MorphismProperty.of_isPullback (isPullback_pullback_map_left q c₁.hom.hom) inferInstance
  obtain ⟨L, hL, eL⟩ := exists_torus_rangeSections_baseChange hK c₁ e₁ q
  exact connectedSpace_centralizer hL ((GroupScheme.baseChange q).map c₁) eL

end SGA.SGA3.ExposeXIX
