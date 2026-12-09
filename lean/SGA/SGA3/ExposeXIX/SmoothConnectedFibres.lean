/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeVIA.ConnectedComponents
import SGA.SGA3.ExposeVIA.ReducedSmooth
import Mathlib.AlgebraicGeometry.Geometrically.Integral
import Mathlib.AlgebraicGeometry.Morphisms.SmoothFiber
import StacksFrontier.RingTheory.Smooth.GeometricallyReducedFibres
import SGA.SGA3.ExposeXIX.SemisimpleBase


/-!
# SGA 3, Exposé XIX, 2.1: smooth groups with connected fibres

For a group scheme `G` affine over `S`:

* `smooth_connected_iff_geometricallyIntegral`: **2.1**, (i) `G` is smooth with connected fibres
  iff (ii) `G` is flat, locally of finite presentation, with geometrically integral fibres. SGA
  says "of finite presentation"; for affine `G` the two agree.
* `smooth_connected_baseChange`: (i) is stable under base change.
* `smooth_connected_of_fpqc`: (i), with "affine", descends along faithfully flat quasi-compact
  morphisms (by `isAffineHom_smooth_of_fpqc` and `connectedSpace_fiber_of_surjective`).
* `geometricallyIrreducible_of_connectedSpace`: over a field, a connected group locally of finite
  type is geometrically irreducible (VI_A 2.1.2, 2.4).

(i) ⇒ (ii): smooth morphisms are geometrically reduced (Stacks), and the fibres are geometrically
irreducible by VI_A. (ii) ⇒ (i): the fibres are reduced over an algebraic closure of `k(s)`, hence
smooth (VI_A 1.3.1), and a flat morphism locally of finite presentation with smooth fibres is
smooth.
-/

set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj

namespace SGA.SGA3.ExposeXIX

/-- Over a field, a connected group scheme locally of finite type is geometrically irreducible
(VI_A 2.1.2 and 2.4). -/
lemma geometricallyIrreducible_of_connectedSpace {k : Type u} [Field k]
    (G : Grp (Over (Spec (.of k)))) [LocallyOfFiniteType G.X.hom] [ConnectedSpace G.X.left] :
    GeometricallyIrreducible G.X.hom := by
  rw [geometricallyIrreducible_iff, geometrically_iff_of_isClosedUnderIsomorphisms]
  intro K _ g
  let G' := (GroupScheme.baseChange g).obj G
  have : ConnectedSpace ↥(Limits.pullback G.X.hom g) :=
    ExposeVIA.connectedSpace_pullback G.X.hom g (η[G.X]).left (Over.w η[G.X])
  have : LocallyOfFiniteType G'.X.hom := by
    change LocallyOfFiniteType (pullback.snd G.X.hom g)
    infer_instance
  obtain ⟨x⟩ : Nonempty G'.X.left := ⟨(η[G'.X]).left (IsLocalRing.closedPoint K)⟩
  have : ConnectedSpace G'.X.left := ‹ConnectedSpace ↥(Limits.pullback G.X.hom g)›
  have h := ExposeVIA.isIrreducible_connectedComponent G' x
  rw [PreconnectedSpace.connectedComponent_eq_univ] at h
  exact (irreducibleSpace_def _).2 h

variable {S : Scheme.{u}} (G : Grp (Over S))

/-- A group scheme locally of finite type with connected fibres is geometrically irreducible. -/
lemma geometricallyIrreducible_of_fibres [LocallyOfFiniteType G.X.hom]
    (h : ∀ s, ConnectedSpace (G.X.hom.fiber s)) : GeometricallyIrreducible G.X.hom := by
  rw [geometricallyIrreducible_iff, geometrically_iff_forall_fiberToSpecResidueField]
  intro s
  rw [← geometricallyIrreducible_iff]
  let F := (GroupScheme.baseChange (S.fromSpecResidueField s)).obj G
  have : LocallyOfFiniteType F.X.hom := by
    change LocallyOfFiniteType (pullback.snd G.X.hom (S.fromSpecResidueField s))
    infer_instance
  have h' : ConnectedSpace F.X.left := h s
  exact @geometricallyIrreducible_of_connectedSpace (S.residueField s) _ F this h'

/-- **XIX 2.1**: for a group scheme `G` affine over `S`, (i) `G` is smooth with connected fibres iff
(ii) `G` is flat, locally of finite presentation (SGA: of finite presentation; `G` is affine, hence
quasi-compact and separated), with geometrically integral fibres. -/
theorem smooth_connected_iff_geometricallyIntegral [IsAffineHom G.X.hom] :
    (Smooth G.X.hom ∧ ∀ s, ConnectedSpace (G.X.hom.fiber s)) ↔
      (Flat G.X.hom ∧ LocallyOfFinitePresentation G.X.hom ∧ GeometricallyIntegral G.X.hom) := by
  constructor
  · rintro ⟨hsm, hconn⟩
    have : GeometricallyReduced G.X.hom := geometricallyReduced_of_smooth G.X.hom
    have : GeometricallyIrreducible G.X.hom := geometricallyIrreducible_of_fibres G hconn
    exact ⟨inferInstance, inferInstance,
      GeometricallyIntegral.of_geometricallyReduced_of_geometricallyIrreducible _⟩
  · rintro ⟨hfl, hlfp, hgi⟩
    refine ⟨Smooth.of_smooth_fiberToSpecResidueField _ fun s ↦ ?_, fun s ↦ ?_⟩
    · have hgr : geometrically (fun X ↦ IsReduced X) (G.X.hom.fiberToSpecResidueField s) :=
        geometrically_iff_forall_fiberToSpecResidueField.1
          ((geometricallyReduced_iff _).1 inferInstance) s
      let K := AlgebraicClosure (S.residueField s)
      have hred : IsReduced (Limits.pullback (G.X.hom.fiberToSpecResidueField s)
          (Spec.map (CommRingCat.ofHom (algebraMap (S.residueField s) K)))) :=
        pullback_of_geometrically hgr K _
      let F := (GroupScheme.baseChange (S.fromSpecResidueField s)).obj G
      have hlft : LocallyOfFiniteType F.X.hom := by
        change LocallyOfFiniteType (pullback.snd G.X.hom (S.fromSpecResidueField s))
        infer_instance
      exact @ExposeVIA.smooth_of_isReduced_baseChange (S.residueField s) _ F K _ _ _ hlft hred
    · have hgi' : geometrically (fun X ↦ IrreducibleSpace X) G.X.hom :=
        (geometricallyIrreducible_iff _).1 inferInstance
      have : IrreducibleSpace (G.X.hom.fiber s) := fiber_of_geometrically hgi' s
      infer_instance

/-- **XIX 2.1**, stability under base change: if `G` is affine and smooth with connected fibres,
so is `G_{S'}` for any `S' ⟶ S`. Through (ii), as in SGA. -/
theorem smooth_connected_baseChange [IsAffineHom G.X.hom] {S' : Scheme.{u}} (g : S' ⟶ S)
    (h : Smooth G.X.hom ∧ ∀ s, ConnectedSpace (G.X.hom.fiber s)) :
    Smooth ((GroupScheme.baseChange g).obj G).X.hom ∧
      ∀ s, ConnectedSpace (((GroupScheme.baseChange g).obj G).X.hom.fiber s) := by
  obtain ⟨hfl, hlfp, hgi⟩ := (smooth_connected_iff_geometricallyIntegral G).1 h
  have : IsAffineHom ((GroupScheme.baseChange g).obj G).X.hom :=
    MorphismProperty.pullback_snd (P := @IsAffineHom) G.X.hom g inferInstance
  refine (smooth_connected_iff_geometricallyIntegral _).2 ⟨?_, ?_, ?_⟩
  · exact MorphismProperty.pullback_snd (P := @Flat) G.X.hom g hfl
  · exact MorphismProperty.pullback_snd (P := @LocallyOfFinitePresentation) G.X.hom g hlfp
  · exact MorphismProperty.pullback_snd (P := @GeometricallyIntegral) G.X.hom g hgi

/-- If the fibres of `G_{S'}` are connected and `S' ⟶ S` is surjective, the fibres of `G` are
connected: the fibre of `G_{S'}` at `s'` maps onto the fibre of `G` at the image of `s'`. -/
lemma connectedSpace_fiber_of_surjective {S' : Scheme.{u}} (f : S' ⟶ S) [Surjective f]
    (h : ∀ s', ConnectedSpace (((GroupScheme.baseChange f).obj G).X.hom.fiber s')) (s : S) :
    ConnectedSpace (G.X.hom.fiber s) := by
  obtain ⟨s', rfl⟩ := f.surjective s
  have hsq := isPullback_fiberToSpecResidueField_of_isPullback
    (IsPullback.of_hasPullback G.X.hom f) s'
  have : Surjective (Spec.map (f.residueFieldMap s')) :=
    ⟨fun x ↦ ⟨IsLocalRing.closedPoint _, Subsingleton.elim (α := PrimeSpectrum _) _ _⟩⟩
  have hs := MorphismProperty.of_isPullback (P := @Surjective) hsq.flip this
  have : ConnectedSpace ↥(Limits.pullback (pullback.snd G.X.hom f) (S'.fromSpecResidueField s')) :=
    h s'
  exact hs.surj.connectedSpace (Scheme.Hom.continuous _)

/-- **XIX 2.1**, fpqc locality: if `S' ⟶ S` is faithfully flat and quasi-compact, and `G_{S'}` is
affine and smooth with connected fibres, so is `G`. -/
theorem smooth_connected_of_fpqc {S' : Scheme.{u}} (f : S' ⟶ S) [Flat f] [Surjective f]
    [QuasiCompact f] (h1 : IsAffineHom ((GroupScheme.baseChange f).obj G).X.hom)
    (h2 : Smooth ((GroupScheme.baseChange f).obj G).X.hom)
    (h3 : ∀ s', ConnectedSpace (((GroupScheme.baseChange f).obj G).X.hom.fiber s')) :
    IsAffineHom G.X.hom ∧ Smooth G.X.hom ∧ ∀ s, ConnectedSpace (G.X.hom.fiber s) :=
  ⟨(isAffineHom_smooth_of_fpqc (G := G) f h1 h2).1,
    (isAffineHom_smooth_of_fpqc (G := G) f h1 h2).2,
    connectedSpace_fiber_of_surjective G f h3⟩

end SGA.SGA3.ExposeXIX
