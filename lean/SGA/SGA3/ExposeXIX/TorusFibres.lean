/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeXIX.CentralizerUnipotentRadical

/-!
# SGA 3, Exposé XIX: a torus is smooth with connected fibres, and 1.4 (ii) without these hypotheses

* `IsTorus.smooth`: a torus over any base is smooth (IX 1.3 with VIII 2.1 e)).
* `IsTorus.connectedSpace_pullback`: for every field `k` and every `y : Spec k ⟶ S`, the torus `Q_k` is connected. So the fibres and the
  geometric fibres of a torus are connected (`IsTorus.connectedSpace_fibre`), and a torus over a field is connected
  (`IsTorus.connectedSpace_left`).
* `connectedSpace_invariants_of_isTorus`: XIX 1.4 (ii) over an algebraically closed field, without asking that the torus be smooth and
  connected.

Proof that `Q_k` is connected. The torus has type `ℤ ^ r` at the image `s` of `y`: there is a field `K` over `s` with `Q_K ≅ D_K(ℤ ^ r)`.
Take a field `L` over both `k` and `K`. Then `Q_L ≅ D_L(ℤ ^ r)` is the spectrum of the domain `L[ℤ ^ r]`, so it is connected, and it maps onto
`Q_k`.
-/

set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory IsLocalRing
open MonObj SGA.SGA3.ExposeVIII SGA.SGA3.ExposeIX SGA.SGA3.ExposeXII

namespace SGA.SGA3.ExposeXIX

section Torus

variable {S : Scheme.{u}} {G : Grp (Over S)}

/-- IX 1.3 with VIII 2.1 e): a torus is smooth over the base. Smoothness is local for the fpqc topology, and `D(ℤ ^ r)` is smooth. -/
theorem _root_.SGA.SGA3.ExposeIX.IsTorus.smooth (h : IsTorus G) : Smooth G.X.hom := by
  have key : Smooth (toUnit G.X).left := of_fpqc_local (toUnit G.X) fun s ↦ by
    obtain ⟨U, S', f, r, hs, h1, h2, h3, hM⟩ := h s
    refine ⟨U, S', f, hs, h1, h2, h3, ?_⟩
    have h4 := (IsSplitBy.hom_iff @Smooth hM).mpr (smooth_torusChar S' r)
    have h5 : IsIso ((Over.pullback (f ≫ U.ι)).obj (𝟙_ (Over S))).hom :=
      inferInstanceAs (IsIso (pullback.snd (𝟙 S) (f ≫ U.ι)))
    have h6 : ((Over.pullback (f ≫ U.ι)).map (toUnit G.X)).left ≫ ((Over.pullback (f ≫ U.ι)).obj (𝟙_ (Over S))).hom =
        ((GroupScheme.baseChange (f ≫ U.ι)).obj G).X.hom := Over.w _
    rw [← h6] at h4
    exact (MorphismProperty.cancel_right_of_respectsIso @Smooth _ _).mp h4
  exact key

/-- A morphism from a nonempty scheme to the spectrum of a field is surjective. -/
lemma surjective_toSpecField {k : Type u} [Field k] {X : Scheme.{u}} [Nonempty X] (p : X ⟶ Spec (.of k)) : Surjective p := by
  refine ⟨fun z ↦ ⟨Classical.arbitrary X, ?_⟩⟩
  have : Subsingleton (Spec (.of k)) := inferInstanceAs (Subsingleton (PrimeSpectrum k))
  exact Subsingleton.elim _ _

/-- Let `X` be a scheme over `S`, `p : Spec k ⟶ S` a point and `K` an extension of `k`. If `X_K` is connected, so is `X_k`: it is the image
of `X_K`. -/
lemma connectedSpace_pullback_of_comp (X : Over S) {k K : Type u} [Field k] [Field K] (p : Spec (.of k) ⟶ S) (b : Spec (.of K) ⟶ Spec (.of k))
    (h : ConnectedSpace ↥(pullback X.hom (b ≫ p))) : ConnectedSpace ↥(pullback X.hom p) := by
  have : Nonempty (Spec (.of K)) := ⟨closedPoint K⟩
  have hfst : Surjective (pullback.fst (pullback.snd X.hom p) b) :=
    MorphismProperty.pullback_fst (P := @Surjective) _ _ (surjective_toSpecField b)
  have hc : ConnectedSpace ↥(pullback (pullback.snd X.hom p) b) :=
    (pullbackLeftPullbackSndIso X.hom p b).inv.homeomorph.surjective.connectedSpace (Scheme.Hom.continuous _)
  exact hfst.surj.connectedSpace (Scheme.Hom.continuous _)

/-- A torus over a field `k` is connected: for every `y : Spec k ⟶ S`, the base change `Q_k` of a torus `Q` is connected. -/
theorem _root_.SGA.SGA3.ExposeIX.IsTorus.connectedSpace_pullback (h : IsTorus G) {k : Type u} [Field k] (y : Spec (.of k) ⟶ S) :
    ConnectedSpace ↥(pullback G.X.hom y) := by
  -- the type of `G` at the image of `y`
  obtain ⟨U, S', f, r, hs, -, h2, -, hM⟩ := h (y (closedPoint k))
  obtain ⟨t, ht⟩ := f.surjective ⟨_, hs⟩
  obtain ⟨K, _, x, ⟨a, ha⟩, hK⟩ := hM.hasType t
  have hxy : x a = y (closedPoint k) := by
    rw [ha, Scheme.Hom.comp_apply, ht]
    rfl
  -- a common extension `L` of `k` and `K`
  obtain ⟨z, -, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := x) (g := y) a (closedPoint k) hxy
  let L := (pullback x y).residueField z
  let j : Spec (.of L) ⟶ pullback x y := (pullback x y).fromSpecResidueField z
  let p : Spec (.of L) ⟶ Spec (.of k) := j ≫ pullback.snd x y
  have hL : IsSplitBy ((GroupScheme.baseChange (p ≫ y)).obj G) (TorusChar.{u} r) :=
    hK.of_comp (j ≫ pullback.fst x y) (by rw [Category.assoc, pullback.condition, ← Category.assoc])
  -- `G_L` is connected, and it maps onto `G_k`
  refine connectedSpace_pullback_of_comp G.X y p ?_
  obtain ⟨e⟩ := hL
  have := connectedSpace_torusChar (k := L) r
  have i2 : IsIso e.inv.hom.hom.left := ExposeXVII.isIso_left_of_grpIso e.symm
  exact (asIso e.inv.hom.hom.left).hom.homeomorph.surjective.connectedSpace (Scheme.Hom.continuous _)

/-- The fibres of a torus are connected. -/
theorem _root_.SGA.SGA3.ExposeIX.IsTorus.connectedSpace_fibre (h : IsTorus G) (s : S) : ConnectedSpace (ExposeVIB.fibre G.X s).left :=
  h.connectedSpace_pullback (S.fromSpecResidueField s)

/-- A torus over a field is connected. -/
theorem _root_.SGA.SGA3.ExposeIX.IsTorus.connectedSpace_left {k : Type u} [Field k] {Q : Grp (Over (Spec (.of k)))} (h : IsTorus Q) :
    ConnectedSpace Q.X.left := by
  have := h.connectedSpace_pullback (𝟙 _)
  have hs : Surjective (pullback.fst Q.X.hom (𝟙 (Spec (.of k)))) := MorphismProperty.pullback_fst (P := @Surjective) _ _ inferInstance
  exact hs.surj.connectedSpace (Scheme.Hom.continuous _)

end Torus

section Field

variable {k : Type u} [Field k] [IsAlgClosed k] {H Q : Grp (Over (Spec (.of k)))}
  (a : PresheafGroupAction (yonedaGrpObj H.X) (yonedaGrpObj Q.X))

/-- XIX 1.4 (ii) over an algebraically closed field: let `Q` be a torus acting on a smooth connected affine group `H`, and `t : I ⟶ H` a
closed subgroup whose points are the invariants `H^Q` (it exists by `exists_invariants`). Then `I` is connected. (SGA: over any base, see
`connectedSpace_fibre_invariants`. Unlike `connectedSpace_invariants`, the torus is not asked to be smooth and connected: every torus
is.) -/
theorem connectedSpace_invariants_of_isTorus (hQ : IsTorus Q) [IsAffineHom H.X.hom] [Smooth H.X.hom] [ConnectedSpace H.X.left]
    {I : Grp (Over (Spec (.of k)))} (t : I ⟶ H) [IsClosedImmersion t.hom.hom.left] (ht : rangeFunctor t.hom.hom = a.invariants) :
    ConnectedSpace I.X.left :=
  have := hQ.smooth
  have := hQ.connectedSpace_left
  connectedSpace_invariants a hQ t ht

end Field

end SGA.SGA3.ExposeXIX
