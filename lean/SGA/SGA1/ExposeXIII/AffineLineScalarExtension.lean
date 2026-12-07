/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeIX.ExactSequence
import SGA.SGA1.ExposeIX.FundamentalGroupDescent
import SGA.SGA1.ExposeXIII.ProperBaseChangeField
import StacksFrontier.AlgebraicGeometry.FundamentalGroup.AffineLineScalarExtension

/-!
# SGA 1, XIII.2.13: the fundamental group of the affine line depends on the base field

In the remarks XIII.2.13, SGA notes that in characteristic `p > 0`, for an extension `k ⊆ k'` of
algebraically closed fields, the natural morphism `π₁(𝔸¹_{k'}) → π₁(𝔸¹_k)`, which is surjective,
is not bijective when `k' ≠ k`, contrary to the proper case (X.1.8). We prove this
(`not_bijective_etaleFundamentalGroup_map_affineLine`, with
`surjective_etaleFundamentalGroup_map_affineLine`) for the fundamental groups of Exposé V.

The mathematical content is [Stacks, Tag 0A47], proved in Axiom's Stacks Project library
(`Stacks.ArtinSchreier.not_bijective_etaleFundamentalGroupMap_affineLine`): the Artin–Schreier
covering `yᵖ - y = μx` of `𝔸¹_{k'}`, `μ ∈ k' - k`, does not come from `𝔸¹_k`. That library states
it for its own fundamental group (automorphisms of the `Type`-valued fibre functor at an
algebraically closed geometric point). We pass between the two through the categories of étale
coverings, which are the same in the two libraries: for either fundamental group, the map is
bijective if and only if the inverse image functor of étale coverings is an equivalence
(`bijective_etaleFundamentalGroup_map_iff_isEquivalence`, V.6.10).
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Polynomial

namespace SGA.SGA1.ExposeXIII

section Equivalence

variable {S S' : Scheme.{u}} (g : S' ⟶ S) [ConnectedSpace S] [ConnectedSpace S']

/-- V.6.10 for étale coverings: for a morphism `g : S' ⟶ S` of connected schemes and a geometric
point `s'` of `S'`, `π₁(S', s') → π₁(S, g(s'))` is bijective if and only if the inverse image
functor from the étale coverings of `S` to those of `S'` is an equivalence. -/
theorem bijective_etaleFundamentalGroup_map_iff_isEquivalence (Ω : Type u) [Field Ω]
    [IsSepClosed Ω] (s' : Spec (.of Ω) ⟶ S') :
    Function.Bijective (ExposeV.etaleFundamentalGroup.map Ω g s') ↔
      (ExposeV.FEt.pullback g).IsEquivalence := by
  have : PreGaloisCategory.FiberFunctor (ExposeV.FEt.pullback g ⋙ ExposeV.FEt.fiber Ω s') :=
    ExposeV.fiberFunctor_of_iso (ExposeV.FEt.pullbackFiberIso Ω g s').symm
  rw [ExposeV.etaleFundamentalGroup.map, ExposeIX.autMap_eq_conjAut_comp, MonoidHom.coe_comp,
    MulEquiv.coe_toMonoidHom, Function.Bijective.of_comp_iff' (MulEquiv.bijective _),
    ExposeIX.bijective_autMap_iff]

end Equivalence

section AffineLine

variable (k k' : Type u) [Field k] [Field k'] [Algebra k k']

/-- The projection `𝔸¹_{k'} = 𝔸¹_k ×_k k' ⟶ 𝔸¹_k`. -/
noncomputable abbrev affineLineScalarExtensionFst :
    pullback (Spec.map (CommRingCat.ofHom (algebraMap k k[X])))
      (Spec.map (CommRingCat.ofHom (algebraMap k k'))) ⟶ Spec (.of k[X]) :=
  pullback.fst _ _

lemma universally_isQuotientMap_affineLineScalarExtensionFst :
    (topologically Topology.IsQuotientMap).universally
      (affineLineScalarExtensionFst k k') := by
  have : ExposeIX.UniversallySubmersive (Spec.map (CommRingCat.ofHom (algebraMap k k'))) :=
    ExposeIX.universallySubmersive_specMap_field k k'
  have : ExposeIX.UniversallySubmersive (affineLineScalarExtensionFst k k') :=
    MorphismProperty.of_isPullback (P := @ExposeIX.UniversallySubmersive)
      (IsPullback.of_hasPullback _ _).flip ‹_›
  exact ExposeIX.universally_isQuotientMap_of_universallySubmersive _

variable [IsAlgClosed k] [IsAlgClosed k']

instance : GeometricallyConnected (affineLineScalarExtensionFst k k') :=
  have := geometricallyConnected_specMap_of_isSepClosed k k'
  MorphismProperty.of_isPullback (P := @GeometricallyConnected)
    (IsPullback.of_hasPullback (Spec.map (CommRingCat.ofHom (algebraMap k k[X])))
      (Spec.map (CommRingCat.ofHom (algebraMap k k')))).flip ‹_›

instance : ConnectedSpace ↥(pullback (Spec.map (CommRingCat.ofHom (algebraMap k k[X])))
    (Spec.map (CommRingCat.ofHom (algebraMap k k')))) :=
  ExposeIX.connectedSpace_of_universally_isQuotientMap (affineLineScalarExtensionFst k k')
    (universally_isQuotientMap_affineLineScalarExtensionFst k k')

/-- XIII.2.13 (remark), surjectivity: for an extension `k ⊆ k'` of algebraically closed fields,
`π₁(𝔸¹_{k'}) → π₁(𝔸¹_k)` is surjective (IX.5.6). -/
theorem surjective_etaleFundamentalGroup_map_affineLine (Ω : Type u) [Field Ω] [IsSepClosed Ω]
    (t : Spec (.of Ω) ⟶ pullback (Spec.map (CommRingCat.ofHom (algebraMap k k[X])))
      (Spec.map (CommRingCat.ofHom (algebraMap k k')))) :
    Function.Surjective
      (ExposeV.etaleFundamentalGroup.map Ω (affineLineScalarExtensionFst k k') t) :=
  ExposeIX.surjective_etaleFundamentalGroup_map _
    (universally_isQuotientMap_affineLineScalarExtensionFst k k') Ω t

/-- XIII.2.13 (remark; [Stacks, Tag 0A47]): let `k ⊆ k'` be an extension of algebraically closed
fields of characteristic `p > 0` with `k' ≠ k`. Then for every geometric point `t` of `𝔸¹_{k'}`,
the morphism `π₁(𝔸¹_{k'}, t) → π₁(𝔸¹_k, t)` is not bijective. (For a proper connected `k`-scheme
it is bijective, X.1.8.) -/
theorem not_bijective_etaleFundamentalGroup_map_affineLine {p : ℕ} [Fact p.Prime] [CharP k p]
    (hk : ¬ Function.Surjective (algebraMap k k')) (Ω : Type u) [Field Ω] [IsSepClosed Ω]
    (t : Spec (.of Ω) ⟶ pullback (Spec.map (CommRingCat.ofHom (algebraMap k k[X])))
      (Spec.map (CommRingCat.ofHom (algebraMap k k')))) :
    ¬ Function.Bijective
      (ExposeV.etaleFundamentalGroup.map Ω (affineLineScalarExtensionFst k k') t) := by
  intro hbij
  -- the inverse image functor of étale coverings is an equivalence, in both libraries
  have heq : (ExposeV.FEt.pullback (affineLineScalarExtensionFst k k')).IsEquivalence :=
    (bijective_etaleFundamentalGroup_map_iff_isEquivalence _ Ω t).mp hbij
  have : (AlgebraicGeometry.finiteEtaleBaseChange
      (Stacks.EtaleCohomology.scalarExtensionFst k k'
        (Stacks.ArtinSchreier.affineLineStructure k))).IsEquivalence := heq
  -- a geometric point of `𝔸¹_{k'}` in the sense of the Stacks library
  let T : Scheme.{u} := Stacks.EtaleCohomology.scalarExtension k k'
    (Stacks.ArtinSchreier.affineLineStructure k)
  let y : T := t.base (IsLocalRing.closedPoint Ω)
  let x : GeometricPoint T :=
    ⟨AlgebraicClosure (T.residueField y),
      Spec.map (CommRingCat.ofHom
        (algebraMap (T.residueField y) (AlgebraicClosure (T.residueField y)))) ≫
        T.fromSpecResidueField y⟩
  exact Stacks.ArtinSchreier.not_bijective_etaleFundamentalGroupMap_affineLine k k' hk x
    (bijective_etaleFundamentalGroupMap_of_isEquivalence _ x)

end AffineLine

end SGA.SGA1.ExposeXIII
