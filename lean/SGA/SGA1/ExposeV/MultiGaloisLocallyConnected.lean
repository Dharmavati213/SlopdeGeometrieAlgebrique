/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeV.MultiGalois

/-!
# SGA 1, Exposé V, §9: schemes with infinitely many connected components

V.9, as SGA states it: if `S` is locally noetherian and `(S_i)` are its connected components,
the category of étale coverings of `S` is equivalent to the product of the categories of étale
coverings of the `S_i`. `SGA.SGA1.ExposeV.MultiGalois` proves this for finitely many components;
here the number of components is arbitrary. (The hypothesis `[Finite ι]` there is in fact not
used by the proofs; the statements below are the same ones without it.)

* `FEt.equivPiOfPairwiseDisjoint`: for *any* family `U : ι → S.Opens` of pairwise disjoint opens
  covering `S`, restriction is an equivalence `FEt S ≌ ∀ i, FEt (U i)`. The only new point is
  that `∐ Z_i → S` is an étale covering for an infinite family too
  (`FEt.finiteEtaleHom_sigmaDesc`): it is étale since being étale is local on the source, and
  finite since being finite is local on the target and its restriction to `U j` is `Z_j`. (The
  source `∐ Z_i` is in general not quasi-compact, but the morphism is.)
* `FEt.equivPiComponentOpens`, `FEt.isMultiGalois_of_locallyConnectedSpace`: if the connected
  components of `S` are open (`[LocallyConnectedSpace S]`), `FEt S` is the product of the Galois
  categories `FEt S_c`, so it is a multi-Galois category.
* `locallyConnectedSpace_of_isLocallyNoetherian`, `FEt.isMultiGalois_of_isLocallyNoetherian`:
  SGA's hypothesis: a locally noetherian scheme is locally connected.

## Openness of the components is essential

The statement fails when the connected components are not open. Let `S = Spec A` for `A` an
infinite product of fields, or an infinite boolean ring: `S` is an infinite profinite space, its
connected components are its points `s` (with the reduced structure, `Spec κ(s)`), and some point
`s₀` is not isolated. The functor `FEt S ⥤ ∏_s FEt (Spec κ(s))` is not essentially surjective:
the degree of an étale covering of `S` is locally constant, so no covering of `S` restricts to
`Spec κ(s₀)` over `s₀` and to the empty covering over every `s ≠ s₀`. It is not full either: for
`A` boolean, the automorphisms of `S ⊔ S` over `S` are the *continuous* maps `S → ℤ/2`, those of
its image in the product are all maps `S → ℤ/2`. This counterexample is not formalized.

The description of `FEt S` by functors on the groupoid of geometric points of `S` (the
generalization of V.5.8 mentioned in V.9) is not formalized.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry PreGaloisCategory

namespace SGA.SGA1.ExposeV

section Decomposition

variable {S : Scheme.{u}} {ι : Type u} {U : ι → S.Opens}

-- Needed to find `IsZariskiLocalAtTarget @IsFinite` (from `HasAffineProperty`).
set_option backward.isDefEq.respectTransparency false in
/-- V.9: for an arbitrary (possibly infinite) family `U` of pairwise disjoint opens covering `S`
and étale coverings `Z_i` of the `U i`, `∐ Z_i → S` is an étale covering: it is étale because
each `Z_i → U i ⊆ S` is, and finite because finiteness is local on the target and the restriction
of `∐ Z_i` to `U j` is `Z_j`. This removes the hypothesis `[Finite ι]` of
`FEt.finiteEtale_sigmaDesc`. -/
lemma FEt.finiteEtaleHom_sigmaDesc (hU : iSup U = ⊤)
    (hd : Pairwise (Function.onFun Disjoint U)) (Z : ∀ i, FEt (U i)) :
    finiteEtaleHom (Sigma.desc fun i ↦ (Z i).hom ≫ (U i).ι) := by
  refine ⟨?_, IsZariskiLocalAtSource.sigmaDesc fun i ↦ inferInstance⟩
  rw [IsZariskiLocalAtTarget.iff_of_openCover (P := (@IsFinite : MorphismProperty Scheme.{u}))
    (openCoverOfISupEqTop' hU)]
  intro j
  have h := (FEt.isPullback_sigmaι hd Z j).flip
  have e : Arrow.mk (Z j).hom ≅ Arrow.mk ((openCoverOfISupEqTop' hU).pullbackHom
      (Sigma.desc fun i ↦ (Z i).hom ≫ (U i).ι) j) :=
    Arrow.isoMk h.isoPullback (Iso.refl _) (by
      simp [openCoverOfISupEqTop', Scheme.Cover.pullbackHom])
  exact (MorphismProperty.arrow_mk_iso_iff @IsFinite e).mp (inferInstanceAs (IsFinite (Z j).hom))

/-- V.9: for an arbitrary family of pairwise disjoint opens covering `S`, restriction of étale
coverings is essentially surjective: a family `Z_i` of étale coverings of the `U i` is the
restriction of `∐ Z_i → S`. This removes the hypothesis `[Finite ι]` of
`FEt.restrictFamily_essSurj`. -/
lemma FEt.restrictFamily_essSurj_of_pairwise_disjoint (hU : iSup U = ⊤)
    (hd : Pairwise (Function.onFun Disjoint U)) : (FEt.restrictFamily U).EssSurj where
  mem_essImage Z := by
    let X : FEt S := MorphismProperty.Over.mk ⊤ (Sigma.desc fun i ↦ (Z i).hom ≫ (U i).ι)
      (FEt.finiteEtaleHom_sigmaDesc hU hd Z)
    refine ⟨X, ⟨Pi.isoMk fun j ↦ MorphismProperty.Over.isoMk
      (FEt.isPullback_sigmaι hd Z j).flip.isoPullback.symm ?_⟩⟩
    exact (FEt.isPullback_sigmaι hd Z j).flip.isoPullback_inv_snd

/-- V.9: for an arbitrary family of pairwise disjoint opens covering `S`, restriction of étale
coverings `FEt S ⥤ ∀ i, FEt (U i)` is an equivalence of categories. -/
lemma FEt.restrictFamily_isEquivalence (hU : iSup U = ⊤)
    (hd : Pairwise (Function.onFun Disjoint U)) : (FEt.restrictFamily U).IsEquivalence :=
  have := FEt.restrictFamily_faithful hU
  have := FEt.restrictFamily_full hU hd
  have := FEt.restrictFamily_essSurj_of_pairwise_disjoint hU hd
  { }

/-- V.9: for an arbitrary (possibly infinite) family `U` of pairwise disjoint opens covering `S`,
the étale coverings of `S` are equivalent to the product of the categories of étale coverings of
the `U i`, by restriction (`FEt.equivPiOfPairwiseDisjoint_functor`). This removes the hypothesis
`[Finite ι]` of `FEt.equivPiOfDisjoint`; SGA states it for the connected components of a locally
noetherian `S` (`FEt.equivPiComponentOpens`). -/
noncomputable def FEt.equivPiOfPairwiseDisjoint (hU : iSup U = ⊤)
    (hd : Pairwise (Function.onFun Disjoint U)) : FEt S ≌ ∀ i, FEt (U i) :=
  have := FEt.restrictFamily_isEquivalence hU hd
  (FEt.restrictFamily U).asEquivalence

@[simp]
lemma FEt.equivPiOfPairwiseDisjoint_functor (hU : iSup U = ⊤)
    (hd : Pairwise (Function.onFun Disjoint U)) :
    (FEt.equivPiOfPairwiseDisjoint hU hd).functor = FEt.restrictFamily U :=
  rfl

end Decomposition

section Components

variable (S : Scheme.{u}) [LocallyConnectedSpace S]

/-- V.9: the connected component `c` of a locally connected scheme (e.g. a locally noetherian
one), as an open subscheme. For a scheme with finitely many components this is
`connectedComponentOpens`. -/
def componentOpens (c : ConnectedComponents S) : S.Opens :=
  ⟨ConnectedComponents.mk ⁻¹' {c}, by
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    rw [connectedComponents_preimage_singleton]
    exact isOpen_connectedComponent⟩

lemma coe_componentOpens_mk (x : S) :
    (componentOpens S (ConnectedComponents.mk x) : Set S) = connectedComponent x :=
  connectedComponents_preimage_singleton

lemma mem_componentOpens_iff (c : ConnectedComponents S) (x : S) :
    x ∈ componentOpens S c ↔ ConnectedComponents.mk x = c :=
  Iff.rfl

lemma iSup_componentOpens : iSup (componentOpens S) = ⊤ := by
  ext x
  simp only [TopologicalSpace.Opens.coe_iSup, Set.mem_iUnion, TopologicalSpace.Opens.coe_top,
    Set.mem_univ, iff_true]
  exact ⟨ConnectedComponents.mk x, rfl⟩

lemma pairwise_disjoint_componentOpens :
    Pairwise (Function.onFun Disjoint (componentOpens S)) := by
  intro c d hcd
  rw [Function.onFun, disjoint_iff]
  ext x
  simp only [TopologicalSpace.Opens.coe_inf, Set.mem_inter_iff, TopologicalSpace.Opens.coe_bot,
    Set.mem_empty_iff_false, iff_false, not_and]
  intro hc hd
  exact hcd ((Set.mem_singleton_iff.mp hc).symm.trans (Set.mem_singleton_iff.mp hd))

instance (c : ConnectedComponents S) : ConnectedSpace (componentOpens S c) := by
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
  have := isConnected_connectedComponent (x := x)
  rw [← coe_componentOpens_mk] at this
  exact isConnected_iff_connectedSpace.mp this

/-- V.9: the étale coverings of a scheme `S` whose connected components `S_c` are open
(arbitrarily many of them) are equivalent to the product of the categories of étale coverings of
the `S_c`, by restriction. SGA assumes `S` locally noetherian, a special case
(`locallyConnectedSpace_of_isLocallyNoetherian`); openness of the components cannot be dropped
(see the module docstring). -/
noncomputable def FEt.equivPiComponentOpens :
    FEt S ≌ ∀ c : ConnectedComponents S, FEt (componentOpens S c) :=
  FEt.equivPiOfPairwiseDisjoint (iSup_componentOpens S) (pairwise_disjoint_componentOpens S)

@[simp]
lemma FEt.equivPiComponentOpens_functor :
    (FEt.equivPiComponentOpens S).functor = FEt.restrictFamily (componentOpens S) :=
  rfl

/-- V.9: if the connected components of `S` are open (e.g. `S` locally noetherian, SGA's
hypothesis: `FEt.isMultiGalois_of_isLocallyNoetherian`), the category of étale coverings of `S`
is a multi-Galois category: it is equivalent to the product, over the set of connected components
of `S` (possibly infinite), of the Galois categories of étale coverings of the components (V.7).
The universes of `IsMultiGalois` fit: for `S : Scheme.{u}` the index set `ConnectedComponents S`
lies in `Type u`, the universe of the morphisms of `FEt S`. -/
theorem FEt.isMultiGalois_of_locallyConnectedSpace : IsMultiGalois (FEt S) :=
  ⟨ConnectedComponents S, fun c ↦ FEt (componentOpens S c), fun _ ↦ inferInstance,
    fun _ ↦ inferInstance, ⟨FEt.equivPiComponentOpens S⟩⟩

end Components

/-- V.9: a locally noetherian scheme is locally connected, i.e. the connected components of its
open subschemes are open: every point has a basis of noetherian (affine) open neighbourhoods
`V`, and the connected component of the point in `V`, one of finitely many, is open in `V`. -/
theorem locallyConnectedSpace_of_isLocallyNoetherian (S : Scheme.{u}) [IsLocallyNoetherian S] :
    LocallyConnectedSpace S := by
  refine locallyConnectedSpace_iff_subsets_isOpen_isConnected.mpr fun x T hT ↦ ?_
  obtain ⟨O, hOT, hO, hxO⟩ := mem_nhds_iff.mp hT
  obtain ⟨V, hV, hxV, hVO⟩ := exists_isAffineOpen_mem_and_subset (U := ⟨O, hO⟩) hxO
  have : IsNoetherianRing Γ(S, V) := IsLocallyNoetherian.component_noetherian ⟨V, hV⟩
  have : TopologicalSpace.NoetherianSpace (V : Set S) := noetherianSpace_of_isAffineOpen V hV
  have := finite_connectedComponents_of_noetherianSpace (V : Set S)
  let y : (V : Set S) := ⟨x, hxV⟩
  have hy : IsOpen (connectedComponent y) := by
    rw [← connectedComponents_preimage_singleton]
    exact (isOpen_discrete _).preimage ConnectedComponents.continuous_coe
  refine ⟨Subtype.val '' connectedComponent y, ?_, V.isOpenEmbedding.isOpenMap _ hy,
    ⟨y, mem_connectedComponent, rfl⟩,
    isConnected_connectedComponent.image _ continuous_subtype_val.continuousOn⟩
  rintro _ ⟨z, _, rfl⟩
  exact hOT (hVO z.2)

/-- V.9, as stated in SGA: for a locally noetherian scheme `S` with connected components `S_c`
(open, arbitrarily many), the category of étale coverings of `S` is equivalent to the product of
the categories of étale coverings of the `S_c`, by restriction. -/
noncomputable def FEt.equivPiComponentOpensOfIsLocallyNoetherian (S : Scheme.{u})
    [IsLocallyNoetherian S] :
    letI := locallyConnectedSpace_of_isLocallyNoetherian S
    FEt S ≌ ∀ c : ConnectedComponents S, FEt (componentOpens S c) :=
  letI := locallyConnectedSpace_of_isLocallyNoetherian S
  FEt.equivPiComponentOpens S

/-- V.9, as stated in SGA: the category of étale coverings of a locally noetherian scheme is a
multi-Galois category, the product of the Galois categories of étale coverings of its connected
components. No finiteness of the set of components is assumed (compare
`FEt.isMultiGalois_of_isNoetherian`). -/
theorem FEt.isMultiGalois_of_isLocallyNoetherian (S : Scheme.{u}) [IsLocallyNoetherian S] :
    IsMultiGalois (FEt S) :=
  have := locallyConnectedSpace_of_isLocallyNoetherian S
  FEt.isMultiGalois_of_locallyConnectedSpace S

end SGA.SGA1.ExposeV
