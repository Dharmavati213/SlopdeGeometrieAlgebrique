/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.CategoryTheory.Adjunction.Triple
import SGA.Foundations.Etale.BigEtaleSite
import StacksFrontier.CategoryTheory.Sites.CoverLifting
import SGA.SGA4.ExposeIII.Functoriality

/-!
# SGA 4, Exposé VII, 3.1, 3.2 and 4.1 (i): smaller and bigger étale sites

* 3.1: a full subcategory of the étale site which contains all affine schemes (up to isomorphism)
  has the same sheaves: `isEquivalence_restriction`.
* 3.2: the case of the étale schemes of finite presentation over `X` (`finitelyPresented`), for `X`
  quasi-separated: `isEquivalence_restriction_finitelyPresented`. It is stable under fibre products
  (`finitelyPresented_pullback`). If `X` is quasi-compact too, its objects are quasi-compact, so
  every covering family has a finite covering subfamily (`exists_finite_covering_subfamily`).
* 4.1 (i): the inverse image `u^*` from the small étale site of `X` to the big one is fully
  faithful, and `G → u_* u^* G` is an isomorphism: `isIso_bigEtaleUnit`.

The sheaves take values in any category for which mathlib has the comparison lemma, for example
sets or abelian groups in the universe of `X`. In 4.1 (i) the sheaves are sheaves of sets in the
next universe, as the footnote of SGA to 4.1 proposes.
-/

universe u u'

open CategoryTheory Limits Opposite AlgebraicGeometry

namespace SGA.SGA4.ExposeVII

variable {X : Scheme.{u}}

section Generators

variable (P : ObjectProperty X.Etale)

/-- `P` contains every affine étale `X`-scheme, up to isomorphism. This is the condition of 3.1. -/
def ContainsAffines : Prop :=
  ∀ U : X.Etale, IsAffine U.left → P.isoClosure U

variable {P}

theorem ContainsAffines.exists_covering (hP : ContainsAffines P) (U : X.Etale) :
    ∃ (ι : Type u) (V : ι → P.FullSubcategory) (f : ∀ i, P.ι.obj (V i) ⟶ U),
      Sieve.ofArrows _ f ∈ X.smallEtaleTopology U := by
  let 𝒰 := U.left.affineCover
  let W : 𝒰.I₀ → X.Etale := fun i => Scheme.Etale.mk (𝒰.f i ≫ U.hom)
  have hW : ∀ i, IsAffine (W i).left := fun i => inferInstanceAs (IsAffine (𝒰.X i))
  choose V hV e using fun i => hP (W i) (hW i)
  let g : ∀ i, W i ⟶ U := fun i => MorphismProperty.Over.homMk (𝒰.f i) rfl
  refine ⟨𝒰.I₀, fun i => ⟨V i, hV i⟩, fun i => (e i).some.inv ≫ g i, ?_⟩
  rw [Scheme.ofArrows_mem_smallEtaleTopology_iff]
  refine Set.eq_univ_of_forall fun x => ?_
  obtain ⟨i, y, hy⟩ := 𝒰.exists_eq x
  refine Set.mem_iUnion.2 ⟨i, (e i).some.hom.left y, ?_⟩
  have h1 : (e i).some.hom.left ≫ ((e i).some.inv ≫ g i).left = 𝒰.f i :=
    (Scheme.Etale.forget X ⋙ Over.forget X).congr_map ((e i).some.hom_inv_id_assoc (g i))
  rw [← hy, ← h1]
  rfl

theorem ContainsAffines.isCoverDense (hP : ContainsAffines P) :
    P.ι.IsCoverDense X.smallEtaleTopology where
  is_cover U := by
    obtain ⟨ι, V, f, hf⟩ := hP.exists_covering U
    refine X.smallEtaleTopology.superset_covering ?_ hf
    rintro Z _ ⟨Z', g, _, ⟨i⟩, rfl⟩
    exact ⟨{ obj := V i, lift := g, map := f i, fac := rfl }⟩

/-- VII.3.1: let `P` be a full subcategory of the étale site of `X` which contains all affine
schemes, up to isomorphism, with the induced topology. Then restriction from sheaves on `X_ét` to
sheaves on `P` is an equivalence. (In SGA the values are sets; here they are in any category `A`
with the properties listed, such as sets or abelian groups.) -/
theorem isEquivalence_restriction (hP : ContainsAffines P) (A : Type u') [Category.{u} A]
    [HasLimits A] :
    have := hP.isCoverDense
    (P.ι.sheafPushforwardContinuous A (P.ι.inducedTopology X.smallEtaleTopology)
      X.smallEtaleTopology).IsEquivalence := by
  have := hP.isCoverDense
  have : Functor.IsOneHypercoverDense.{u} P.ι (P.ι.inducedTopology X.smallEtaleTopology)
      X.smallEtaleTopology :=
    Functor.IsOneHypercoverDense.of_hasPullbacks hP.exists_covering
  exact Functor.isEquivalence_of_isOneHypercoverDense _ _ _ _

end Generators

section FinitePresentation

variable (X) in
/-- The restricted étale site of 3.2: the étale `X`-schemes of finite presentation over `X`. (Étale
schemes are locally of finite presentation, so this says quasi-compact and quasi-separated.) -/
def finitelyPresented : ObjectProperty X.Etale := fun U =>
  QuasiCompact U.hom ∧ QuasiSeparated U.hom

theorem containsAffines_finitelyPresented [QuasiSeparatedSpace X] :
    ContainsAffines (finitelyPresented X) := fun U hU => by
  refine ObjectProperty.le_isoClosure _ _ ⟨?_, ?_⟩
  · have : CompactSpace U.left := inferInstance
    exact @quasiCompact_of_compactSpace U.left X U.hom _ _
  · have : QuasiSeparatedSpace U.left := inferInstance
    exact (quasiSeparated_iff_quasiSeparatedSpace (X := U.left) (Y := X) U.hom).2 this

/-- VII.3.2 (i), first part: the restricted étale site is stable under fibre products. -/
theorem finitelyPresented_pullback {U V W : X.Etale} (f : U ⟶ W) (g : V ⟶ W)
    (hU : finitelyPresented X U) (hV : finitelyPresented X V) (hW : finitelyPresented X W) :
    finitelyPresented X (pullback f g) := by
  obtain ⟨_, _⟩ := hU
  obtain ⟨_, _⟩ := hV
  obtain ⟨_, _⟩ := hW
  have h := (IsPullback.of_hasPullback f g).map (Scheme.Etale.forget X ⋙ Over.forget X)
  have hgc : g.left ≫ W.hom = V.hom := MorphismProperty.Over.w g
  have hg : QuasiCompact g.left := by
    have : QuasiCompact (g.left ≫ W.hom) := by rw [hgc]; assumption
    exact QuasiCompact.of_comp g.left W.hom
  have hg' : QuasiSeparated g.left := by
    have : QuasiSeparated (g.left ≫ W.hom) := by rw [hgc]; assumption
    exact QuasiSeparated.of_comp g.left W.hom
  have h1 : QuasiCompact (pullback.fst f g).left :=
    MorphismProperty.of_isPullback (P := @QuasiCompact) h.flip hg
  have h2 : QuasiSeparated (pullback.fst f g).left :=
    MorphismProperty.of_isPullback (P := @QuasiSeparated) h.flip hg'
  have hc : (pullback.fst f g).left ≫ U.hom = (pullback f g).hom :=
    MorphismProperty.Over.w (pullback.fst f g)
  refine ⟨?_, ?_⟩
  · rw [← hc]
    infer_instance
  · rw [← hc]
    infer_instance

/-- VII.3.2 (i), second part: if `X` is quasi-compact, every covering family of an object of
the restricted étale site has a finite covering subfamily. -/
theorem exists_finite_covering_subfamily [CompactSpace X] {U : X.Etale}
    (hU : finitelyPresented X U) {ι : Type*} {V : ι → X.Etale} (f : ∀ i, V i ⟶ U)
    (hf : Sieve.ofArrows _ f ∈ X.smallEtaleTopology U) :
    ∃ t : Finset ι, Sieve.ofArrows _ (fun i : t => f i) ∈ X.smallEtaleTopology U := by
  obtain ⟨_, _⟩ := hU
  have : CompactSpace U.left :=
    QuasiCompact.compactSpace_of_compactSpace (X := U.left) (Y := X) U.hom
  rw [Scheme.ofArrows_mem_smallEtaleTopology_iff] at hf
  have hopen : ∀ i, IsOpen (Set.range (f i).left) := fun i => (f i).left.isOpenMap.isOpen_range
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover _ hopen hf.ge
  refine ⟨t, ?_⟩
  rw [Scheme.ofArrows_mem_smallEtaleTopology_iff]
  refine Set.eq_univ_of_univ_subset (ht.trans ?_)
  simp only [Set.iUnion_subset_iff]
  exact fun i hi => Set.subset_iUnion_of_subset ⟨i, hi⟩ subset_rfl

/-- VII.3.2 (ii): for `X` quasi-separated, the étale schemes of finite presentation over `X` have
the same sheaves as the étale site of `X`. -/
theorem isEquivalence_restriction_finitelyPresented [QuasiSeparatedSpace X] (A : Type u')
    [Category.{u} A] [HasLimits A] :
    have := (containsAffines_finitelyPresented (X := X)).isCoverDense
    ((finitelyPresented X).ι.sheafPushforwardContinuous A
      ((finitelyPresented X).ι.inducedTopology X.smallEtaleTopology)
      X.smallEtaleTopology).IsEquivalence :=
  isEquivalence_restriction containsAffines_finitelyPresented A

end FinitePresentation

section BigSite

variable (X) in
/-- The inverse image `u^*` from sheaves on the small étale site of `X` to sheaves on the big étale
site (all `X`-schemes with the étale topology), for sheaves of sets in the next universe. -/
noncomputable abbrev bigEtaleInverseImage :
    Sheaf X.smallEtaleTopology (Type (u + 1)) ⥤
      Sheaf (Scheme.etaleTopology.over X) (Type (u + 1)) :=
  (Scheme.Etale.forget X).sheafPullback (Type (u + 1)) X.smallEtaleTopology
    (Scheme.etaleTopology.over X)

variable (X) in
/-- The direct image `u_*`, that is, restriction from the big étale site to the small one. -/
noncomputable abbrev bigEtaleRestriction :
    Sheaf (Scheme.etaleTopology.over X) (Type (u + 1)) ⥤
      Sheaf X.smallEtaleTopology (Type (u + 1)) :=
  (Scheme.Etale.forget X).sheafPushforwardContinuous (Type (u + 1)) X.smallEtaleTopology
    (Scheme.etaleTopology.over X)

variable (X) in
/-- The adjunction `u^* ⊣ u_*`. -/
noncomputable abbrev bigEtaleAdjunction : bigEtaleInverseImage X ⊣ bigEtaleRestriction X :=
  (Scheme.Etale.forget X).sheafAdjunctionContinuous (Type (u + 1)) X.smallEtaleTopology
    (Scheme.etaleTopology.over X)

variable (X) in
/-- `u^*`, `u_*` and the right adjoint of `u_*`. -/
noncomputable def bigEtaleTriple :
    Adjunction.Triple (bigEtaleInverseImage X) (bigEtaleRestriction X)
      ((Scheme.Etale.forget X).sheafPushforwardCocontinuous (Type (u + 1)) X.smallEtaleTopology
        (Scheme.etaleTopology.over X)) where
  adj₁ := bigEtaleAdjunction X
  adj₂ := (Scheme.Etale.forget X).sheafAdjunctionCocontinuous (Type (u + 1)) X.smallEtaleTopology
    (Scheme.etaleTopology.over X)

/-- VII.4.1 (i): `G → u_* u^* G` is an isomorphism, for all sheaves `G` on the small étale site. -/
theorem isIso_bigEtaleUnit : IsIso (bigEtaleAdjunction X).unit := by
  have h : IsIso (bigEtaleTriple X).adj₂.counit :=
    Functor.isIso_sheafAdjunctionCocontinuous_counit (Scheme.Etale.forget X) (Type (u + 1))
      X.smallEtaleTopology (Scheme.etaleTopology.over X)
  exact (bigEtaleTriple X).isIso_unit_iff_isIso_counit.2 h

/-- VII.4.1 (i): `u^*` from the small étale site to the big one is fully faithful. -/
noncomputable def bigEtaleInverseImageFullyFaithful : (bigEtaleInverseImage X).FullyFaithful := by
  have := isIso_bigEtaleUnit (X := X)
  exact (bigEtaleAdjunction X).fullyFaithfulLOfIsIsoUnit

end BigSite

end SGA.SGA4.ExposeVII
