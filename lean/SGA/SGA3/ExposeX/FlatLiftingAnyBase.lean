/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeX.FlatLifting
import SGA.SGA3.ExposeX.InfinitesimalEquivalence

/-!
# SGA 3, Exposé X, 2.3 over any base

`FlatLifting` proves X 2.3 over `Spec R`, with a nilpotent ideal `J`. SGA's `S₀` is defined by a
locally nilpotent ideal of any base `S`: on an affine open cover `Spec R` of `S`, the ideal is
nilpotent, so `Spec (R / J) ⟶ Spec R` factors through `S₀` for a nilpotent `J`. A flat group `H`
over `S` whose restriction to `S₀` is of quasi-isotrivial multiplicative type is then so itself
(`isQuasiIsotrivial_of_locallyNilpotent`): on each `Spec R` this is the affine case, and
quasi-isotriviality glues along an open cover (`isQuasiIsotrivial_of_cover`: the disjoint union of
the étale covers of the pieces is an étale cover of `S`).
-/

universe u

open CategoryTheory Limits AlgebraicGeometry SGA.SGA3.ExposeVIII SGA.SGA3.ExposeIX GroupScheme

namespace SGA.SGA3.ExposeX

variable {S : Scheme.{u}} {H : Grp (Over S)}

lemma IsQuasiIsotrivial.of_comp_eq {T T' : Scheme.{u}} {f : T ⟶ S} {g : T' ⟶ T} {k : T' ⟶ S}
    (hk : g ≫ f = k) (h : IsQuasiIsotrivial ((GroupScheme.baseChange k).obj H)) :
    IsQuasiIsotrivial ((GroupScheme.baseChange g).obj ((GroupScheme.baseChange f).obj H)) := by
  subst hk
  exact IsQuasiIsotrivial.of_iso h (GroupScheme.baseChangeComp f g H).symm

/-- A group which is quasi-isotrivial over the members of an open cover by spectra is
quasi-isotrivial. -/
theorem isQuasiIsotrivial_of_cover
    (h : ∀ s : S, ∃ (R : CommRingCat.{u}) (f : Spec R ⟶ S) (_ : IsOpenImmersion f),
      s ∈ Set.range f ∧ IsQuasiIsotrivial ((GroupScheme.baseChange f).obj H)) :
    IsQuasiIsotrivial H := by
  choose R f hf hs hH using h
  choose S' g hg hgs hloc using hH
  let k : (∐ S') ⟶ S := Sigma.desc fun s ↦ g s ≫ f s
  have hk : Etale k := IsZariskiLocalAtSource.sigmaDesc fun s ↦ inferInstance
  have hks : Surjective k := ⟨fun s ↦ by
    obtain ⟨y, hy⟩ := hs s
    obtain ⟨z, rfl⟩ := (g s).surjective y
    exact ⟨Sigma.ι S' s z, by
      rw [← Scheme.Hom.comp_apply, Sigma.ι_desc, Scheme.Hom.comp_apply, hy]⟩⟩
  refine ⟨∐ S', k, hk, hks, fun t ↦ ?_⟩
  obtain ⟨i, y, rfl⟩ := (sigmaOpenCover S').exists_eq t
  obtain ⟨U, hyU, hU⟩ := hloc i y
  let V : (∐ S').Opens := (Sigma.ι S' i) ''ᵁ U
  have hr : Set.range V.ι = Set.range (U.ι ≫ Sigma.ι S' i) := by
    rw [Scheme.Opens.range_ι, Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp,
      Scheme.Opens.range_ι]
    rfl
  let e := IsOpenImmersion.isoOfRangeEq V.ι (U.ι ≫ Sigma.ι S' i) hr
  refine ⟨V, ⟨y, hyU, rfl⟩, ?_⟩
  have h1 := (hU.of_comp' rfl).of_comp' rfl
  refine (h1.of_comp e.hom ?_).baseChange_of_eq rfl
  have hV : V.ι = e.hom ≫ U.ι ≫ Sigma.ι S' i :=
    (IsOpenImmersion.isoOfRangeEq_hom_fac V.ι (U.ι ≫ Sigma.ι S' i) hr).symm
  rw [hV]
  simp only [Category.assoc, k]
  erw [Limits.Sigma.ι_desc]


/-- **X 2.3**, over any base: let `S₀ ⟶ S` be defined by a locally nilpotent ideal, in the form:
every point of `S` has an affine open neighbourhood `Spec R` such that `Spec (R / J) ⟶ Spec R`
factors through `S₀`, for a nilpotent ideal `J`. Let `H` be a flat group over `S`. If `H ×_S S₀` is
of quasi-isotrivial multiplicative type, so is `H`. -/
theorem isQuasiIsotrivial_of_locallyNilpotent {S₀ : Scheme.{u}} (i : S₀ ⟶ S) [Flat H.X.hom]
    (hloc : ∀ s : S, ∃ (R : Type u) (_ : CommRing R) (f : Spec (.of R) ⟶ S) (_ : IsOpenImmersion f)
      (J : Ideal R) (e : Spec (.of (R ⧸ J)) ⟶ S₀),
      s ∈ Set.range f ∧ IsNilpotent J ∧ e ≫ i = specBase R (R ⧸ J) ≫ f)
    (h : IsQuasiIsotrivial ((GroupScheme.baseChange i).obj H)) : IsQuasiIsotrivial H := by
  refine isQuasiIsotrivial_of_cover fun s ↦ ?_
  obtain ⟨R, _, f, hf, J, e, hs, hJ, he⟩ := hloc s
  refine ⟨.of R, f, hf, hs, ?_⟩
  have : Flat ((GroupScheme.baseChange f).obj H).X.hom :=
    inferInstanceAs (Flat (pullback.snd H.X.hom f))
  refine isQuasiIsotrivial_of_specBase hJ ?_
  have h2 : IsQuasiIsotrivial ((GroupScheme.baseChange (e ≫ i)).obj H) :=
    IsQuasiIsotrivial.of_iso (IsQuasiIsotrivial.baseChange h e) (GroupScheme.baseChangeComp i e H)
  rw [he] at h2
  exact IsQuasiIsotrivial.of_comp_eq rfl h2

end SGA.SGA3.ExposeX
