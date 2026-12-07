/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA2.ExposeX.LefschetzTheorem
import SGA.SGA2.ExposeX.PuncturedSpectrumDepth
import StacksFrontier.AlgebraicGeometry.FundamentalGroup.PurityLocalCase.PuncturedNeighbourhoodEquivalence
import StacksFrontier.AlgebraicGeometry.FormalGeometry.CompletionFullyFaithful.IdealSheafEq
import StacksFrontier.AlgebraicGeometry.FormalGeometry.CompletionFullyFaithful.PrincipalComplement
import StacksFrontier.AlgebraicGeometry.FormalGeometry.ComparisonInjectivityClosed
import StacksFrontier.AlgebraicGeometry.Divisors.HartogsExtension.Basic
import StacksFrontier.AlgebraicGeometry.Variety.CohenMacaulayDepthDimensionBound
import StacksFrontier.AlgebraicGeometry.CoherenceCriteria.Basic
import StacksFrontier.AlgebraicGeometry.Cohomology.LocallyNoetherian.Coherent
import StacksFrontier.AlgebraicGeometry.Algebraization.LefschetzZeroSchemeImprovementHypotheses

/-!
# SGA 2, Exposé X, 2.1: `Lef` and `Leff` for a hypersurface section of a punctured spectrum

SGA 2 X.2.1: let `A` be a noetherian local ring, quotient of a regular local ring, `t ∈ 𝔪` an
`A`-regular element, `A` complete for the `t`-adic topology, `X` the punctured spectrum of `A` and
`Y = X ∩ V(t)`. If `depth A_𝔭 ≥ 2` at the primes with `dim A/𝔭 = 1`, then `Lef(X, Y)`; if moreover
`depth A_𝔭 ≥ 3` at those containing `t`, then `Leff(X, Y)`.

Here `LocalLefschetzStatement` is proved (`localLefschetzStatement`). The proof follows the
Stacks Project rather than SGA's (which goes through the coherence of `j_* E`, VIII and IX.1.5):

* SGA's depth hypotheses give the finiteness of `H¹_𝔪(A/tA)` (and of `H²_𝔪(A/tA)` under (ii)), by
  [Stacks, Tag 0EFD] (`SGA.SGA2.ExposeX.PuncturedSpectrumDepth`);
* [Stacks, Tag 0EKV] then gives the full faithfulness of completion in the colimit form of
  [Stacks, Tag 0EK2] (4), hence its condition (3): for every open `V ⊇ Y` and finite locally free
  `E` on `V`, `colim_{W ⊇ Y} Γ(W, E) = lim Γ(Y_n, E_n)`;
* `Lef(X, Y)` asks for `Γ(V, E) = lim Γ(Y_n, E_n)` on each `V`: the complement `V ∖ W` of a smaller
  neighbourhood consists of closed points of `X` (SGA's "the complement of `U` is a finite set of
  closed points"), where `depth ≥ 2`, so `Γ(V, E) → Γ(W, E)` is bijective by Hartogs' extension
  [Stacks, Tag 0E9I] (`lef_of_finiteLocallyFreeComplete`);
* the effectivity half of `Leff(X, Y)` is the algebraization step of [Stacks, Tag 0BLV]
  ([Stacks, Tag 0EKZ], [Stacks, Tag 0DXW]).
-/

universe u

open CategoryTheory Limits AlgebraicGeometry IsLocalRing Opposite

attribute [local instance] HasDerivedCategory.standard

namespace SGA.SGA2.ExposeX

open Stacks.FundamentalGroup (Neighborhood)
open Stacks.Algebraization (nbhdTower)

/-! ### `Lef` from the colimit form of [Stacks, Tag 0EK2] and Hartogs' extension -/

section Neighbourhoods

/-- If a compatible family on the terms of an infinitesimal tower comes from a section over some
open containing the support, unique on a smaller one, and restriction from `Z` to every such open
is bijective, then the family comes from a unique global section. (Stated for an abstract tower.) -/
theorem isGlobalSectionsComplete_of_isSectionsComplete {Z : Scheme.{u}}
    (T : Stacks.Algebraization.InfinitesimalTower Z) (E : Z.Modules)
    (hT : T.IsSectionsComplete E)
    (hres : ∀ W : Z.Opens, T.support ⊆ W →
      Function.Bijective (E.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op)) :
    T.IsGlobalSectionsComplete E := by
  have htop : T.support ⊆ ((⊤ : Z.Opens) : Set Z) := fun _ _ => trivial
  intro s hs
  obtain ⟨W, hW, t, ht⟩ := hT.exists_section s hs
  obtain ⟨t₀, rfl⟩ := (hres W hW).2 t
  have key : ∀ n, pullbackGlobalSections (T.obj n).hom E t₀ = s n := fun n =>
    (T.sectionsAt_restrict E le_top htop hW n t₀).symm.trans (ht n)
  refine ⟨t₀, key, fun u hu => ?_⟩
  obtain ⟨W'', hW'', h₁, h₂, heq⟩ :=
    hT.eq_of_sectionsAt_eq ⊤ ⊤ htop htop u t₀ fun n => (hu n).trans (key n).symm
  exact (hres W'' hW'').1 heq

/-- `Lef(X, Y)` from condition (3) of [Stacks, Tag 0EK2] (colimit form) when restriction of
sections of finite locally free modules is bijective between any two open neighbourhoods
`W ⊆ V` of `Y`. -/
theorem lef_of_finiteLocallyFreeComplete {X : Scheme.{u}} {Y : X.IdealSheafData}
    (hc : Stacks.Algebraization.NeighbourhoodCompletion.FiniteLocallyFreeComplete Y.subschemeι)
    (hres : ∀ (V : X.Opens) (hV : Set.range Y.subschemeι.base ⊆ V) (E : V.toScheme.Modules),
      AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} E →
      ∀ W : V.toScheme.Opens, (nbhdTower Y.subschemeι V hV).support ⊆ W →
        Function.Bijective (E.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op)) :
    Lef X Y := by
  intro N E hE
  have hj : Neighborhood.toSchemeHom X Y N ≫ (Neighborhood.open X Y N).ι = Y.subschemeι :=
    Neighborhood.toSchemeHom_fac X Y N
  have hV : Set.range Y.subschemeι.base ⊆ Neighborhood.open X Y N := by
    rintro _ ⟨y, rfl⟩
    rw [← hj, Scheme.Hom.comp_apply]
    exact ((Neighborhood.toSchemeHom X Y N) y).2
  have : E.IsQuasicoherent :=
    Stacks.AlgebraicGeometry.CoherenceCriteria.isQuasicoherent_of_isFiniteLocallyFree E
  exact (Stacks.Algebraization.isInfinitesimalSectionsComplete_iff_infTower _ E).2
    (Stacks.Algebraization.InfinitesimalTower.IsGlobalSectionsComplete.of_iso
      (T := Stacks.Algebraization.infTower (Neighborhood.toSchemeHom X Y N))
      (T' := nbhdTower Y.subschemeι (Neighborhood.open X Y N) hV) E
      (fun n => Stacks.Algebraization.nthInfinitesimalNeighbourhoodOverIsoNbhdOver Y.subschemeι
        (Neighborhood.open X Y N) hV (Neighborhood.toSchemeHom X Y N) hj n)
      (fun _ m _ => Stacks.Flatness.over_hom_ext_of_mono_hom
        (inferInstanceAs (Mono (Stacks.Algebraization.nbhdOver Y.subschemeι
          (Neighborhood.open X Y N) hV m).hom)) _ _)
      (isGlobalSectionsComplete_of_isSectionsComplete _ E (hc _ hV E hE) (hres _ hV E hE)))

/-- Hartogs' extension ([Stacks, Tag 0E9I]) for a finite locally free module: if every point off
the open `W` has a local ring of depth `≥ 2`, restriction `Γ(Z, E) → Γ(W, E)` is bijective. -/
theorem bijective_restrict_of_two_le_depth {Z : Scheme.{u}} [IsLocallyNoetherian Z]
    (E : Z.Modules) (hE : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} E)
    (W : Z.Opens)
    (h : ∀ z : Z, z ∉ W →
      2 ≤ Module.depth (Z.presheaf.stalk z) (maximalIdeal (Z.presheaf.stalk z))
        (Z.presheaf.stalk z)) :
    Function.Bijective (E.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op) := by
  have := hE
  have := Stacks.AlgebraicGeometry.CoherentTFAE.isCoherent_of_isFiniteLocallyFree Z E
  exact restriction_bijective_of_depth_ge_two Z E W fun z hz =>
    (h z hz).trans (Stacks.Algebraization.depth_stalk_le_sheafDepthAt (hE := hE) E z)

end Neighbourhoods

/-! ### The punctured spectrum -/

section Local

variable (A : Type u) [CommRing A] [IsNoetherianRing A] [IsLocalRing A] (t : A)

/-- A point `z` of an open `V ⊇ Y` of the punctured spectrum `X` of `A`, outside a smaller open
neighbourhood `W` of `Y = X ∩ V(t)`, is a closed point of `X`; under SGA's hypothesis (i) its local
ring has depth `≥ 2`. -/
theorem two_le_depth_stalk_of_notMem (ht : t ∈ maximalIdeal A)
    (h1 : ∀ 𝔭 : Ideal A, ∀ _ : 𝔭.IsPrime, ringKrullDim (A ⧸ 𝔭) = 1 →
      2 ≤ Module.depth (Localization.AtPrime 𝔭) (maximalIdeal (Localization.AtPrime 𝔭))
        (Localization.AtPrime 𝔭))
    (V : (Stacks.LocalCohomology.complementZeroLocus A (maximalIdeal A) : Scheme).Opens)
    (hV : Set.range (Stacks.Algebraization.idealSheafNearVanishing A (Ideal.span {t})
      (maximalIdeal A)).subschemeι.base ⊆ V)
    (W : V.toScheme.Opens)
    (hW : (nbhdTower (Stacks.Algebraization.idealSheafNearVanishing A (Ideal.span {t})
      (maximalIdeal A)).subschemeι V hV).support ⊆ W)
    (z : V.toScheme) (hz : z ∉ W) :
    2 ≤ Module.depth (V.toScheme.presheaf.stalk z) (maximalIdeal (V.toScheme.presheaf.stalk z))
      (V.toScheme.presheaf.stalk z) := by
  let U := Stacks.LocalCohomology.complementZeroLocus A (maximalIdeal A)
  let Y := Stacks.Algebraization.idealSheafNearVanishing A (Ideal.span {t}) (maximalIdeal A)
  let f : V.toScheme ⟶ Spec (.of A) := V.ι ≫ U.ι
  let q : PrimeSpectrum A := f.base z
  -- the local ring at `z` is `A_q`
  have hdepth : Module.depth (V.toScheme.presheaf.stalk z)
      (maximalIdeal (V.toScheme.presheaf.stalk z)) (V.toScheme.presheaf.stalk z) =
      Module.depth (Localization.AtPrime q.asIdeal) (maximalIdeal (Localization.AtPrime q.asIdeal))
        (Localization.AtPrime q.asIdeal) :=
    (Module.depth_self_eq_of_ringEquiv (asIso (f.stalkMap z)).commRingCatIsoToRingEquiv).symm.trans
      (Module.depth_self_eq_of_ringEquiv (Spec.stalkIso (.of A) q).commRingCatIsoToRingEquiv)
  rw [hdepth]
  -- `q` is not the closed point
  have hqU : q ∈ (U : Set (Spec (.of A))) := (V.ι.base z).2
  have hqm : q ≠ closedPoint A := by
    intro hc
    apply hqU
    rw [hc]
    exact (PrimeSpectrum.mem_zeroLocus _ _).mpr le_rfl
  -- every prime above `q` containing `t` is `𝔪`
  have hmax : ∀ Q : Ideal A, Q.IsPrime → q.asIdeal ≤ Q → t ∈ Q → Q = maximalIdeal A := by
    intro Q hQ hqQ htQ
    by_contra hQm
    let Q' : PrimeSpectrum A := ⟨Q, hQ⟩
    have hQ'U : Q' ∈ (U : Set (Spec (.of A))) := fun hmem =>
      hQm (le_antisymm (le_maximalIdeal hQ.ne_top) ((PrimeSpectrum.mem_zeroLocus _ _).mp hmem))
    let u : U.toScheme := ⟨Q', hQ'U⟩
    have huY : u ∈ Y.support :=
      Stacks.Algebraization.mem_support_baseIdealSheaf (Ideal.span {t}) U.ι
        ((Ideal.span_singleton_le_iff_mem _).mpr htQ)
    have huY' : u ∈ Set.range Y.subschemeι.base := by
      rw [Scheme.IdealSheafData.range_subschemeι]
      exact huY
    obtain ⟨y, hy⟩ := huY'
    have huV : u ∈ V := hy ▸ hV ⟨y, rfl⟩
    let v : V.toScheme := ⟨u, huV⟩
    have hvW : v ∈ W := by
      refine hW ⟨y, V.ι.isOpenEmbedding.injective ?_⟩
      rw [← Scheme.Hom.comp_apply, Stacks.Algebraization.nbhdImmersion_ι, hy]
      rfl
    have hspec : z ⤳ v :=
      (f.isOpenEmbedding.isInducing.specializes_iff).mp
        ((PrimeSpectrum.le_iff_specializes q Q').mp hqQ)
    exact hz (hspec.mem_open W.isOpen hvW)
  have hdim := Stacks.Algebraization.ringKrullDim_quotient_le_one_of_forall_prime_eq q.asIdeal
    ht hmax
  have hlt := lt_depth_add_ringKrullDim_quotient A Set.univ
    (fun _ _ _ _ => trivial) 2 (fun q' _ hq' => h1 q'.asIdeal q'.2 hq') trivial hqm
  exact_mod_cast le_of_lt_add_of_le_one (n := 1) (by exact_mod_cast hlt) hdim

/-- X.2.1 (i), with the hypothesis of [Stacks, Tag 0EKV] (`H¹_𝔪(A/tA)` finite) in place of
"quotient of a regular local ring": if `t ∈ 𝔪` is a nonzerodivisor, `A` is `t`-adically complete,
`H¹_𝔪(A/tA)` is finite and `depth A_𝔭 ≥ 2` at the primes with `dim A/𝔭 = 1`, then `Lef(X, Y)`
for the punctured spectrum `X` of `A` and `Y = X ∩ V(t)`. -/
theorem lef_puncturedSpectrum (ht : t ∈ maximalIdeal A)
    (hcomplete : IsAdicComplete (Ideal.span {t}) A) (hnzd : t ∈ nonZeroDivisors A)
    (hH1 : Module.Finite A (Stacks.LocalCohomology.localCohomologyModule A (maximalIdeal A)
      (maximalIdeal A).fg_of_isNoetherianRing (ModuleCat.of A (A ⧸ Ideal.span {t})) 1))
    (h1 : ∀ 𝔭 : Ideal A, ∀ _ : 𝔭.IsPrime, ringKrullDim (A ⧸ 𝔭) = 1 →
      2 ≤ Module.depth (Localization.AtPrime 𝔭) (maximalIdeal (Localization.AtPrime 𝔭))
        (Localization.AtPrime 𝔭)) :
    Lef (Stacks.LocalCohomology.complementZeroLocus A (maximalIdeal A) : Scheme)
      (Stacks.Algebraization.idealSheafNearVanishing A (Ideal.span {t}) (maximalIdeal A)) := by
  have hff := Stacks.FundamentalGroup.completionFullyFaithfulComplete_puncturedSpectrum_principal
    A t ht hcomplete hnzd hH1
  have hc := (Stacks.Algebraization.NeighbourhoodCompletion.implications_among_conditions
    _).2.2.2 hff
  refine lef_of_finiteLocallyFreeComplete hc fun V hV E hE W hW => ?_
  have : IsLocallyNoetherian V.toScheme := isLocallyNoetherian_of_isOpenImmersion V.ι
  exact bijective_restrict_of_two_le_depth E hE W fun z hz =>
    two_le_depth_stalk_of_notMem A t ht h1 V hV W hW z hz

end Local

/-! ### X.2.1 -/

/-- X.2.1: let `A` be a noetherian local ring, quotient of a regular local ring, `t ∈ 𝔪` an
`A`-regular element, `A` complete for the `t`-adic topology, `X` the punctured spectrum of `A` and
`Y = X ∩ V(t)`. (i) If `depth A_𝔭 ≥ 2` for every prime `𝔭` with `dim A/𝔭 = 1`, then `Lef(X, Y)`;
(ii) if moreover `depth A_𝔭 ≥ 3` for every prime `𝔭 ∋ t` with `dim A/𝔭 = 1`, then `Leff(X, Y)`. -/
theorem localLefschetzStatement : LocalLefschetzStatement.{u} := by
  intro A _ _ _ t hreg ht htreg hcomplete h1
  rw [Stacks.Algebraization.complementPrincipalIdealSheaf_eq_idealSheafNearVanishing]
  obtain ⟨R, _, _, f, hf⟩ := hreg
  obtain ⟨omega, homega⟩ := exists_isDualizingComplex_of_surjective R f hf
  have hnzd := mem_nonZeroDivisors_of_isSMulRegular A htreg
  -- `H¹_𝔪(A/tA)` is finite
  have hH1 := finite_localCohomologyModule_quotient A t 1 omega homega (fun p htp hpm => by
    have hlt := lt_depth_add_ringKrullDim_quotient A Set.univ
      (fun _ _ _ _ => trivial) 2 (fun q' _ hq' => h1 q'.asIdeal q'.2 hq') trivial hpm
    rw [← depth_localizedModule_quotient_add_one A htreg htp] at hlt
    exact lt_add_of_succ_lt_add_one_add (n := 1) (by exact_mod_cast hlt)) 1 le_rfl
  have hlef := lef_puncturedSpectrum A t ht hcomplete hnzd hH1 h1
  refine ⟨hlef, fun h2 => ⟨hlef, fun F hF => ?_⟩⟩
  -- `H²_𝔪(A/tA)` is finite
  have hH2 := finite_localCohomologyModule_quotient A t 2 omega homega (fun p htp hpm => by
    have hlt := lt_depth_add_ringKrullDim_quotient A (PrimeSpectrum.zeroLocus {t})
      (PrimeSpectrum.isClosed_zeroLocus _).stableUnderSpecialization 3
      (fun q' hq' hdim => h2 q'.asIdeal q'.2
        (Set.singleton_subset_iff.mp ((PrimeSpectrum.mem_zeroLocus _ _).mp hq')) hdim)
      ((PrimeSpectrum.mem_zeroLocus _ _).mpr (Set.singleton_subset_iff.mpr htp)) hpm
    rw [← depth_localizedModule_quotient_add_one A htreg htp] at hlt
    exact lt_add_of_succ_lt_add_one_add (n := 2) (by exact_mod_cast hlt)) 2 le_rfl
  exact Stacks.FundamentalGroup.exists_finiteLocallyFree_completion_puncturedSpectrum_principal
    A t ht hcomplete hnzd hH1 hH2 F hF

end SGA.SGA2.ExposeX
