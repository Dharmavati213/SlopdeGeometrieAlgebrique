/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXII.GAGA
import SGA.SGA1.ExposeXII.AnalyticGluingPoints
import SGA.SGA1.ExposeXII.Proper
import SGA.SGA1.ExposeXII.Separated
import SGA.Foundations.Analytic.CoherentStatements
import SGA.Foundations.Analytic.ModulesLongExact

/-!
# SGA 1, Exposé XII, §4: applying the Cartan–Serre finiteness theorem to `X^an`

Serre's proof of essential surjectivity in GAGA (SGA 1 XII.4.4; Serre, GAGA, no. 14–15) uses the
theorem of H. Cartan and J.-P. Serre (*Un théorème de finitude concernant les variétés analytiques
compactes*, C. R. Acad. Sci. Paris 237 (1953), 128–130): the cohomology of a coherent analytic
sheaf on a compact complex analytic space is finite-dimensional. In all degrees it is the
hypothesis `AnalyticGeometry.CartanSerreFinitenessStatement`; its case `q = 1`, the only one used,
is proved (`AnalyticGeometry.cartanSerreFinitenessOneStatement`,
`SGA.Foundations.Analytic.CartanSerreOne`). This file checks its
hypotheses for `X^an = AnalyticGluing.analyticSpace X`, `X` a separated `ℂ`-scheme locally of
finite type:

* `X^an` is a complex analytic space over `ℂ` for the structure morphism
  `X^an → X → Spec ℂ` (`isAnalyticSpaceOver_analyticSpace`): the chart isomorphisms
  `U^an ≅ Z(g) ⊆ ℂⁿ` of `isAnalyticSpace_analyticSpace` are `ℂ`-linear, because
  `U^an → Spec Γ(X, U) → Spec ℂ` is the `ℂ`-structure of the local model
  (`AffineAnalytification.affineToSpec_comp_algebraMap`);
* `X^an` is Hausdorff, and compact when `X` is proper (`t2Space_analyticSpace`,
  `compactSpace_analyticSpace`; XII.3.1 (viii), XII.3.2 (v), transported along
  `X^an ≃ₜ X(ℂ)`).

Hence (`finite_H'_analyticSpace`) for `X` proper and `M` a finitely presented `𝒪_{X^an}`-module,
`Hᵠ(X^an, M)` is a finite-dimensional `ℂ`-vector space, and
(`exists_bijective_H'_map_of_surjective_of_finite`, Serre, GAGA, no. 14, lemme 5) a sequence of
surjections `Hᵠ(X^an, M_d) ↠ Hᵠ(X^an, M_{d+1})` between finite-dimensional spaces, `d ≥ d₀`,
consists of bijections for `d ≫ 0`. Serre's proof of GAGA uses this only for `q = 1`
(`exists_bijective_H'_map_of_surjective`), so it needs only the case `q = 1` of Cartan–Serre,
`AnalyticGeometry.CartanSerreFinitenessOneStatement` (`finite_H'_one_analyticSpace`).
-/

noncomputable section

open CategoryTheory AlgebraicGeometry AnalyticGeometry Opposite

namespace SGA.SGA1.ExposeXII

namespace AffineAnalytification

variable (𝕜 : Type) [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]

/-- For `A = 𝕜[x]/(g)`, the composite `Spec(A)^an → Spec A → Spec 𝕜` is the `𝕜`-structure of the
local model `Z(g)` (its constants). -/
lemma toSpec_comp_algebraMap {n k : ℕ} (g : Fin k → MvPolynomial (Fin n) 𝕜) :
    toSpec g ≫ Spec.locallyRingedSpaceMap
        (CommRingCat.ofHom (algebraMap 𝕜 (PresentedAlgebra g))) =
      (polynomialModel g).toSpecField := by
  have h : CommRingCat.ofHom (algebraMap 𝕜 (PresentedAlgebra g)) ≫
      CommRingCat.ofHom (algebraToSections g) = (polynomialModel g).constHom := by
    ext c
    exact LocalModelData.polynomialSection_C c
  exact (Category.assoc _ _ _).trans (congrArg ((analytification g).toΓSpec ≫ ·)
    ((Spec.locallyRingedSpaceMap_comp _ _).symm.trans (congrArg _ h)))

variable (A : Type) [CommRing A] [Algebra 𝕜 A] [Algebra.FinitePresentation 𝕜 A]

/-- XII.1.1: the composite `Spec(A)^an → Spec A → Spec 𝕜` is the `𝕜`-structure of the local model
`Spec(A)^an` (its constants): `φ : Spec(A)^an → Spec A` is `𝕜`-linear. -/
lemma affineToSpec_comp_algebraMap :
    affineToSpec 𝕜 A ≫ Spec.locallyRingedSpaceMap (CommRingCat.ofHom (algebraMap 𝕜 A)) =
      (polynomialModel (presentationPolys 𝕜 A)).toSpecField := by
  have h : CommRingCat.ofHom (algebraMap 𝕜 A) ≫
      CommRingCat.ofHom (presentationEquiv 𝕜 A).symm.toRingHom =
        CommRingCat.ofHom (algebraMap 𝕜 (PresentedAlgebra (presentationPolys 𝕜 A))) := by
    ext c
    exact (presentationEquiv 𝕜 A).symm.commutes c
  exact (Category.assoc _ _ _).trans ((congrArg (toSpec (presentationPolys 𝕜 A) ≫ ·)
    ((Spec.locallyRingedSpaceMap_comp _ _).symm.trans (congrArg _ h))).trans
      (toSpec_comp_algebraMap 𝕜 _))

end AffineAnalytification

namespace AnalyticGluing

open AffineAnalytification SchemePoints LocallyRingedSpace.Modules

attribute [local instance] sectionsAlgebra finitePresentation_sections

variable {X : Scheme.{0}} [X.Over (Spec (.of ℂ))] [LocallyOfFiniteType (X ↘ Spec (.of ℂ))]

/-- The chart `U^an → U ⊆ X → Spec ℂ` is the `ℂ`-structure of the local model `U^an`. -/
lemma chartToScheme_comp_over (U : X.affineOpens) :
    chartToScheme U ≫ (X ↘ Spec (.of ℂ)).toLRSHom =
      (polynomialModel (presentationPolys ℂ Γ(X, U))).toSpecField := by
  exact (Category.assoc _ _ _).trans
    ((congrArg (fun h ↦ affineToSpec ℂ Γ(X, U) ≫ Scheme.Hom.toLRSHom h)
      (fromSpec_over (K := ℂ) (isAffineOpen U))).trans (affineToSpec_comp_algebraMap ℂ Γ(X, U)))

variable [IsSeparated (X ↘ Spec (.of ℂ))]

/-- XII.1.1: `X^an`, with the structure morphism `X^an → X → Spec ℂ`, is a complex analytic space:
every point has an open neighbourhood `ℂ`-linearly isomorphic to a local model (the chart of an
affine open). -/
theorem isAnalyticSpaceOver_analyticSpace :
    IsAnalyticSpaceOver ℂ (analyticSpace X) (structureMorphism X) := by
  intro x
  obtain ⟨U, y, rfl⟩ := ι_jointly_surjective x
  have ho : Topology.IsOpenEmbedding (ι U).base :=
    (inferInstance : LocallyRingedSpace.IsOpenImmersion (ι U)).base_open
  let W : TopologicalSpace.Opens (analyticSpace X) := ⟨Set.range (ι U).base, ho.isOpen_range⟩
  have hW : Set.range ((analyticSpace X).ofRestrict W.isOpenEmbedding).base =
      Set.range (ι U).base := by
    change Set.range (Subtype.val : W → analyticSpace X) = _
    rw [Subtype.range_coe]
    rfl
  let e := LocallyRingedSpace.isoOfRangeEq ((analyticSpace X).ofRestrict W.isOpenEmbedding)
    (ι U) hW
  refine ⟨W, ⟨y, rfl⟩, presentationVars ℂ Γ(X, U), polynomialModel (presentationPolys ℂ Γ(X, U)),
    e, ?_⟩
  have he : e.hom ≫ ι U = (analyticSpace X).ofRestrict W.isOpenEmbedding :=
    LocallyRingedSpace.IsOpenImmersion.lift_fac _ _ hW.le
  rw [← he, Category.assoc]
  exact congrArg (e.hom ≫ ·)
    ((chartToScheme_comp_over U).symm.trans (ι_toScheme_assoc U _).symm)

/-- XII.3.1 (viii), for `X^an`: the analytic space of a separated `ℂ`-scheme is Hausdorff. -/
instance t2Space_analyticSpace : T2Space (analyticSpace X) :=
  have := SchemePoints.t2Space ℂ X
  (pointsHomeomorph X).isEmbedding.t2Space

end AnalyticGluing

namespace AnalyticGluing

open LocallyRingedSpace.Modules

variable {X : Scheme.{0}} [X.Over (Spec (.of ℂ))] [IsProper (X ↘ Spec (.of ℂ))]

/-- XII.3.2 (v), for `X^an`: the analytic space of a proper `ℂ`-scheme is compact. -/
instance compactSpace_analyticSpace : CompactSpace (analyticSpace X) :=
  have : CompactSpace (SchemePoints ℂ X) := SchemePoints.compactSpace_of_isProper
  (pointsHomeomorph X).symm.compactSpace

/-- **Cartan–Serre for `X^an`**: for `X` proper over `ℂ` and `M` a finitely presented
`𝒪_{X^an}`-module, `Hᵠ(X^an, M)` is a finite-dimensional `ℂ`-vector space, for the `ℂ`-structure
induced by `X^an → Spec ℂ` (`LocallyRingedSpace.Modules.cohomologyModule`). This applies the
hypothesis `hCS` (H. Cartan and J.-P. Serre, C. R. Acad. Sci. Paris 237 (1953)), which is not
proved. -/
theorem finite_H'_analyticSpace (hCS : CartanSerreFinitenessStatement)
    (M : (analyticSpace X).Modules)
    [SheafOfModules.IsFinitePresentation.{0} M] (q : ℕ) :
    letI := cohomologyModule (LocallyRingedSpace.structureRingHom (structureMorphism X)) M q ⊤
    Module.Finite ℂ (M.toAbSheaf.H' q ⊤) :=
  hCS (analyticSpace X) (structureMorphism X) isAnalyticSpaceOver_analyticSpace inferInstance
    inferInstance M inferInstance q

/-- **Cartan–Serre in degree one for `X^an`**: for `X` proper over `ℂ` and `M` a finitely
presented `𝒪_{X^an}`-module, `H¹(X^an, M)` is a finite-dimensional `ℂ`-vector space. This applies
the hypothesis `hCS` (the case `q = 1` of the Cartan–Serre theorem, proved as
`AnalyticGeometry.cartanSerreFinitenessOneStatement`). -/
theorem finite_H'_one_analyticSpace (hCS : CartanSerreFinitenessOneStatement)
    (M : (analyticSpace X).Modules)
    [SheafOfModules.IsFinitePresentation.{0} M] :
    letI := cohomologyModule (LocallyRingedSpace.structureRingHom (structureMorphism X)) M 1 ⊤
    Module.Finite ℂ (M.toAbSheaf.H' 1 ⊤) :=
  hCS (analyticSpace X) (structureMorphism X) isAnalyticSpaceOver_analyticSpace inferInstance
    inferInstance M inferInstance

/-- An antitone sequence of natural numbers is eventually constant. -/
private lemma exists_eventually_eq_of_antitone {g : ℕ → ℕ} (hg : Antitone g) :
    ∃ N, ∀ n ≥ N, g n = g N := by
  obtain ⟨N, hN⟩ : sInf (Set.range g) ∈ Set.range g := Nat.sInf_mem (Set.range_nonempty g)
  refine ⟨N, fun n hn ↦ le_antisymm (hN ▸ hg hn) ?_⟩
  rw [hN]
  exact Nat.sInf_le ⟨n, rfl⟩

/-- **Serre, GAGA, no. 14, lemme 5** (stabilization): let `X` be proper over `ℂ`, `M_d`
(`d ∈ ℤ`) `𝒪_{X^an}`-modules with finite-dimensional `Hᵠ(X^an, M_d)` (hypothesis `hfin`; by
Cartan–Serre this holds for finitely presented `M_d`) and `f_d : M_d → M_{d+1}` morphisms such
that `Hᵠ(X^an, M_d) → Hᵠ(X^an, M_{d+1})` is surjective for `d ≥ d₀`. Then these maps are
bijective for `d ≫ 0`: the dimensions are non-increasing, hence stabilize. In Serre's argument
`M_d = 𝓜(d)` and `f_d` is multiplication by a linear form. -/
theorem exists_bijective_H'_map_of_surjective_of_finite
    (M : ℤ → (analyticSpace X).Modules) (q : ℕ)
    (hfin : ∀ d,
      letI := cohomologyModule (LocallyRingedSpace.structureRingHom (structureMorphism X))
        (M d) q ⊤
      Module.Finite ℂ ((M d).toAbSheaf.H' q ⊤))
    (f : ∀ d, M d ⟶ M (d + 1))
    (d₀ : ℤ) (hsurj : ∀ d ≥ d₀, Function.Surjective (H'.map (f d) q ⊤)) :
    ∃ d₁ ≥ d₀, ∀ d ≥ d₁, Function.Bijective (H'.map (f d) q ⊤) := by
  let φ : ℂ →+* (analyticSpace X).presheaf.obj (op ⊤) :=
    LocallyRingedSpace.structureRingHom (structureMorphism X)
  let r : ℤ → ℕ := fun d ↦
    letI := cohomologyModule φ (M d) q ⊤
    Module.finrank ℂ ((M d).toAbSheaf.H' q ⊤)
  have hle (d : ℤ) (hd : d ≥ d₀) : r (d + 1) ≤ r d := by
    let := cohomologyModule φ (M d) q ⊤
    let := cohomologyModule φ (M (d + 1)) q ⊤
    have := hfin d
    exact LinearMap.finrank_le_finrank_of_surjective (f := H'.mapLinear φ (f d) q ⊤) (hsurj d hd)
  have hanti : Antitone fun n : ℕ ↦ r (d₀ + n) := by
    refine antitone_nat_of_succ_le fun n ↦ ?_
    have h := hle (d₀ + n) (by omega)
    rwa [show d₀ + n + 1 = d₀ + ((n + 1 : ℕ) : ℤ) by push_cast; ring] at h
  obtain ⟨N, hN⟩ := exists_eventually_eq_of_antitone hanti
  have hr (d : ℤ) (hd : d ≥ d₀ + N) : r d = r (d₀ + N) := by
    have h := hN (d - d₀).toNat (by omega)
    rwa [show d₀ + ((d - d₀).toNat : ℤ) = d by omega] at h
  refine ⟨d₀ + N, by omega, fun d hd ↦ ⟨?_, hsurj d (by omega)⟩⟩
  let := cohomologyModule φ (M d) q ⊤
  let := cohomologyModule φ (M (d + 1)) q ⊤
  have := hfin d
  have := hfin (d + 1)
  have heq : r d = r (d + 1) := (hr d hd).trans (hr (d + 1) (by omega)).symm
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := H'.mapLinear φ (f d) q ⊤)
    heq).mpr (hsurj d (by omega))

/-- **Serre, GAGA, no. 14, lemme 5** in degree one, from Cartan–Serre in degree one: let `X` be
proper over `ℂ`, `M_d` (`d ∈ ℤ`) finitely presented `𝒪_{X^an}`-modules and
`f_d : M_d → M_{d+1}` morphisms such that `H¹(X^an, M_d) → H¹(X^an, M_{d+1})` is surjective for
`d ≥ d₀`. Then these maps are bijective for `d ≫ 0`. The `ℂ`-vector spaces `H¹(X^an, M_d)` are
finite-dimensional by the hypothesis `hCS` (the case `q = 1` of the Cartan–Serre theorem, not
proved). -/
theorem exists_bijective_H'_map_of_surjective (hCS : CartanSerreFinitenessOneStatement)
    (M : ℤ → (analyticSpace X).Modules)
    (hM : ∀ d, SheafOfModules.IsFinitePresentation.{0} (M d)) (f : ∀ d, M d ⟶ M (d + 1))
    (d₀ : ℤ) (hsurj : ∀ d ≥ d₀, Function.Surjective (H'.map (f d) 1 ⊤)) :
    ∃ d₁ ≥ d₀, ∀ d ≥ d₁, Function.Bijective (H'.map (f d) 1 ⊤) :=
  exists_bijective_H'_map_of_surjective_of_finite M 1
    (fun d ↦ have := hM d; finite_H'_one_analyticSpace hCS (M d)) f d₀ hsurj

end AnalyticGluing

end SGA.SGA1.ExposeXII
