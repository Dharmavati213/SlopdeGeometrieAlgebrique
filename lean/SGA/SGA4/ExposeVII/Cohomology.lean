/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Etale.AbelianSheaves
import SGA.Foundations.Etale.BoundedSite
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ComparingBigSmall.SheafCohomology
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DirectSumsOfEtaleCohomology
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.CechComparison.SmallEtaleQuasiCoherentCohomology
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Colimits.SmallEtaleColimitUnconditional
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Colimits.PullbackSystemCohomologyColimit

/-!
# SGA 4 VII: cohomology of the étale site, comparison with Zariski, passage to the limit

* VII 3.3: for `X` quasi-compact and quasi-separated, `H^q(X_ét, -)` commutes with filtered
  colimits (`preservesColimitsOfShape_sheafH`, Stacks 0739/03Q5 on mathlib's site).
* VII 4.1 (ii): the cohomology of an abelian sheaf `F` on the big étale site `(Sch)/X` is that of
  its restriction `F ∘ u` to `X_ét` (`sheafHBigEtaleAddEquiv`, Stacks 03YX). The big étale site
  is Stacks' `BigEtaleOver.topology B X hX`, cut out of a big étale site `B` (SGA's `(Sch)` is a
  `𝒰`-small category of schemes in the same way).
* VII 4.3: for a quasi-coherent module `F`, `H^q(X, F) ≅ H^q(X_ét, F_ét)`
  (`quasiCoherentCohomologyIso`, Stacks 03DW/03P2).
* VII 5.7: for a filtered projective system `(X_i)` of quasi-compact quasi-separated schemes with
  affine transition morphisms and limit `X`, `lim→ H^n(X_i, F_i) ≅ H^n(X, F_∞)`
  (`isCohomologyColimit_of_isLimit`, Stacks 09YQ).
* VII 5.8: the case `F_i` = inverse image of one sheaf (`isCohomologyColimit_inverseImage`).

Coefficients are abelian sheaves with values in `AddCommGrpCat.{u + 1}`
(`SGA.Foundations.Etale.AbelianSheaves`).

The colimit statements are in the elementwise form of Stacks'
`Stacks.EtaleCohomology.SmallEtaleLimitCohomology.IsCohomologyColimit`: every class on `X` comes
from some `X_i`, and a class on `X_i` whose image on `X` vanishes already vanishes on some
`X_j`, `j ≥ i`. For a filtered index and abelian groups this is the bijectivity of
`lim→ H^n(X_i, F_i) → H^n(X, F_∞)`. Stacks writes the system `(F_i)` as an
`EtaleSheafSystem` (Stacks Tag 0EZL: sheaves with transition maps satisfying the cocycle
condition) presented on `X` by `F_∞`, rather than as a sheaf on SGA's fibred site
`Γ_𝔛` of VII 5.5; the two data are equivalent, but the dictionary is not formalized.

Missing: VII 5.9 and 5.12 (coefficients in a commutative group scheme), the corollaries 5.10 and
5.13 as stated, and VII 5.14 (non-abelian `H¹`).
-/

universe v u

open CategoryTheory Limits AlgebraicGeometry Opposite

namespace SGA.SGA4.ExposeVII

/-- VII.3.3: for `X` quasi-compact and quasi-separated, the functors `H^q(X_ét, -)` on abelian
sheaves commute with filtered colimits (Stacks 0739). The index categories are the small
filtered categories of `Type (u + 1)`, which include SGA's `𝒰`-small filtered ones. -/
theorem preservesColimitsOfShape_sheafH (X : Scheme.{u}) [CompactSpace X]
    [QuasiSeparatedSpace X] (q : ℕ) (I : Type (u + 1)) [SmallCategory I] [IsFiltered I] :
    PreservesColimitsOfShape I (Sheaf.functorH.{u + 1, u + 1} X.smallEtaleTopology q) :=
  have := Stacks.EtaleCohomology.preservesColimitsOfShape_rightDerived_Γ_smallEtale.{0, u} X q I
  preservesColimitsOfShape_of_natIso (Scheme.etaleSheafHIsoRightDerivedΓ X q).symm

/-- VII.4.1 (ii) (Stacks 03YX): for an abelian sheaf `F` on the big étale site `(Sch)/X` (cut
out of a big étale site `B`), `H^p((Sch)/X, F) ≅ H^p(X_ét, F ∘ u)`, where `F ∘ u` is the
restriction of `F` to the small étale site, transported to mathlib's small étale site. -/
noncomputable def sheafHBigEtaleAddEquiv (B : BigEtaleSite.{u}) {X : Scheme.{u}}
    (hX : B.Contains X) [HasSheafify (BigEtaleOver.topology B X hX) AddCommGrpCat.{u + 1}]
    [HasExt.{u + 1} (Sheaf (BigEtaleOver.topology B X hX) AddCommGrpCat.{u + 1})]
    (F : Sheaf (BigEtaleOver.topology B X hX) AddCommGrpCat.{u + 1}) (p : ℕ) :
    Sheaf.H.{u + 1} F p ≃+
      Sheaf.H.{u + 1} ((SmallEtale.sheafEquiv B X hX AddCommGrpCat.{u + 1}).functor.obj
        (((SmallEtale.inclusion B X hX).sheafPushforwardContinuous AddCommGrpCat.{u + 1}
          (SmallEtale.topology B X hX) (BigEtaleOver.topology B X hX)).obj F)) p :=
  (bigSmallEtaleSheafCohomologyIso B X hX F p).trans (SmallEtale.sheafHFunctorAddEquiv B hX _ p)

attribute [local instance] Stacks.Topology.hasExt_sheafOpens in
/-- VII.4.3: for a quasi-coherent module `F` on a scheme `S`, the canonical map
`H^p(S, F) → H^p(S_ét, F_ét)` from Zariski to étale cohomology is an isomorphism, `F_ét` being
the associated sheaf `U ↦ Γ(U, F ⊗ 𝒪_U)` (Stacks 03DW, 03P2). -/
noncomputable def quasiCoherentCohomologyIso (S : Scheme.{u}) (F : S.Modules)
    [F.IsQuasicoherent] (p : ℕ) :
    Sheaf.H'.{u} ((SheafOfModules.toSheaf S.ringCatSheaf).obj F) p ⊤ ≅
      Sheaf.H'.{u} (smallEtaleAssociatedSheaf S F) p ((opensToEtale S).obj ⊤) :=
  smallEtaleQuasiCoherentGlobalCohomologyIso S F p

section Limits

open Stacks.EtaleCohomology Stacks.EtaleCohomology.SmallEtaleLimitCohomology

variable {I : Type v} [Preorder I] [Nonempty I] [IsDirected I (· ≤ ·)]
  (D : Iᵒᵖ ⥤ Scheme.{max u v}) (c : Cone D) (hc : IsLimit c)
  [∀ {i j : Iᵒᵖ} (a : i ⟶ j), IsAffineHom (D.map a)]
  [∀ i : Iᵒᵖ, CompactSpace (D.obj i)] [∀ i : Iᵒᵖ, QuasiSeparatedSpace (D.obj i)]

include hc in
/-- VII.5.7 (Stacks 09YQ): let `(X_i)_{i ∈ I}` be a projective system of quasi-compact
quasi-separated schemes over a directed set `I`, with affine transition morphisms and limit
`X`, let `(F_i)` be a system of abelian sheaves on the `X_i` (Stacks 0EZL) and `F_∞` its colimit
on `X` (presented by `E`). Then `lim→ H^n(X_i, F_i) → H^n(X, F_∞)` is bijective, for every `n`
(in the elementwise form `IsCohomologyColimit`). The system is not a sheaf on SGA's fibred site
`Γ_𝔛` but the equivalent datum of Stacks 0EZL. -/
theorem isCohomologyColimit_of_isLimit (n : ℕ)
    (E : PresentedSystem (c := c) IsColimitPresentation) : IsCohomologyColimit E n := by
  have : Small.{max u v} ↥(Set.range D.obj ∪ {c.pt} : Set Scheme.{max u v}) := by
    have : Small.{max u v} ↥(Set.range D.obj) := small_range _
    infer_instance
  obtain ⟨B, hB⟩ :=
    BigEtaleSite.exists_contains_of_small (Set.range D.obj ∪ {c.pt} : Set Scheme.{max u v})
  exact SmallEtaleLimitCohomology.isCohomologyColimit_of_isLimit D c B
    (fun i ↦ hB _ (Or.inl ⟨i, rfl⟩)) (hB _ (Or.inr rfl)) hc n E

end Limits

section InverseImage

open Stacks.EtaleCohomology Stacks.EtaleCohomology.SmallEtaleLimitCohomology

variable {S : Scheme.{u}} {I : Type u} [Preorder I] [Nonempty I] [IsDirected I (· ≤ ·)]
  {D : Iᵒᵖ ⥤ Scheme.{u}} [∀ {i j : Iᵒᵖ} (a : i ⟶ j), IsAffineHom (D.map a)]
  [∀ i : Iᵒᵖ, CompactSpace (D.obj i)] [∀ i : Iᵒᵖ, QuasiSeparatedSpace (D.obj i)]
  (G : Sheaf S.smallEtaleTopology AddCommGrpCat.{u + 1}) (s : ∀ i : Iᵒᵖ, D.obj i ⟶ S)
  (hs : ∀ {i j : Iᵒᵖ} (a : i ⟶ j), s i = D.map a ≫ s j)
  {c : Cone D} (hc : IsLimit c) (sc : c.pt ⟶ S) (hsc : ∀ i : Iᵒᵖ, sc = conePi c i ≫ s i)

include hc in
/-- VII.5.8 (Stacks 09YQ, 03Q6): in the situation of VII 5.7, let the `X_i` lie over a scheme
`S`, let `G` be an abelian sheaf on `S_ét` and `F_i`, `F_∞` its inverse images on `X_i` and `X`.
Then `lim→ H^n(X_i, F_i) → H^n(X, F_∞)` is bijective (in the elementwise form
`IsCohomologyColimit`). SGA takes `S = X_{i₀}` and `i ≥ i₀`; a scheme `S` under the whole system
is the same up to replacing `I` by the cofinal set of `i ≥ i₀`. -/
theorem isCohomologyColimit_inverseImage (n : ℕ) :
    IsCohomologyColimit (pullbackPresentedSystem G s hs sc hsc) n :=
  isCohomologyColimit_pullbackPresentedSystem G s hs hc sc hsc n

end InverseImage

end SGA.SGA4.ExposeVII
