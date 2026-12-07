/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA2.ExposeX.LefschetzCondition
import SGA.SGA2.ExposeX.Purity
import StacksFrontier.AlgebraicGeometry.FundamentalGroup.TopologicalInvarianceFundamental.CoverEquivalenceInvariance
import StacksFrontier.AlgebraicGeometry.FormalGeometry.CompletionFullyFaithful.PrincipalComplete

/-!
# SGA 2, Exposé X, 2.1, 2.2 and 3.10: the examples and the Lefschetz theorem for `π₁`

SGA 2 X.3.10: let `X` be locally noetherian and `Y ⊆ X` closed with `Leff(X, Y)`, and suppose
that for every open neighbourhood `U` of `Y` and every `x ∉ U`, `𝒪_{X,x}` is regular of dimension
`≥ 2` or a complete intersection of dimension `≥ 3`. Then `π₀(Y) → π₀(X)` is bijective and, `X`
being connected, `π₁(Y) → π₁(X)` is an isomorphism.

SGA's proof: `Leff` extends every étale covering of `Y` to some neighbourhood `U` (X.2.5), the
purity theorem X.3.4 extends it from `U` to `X` (X.3.3), and `Lef` gives full faithfulness. Here
the same argument runs on [Stacks, Tag 0EK1] (through `Leff.exists_pullback_iso`),
[Stacks, Tag 0EY7] and `Lef.fullyFaithful_pullback_subschemeι`; the conclusions on `π₀` and `π₁`
are [Stacks, Tag 0BQA] and SGA 1 V.6.10 (`bijective_map_of_isEquivalence`). The theorem is proved
with purity as hypothesis (`isEquivalence_pullback_of_leff`), and with SGA's hypotheses on the
local rings (`isEquivalence_pullback_of_leff_of_isRegularLocalRing_or`).

The two examples X.2.1 (punctured spectrum of a complete local ring and a hypersurface section)
and X.2.2 (ample divisor on a proper scheme over a field) are stated here
(`LocalLefschetzStatement`, `ProjectiveLefschetzStatement`) and proved in
`SGA.SGA2.ExposeX.LocalLefschetz` (`localLefschetzStatement`, from [Stacks, Tag 0EFD],
[Stacks, Tag 0EKV], [Stacks, Tag 0BLV] and Hartogs' extension [Stacks, Tag 0E9I]) and
`SGA.SGA2.ExposeX.ProjectiveLefschetz` (`projectiveLefschetzStatement`, from
[Stacks, Tag 0EL2], [Stacks, Tag 0EJZ] and [Stacks, Tag 0EL5]); SGA 1 X
(`LefschetzAmpleSection`) has the consequences of X.2.2 and X.3.10 on `π₁` for normal,
respectively regular, proper `X`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry IsLocalRing

namespace SGA.SGA2.ExposeX

open SGA.SGA1.ExposeV
open Stacks.FundamentalGroup (Neighborhood)

variable {X : Scheme.{u}} [IsNoetherian X] {Y : X.IdealSheafData}

/-! ### X.3.10 -/

/-- X.3.10, on étale coverings, with purity as hypothesis: if `Leff(X, Y)` and, for every open
neighbourhood `U` of `Y` and every `x ∉ U`, every étale covering of the punctured spectrum of
`𝒪_{X,x}` extends (`HasPurity`, e.g. `𝒪_{X,x}` pure), then `X' ↦ X' ×_X Y` is an equivalence from
the étale coverings of `X` to those of `Y`. -/
theorem isEquivalence_pullback_of_leff (h : Leff X Y)
    (hpure : ∀ (U : Neighborhood X Y) (x : X), x ∉ Neighborhood.open X Y U →
      HasPurity (X.presheaf.stalk x)) :
    (FEt.pullback Y.subschemeι).IsEquivalence := by
  have := h.lef.full_pullback_subschemeι
  have := h.lef.faithful_pullback_subschemeι
  have : (FEt.pullback Y.subschemeι).EssSurj := by
    refine ⟨fun R ↦ ?_⟩
    obtain ⟨U, R', ⟨e⟩⟩ := h.exists_pullback_iso R
    have : (FEt.pullback (Neighborhood.open X Y U).ι).EssSurj :=
      essSurj_finiteEtaleBaseChange_of_hasPurity (Neighborhood.open X Y U).ι fun x hx ↦
        hpure U x (by simpa using hx)
    obtain ⟨R'', ⟨e'⟩⟩ :=
      Functor.EssSurj.mem_essImage (F := FEt.pullback (Neighborhood.open X Y U).ι) R'
    let c : FEt.pullback Y.subschemeι ≅ FEt.pullback (Neighborhood.open X Y U).ι ⋙
        FEt.pullback (Neighborhood.toSchemeHom X Y U) :=
      MorphismProperty.Over.pullbackCongr (Neighborhood.toSchemeHom_fac X Y U).symm ≪≫
        MorphismProperty.Over.pullbackComp _ _
    exact ⟨R'', ⟨c.app R'' ≪≫ (FEt.pullback (Neighborhood.toSchemeHom X Y U)).mapIso e' ≪≫ e⟩⟩
  exact { }

/-- X.3.10, `π₁`, with purity as hypothesis: under the hypotheses of
`isEquivalence_pullback_of_leff`, for every geometric point `y` of `Y`, `π₁(Y, y) → π₁(X, y)` is
an isomorphism (bijective). -/
theorem bijective_map_of_leff (h : Leff X Y)
    (hpure : ∀ (U : Neighborhood X Y) (x : X), x ∉ Neighborhood.open X Y U →
      HasPurity (X.presheaf.stalk x))
    (Ω : Type u) [Field Ω] (y : Spec (.of Ω) ⟶ Y.subscheme) :
    Function.Bijective (etaleFundamentalGroup.map Ω Y.subschemeι y) :=
  have := isEquivalence_pullback_of_leff h hpure
  SGA.SGA1.ExposeX.bijective_map_of_isEquivalence _ Ω y

/-- The local rings of SGA 2 X.3.10: regular of dimension `≥ 2`, or a complete intersection of
dimension `≥ 3` (in the sense of the Stacks Project, Tag 09Q3), have the effectivity property
`HasPurity` (X.3.4, [Stacks, Tag 0BMA], [Stacks, Tag 0BPD]). -/
theorem hasPurity_of_isRegularLocalRing_or (A : Type u) [CommRing A] [IsNoetherianRing A]
    [IsLocalRing A]
    (hA : (IsRegularLocalRing A ∧ 2 ≤ ringKrullDim A) ∨
      (LocalCompleteIntersection.IsCompleteIntersectionRing A ∧ 3 ≤ ringKrullDim A)) :
    HasPurity A := by
  rcases hA with ⟨hreg, hdim⟩ | ⟨hci, hdim⟩
  · exact (isPure_of_isRegularLocalRing A hdim).hasPurity
  · exact hasPurity_of_isCompleteIntersectionRing A hci hdim

/-- X.3.10 (the Lefschetz theorem for the fundamental group): let `X` be noetherian and `Y ⊆ X`
closed with `Leff(X, Y)`; suppose that for every open neighbourhood `U` of `Y` and every `x ∉ U`
the local ring `𝒪_{X,x}` is regular of dimension `≥ 2` or a complete intersection of dimension
`≥ 3`. Then `X' ↦ X' ×_X Y` is an equivalence from the étale coverings of `X` to those of `Y`.
SGA's conclusions follow: `π₀(Y) ≅ π₀(X)` (`isHomeomorph_connectedComponentsMap_of_leff`) and
`π₁(Y, y) ≅ π₁(X, y)` (`bijective_map_of_leff`), whose purity hypothesis is supplied by
`hasPurity_of_isRegularLocalRing_or`.

Compared with SGA: `X` is noetherian (SGA: locally noetherian); "complete intersection" is the
Stacks Project's notion (`LocalCompleteIntersection.IsCompleteIntersectionRing`, Tag 09Q3), which
SGA's absolute complete intersections satisfy (not formalized here). -/
theorem isEquivalence_pullback_of_leff_of_isRegularLocalRing_or (h : Leff X Y)
    (hloc : ∀ (U : Neighborhood X Y) (x : X), x ∉ Neighborhood.open X Y U →
      (IsRegularLocalRing (X.presheaf.stalk x) ∧ 2 ≤ ringKrullDim (X.presheaf.stalk x)) ∨
      (LocalCompleteIntersection.IsCompleteIntersectionRing (X.presheaf.stalk x) ∧
        3 ≤ ringKrullDim (X.presheaf.stalk x))) :
    (FEt.pullback Y.subschemeι).IsEquivalence :=
  isEquivalence_pullback_of_leff h fun U x hx ↦
    hasPurity_of_isRegularLocalRing_or _ (hloc U x hx)

/-- X.3.10, `π₀`: under the hypotheses of `isEquivalence_pullback_of_leff`, the map
`π₀(Y) → π₀(X)` on connected components is a homeomorphism ([Stacks, Tag 0BQA]). -/
theorem isHomeomorph_connectedComponentsMap_of_leff (h : Leff X Y)
    (hpure : ∀ (U : Neighborhood X Y) (x : X), x ∉ Neighborhood.open X Y U →
      HasPurity (X.presheaf.stalk x)) :
    IsHomeomorph Y.subschemeι.continuous.connectedComponentsMap := by
  have : CompactSpace Y.subscheme := Y.subschemeι.isClosedEmbedding.compactSpace
  have : IsLocallyNoetherian Y.subscheme := isLocallyNoetherian_of_isClosedImmersion Y.subschemeι
  have : IsNoetherian Y.subscheme := ⟨⟩
  exact isHomeomorph_connectedComponentsMap_of_finiteEtaleBaseChange Y.subschemeι
    (isEquivalence_pullback_of_leff h hpure)

/-! ### X.2.1 and X.2.2 -/

/-- SGA 2 X.2.1 (proved as `SGA.SGA2.ExposeX.localLefschetzStatement`). Let `A` be a noetherian
local ring, quotient of a regular local ring, `t ∈ 𝔪` an `A`-regular element, `A` complete for
the `t`-adic topology; let `X` be the punctured spectrum of `A` and `Y = X ∩ V(t)`.
(i) If `depth A_𝔭 ≥ 2` for every prime `𝔭` with `dim A/𝔭 = 1`, then `Lef(X, Y)`.
(ii) If moreover `depth A_𝔭 ≥ 3` for every prime `𝔭 ∋ t` with `dim A/𝔭 = 1`, then `Leff(X, Y)`.
Here `X = Spec A ∖ V(𝔪)` (`complementZeroLocus`) and `Y` is cut out by `t𝒪_X`
(`complementPrincipalIdealSheaf`). The statement is SGA's. The proof does not follow SGA's
(coherence of `j_* E`, VIII, IX.1.5): SGA's depth hypotheses give the finiteness of
`H^{1,2}_𝔪(A/tA)` ([Stacks, Tag 0EFD]), hence the colimit forms of `Lef` and `Leff`
([Stacks, Tag 0EKV], [Stacks, Tag 0BLV]), and Hartogs' extension across the closed points of
`X` passes from the colimit to each open `U ⊇ Y`. -/
def LocalLefschetzStatement : Prop :=
  ∀ (A : Type u) [CommRing A] [IsNoetherianRing A] [IsLocalRing A] (t : A),
    (∃ (R : Type u) (_ : CommRing R) (_ : IsRegularLocalRing R) (f : R →+* A),
      Function.Surjective f) →
    t ∈ maximalIdeal A → IsSMulRegular A t → IsAdicComplete (Ideal.span {t}) A →
    (∀ 𝔭 : Ideal A, ∀ _ : 𝔭.IsPrime, ringKrullDim (A ⧸ 𝔭) = 1 →
      2 ≤ Module.depth (Localization.AtPrime 𝔭) (maximalIdeal (Localization.AtPrime 𝔭))
        (Localization.AtPrime 𝔭)) →
    Lef (Stacks.LocalCohomology.complementZeroLocus A (maximalIdeal A) : Scheme)
        (Stacks.Algebraization.complementPrincipalIdealSheaf A (maximalIdeal A) t) ∧
      ((∀ 𝔭 : Ideal A, ∀ _ : 𝔭.IsPrime, t ∈ 𝔭 → ringKrullDim (A ⧸ 𝔭) = 1 →
          3 ≤ Module.depth (Localization.AtPrime 𝔭) (maximalIdeal (Localization.AtPrime 𝔭))
            (Localization.AtPrime 𝔭)) →
        Leff (Stacks.LocalCohomology.complementZeroLocus A (maximalIdeal A) : Scheme)
          (Stacks.Algebraization.complementPrincipalIdealSheaf A (maximalIdeal A) t))

/-- SGA 2 X.2.2 (proved as `SGA.SGA2.ExposeX.projectiveLefschetzStatement`). Let `X` be proper
over a field `K`, `L` an ample invertible `𝒪_X`-module, `t ∈ Γ(X, L)` an `𝒪_X`-regular section
and `Y = V(t)`.
(i) If `depth 𝒪_{X,x} ≥ 2` at every closed point `x`, then `Lef(X, Y)`.
(ii) If moreover `depth 𝒪_{X,y} ≥ 3` at every closed point `y ∈ Y`, then `Leff(X, Y)`.
Here `L` is invertible and ample in the sense of the Stacks Project in Lean
(`Stacks.Ample.IsInvertibleModule`, `Stacks.Ample.IsAmple`), `Y` is the zero scheme of `t`, and
"`t` is regular" is "`Y` is an effective Cartier divisor" (a hypothesis the proof does not
use). The proof rests on [Stacks, Tag 0EL2] (with `depth + dim {x}‾ > 1` off `Y`, which SGA's
hypothesis implies) and on the algebraization half of [Stacks, Tag 0EL7], rerun with
`depth + dim {x}‾ > 2` only at the points specializing into `Y` (Stacks asks it at every point
off `Y`, which SGA does not assume at closed points); SGA 1 X has the consequences on `π₁` for
normal and regular `X` (`SGA.SGA1.ExposeX.fullyFaithful_pullback_zeroScheme`,
`SGA.SGA1.ExposeX.isEquivalence_pullback_zeroScheme`). -/
def ProjectiveLefschetzStatement : Prop :=
  ∀ (K : Type u) [Field K] (X : Scheme.{u}) (f : X ⟶ Spec (.of K)) [IsProper f]
    [IsLocallyNoetherian X] (L : X.Modules) [Stacks.Ample.IsInvertibleModule X L],
    Stacks.Ample.IsAmple X L → ∀ t : Γ(L, ⊤),
    Stacks.Divisors.IsEffectiveCartierDivisor (zeroScheme X L t) →
    (∀ x : X, IsClosed ({x} : Set X) →
      2 ≤ Module.depth (X.presheaf.stalk x) (maximalIdeal (X.presheaf.stalk x))
        (X.presheaf.stalk x)) →
    Lef X (zeroScheme X L t) ∧
      ((∀ y : X, y ∈ (zeroScheme X L t).support → IsClosed ({y} : Set X) →
          3 ≤ Module.depth (X.presheaf.stalk y) (maximalIdeal (X.presheaf.stalk y))
            (X.presheaf.stalk y)) →
        Leff X (zeroScheme X L t))

end SGA.SGA2.ExposeX
