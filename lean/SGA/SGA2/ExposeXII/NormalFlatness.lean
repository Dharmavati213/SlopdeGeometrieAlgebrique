/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA2.ExposeX.Purity
import SGA.SGA2.ExposeXI.Parafactorial
import StacksFrontier.RingTheory.LocalCohomology.HartshorneConnectedness
import StacksFrontier.AlgebraicGeometry.FormalGeometry.AlgebraizationCoherentFormal.GlobalProperOverCompleteLocal
import StacksFrontier.AlgebraicGeometry.FundamentalGroup.PuncturedSpectrumFiniteEtaleFullyFaithful

/-!
# SGA 2, Exposé XII, §4: formal completion and normal flatness (local statements)

SGA 2 XII.4 studies a noetherian local ring `A` with an ideal `J ⊆ 𝔪` such that `A` is *normally
flat along `J`* (`gr_J(A) = ⊕ Jᵐ/Jᵐ⁺¹` flat, i.e. free, over `A₀ = A/J`) and `depth A₀ ≥ 3`:

* XII.4.6: `U = Spec A ∖ {𝔪}` and `U₀ = V(J) ∖ {𝔪}` are connected, `π₁(U₀) → π₁(U)` is surjective
  and `Pic(U) → Pic(U₀)` is injective (for `A` `J`-adically complete);
* XII.4.7: if `A₀` is pure (resp. parafactorial), so is `A`;
* XII.4.8: for `f : X → Y` flat, if `𝒪_{X_y,x}` is pure (resp. parafactorial) of depth `≥ 3`, so is
  `𝒪_{X,x}`.

Here: the definition `IsNormallyFlat` (XII.4.1 a)); XII.4.6 a), connectedness, from
[Stacks, Tag 0BLR] (`isConnected_puncturedSpectrum_of_normallyFlat`, with `depth A ≥ 2` as a
hypothesis: SGA obtains it from normal flatness through the lemma XII.4.2, which is not
formalized); XII.4.5, XII.4.7 and XII.4.8 as statements (`NormallyFlatAlgebraizationStatement`,
`PurityAscentStatement`, `FlatPurityAscentStatement`). XII.4.1–4.4 (finiteness of
`⊕ Rᵖi_*(𝒥ᵐF)` over the Rees algebra, the depth lemma 4.2, the general form of 4.5) are not
formalized. The Stacks Project has the principal case `J = (f)` of the
ingredients ([Stacks, Tag 0EKZ], [Stacks, Tag 0BLP], [Stacks, Tag 0BLM], [Stacks, Tag 0F2B],
[Stacks, Tag 0F2D], [Stacks, Tag 0F2F]); SGA 2 X.3.9
(`SGA.SGA2.ExposeX.purityHypersurfaceStatement`) is the purity half of XII.4.7 for
`J = (t)`. "Pure" and "parafactorial" are SGA 2 X.3.2 and XI.3.2 (`SGA.SGA2.ExposeX.IsPure`,
`SGA.SGA2.ExposeXI.IsParafactorial`).
-/

universe u

open CategoryTheory AlgebraicGeometry IsLocalRing

namespace SGA.SGA2.ExposeXII

open SGA.SGA2.ExposeX SGA.SGA2.ExposeXI

/-- SGA 2 XII.4.1 a), for a ring: `A` is *normally flat along* the ideal `J` if every graded piece
`Jⁿ/Jⁿ⁺¹` of `gr_J(A)` is flat over `A₀ = A/J`. (Over a noetherian local ring these finite modules
are then free, which is the form used in XII.4.5.) -/
def IsNormallyFlat (A : Type u) [CommRing A] (J : Ideal A) : Prop :=
  ∀ n : ℕ, Module.Flat (A ⧸ J) (↥(J ^ n) ⧸ J • (⊤ : Submodule A ↥(J ^ n)))

/-- XII.4.6 a), connectedness: let `A` be a noetherian local ring, `J ⊆ 𝔪` an ideal, `A₀ = A/J`
with `depth A₀ ≥ 3`. Then `U₀ = V(J) ∖ {𝔪}`, the punctured spectrum of `A₀`, is connected; and if
`depth A ≥ 2`, the punctured spectrum `U` of `A` is connected ([Stacks, Tag 0BLR]).

Compared with SGA: SGA assumes `A` `J`-adically complete and normally flat along `J`
(`IsNormallyFlat`), from which it deduces `depth A ≥ depth A₀ ≥ 3` (XII.4.2); here neither
completeness nor normal flatness is assumed, and `depth A ≥ 2` is assumed instead for `U`. The
assertions on `π₁` and `Pic` are not formalized. -/
theorem isConnected_puncturedSpectrum_of_normallyFlat (A : Type u) [CommRing A]
    [IsNoetherianRing A] [IsLocalRing A] (J : Ideal A) [Nontrivial (A ⧸ J)]
    (hdepth₀ : 3 ≤ Module.depth (A ⧸ J) (maximalIdeal (A ⧸ J)) (A ⧸ J))
    (hdepth : 2 ≤ Module.depth A (maximalIdeal A) A) :
    _root_.IsConnected ({closedPoint A}ᶜ : Set (PrimeSpectrum A)) ∧
      _root_.IsConnected ({closedPoint (A ⧸ J)}ᶜ : Set (PrimeSpectrum (A ⧸ J))) :=
  ⟨Stacks.PuncturedSpectrum.isConnected_puncturedSpectrum_of_two_le_depth A hdepth,
    Stacks.PuncturedSpectrum.isConnected_puncturedSpectrum_of_two_le_depth (A ⧸ J)
      (le_trans (by norm_num) hdepth₀)⟩

/-- XII.4.5 (statement only): let `A` be a noetherian local ring, `J ⊆ 𝔪` an ideal, `A₀ = A/J`,
with (i) `depth A₀ ≥ 3`, (ii) `gr_J(A)` free over `A₀` (here: `IsNormallyFlat`), (iii) `A`
`J`-adically complete. Let `U = Spec A ∖ {𝔪}`, `U₀ = V(J) ∩ U` and `Û` the formal completion of `U`
along `U₀`. Then `F ↦ F̂` is fully faithful on locally free coherent `𝒪_U`-modules (`Γ(U, E) →
Γ(Û, Ê)` is bijective for `E` locally free), and every locally free coherent `𝒪_Û`-module is the
completion of a coherent (not necessarily locally free) `𝒪_U`-module.

Compared with SGA: the formal completion is the tower of infinitesimal neighbourhoods of `U₀` in
`U` (as in `SGA.SGA2.ExposeX.Lef`), and `𝒪_Û`-modules are coherent adic systems. For `J = (f)`
principal, the Stacks Project has the colimit form ([Stacks, Tag 0EKZ], [Stacks, Tag 0BLP]). -/
def NormallyFlatAlgebraizationStatement : Prop :=
  ∀ (A : Type u) [CommRing A] [IsNoetherianRing A] [IsLocalRing A] (J : Ideal A)
    [Nontrivial (A ⧸ J)],
    3 ≤ Module.depth (A ⧸ J) (maximalIdeal (A ⧸ J)) (A ⧸ J) → IsNormallyFlat A J →
    IsAdicComplete J A →
    Stacks.FundamentalGroup.SectionsCompleteFiniteLocallyFree
        (Stacks.Algebraization.idealSheafNearVanishing A J (maximalIdeal A)).subschemeι ∧
      ∀ F : Stacks.Coherent.CoherentAdicSystems
          (Stacks.Algebraization.idealSheafNearVanishing A J (maximalIdeal A)),
        Stacks.Algebraization.IsFiniteLocallyFreeAdic _ F →
          Stacks.Algebraization.IsCompletionOfCoherent _ F

/-- XII.4.7 (statement only): let `A` be a noetherian local ring, `J ⊆ 𝔪` an ideal and `A₀ = A/J`,
with `depth A₀ ≥ 3` and `gr_J(A)` free over `A₀` (here: normally flat, `IsNormallyFlat`, which is
the same for these finite modules over the local ring `A₀`). If `A₀` is pure (X.3.2), so is `A`;
if `A₀` is parafactorial (XI.3.2), so is `A`. -/
def PurityAscentStatement : Prop :=
  ∀ (A : Type u) [CommRing A] [IsNoetherianRing A] [IsLocalRing A] (J : Ideal A)
    [Nontrivial (A ⧸ J)],
    3 ≤ Module.depth (A ⧸ J) (maximalIdeal (A ⧸ J)) (A ⧸ J) → IsNormallyFlat A J →
      (IsPure (A ⧸ J) → IsPure A) ∧ (IsParafactorial (A ⧸ J) → IsParafactorial A)

/-- XII.4.8 (statement only): let `f : X → Y` be a flat morphism of locally noetherian schemes,
`x ∈ X` and `y = f(x)`. If the local ring `𝒪_{X_y,x}` of the fibre is pure (resp. parafactorial)
of depth `≥ 3`, so is `𝒪_{X,x}`.

Compared with SGA: the local ring of the fibre `X_y` at `x` is written as the quotient
`𝒪_{X,x}/𝔪_y 𝒪_{X,x}` (to which it is isomorphic). -/
def FlatPurityAscentStatement : Prop :=
  ∀ (X Y : Scheme.{u}) [IsLocallyNoetherian X] [IsLocallyNoetherian Y] (f : X ⟶ Y) [Flat f]
    (x : X),
    let I : Ideal (X.presheaf.stalk x) :=
      (maximalIdeal (Y.presheaf.stalk (f x))).map (f.stalkMap x).hom
    ∀ [Nontrivial (X.presheaf.stalk x ⧸ I)],
      3 ≤ Module.depth (X.presheaf.stalk x ⧸ I) (maximalIdeal (X.presheaf.stalk x ⧸ I))
          (X.presheaf.stalk x ⧸ I) →
        (IsPure (X.presheaf.stalk x ⧸ I) → IsPure (X.presheaf.stalk x)) ∧
          (IsParafactorial (X.presheaf.stalk x ⧸ I) → IsParafactorial (X.presheaf.stalk x))

end SGA.SGA2.ExposeXII
