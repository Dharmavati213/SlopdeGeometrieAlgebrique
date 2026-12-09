/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeXXI.RootData
import SGA.SGA3.ExposeXXI.PairsOfRoots
import SGA.SGA3.ExposeXXI.SimpleRoots
import SGA.SGA3.ExposeXXI.Subsystems
import SGA.SGA3.ExposeXXI.ClosedSets
import SGA.SGA3.ExposeXXI.ExtendSimpleRoots
import SGA.SGA3.ExposeXXI.WeylGroup
import SGA.SGA3.ExposeXXI.CoxeterPresentation
import SGA.SGA3.ExposeXXI.RankTwo
import SGA.SGA3.ExposeXXI.WeylChambers
import SGA.SGA3.ExposeXXI.Morphisms
import SGA.SGA3.ExposeXXI.Decomposition
import SGA.SGA3.ExposeXXI.RootLengths
import SGA.SGA3.ExposeXXI.DynkinStructures
import SGA.SGA3.ExposeXXI.DynkinAutomorphisms
import SGA.SGA3.ExposeXXI.DynkinAutomorphismList
import SGA.SGA3.ExposeXXI.PMorphismTypes
import SGA.SGA3.ExposeXXI.PMorphismPinned
import SGA.SGA3.ExposeXXI.PMorphismComposites
import SGA.SGA3.ExposeXXI.CartanMatrices
import SGA.SGA3.ExposeXXI.InducedData
import SGA.SGA3.ExposeXXI.MorphismFactorization
import SGA.SGA3.ExposeXXI.Radical
import SGA.SGA3.ExposeXXI.Products
import SGA.SGA3.ExposeXXI.IrreducibleProducts
import SGA.SGA3.ExposeXXI.RadicalPairing
import SGA.SGA3.ExposeXXI.DynkinClassification
import SGA.SGA3.ExposeXXI.WeylDuality
import SGA.SGA3.ExposeXXI.IndivisibleRoots
import SGA.SGA3.ExposeXXI.ProportionalCoroots
import SGA.SGA3.ExposeXXI.PositiveRootReduction
import SGA.SGA3.ExposeXXI.BaseLattice
import SGA.SGA3.ExposeXXI.LongHomForm
import SGA.SGA3.ExposeXXI.RankTwoHalfSums
import SGA.SGA3.ExposeXXI.ProductWeylGroup
import SGA.SGA3.ExposeXXI.ChamberOfForms
import SGA.SGA3.ExposeXXI.SemisimpleAutomorphisms
import SGA.SGA3.ExposeXXI.ChamberCorrespondence
import SGA.SGA3.ExposeXXI.RootRelations
import SGA.SGA3.ExposeXXI.SimpleRootConditions
import SGA.SGA3.ExposeXXI.WeightLattice
import SGA.SGA3.ExposeXXI.SemisimpleData
import SGA.SGA3.ExposeXXI.SemisimpleSubdata
import SGA.SGA3.ExposeXXI.SemisimpleProducts
import SGA.SGA3.ExposeXXI.TrivialFactor
import SGA.SGA3.ExposeXXI.AutomorphismFiniteness
import SGA.SGA3.ExposeXXI.RadicalData
import SGA.SGA3.ExposeXXI.InfiniteDihedral
import SGA.SGA3.ExposeXXI.IsogenyDuality
import SGA.SGA3.ExposeXXI.NDuality
import SGA.SGA3.ExposeXXI.CenterDuality
import SGA.SGA3.ExposeXXI.PiProducts
import SGA.SGA3.ExposeXXI.RationalDuality
import SGA.SGA3.ExposeXXI.CartanSimplyConnected
import SGA.SGA3.ExposeXXI.WeightsInLattice
import SGA.SGA3.ExposeXXI.CenterProducts
import SGA.SGA3.ExposeXXI.PiWeylGroup
import SGA.SGA3.ExposeXXI.PMorphismLengths
import SGA.SGA3.ExposeXXI.CenterOfProduct
import SGA.SGA3.ExposeXXI.CenterWeylAction
import SGA.SGA3.ExposeXXI.NonReducedLengths
import SGA.SGA3.ExposeXXI.RankTwoSequences
import SGA.SGA3.ExposeXXI.RankTwoDihedral
import SGA.SGA3.ExposeXXI.RankTwoHeights
import SGA.SGA3.ExposeXXI.ChamberWalls
import SGA.SGA3.ExposeXXI.WeylChamberWalls
import SGA.SGA3.ExposeXXI.PinnedRootData

/-!
# SGA 3, Exposé XXI: root data

* `RootData`: part of XXI §1, with the base change from `ℤ` to `ℚ`.
* `IndivisibleRoots`, `ProportionalCoroots`: 2.1.1–2.1.6, indivisible roots, the coroots of
  proportional roots, and the root data of semisimple rank one; 3.1.11; 3.2.12 for the coroots.
* `PositiveRootReduction`: 3.1.2, 3.2.7, 3.2.16, 3.3.3, 3.3.4, 3.3.9.
* `BaseLattice`: 3.1.8, a base is a basis of `Γ₀(R)`; 3.2.10; 3.4.6.
* `LongHomForm`: 7.2.8, 7.2.9, the form `(u(x), y)` is symmetric and positive definite.
* `RankTwoHalfSums`: 4.0, the half-sums of the positive roots in rank 2.
* `ProductWeylGroup`: 6.4.2, the Weyl group of a product.
* `ChamberOfForms`: 3.6.1, 3.6.2, 3.6.5 (closure), chambers of independent linear forms.
* `SemisimpleAutomorphisms`: 6.7.3–6.7.7, the finite group `Aut^s(𝓡)`.
* `ChamberCorrespondence`: 6.1.3 for Weyl chambers.
* `SimpleRootConditions`: 3.1.5, the three conditions on a system of simple roots are equivalent,
  and for reduced data they describe the supports of mathlib's `RootPairing.Base`.
* `WeightLattice`: 6.6.6–6.6.8, the morphism `𝓡 → sc(𝓡)`; `M = Λ(𝓡)` and `M ⊂ Λ(𝓡)`.
* `SemisimpleData`: 6.5.4–6.5.6, 6.5.9 (i) ⇔ (ii): `ss(𝓡)`, `dér(𝓡)`, the row of isogenies, `K(h) ≅ N(𝓡)`.
* `SemisimpleSubdata`: 6.5.11, `ss(𝓡_{Δ'})` and `dér(𝓡_{Δ'})`.
* `SemisimpleProducts`: 6.5.7–6.5.9, `ss(𝓡) × corad(𝓡) → 𝓡`, `K(h₁) ≅ N(𝓡)`.
* `TrivialFactor`: 6.5.9 (iv), (v), 6.5.10: products of morphisms, `ad(𝓡) × 𝓡₀ → 𝓡 → sc(𝓡) × 𝓡₀`.
* `AutomorphismFiniteness`: 6.7.8, `Aut(𝓡)` is finite iff `rgred - rgss ≤ 1`.
* `RadicalData`: 6.3.4–6.3.6 for the root data `corad(𝓡)`, `rad(𝓡)`.
* `InfiniteDihedral`: 3.4.4 for every invariant subgroup.
* `IsogenyDuality`: 6.2.3, `K(f)` and `K(ᵗf)` are in duality.
* `NDuality`: 6.3.5, `N(𝓡)` and `N(𝓡^*)` are in duality; 6.5.8 for `h₂`.
* `CenterDuality`: 6.6.10, 6.6.11, the group `Z(𝓡)` and the duality of `Z(𝓡)`, `Z(𝓡^*)`.
* `PiProducts`, `PiWeylGroup`: 6.4.2–6.4.4 for finitely many factors, with the Weyl group.
* `RationalDuality`: 1.2.3 and 1.2.5 for a root datum, in `M ⊗ ℚ`.
* `NonReducedLengths`: 7.2.4, in a datum that is not reduced, non-proportional roots of `R₁` are orthogonal.
* `RankTwoSequences`: 4.1, the sequences `u_k` in rank 2 (periodicity, end values, positivity); 4.2; 4.3 for the elements `w_k`.
* `RankTwoDihedral`: 4.3 for every element of `W_{α,β}`; `(s_β s_α)^n = 1`; `W_{α,β} = {w_0, …, w_{2n-1}}`.
* `RankTwoHeights`: 4.4, with its strict part: `ord_Δ(w γ) < ord_Δ(γ)` for `w ∈ W_{α,β}`, `w ≠ 1, s_β`.
* `ChamberWalls`: 3.6.3, 3.6.5 (walls), 3.6.6, 3.6.7 (faces) for chambers of independent forms.
* `WeylChamberWalls`: 3.6.9 (ii), the end: the walls of a Weyl chamber are the hyperplanes of the simple roots.
* `PinnedRootData`: XXIII 1.5, pinned root data; composition and identity of `p`-morphisms (6.8).
* `PMorphismLengths`: 7.5.2, first sentence: `q(α)` depends only on the length of `α`.
* `CartanSimplyConnected`: 7.3.2 for simply connected data, as an isomorphism of the data.
* `CenterWeylAction`: 6.6.10, the action of `Aut(𝓡) ⊃ W` on `Λ(𝓡)` and `Z(𝓡)`.
* `CenterOfProduct`: 6.6.12, `Z(𝓡 × 𝓡') ≅ Z(𝓡) × Z(𝓡')`.
* `CenterProducts`: 6.6.12, `M / Γ₀(R)` for a product of trivial and simply connected data.
* `WeightsInLattice`: 6.6.9, `M ⊃ Λ(𝓡)` iff `ss(𝓡)` is simply connected; then `𝓡 ≅ ss(𝓡) × corad(𝓡)`.

See `notes/topics/sga3-open-items.md`; the docstrings say how each statement differs from SGA 3.
-/
