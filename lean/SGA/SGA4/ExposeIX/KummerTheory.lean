/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Etale.AbelianSheaves
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.KummerTheory.Sequence
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Picard.MultiplicativeFirstCohomology
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ArtinSchreierSequence.ConstantKernel

/-!
# SGA 4 IX §3: Kummer and Artin–Schreier theory

* IX 3.2 (Kummer): for `n` invertible on `X`, `0 → μ_n → 𝔾_m → 𝔾_m → 0` (the last map
  `u ↦ u^n`) is an exact sequence of abelian sheaves on `X_ét` (`kummerSequence_shortExact`).
* IX 3.3 (Hilbert 90): `H^1(X_ét, 𝔾_m) ≅ Pic X` (`etaleH1MultiplicativeAddEquivPicard`,
  Stacks 03P8).
* IX 3.5 (Artin–Schreier): for `X` of characteristic `p > 0`,
  `0 → ℤ/p → 𝒪_X → 𝒪_X → 0` (the last map `f ↦ f^p - f`) is exact on `X_ét`
  (`constantArtinSchreierSequence_shortExact`).

All three are stated on mathlib's small étale site with coefficients in `AddCommGrpCat.{u + 1}`,
from the Stacks Project in Lean. Missing: IX 3.4 (Cartier divisors), 3.6 (`H^1(X, ℤ) = 0` for
`X` geometrically unibranch).
-/

universe u

open CategoryTheory Limits AlgebraicGeometry

namespace SGA.SGA4.ExposeIX

/-- IX.3.2 (Kummer theory; Stacks 03PL on mathlib's small étale site): for `n ≠ 0` invertible on
`X`, the sequence `0 → μ_n → 𝔾_m → 𝔾_m → 0` of abelian sheaves on `X_ét`, with `𝔾_m → 𝔾_m` the
`n`-th power map and `μ_n` its kernel, is short exact. -/
theorem kummerSequence_shortExact (X : Scheme.{u}) {n : ℕ} (hn0 : n ≠ 0)
    (hX : IsUnit ((n : ℕ) : Γ(X, ⊤))) : (Stacks.Kummer.kummerSequence.{u, 0} X n).ShortExact :=
  Stacks.Kummer.kummerSequence_shortExact X hn0 hX

/-- IX.3.3 (Hilbert's theorem 90; Stacks 03P8): `H^1(X_ét, 𝔾_m) ≅ Pic X` for every scheme `X`,
where `Pic X` is the group of isomorphism classes of invertible `𝒪_X`-modules. -/
noncomputable def etaleH1MultiplicativeAddEquivPicard (X : Scheme.{u}) :
    Sheaf.H.{u + 1} (Stacks.Kummer.multiplicativeSheaf.{u, 0} X) 1 ≃+ Stacks.Picard.ofScheme X :=
  Stacks.Kummer.etaleH1MultiplicativeAddEquivPicard X

/-- IX.3.5 (Artin–Schreier theory): for a scheme `X` of characteristic `p` (`p` prime, `p = 0` in
`Γ(X, 𝒪_X)`), the sequence `0 → ℤ/p → 𝔾_a → 𝔾_a → 0` of abelian sheaves on `X_ét`, with
`𝔾_a → 𝔾_a` the map `f ↦ f^p - f` and `ℤ/p` the constant sheaf, is short exact. -/
theorem constantArtinSchreierSequence_shortExact (X : Scheme.{u}) {p : ℕ} (hp : p.Prime)
    (hX : (p : Γ(X, ⊤)) = 0) :
    (Stacks.ArtinSchreier.constantArtinSchreierSequence.{u, 0} X hp hX).ShortExact :=
  Stacks.ArtinSchreier.constantArtinSchreierSequence_shortExact X hp hX

end SGA.SGA4.ExposeIX
