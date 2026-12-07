/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import StacksFrontier.AlgebraicGeometry.Morphisms.FlatMorphisms.FlatLocusBaseChange
import StacksFrontier.RingTheory.Flat.FiniteFreeResidueExtension
import StacksFrontier.RingTheory.Module.Free.Basis
import StacksFrontier.RingTheory.Norm.NonvanishingFibre

/-!
# SGA 3, Exposé V: the lemmas 4.1.1, 4.1.2, 4.1.3, 4.2 and 7.4

* 4.1.1: the norm of `a ∈ A'` lies in `𝔭` iff `a` lies in a prime of `A'` over `𝔭`.
* 4.1.2: a flat local extension with a given residue field (Stacks 03C3, 07NE).
* 4.1.3: a finite monomorphism is a closed immersion (mathlib).
* 4.2: a generating submodule contains a basis (Stacks 03C1).
* 7.4 (i), one direction, for quasi-coherent modules (Stacks 047C). 7.4 (ii) is a private
  declaration of Stacks and is not recorded.
-/

universe v u

open AlgebraicGeometry CategoryTheory IsLocalRing

namespace SGA.SGA3.ExposeV

/-- V.4.1.1: let `A'` be a finite projective `A`-algebra (SGA: of constant rank `n`). The norm of
`a ∈ A'` lies in a prime `𝔭` of `A` iff `a` lies in some prime of `A'` over `𝔭`. -/
theorem norm_mem_iff {A A' : Type u} [CommRing A] [CommRing A'] [Algebra A A'] [Module.Finite A A']
    [Module.Projective A A'] (p : PrimeSpectrum A) (a : A') :
    Algebra.projectiveNorm A a ∈ p.asIdeal ↔
      ∃ q : PrimeSpectrum A', PrimeSpectrum.comap (algebraMap A A') q = p ∧ a ∈ q.asIdeal :=
  Algebra.projectiveNorm_mem_iff_exists_comap_eq p a

/-- V.4.1.2, first assertion: let `A` be a local ring with residue field `k` and `K` an extension
of `k`. There is a flat local `A`-algebra `B` with `𝔪 B` maximal and residue field `K`. -/
alias exists_flat_residueField := IsLocalRing.exists_flat_residueField_algEquiv

/-- V.4.1.2, second assertion: if `K` is finite over `k`, one may take `B` finite free over `A`.
(Stacks 07NE: for any prime `𝔭` of any ring, with the conclusion stated at `𝔭`.) -/
alias exists_finiteFree_residueField := exists_isFiniteFree_residueField_equiv

/-- V.4.1.3: a finite monomorphism of schemes is a closed immersion. -/
theorem isClosedImmersion_of_isFinite_of_mono {T Z : Scheme.{u}} (f : T ⟶ Z) [IsFinite f]
    [Mono f] : IsClosedImmersion f :=
  (IsClosedImmersion.iff_isFinite_and_mono f).mpr ⟨inferInstance, inferInstance⟩

/-- V.4.2: let `B` be a local ring with infinite residue field, `A` a semilocal `B`-algebra with
`𝔫 A` contained in the radical, `M` a free `A`-module of finite rank, and `N` a `B`-submodule which
generates `M` over `A`. Then `N` contains a basis of `M` over `A`. -/
alias contains_basis_of_generates := contains_sBasis_of_generates

/-- V.7.4 (i), "only if", for a quasi-coherent module `F` on `F₁` (SGA: `F = 𝒪`):
flatness of `F` at `v(x)` follows from flatness of its pullback at `x` when `u` is flat at
`d'(x)`. -/
alias isFlatOverAt_of_pullback := isFlatOverAt_of_modulePullback

end SGA.SGA3.ExposeV
