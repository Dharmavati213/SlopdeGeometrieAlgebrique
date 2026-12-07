/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Etale.AbelianSheaves
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.AffineAnalogProper.Gabber.Theorem
import StacksFrontier.RingTheory.Henselian.Pair.LocalRing

/-!
# SGA 4, Exposé VIII, 8.6: cohomology over a henselian local ring, torsion sheaves

Let `A` be a henselian local ring with residue field `k`. SGA: `H^n(Spec A, F) → H^n(Spec k, F)` is
bijective, for every abelian étale sheaf `F` on `Spec A`.

`bijective_restriction_residueField` proves this for torsion sheaves `F`. It is Gabber's theorem
(Stacks 09ZI), which holds for every henselian pair. The case of any `F` is missing; SGA deduces
it from the Hochschild–Serre spectral sequence (8.5).
-/

universe u

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme Stacks.EtaleCohomology

namespace SGA.SGA4.ExposeVIII

/-- VIII.8.6 for torsion sheaves (Stacks 09ZI): if `A` is a henselian local ring with residue field
`k`, and `F` is a torsion abelian étale sheaf on `Spec A`, then
`H^n(Spec A, F) → H^n(Spec k, F)` is bijective for all `n`. -/
theorem bijective_restriction_residueField (A : Type u) [CommRing A] [HenselianLocalRing A]
    (F : Sheaf (Spec (.of A)).smallEtaleTopology AddCommGrpCat.{u + 1})
    (hF : Stacks.Torsion.torsionSheafProperty (Spec (.of A)).smallEtaleTopology F) (n : ℕ) :
    Function.Bijective (etaleCohomologyRestrictionMap.{u, 0, u + 1}
      (Spec.map (CommRingCat.ofHom (IsLocalRing.residue A))) F n) :=
  etaleCohomologyRestrictionMap_bijective_of_henselianPair A (IsLocalRing.maximalIdeal A)
    (henselianPair_maximalIdeal A) F hF n

end SGA.SGA4.ExposeVIII
