/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA4.ExposeI.GeneratingFamiliesCounts

/-!
# SGA 4, Exposé I, 7.5.3 for categories with kernels of pairs

`GeneratingFamiliesCounts` proves 7.5.2: if `P` is generating by epimorphisms, a strict quotient of
a family `X_i` is known from the pairs of arrows `T → X_i`, `T → X_j` (with `T` in `P`) that it
identifies. 7.5.3 says the same for `P` generating only for strict monomorphisms, for the effective
quotients, if the products `X_i × X_j` exist.

If `E` has kernels of pairs, a family generating for strict monomorphisms is generating
(`isSeparating_of_detectsStrictMono`), so 7.5.3 follows from 7.5.2, for all strict quotients:

* `existsUnique_iso_of_family_of_detectsStrictMono`;
* `mk_strictFamilyQuotient_le_of_detectsStrictMono`, the bound.

Without kernels of pairs this is open: SGA's argument (the strict subobjects `X_i ×_{X'} X_j` of
`X_i × X_j` are known by their points) needs the intersection of two strict subobjects.
-/

universe w v u

open CategoryTheory Limits

namespace SGA.SGA4.ExposeI

variable {E : Type u} [Category.{v} E] {P : ObjectProperty E} {ι : Type w} {X : ι → E}

/-- **I.7.5.3**, if `E` has kernels of pairs: let `P` be generating for strict monomorphisms. If
two strict quotients `Q`, `Q'` of the family `X_i` identify the same pairs of arrows `T → X_i`,
`T → X_j` with `T` in `P`, then there is exactly one isomorphism between them that agrees with the
arrows from the `X_i`. -/
theorem existsUnique_iso_of_family_of_detectsStrictMono [HasEqualizers E]
    (hP : DetectsStrictMono P) (Q Q' : StrictFamilyQuotient X)
    (h : ∀ ⦃G : E⦄, P G → ∀ (i j : ι) (a : G ⟶ X i) (b : G ⟶ X j),
      a ≫ Q.p i = b ≫ Q.p j ↔ a ≫ Q'.p i = b ≫ Q'.p j) :
    ∃! e : Q.pt ≅ Q'.pt, ∀ i, Q.p i ≫ e.hom = Q'.p i :=
  existsUnique_iso_of_family (isSeparating_of_detectsStrictMono hP) Q Q' h

variable (X) in
/-- **I.7.5.3**, the bound, if `E` has kernels of pairs and `P` is generating for strict
monomorphisms: the set of strict quotients of a family `X_i` has at most
`∏_T ∏_{i, j} 2 ^ (card Hom(T, X_i) × card Hom(T, X_j))` elements. -/
theorem mk_strictFamilyQuotient_le_of_detectsStrictMono [HasEqualizers E]
    (hP : DetectsStrictMono P) :
    Cardinal.lift.{max u v w} (Cardinal.mk (Quotient (strictFamilyQuotientSetoid X))) ≤
      Cardinal.lift.{max u v w} (Cardinal.mk
        (∀ T : {T // P T}, ∀ p : ι × ι, Set ((T.1 ⟶ X p.1) × (T.1 ⟶ X p.2)))) :=
  mk_strictFamilyQuotient_le X (isSeparating_of_detectsStrictMono hP)

end SGA.SGA4.ExposeI
