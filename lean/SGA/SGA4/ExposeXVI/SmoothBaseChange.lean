/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Etale.AbelianSheaves
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.SmoothBaseChange.Unconditional
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.SmoothBaseChange.SeparablyClosedFieldInvariance
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.LocalAcyclicity.SmoothProperSpecializationUnconditional

/-!
# SGA 4 XVI §1–2: the smooth base change theorem and its first consequences

SGA 4 XVI 1.2 (the smooth base change theorem): for a cartesian square

```
X' --g'--> X
|f'        |f
v          v
S' --g---> S
```

with `g` smooth and `f` quasi-compact and quasi-separated, and a torsion abelian sheaf `F` on
`X_ét` whose torsion is prime to the residue characteristics of `S`, the base change morphisms
`φ^q : g^* R^q f_* F → R^q f'_* g'^* F` are isomorphisms for every `q` (also `q = 0` for sheaves of
sets, `q ≤ 1` for ind-`L`-groups). XVI 1.6: étale cohomology does not change under an extension
`K/k` of separably closed fields, for coefficients prime to the characteristic. XVI 2.3: for `f`
proper and locally acyclic and `F` locally constant, the specialization maps of `R^q f_* F` are
bijective.

This file records, from the Stacks Project in Lean:

* XVI 1.2 for abelian sheaves, in every degree
  (`isIso_higherBaseChangeMapAb_of_smooth`, Stacks 0EYU), and as an isomorphism
  `g^* R^q f_* F ≅ R^q f'_* g'^* F` in this repository's vocabulary
  (`etaleHigherDirectImageSmoothBaseChangeIso`);
* XVI 1.6 for complexes (`bijective_etaleCohomology_pullback_of_isSepClosed`,
  `isIso_derivedUnit_baseChange_of_isSepClosed`, Stacks 0F0B);
* XVI 2.3 for `f` smooth and proper (`isIso_specializationMap_of_smooth_of_isProper`,
  Stacks 0GKD).

Stacks names the smooth morphism `f` and the quasi-compact quasi-separated one `g`, the reverse
of SGA; the statements below use SGA's letters. Coefficients are abelian sheaves with values in
`AddCommGrpCat.{u + 1}` (`SGA.Foundations.Etale.AbelianSheaves`).

Missing: XVI 1.1 (base change along a universally locally acyclic morphism, abstract form) in
degrees `≥ 1`; the non-abelian cases (`q ≤ 1`, sheaves of groups) of 1.1, 1.2, 1.6, 2.1–2.3;
XVI 1.5 as a local acyclicity statement; 2.1 for proper locally acyclic morphisms in SGA's form;
2.4–2.5.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry

namespace SGA.SGA4.ExposeXVI

section SmoothBaseChange

variable {X S S' X' : Scheme.{u}} (g : S' ⟶ S) (f' : X' ⟶ S') (g' : X' ⟶ X) (f : X ⟶ S)

/-- XVI.1.2 (smooth base change; Stacks 0EYU): for a cartesian square `X' = X ×_S S'` with
`g : S' ⟶ S` smooth and `f : X ⟶ S` quasi-compact and quasi-separated, and an abelian sheaf `F`
on `X_ét` every element of every stalk of which is killed by an integer `n > 0` invertible on
`S` (that is, `F` is a torsion sheaf with torsion prime to the residue characteristics of `S`),
the base change morphism `φ^q : g^* R^q f_* F → R^q f'_* g'^* F` is an isomorphism for every
`q`. This is the abelian case of XVI 1.2. The base change morphism is Stacks'
`higherBaseChangeMapAb`, the degree-`q` cohomology of the derived base change morphism; its
identification with SGA's `φ^q` (XII 4.2) is not formalized. -/
theorem isIso_higherBaseChangeMapAb_of_smooth (sq : IsPullback f' g' g f) [Smooth g]
    [QuasiCompact f] [QuasiSeparated f] (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1})
    (hF : ∀ (t : GeometricPoint X) (a : (Scheme.etaleStalkAb t).obj F),
      ∃ n : ℕ, 0 < n ∧ IsUnit ((n : ℤ) : Γ(S, ⊤)) ∧ n • a = 0) (q : ℕ) :
    IsIso ((Stacks.EtaleCohomology.higherBaseChangeMapAb g f f' g' sq.w q).app F) :=
  Stacks.EtaleCohomology.SmoothBaseChange.isIso_higherBaseChangeMapAb_app_of_smooth
    g f' g' f sq F hF q

/-- XVI.1.2, as an isomorphism in this repository's vocabulary: under the hypotheses of
`isIso_higherBaseChangeMapAb_of_smooth`, `g^* R^q f_* F ≅ R^q f'_* g'^* F`, where `g^*`, `g'^*`
are `Scheme.etalePullbackAb` and `R^q` is `Scheme.etaleHigherDirectImage`. -/
noncomputable def etaleHigherDirectImageSmoothBaseChangeIso (sq : IsPullback f' g' g f)
    [Smooth g] [QuasiCompact f] [QuasiSeparated f]
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1})
    (hF : ∀ (t : GeometricPoint X) (a : (Scheme.etaleStalkAb t).obj F),
      ∃ n : ℕ, 0 < n ∧ IsUnit ((n : ℤ) : Γ(S, ⊤)) ∧ n • a = 0) (q : ℕ) :
    (Scheme.etalePullbackAb g).obj ((Scheme.etaleHigherDirectImage f q).obj F) ≅
      (Scheme.etaleHigherDirectImage f' q).obj ((Scheme.etalePullbackAb g').obj F) :=
  (Scheme.etalePullbackAbIsoSmallEtalePullbackAb g).app _ ≪≫
    @asIso _ _ _ _ ((Stacks.EtaleCohomology.higherBaseChangeMapAb g f f' g' sq.w q).app F)
      (isIso_higherBaseChangeMapAb_of_smooth g f' g' f sq F hF q) ≪≫
    (Scheme.etaleHigherDirectImage f' q).mapIso
      ((Scheme.etalePullbackAbIsoSmallEtalePullbackAb g').app F).symm

end SmoothBaseChange

section FieldInvariance

attribute [local instance] HasDerivedCategory.standard

/-- XVI.1.6 (Stacks 0F0B (1)): let `K/k` be an extension of separably closed fields, `X` a
quasi-compact quasi-separated `k`-scheme, `p : X_K ⟶ X` its base change, and `E ∈ D⁺(X_ét)`
whose cohomology sheaves are torsion of orders invertible in `k`. Then for every `q` the
restriction map `H^q(X, E) → H^q(X_K, E|X_K)` is bijective; here `H^q(X, E)` is
`Hom_{D⁺}(ℤ[-q], E)`. SGA has a sheaf `E = F` and no finiteness hypothesis on `X`; here `E` is a
complex, but `X` is quasi-compact and quasi-separated. The identification of
`Hom_{D⁺}(ℤ[-q], F[0])` with `Sheaf.H F q` is not formalized here. -/
theorem bijective_etaleCohomology_pullback_of_isSepClosed {k K : Type u} [Field k] [Field K]
    [Algebra k K] [IsSepClosed k] [IsSepClosed K] {X XK : Scheme.{u}} (f : X ⟶ Spec (.of k))
    [QuasiCompact f] [QuasiSeparated f] (p : XK ⟶ X) (fK : XK ⟶ Spec (.of K))
    (sq : IsPullback p fK f (Spec.map (CommRingCat.ofHom (algebraMap k K))))
    (E : DerivedCategory.Plus (Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}))
    (hE : ∀ q : ℤ, Stacks.EtaleCohomology.HasTorsionOrdersInvertibleOn (Spec (.of k))
      ((DerivedCategory.Plus.homologyFunctor (Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1})
        q).obj E))
    (q : ℤ) :
    Function.Bijective
      (fun φ : (DerivedCategory.Plus.singleFunctor _ (-q)).obj
          (Stacks.EtaleCohomology.constantZ X) ⟶ E ↦
        (Stacks.EtaleCohomology.singleConstantZPullbackIso p (-q)).hom ≫
          (Stacks.EtaleCohomology.smallEtalePullbackAb p).rightDerivedFunctorPlus.map φ) :=
  Stacks.EtaleCohomology.bijective_etaleCohomology_pullback_of_isSepClosed f p fK sq E hE q

/-- XVI.1.6, local form (Stacks 0F0B (2)): under the hypotheses of
`bijective_etaleCohomology_pullback_of_isSepClosed` (without quasi-compactness of `X`), the unit
`E → Rp_* p^* E` of the derived adjunction of `p : X_K ⟶ X` is an isomorphism. In degree `0` and
for a sheaf `E = F`, this says `R^q p_* (p^* F) = 0` for `q > 0` and `F ≅ p_* p^* F`. -/
theorem isIso_derivedUnit_baseChange_of_isSepClosed {k K : Type u} [Field k] [Field K]
    [Algebra k K] [IsSepClosed k] [IsSepClosed K] {X XK : Scheme.{u}} (f : X ⟶ Spec (.of k))
    (p : XK ⟶ X) (fK : XK ⟶ Spec (.of K))
    (sq : IsPullback p fK f (Spec.map (CommRingCat.ofHom (algebraMap k K))))
    (E : DerivedCategory.Plus (Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}))
    (hE : ∀ q : ℤ, Stacks.EtaleCohomology.HasTorsionOrdersInvertibleOn (Spec (.of k))
      ((DerivedCategory.Plus.homologyFunctor (Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1})
        q).obj E)) :
    IsIso ((Stacks.EtaleCohomology.smallEtaleAdjunctionAb p).rightDerivedFunctorPlus.unit.app E) :=
  Stacks.EtaleCohomology.isIso_derivedUnit_baseChange_of_isSepClosed f p fK sq E hE

end FieldInvariance

section Specialization

attribute [local instance] HasDerivedCategory.standard

/-- XVI.2.3, for `f` smooth and proper (Stacks 0GKD): let `f : X ⟶ S` be smooth and proper and
`F` a locally constant abelian sheaf on `X_ét` whose stalks are torsion of orders prime to the
residue characteristics. Then for every geometric point `s̄` of `S` and every geometric point `t̄`
of the strict localization `Spec 𝒪^{sh}_{S,s̄}` (formed in a big étale site `B` containing `X`
and `S`), the specialization map `(Rf_* F)_{s̄} → (Rf_* F)_{t̄}` of derived stalks is an
isomorphism. SGA states the bijectivity of the specialization maps of `R^q f_* F` for `f` proper
and locally acyclic, along specializations of geometric points of `S`; here `f` is proper and
smooth, and the statement is on derived stalks (all `q` at once). -/
theorem isIso_specializationMap_of_smooth_of_isProper (B : BigEtaleSite.{u}) {X S : Scheme.{u}}
    (hX : B.Contains X) (hS : B.Contains S) (f : X ⟶ S) [Smooth f] [IsProper f]
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1})
    (hFlc : Stacks.ConstantSheaf.IsLocallyConstant X.smallEtaleTopology F)
    (hFtors : ∀ (x : GeometricPoint X) (a : (Scheme.etaleStalkAb x).obj F),
      ∃ n : ℕ, 0 < n ∧
        (ringChar x.residueField = 0 ∨ Nat.Coprime n (ringChar x.residueField)) ∧ n • a = 0)
    (s : GeometricPoint S) (t : GeometricPoint (strictHenselization B S hS s)) :
    IsIso ((smallEtaleDerivedSpecializationStalkAbAt B S hS s t).app
      ((Stacks.EtaleCohomology.smallEtaleDerivedPushforwardAb f).obj
        ((DerivedCategory.singleFunctor
          (Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}) 0).obj F))) :=
  isIso_specializationMap_of_smooth_of_isProper_unconditional B hX hS f F hFlc hFtors s t

end Specialization

end SGA.SGA4.ExposeXVI
