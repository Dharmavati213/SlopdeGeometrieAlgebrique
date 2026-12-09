/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA2.ExposeXIV.AffineLefschetzComplexes
import SGA.SGA2.ExposeXIV.ProperSupportDepth
import SGA.SGA2.ExposeXIV.EtaleDepthPoints
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.TorsionSheavesCurves.ConstructibleEtale

/-!
# SGA 2, XIV.4.2 (ii) ⇒ (i) over a complete strictly local base

Part 2° of the proof of XIV.4.2 works over a complete strictly local excellent base `S` of characteristic zero,
with closed point `t`. It uses two inputs from outside SGA 2:

* the affine Lefschetz theorem XIV.3.1 (SGA 4 XIX 6.1 bis, proved there with resolution of singularities):
  `AffineLefschetzStatement`;
* étale duality of SGA 5 I: a dualizing complex exists (3.4.3), `Rf_* ∘ D ≅ D ∘ R_!f` (1.12), and local duality
  (4.5.3). Here it is the hypothesis `EtaleLocalDualityStatement`, in the two forms in which SGA uses it.

From these two, `hasEtaleDepthComplex_derivedLowerShriek_of_pointDelta` proves (ii) ⇒ (i) of XIV.4.2 over such a
base `S`, with `T = {t}`. The proof is SGA's: (ii) gives the vanishing `(**)` of the stalks of `ℋ^q(D F)` (XIV.4.2.2);
XIV.3.1, through the vanishing form of the spectral sequence (`subsingleton_etaleDerivedCohomology_of_pointDelta_le`),
gives `(***)`: `Hⁱ(U₁, D F) = 0` for `i > -n`; duality turns `(***)` into (i).

Not formalized here:
* the converse (i) ⇒ (ii): it needs XIV.3.6 (or 3.7 (i) ⇒ (ii)) for the complex `D F`;
* the reduction XIV.4.2.1 from any excellent `S` and any closed `T` to the complete strictly local case: it needs
  base change of `R_!` to the completion of a strict localization, XIV.1.16, and XIV.2.2.1.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry Stacks.EtaleCohomology IsLocalRing

attribute [local instance] HasDerivedCategory.standard

namespace SGA.SGA2.ExposeXIV

/-- The number `δ(x)` of XIV.2 is a natural number when the base is noetherian local and `f` is locally of finite
type. -/
theorem exists_pointDelta_eq_natCast {A : CommRingCat.{u}} [IsLocalRing A] [IsNoetherianRing A] {X : Scheme.{u}}
    (f : X ⟶ Spec A) [LocallyOfFiniteType f] (x : X) : ∃ d : ℕ, pointDelta f x = d := by
  obtain ⟨a, ha⟩ := ENat.ne_top_iff_exists.1 (pointTrdeg_ne_top f x)
  have : Nontrivial (A ⧸ (f x).asIdeal) := Ideal.Quotient.nontrivial_iff.2 (f x).isPrime.ne_top
  have h0 : 0 ≤ ringKrullDim (A ⧸ (f x).asIdeal) := ringKrullDim_nonneg_of_nontrivial
  have h1 : ringKrullDim (A ⧸ (f x).asIdeal) < ⊤ :=
    (ringKrullDim_le_of_surjective _ Ideal.Quotient.mk_surjective).trans_lt ringKrullDim_lt_top
  obtain ⟨b, hb⟩ : ∃ b : ℕ, ringKrullDim (A ⧸ (f x).asIdeal) = b := by
    induction h : ringKrullDim (A ⧸ (f x).asIdeal) using WithBot.recBotCoe with
    | bot => rw [h] at h0; exact absurd h0 (by simp)
    | coe e =>
      induction e using ENat.recTopCoe with
      | top => rw [h] at h1; exact absurd h1 (lt_irrefl _)
      | coe b => exact ⟨b, rfl⟩
  refine ⟨a + b, ?_⟩
  rw [pointDelta_def, hb, ← ha]
  push_cast
  rfl

/-- The conditions of XIV.4.2 on a complex `F` of sheaves of `ℤ/mℤ`-modules: its cohomology sheaves are
constructible (Stacks Tag 03RW, for the underlying abelian sheaves). Here `F` is also bounded above, as in the
proof of XIV.4.2, which reduces to that case by truncating `F` in a high degree. -/
def IsBoundedConstructible {U : Scheme.{u}} (m : ℕ) (F : DerivedCategory.Plus (EtaleModules.{u, 0} (ZMod m) U)) :
    Prop :=
  (∃ b : ℤ, ((plusToEtaleDerived (ZMod m) U).obj F).IsLE b) ∧
    ∀ q : ℤ, IsConstructibleSmallEtaleSheaf
      ((DerivedCategory.homologyFunctor _ q).obj ((plusToEtaleDerived (ZMod m) U).obj F))

/-- **SGA 5 I 3.4.3, 1.12 and 4.5.3, in the form SGA 2 XIV.4.2 uses them** (statement only; SGA 2 takes them
from SGA 5). Let `S = Spec A` be complete, strictly local, of characteristic zero (`A` contains `ℚ`), with closed
point `t`; let `f : U ⟶ S` be separated of finite type, `m` a power of a prime, and `F` a bounded complex of
sheaves of `ℤ/mℤ`-modules on `U` with constructible cohomology. By SGA 5 I 3.4.3, `S` has a dualizing complex `K`,
normalized at `t`, and `R^!f(K)` is dualizing on `U`; let `D F` be the dual of `F` for `R^!f(K)`. Then:

1. `D F` is bounded below, and its cohomology sheaves are torsion;
2. (XIV.4.2.2: SGA 5 I 4.5.3 at a point `x`, with XIV.2.3.2) for every point `x` of `U` with `δ(x) = d` and every
   integer `k`: `prof_x(F) ≥ k - d` if and only if `ℋ^q(D F)` has zero stalks over `x` for all `q > -k - d`;
3. (SGA 5 I 1.12 and 4.5.3 at `t`) for every `e : U₁ ⟶ U` étale and every compactification of `f₁ = f ∘ e`, and
   every integer `k`: `prof_t(R_!f₁(F|_{U₁})) ≥ k` if and only if `Hⁱ(U₁, D F|_{U₁}) = 0` for all `i > -k`.

SGA 5 gives isomorphisms `D(H^i_x(F)) ≅ ℋ^{-i-2δ(x)}(D F)_x` and `Hⁱ(U₁, D F) ≅ D(H^{-i}_t(R_!f₁ F))`, where `D` on
groups is `Hom(-, ℤ/mℤ)`. A `ℤ/mℤ`-module is zero exactly when its dual is zero, and SGA uses only these
vanishings; so the statement keeps only them, in a range of degrees. `H^0(U₁, D F) = (Rf₁_* D F)_t` because `S` is
strictly local; `D F|_{U₁}` is the dual of `F|_{U₁}` because `R^!e = e^*` for `e` étale. -/
def EtaleLocalDualityStatement : Prop :=
  ∀ (A : CommRingCat.{u}) [IsNoetherianRing A] [StrictlyHenselianLocalRing A] [Algebra ℚ A],
    IsAdicComplete (maximalIdeal A) A →
    ∀ (U : Scheme.{u}) (f : U ⟶ Spec A) [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f]
      (m : ℕ), IsPrimePow m →
      ∀ F : DerivedCategory.Plus (EtaleModules.{u, 0} (ZMod m) U), IsBoundedConstructible m F →
        ∃ (DF : EtaleDerived U) (a : ℤ), DF.IsGE a ∧
          (∀ q : ℤ, Stacks.Torsion.torsionSheafProperty U.smallEtaleTopology
            ((DerivedCategory.homologyFunctor _ q).obj DF)) ∧
          (∀ (B : BigEtaleSite.{u}) (hU : B.Contains U) (x : U) (d : ℕ), pointDelta f x = d →
            ∀ k : ℤ, (HasEtaleDepthComplexAtPoint B hU ((plusToEtaleDerived (ZMod m) U).obj F) x
              (k - d) ↔ ∀ q : ℤ, -k - d < q →
                x ∉ smallEtaleSupport ((DerivedCategory.homologyFunctor _ q).obj DF))) ∧
          ∀ (U₁ : Scheme.{u}) (e : U₁ ⟶ U) [Etale e] (c : CompactificationOf (Over.mk (e ≫ f)))
            (k : ℤ),
            HasEtaleDepthComplex (puncturedSpec A) ((plusToEtaleDerived (ZMod m) (Spec A)).obj
              ((derivedLowerShriek.{u, 0} (e ≫ f) c (ZMod m)).obj
                ((etaleModuleInverseImage.{u, 0} (ZMod m) e).mapDerivedCategoryPlus.obj F))) k ↔
              ∀ i : ℤ, -k < i → Subsingleton (etaleDerivedCohomology.{u, 0} U₁ i
                ((etaleAbelianDerivedInverseImage.{u, 0} e).obj DF))

/-- **SGA 2 XIV.4.2, (ii) ⇒ (i), over a complete strictly local base**, from the affine Lefschetz theorem XIV.3.1
(`AffineLefschetzStatement`, from SGA 4 XIX, which uses resolution of singularities) and SGA 5 duality
(`EtaleLocalDualityStatement`). Let `S = Spec A` be complete, strictly local, excellent, of characteristic zero,
with closed point `t`; let `f : U ⟶ S` be separated of finite type, `m` a power of a prime, and `F` a bounded
complex of sheaves of `ℤ/mℤ`-modules on `U` with constructible cohomology. Suppose (ii): `prof_u(F) ≥ n - δ_t(u)`
at every point `u` of `U`. Then (i): for every affine `U₁` étale over `U`, with `f₁ : U₁ ⟶ S`,
`prof_t(R_!f₁(F|_{U₁})) ≥ n`.

How this differs from SGA: only (ii) ⇒ (i) is proved, and only over a complete strictly local base with
`T = {t}` (part 2° of SGA's proof; SGA reduces to this case in 4.2.1, which is not formalized). `F` is also bounded
above (SGA reduces to this case by truncation). `R_!f₁` is computed through any compactification `c` of `f₁`
(Stacks' `derivedLowerShriek`). Depth at points is SGA's definition on the strict localization
(`HasEtaleDepthComplexAtPoint`), and depth of `R_!f₁(F)` is that of the underlying complex of abelian sheaves. -/
theorem hasEtaleDepthComplex_derivedLowerShriek_of_pointDelta (hL : AffineLefschetzStatement.{u})
    (hD : EtaleLocalDualityStatement.{u}) (A : CommRingCat.{u}) [IsNoetherianRing A]
    [StrictlyHenselianLocalRing A] [Algebra ℚ A] (hAc : IsAdicComplete (maximalIdeal A) A)
    (hA : IsExcellent A)
    {U : Scheme.{u}} (f : U ⟶ Spec A) [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f]
    (m : ℕ) (hm : IsPrimePow m) (F : DerivedCategory.Plus (EtaleModules.{u, 0} (ZMod m) U))
    (hF : IsBoundedConstructible m F) (B : BigEtaleSite.{u}) (hU : B.Contains U) (n : ℤ)
    (hii : ∀ (x : U) (d : ℕ), pointDelta f x = d →
      HasEtaleDepthComplexAtPoint B hU ((plusToEtaleDerived (ZMod m) U).obj F) x (n - d))
    {U₁ : Scheme.{u}} [IsAffine U₁] (e : U₁ ⟶ U) [Etale e]
    (c : CompactificationOf (Over.mk (e ≫ f))) :
    HasEtaleDepthComplex (puncturedSpec A) ((plusToEtaleDerived (ZMod m) (Spec A)).obj
      ((derivedLowerShriek.{u, 0} (e ≫ f) c (ZMod m)).obj
        ((etaleModuleInverseImage.{u, 0} (ZMod m) e).mapDerivedCategoryPlus.obj F))) n := by
  obtain ⟨DF, a, hDFa, hDFt, hloc, hglob⟩ := hD A hAc U f m hm F hF
  have := hDFa
  -- `(**)`: the stalks of `ℋ^q(D F)` over `x` vanish for `q > -n - δ(x)`
  have hn : ∀ j : ℤ, ∀ x ∈ smallEtaleSupport ((DerivedCategory.homologyFunctor _ j).obj DF),
      j ≤ -n ∧ pointDelta f x ≤ (-n - j).toNat := by
    intro j x hx
    obtain ⟨d, hd⟩ := exists_pointDelta_eq_natCast f x
    have hj : ¬ (-n - d < j) := fun hlt ↦ ((hloc B hU x d hd n).1 (hii x d hd)) j hlt hx
    refine ⟨by lia, ?_⟩
    rw [hd]
    exact_mod_cast (show d ≤ (-n - j).toNat by lia)
  -- `(***)`, from XIV.3.1
  refine (hglob U₁ e c n).2 fun i hi ↦ ?_
  exact subsingleton_etaleDerivedCohomology_of_pointDelta_le hL A hA f DF a hDFt (-n) hn e i hi

end SGA.SGA2.ExposeXIV
