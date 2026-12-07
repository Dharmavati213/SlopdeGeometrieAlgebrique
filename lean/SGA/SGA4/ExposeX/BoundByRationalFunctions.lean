/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA4.ExposeX.StrictLocalizationOfClosure
import SGA.SGA4.ExposeX.CodimensionBound
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.CohomologicalDimension.HenselianNonClosedPoint
import StacksFrontier.AlgebraicGeometry.Topologies.Etale.LocallyFiniteTypeSiteGabberUnconditional

/-!
# SGA 4, Exposé X, 4.1 and 4.2 in SGA's words, and 4.2 without (ii) for `ℓ` invertible

Let `x` be a point of a noetherian scheme `X`, `s` a geometric point over a point `y ≠ x` of the closure `Y` of `x`, and `A` the strict
localization of `Y` at `s` (`StrictLocalizationOfClosure`). SGA writes `K = R(A)` for the ring of rational functions of `A`. Since `A` is
reduced, `K` is the total ring of fractions `FractionRing A`.

* X.4.1 with SGA's condition (ii): `cd_ℓ K < φ(x) - φ(y)` (`subsingleton_sheafH_of_rationalFunctionBound`).
* X.4.2 with SGA's condition (ii): `cd_ℓ K ≤ dim A` (`subsingleton_sheafH_of_codimension_of_dimension`). As in SGA, this uses
  `dim A + c(x) ≤ c(y)` (`ringKrullDim_strictLocalizationOfClosure_add_le`).
* X.4.2 without (ii), if `ℓ` is invertible on `X`, with SGA's last sentence (`subsingleton_sheafH_of_codimension_of_isUnit`). Here (ii) of
  4.1 comes from Gabber's bound `cd_ℓ K ≤ 2 dim A - 1` (Stacks), which is weaker than SGA's (ii) of 4.2 but enough for 4.1.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry IsLocalRing Stacks.EtaleCohomology
open AlgebraicGeometry.Scheme (etaleCohomologicalDimensionAt etaleCohomologicalDimensionAt_le_iff IsTorsionVanishingBound)

namespace SGA.SGA4.ExposeX

variable {X : Scheme.{u}} (B : BigEtaleSite.{u}) (hX : B.Contains X)

section Dimension

variable {x : X} {s : GeometricPoint X} (h : x ⤳ underlyingPoint s)

/-- `A` is ind-étale over `𝒪_{X,y} ⧸ 𝔭`. -/
theorem ind_etale_strictLocalizationOfClosure :
    (CommAlgCat.etale.{u} (X.presheaf.stalk (underlyingPoint s) ⧸ closurePrime h)).ind.{u}
      (CommAlgCat.of (X.presheaf.stalk (underlyingPoint s) ⧸ closurePrime h) (StrictLocalizationOfClosure B hX h)) := by
  obtain ⟨_, _, _, _, hind, _, _⟩ := strictLocalizationOfClosure_isStrictHenselization B hX h
  exact hind

/-- `dim A + c(x) ≤ c(y)`, where `c` is the codimension of a point (the dimension of its local ring). -/
theorem ringKrullDim_strictLocalizationOfClosure_add_le :
    ringKrullDim (StrictLocalizationOfClosure B hX h) + (Order.coheight x : WithBot ℕ∞) ≤ Order.coheight (underlyingPoint s) := by
  let : Algebra (X.presheaf.stalk (underlyingPoint s)) (X.presheaf.stalk x) := (X.presheaf.stalkSpecializes h).hom.toAlgebra
  have : IsLocalization.AtPrime (X.presheaf.stalk x) (closurePrime h) :=
    Stacks.StalkSpecialization.isLocalization_atPrime_stalkSpecializes h
  have h1 := ringKrullDim_le_of_ind_etale _ _ (ind_etale_strictLocalizationOfClosure B hX h)
  have h2 := Ideal.ringKrullDim_quotient_add_height_le (closurePrime h)
  have h3 : ((closurePrime h).height : WithBot ℕ∞) = Order.coheight x := by
    rw [← IsLocalization.AtPrime.ringKrullDim_eq_height (closurePrime h) (X.presheaf.stalk x), ringKrullDim_stalk_eq_coheight]
  calc ringKrullDim (StrictLocalizationOfClosure B hX h) + (Order.coheight x : WithBot ℕ∞)
      = ringKrullDim (StrictLocalizationOfClosure B hX h) + ((closurePrime h).height : WithBot ℕ∞) := by rw [h3]
    _ ≤ ringKrullDim (X.presheaf.stalk (underlyingPoint s) ⧸ closurePrime h) + ((closurePrime h).height : WithBot ℕ∞) :=
      add_le_add h1 le_rfl
    _ ≤ ringKrullDim (X.presheaf.stalk (underlyingPoint s)) := h2
    _ = Order.coheight (underlyingPoint s) := ringKrullDim_stalk_eq_coheight _

end Dimension

section SGAForm

/-- X.4.1 (i) and (ii), in SGA's words. In (ii), `y` is the point under the geometric point `s`, and `K` is the total ring of fractions of
the strict localization `A` of the closure of `x` at `s`. -/
structure IsRationalFunctionBound (ℓ : ℕ) (φ : X → ℕ) : Prop where
  /-- (i): `cd_ℓ k(x) ≤ φ(x)`. -/
  residueField (x : X) : etaleCohomologicalDimensionAt ℓ (Spec (X.residueField x)) ≤ φ x
  /-- (ii): `cd_ℓ K < φ(x) - φ(y)` if `y ≠ x` is in the closure of `x`. -/
  fibre (x : X) (s : GeometricPoint X) (h : x ⤳ underlyingPoint s) (hne : x ≠ underlyingPoint s) :
    etaleCohomologicalDimensionAt ℓ (Spec (.of (FractionRing (StrictLocalizationOfClosure B hX h)))) + φ (underlyingPoint s) < φ x

variable {B hX} in
/-- SGA's conditions give those of the file `CohomologyBoundByPoints`. -/
theorem IsRationalFunctionBound.isPointBound {ℓ : ℕ} {φ : X → ℕ} (hφ : IsRationalFunctionBound B hX ℓ φ) :
    IsPointBound B hX ℓ φ :=
  ⟨hφ.residueField, fun x s h hne => by
    rw [etaleCohomologicalDimensionAt_strictHenselizationBaseChange B hX h]
    exact hφ.fibre x s h hne⟩

variable {B hX} in
/-- X.4.1: let `X` be a noetherian scheme, `ℓ` a prime, and `φ` a function on the points of `X` with values in the natural numbers which
satisfies (i) and (ii) (`IsRationalFunctionBound`). Let `F` be an `ℓ`-torsion sheaf. If `q > φ(x)` for every `x` at which `F` is not zero,
then `H^q(X, F) = 0`. As in SGA; `K` is the total ring of fractions of the strict localization `A`, and `A` is reduced. -/
theorem subsingleton_sheafH_of_rationalFunctionBound [IsNoetherian X] {ℓ : ℕ} {φ : X → ℕ} (hφ : IsRationalFunctionBound B hX ℓ φ)
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}) (hF : ExposeIX.IsTorsionFor {ℓ} F) (q : ℕ)
    (hq : ∀ s : GeometricPoint X, ¬ IsZero ((smallEtaleStalkAb s.hom).obj F) → φ (underlyingPoint s) < q) :
    Subsingleton (Sheaf.H.{u + 1} F q) :=
  subsingleton_sheafH_of_pointFunction hφ.isPointBound F hF q hq

/-- X.4.2 in SGA's words: let `X` be a noetherian scheme, `ℓ` a prime, `n` a natural number. Suppose (i) `cd_ℓ k(y) + 2c(y) ≤ n` for every
point `y`, where `c(y)` is the codimension of `y`; and (ii) `cd_ℓ R(A) ≤ dim A` for every strict localization `A` of the closure of a point
`x` at a geometric point over a point `y ≠ x`. Let `F` be an `ℓ`-torsion sheaf which is zero at every point of codimension `< s`. Then
`H^q(X, F) = 0` for `q > n - 2s`; with `s = 0`, `cd_ℓ X ≤ n`. (SGA asks (ii) also for `y = x`; it is not needed.) -/
theorem subsingleton_sheafH_of_codimension_of_dimension [IsNoetherian X] {ℓ n : ℕ}
    (h₁ : ∀ y : X, etaleCohomologicalDimensionAt ℓ (Spec (X.residueField y)) + 2 * Order.coheight y ≤ n)
    (h₂ : ∀ (x : X) (s : GeometricPoint X) (h : x ⤳ underlyingPoint s), x ≠ underlyingPoint s →
      (etaleCohomologicalDimensionAt ℓ (Spec (.of (FractionRing (StrictLocalizationOfClosure B hX h)))) : WithBot ℕ∞) ≤
        ringKrullDim (StrictLocalizationOfClosure B hX h))
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}) (hF : ExposeIX.IsTorsionFor {ℓ} F) (sdim : ℕ)
    (hFs : ∀ t : GeometricPoint X, ¬ IsZero ((smallEtaleStalkAb t.hom).obj F) → (sdim : ℕ∞) ≤ Order.coheight (underlyingPoint t))
    (q : ℕ) (hq : n < q + 2 * sdim) : Subsingleton (Sheaf.H.{u + 1} F q) := by
  refine subsingleton_sheafH_of_codimension B hX h₁ (fun x s hs hne => ?_) F hF sdim hFs q hq
  rw [etaleCohomologicalDimensionAt_strictHenselizationBaseChange B hX hs]
  have h := (add_le_add (h₂ x s hs hne) le_rfl).trans (ringKrullDim_strictLocalizationOfClosure_add_le B hX hs)
  exact_mod_cast h

end SGAForm

section Gabber

variable {x : X} {s : GeometricPoint X} (h : x ⤳ underlyingPoint s)

/-- Gabber's bound for `Spec K`: if `n > 0` is invertible at `y`, and `dim A ≤ D` with `D ≥ 1`, then `2D - 1` bounds the cohomology of
`Spec K` with coefficients killed by `n`. -/
theorem isTorsionVanishingBound_fractionRing_strictLocalizationOfClosure [IsLocallyNoetherian X] {n : ℕ} (hn : 0 < n)
    (hnR : IsUnit (n : X.presheaf.stalk (underlyingPoint s))) {D : ℕ} (hD : 1 ≤ D)
    (hdim : ringKrullDim (StrictLocalizationOfClosure B hX h) ≤ D) :
    IsTorsionVanishingBound (Spec (.of (FractionRing (StrictLocalizationOfClosure B hX h)))) n ((2 * D - 1 : ℕ) : WithBot ℕ∞) := by
  let R := X.presheaf.stalk (underlyingPoint s)
  let O := ↥(etaleLocalRing B X hX s)
  let A := StrictLocalizationOfClosure B hX h
  obtain ⟨_, _, _, hhen, hind, -, hsep⟩ := strictLocalizationOfClosure_isStrictHenselization B hX h
  have : IsNoetherianRing O := IsLocalRing.isNoetherianRing_of_isHenselization (A := R) (ResidueField O)
  have : StrictlyHenselianLocalRing A := { toHenselianLocalRing := hhen, toIsSepClosed := hsep.sep_closed }
  have hind' : StacksDraft.IndEtale (R ⧸ closurePrime h) A := StacksDraft.indEtale_iff.mpr hind
  have hnA : IsUnit (n : A) := by
    have := hnR.map ((Ideal.Quotient.mk ((closurePrime h).map (algebraMap R O))).comp (algebraMap R O))
    simpa using this
  have hbound := AlgebraicGeometry.Scheme.isTorsionVanishingBound_spec_tensor_residueField hn
    (AlgebraicGeometry.Scheme.ZariskiRiemann.fractionFieldVanishingBound n) (⊥ : Ideal (R ⧸ closurePrime h)) A hind' hD hdim hnA
  -- the fibre of `A` over the generic point of `𝒪_{X,y} ⧸ 𝔭` is `K`
  have : Module.Flat (R ⧸ closurePrime h) A := StacksDraft.flat_of_indEtale hind'
  have : Ring.KrullDimLE 0 ((⊥ : Ideal (R ⧸ closurePrime h)).Fiber A) :=
    (StacksDraft.fiber_reduced_and_krullDimLE_zero hind' ⊥).2
  let := (Algebra.TensorProduct.includeRight : A →ₐ[R ⧸ closurePrime h] (⊥ : Ideal (R ⧸ closurePrime h)).Fiber A).toRingHom.toAlgebra
  have := Ideal.isFractionRing_fiber_of_map_eq_bot (S := A) (⊥ : Ideal (R ⧸ closurePrime h)) (Ideal.map_bot)
  let e : (⊥ : Ideal (R ⧸ closurePrime h)).Fiber A ≃+* FractionRing A :=
    (IsLocalization.algEquiv (nonZeroDivisors A) _ _).toRingEquiv
  exact hbound.of_iso (AlgebraicGeometry.Scheme.Spec.mapIso e.toCommRingCatIso.op)

end Gabber

/-- X.4.2 without (ii), for `ℓ` invertible on `X`: let `X` be a noetherian scheme, `ℓ` a prime invertible on `X`, and `n` a natural number
such that `cd_ℓ k(y) + 2c(y) ≤ n` for every point `y`, where `c(y)` is the codimension of `y`. Let `F` be an `ℓ`-torsion sheaf which is
zero at every point of codimension `< s`. Then `H^q(X, F) = 0` for `q > n - 2s`; with `s = 0`, `cd_ℓ X ≤ n`. SGA also asks (ii); for `ℓ`
invertible, Gabber's theorem makes it unnecessary. -/
theorem subsingleton_sheafH_of_codimension_of_isUnit [IsNoetherian X] {ℓ n : ℕ} (hℓ : ℓ.Prime) (hℓX : IsUnit (ℓ : Γ(X, ⊤)))
    (h₁ : ∀ y : X, etaleCohomologicalDimensionAt ℓ (Spec (X.residueField y)) + 2 * Order.coheight y ≤ n)
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}) (hF : ExposeIX.IsTorsionFor {ℓ} F) (sdim : ℕ)
    (hFs : ∀ t : GeometricPoint X, ¬ IsZero ((smallEtaleStalkAb t.hom).obj F) → (sdim : ℕ∞) ≤ Order.coheight (underlyingPoint t))
    (q : ℕ) (hq : n < q + 2 * sdim) : Subsingleton (Sheaf.H.{u + 1} F q) := by
  have : IsLocallyNoetherian X := IsNoetherian.toIsLocallyNoetherian
  let B := BigEtaleSite.containing X
  have hX : B.Contains X := BigEtaleSite.contains_containing X
  -- every point has finite codimension `c y ≤ n / 2`
  have hc : ∀ y : X, ∃ c : ℕ, Order.coheight y = c ∧ 2 * c ≤ n := by
    intro y
    have h := le_trans le_add_self (h₁ y)
    obtain ⟨c, hc⟩ := ENat.ne_top_iff_exists.1 (show Order.coheight y ≠ ⊤ from fun ht => by
      rw [ht, ENat.mul_top (show (2 : ℕ∞) ≠ 0 by norm_num)] at h
      exact ENat.natCast_ne_top n (top_le_iff.1 h))
    refine ⟨c, hc.symm, ?_⟩
    rw [← hc] at h
    exact_mod_cast h
  choose c hcy hcn using hc
  let φ : X → ℕ := fun y => n - 2 * c y
  refine subsingleton_sheafH_of_pointFunction (B := B) (hX := hX) (φ := φ) ⟨fun y => ?_, fun x s hs hne => ?_⟩ F hF q fun t ht => ?_
  · have h := h₁ y
    rw [hcy y] at h
    obtain ⟨a, ha⟩ := ENat.ne_top_iff_exists.1 (ne_top_of_le_ne_top (ENat.natCast_ne_top n) (le_trans le_self_add h))
    rw [← ha] at h ⊢
    have h' : a + 2 * c y ≤ n := by exact_mod_cast h
    exact_mod_cast (by omega : a ≤ n - 2 * c y)
  · have hlt := coheight_add_one_le_of_specializes hs hne
    have hdim := ringKrullDim_strictLocalizationOfClosure_add_le B hX hs
    rw [hcy x, hcy (underlyingPoint s)] at hlt hdim
    have hlt' : c x + 1 ≤ c (underlyingPoint s) := by exact_mod_cast hlt
    have hcn' := hcn (underlyingPoint s)
    -- `dim A ≤ D := c(y) - c(x)`
    have hdimD : ringKrullDim (StrictLocalizationOfClosure B hX hs) ≤ ((c (underlyingPoint s) - c x : ℕ) : WithBot ℕ∞) := by
      generalize ringKrullDim (StrictLocalizationOfClosure B hX hs) = d at hdim ⊢
      induction d using WithBot.recBotCoe with
      | bot => exact bot_le
      | coe a =>
        induction a using ENat.recTopCoe with
        | top =>
          have h' : (⊤ : ℕ∞) + c x ≤ c (underlyingPoint s) := by exact_mod_cast hdim
          simp at h'
        | coe m =>
          have h' : m + c x ≤ c (underlyingPoint s) := by exact_mod_cast hdim
          show (((m : ℕ∞)) : WithBot ℕ∞) ≤ (((c (underlyingPoint s) - c x : ℕ) : ℕ∞) : WithBot ℕ∞)
          exact WithBot.coe_le_coe.2 (Nat.cast_le.2 (by omega))
    -- Gabber's bound: `cd_ℓ K ≤ 2D - 1`
    have hcd : etaleCohomologicalDimensionAt ℓ (strictHenselizationBaseChange B hX (X.fromSpecResidueField x) s) ≤
        ((2 * (c (underlyingPoint s) - c x) - 1 : ℕ) : ℕ∞) := by
      rw [etaleCohomologicalDimensionAt_strictHenselizationBaseChange B hX hs]
      refine (etaleCohomologicalDimensionAt_le_iff _).2 fun k => ?_
      have hunit : IsUnit (((ℓ ^ k : ℕ) : ℕ) : X.presheaf.stalk (underlyingPoint s)) := by
        have h0 := (hℓX.map (X.presheaf.germ ⊤ (underlyingPoint s) trivial).hom).pow k
        simpa using h0
      exact_mod_cast isTorsionVanishingBound_fractionRing_strictLocalizationOfClosure B hX hs (pow_pos hℓ.pos k) hunit
        (by omega) hdimD
    calc etaleCohomologicalDimensionAt ℓ (strictHenselizationBaseChange B hX (X.fromSpecResidueField x) s) +
          (φ (underlyingPoint s) : ℕ∞) ≤ ((2 * (c (underlyingPoint s) - c x) - 1 : ℕ) : ℕ∞) + (φ (underlyingPoint s) : ℕ∞) :=
          add_le_add hcd le_rfl
      _ < φ x := by
        simp only [φ]
        exact_mod_cast (by omega : 2 * (c (underlyingPoint s) - c x) - 1 + (n - 2 * c (underlyingPoint s)) < n - 2 * c x)
  · have h := hFs t ht
    rw [hcy] at h
    have h' : sdim ≤ c (underlyingPoint t) := by exact_mod_cast h
    have := hcn (underlyingPoint t)
    show n - 2 * c (underlyingPoint t) < q
    omega

end SGA.SGA4.ExposeX
