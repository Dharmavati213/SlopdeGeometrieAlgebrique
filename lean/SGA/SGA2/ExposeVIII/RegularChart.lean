/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA2.ExposeVIII.LocalDualityBridge
import SGA.Foundations.Dimension.LocallyImmersibleRegular
import SGA.Foundations.Dimension.StalkSupport
import SGA.Foundations.CommAlg.RegularProjectiveDimension
import StacksFrontier.AlgebraicGeometry.Cohomology.Coherent.ArtinRees

/-!
# SGA 2, Exposé VIII: charts by regular rings

* `exists_regularChart`: a scheme locally immersible in a regular scheme is covered by affine opens
  `V` whose ring of sections is a quotient of a regular ring `R`.
* `topCodim_eq_ringKrullDim_quotient_under`: `codim({y}‾, {x}‾) = dim 𝒪_{X,y}/𝔭_x` for `x ⤳ y`.
* `ringKrullDim_localization_add_ringKrullDim_quotient`: let `R` be a regular ring and `S` a local
  ring, quotient of `R_q'`. For a prime `P` of `S` with inverse image `q` in `R`,
  `dim R_q + dim S/P = dim R_q'`.

Together the last two say that on a chart the codimension `codim({y}‾, {x}‾)` is the difference of
the dimensions of the local rings of `R` at the primes of `y` and `x`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry IsLocalRing TopologicalSpace
open TopologicalSpace.IrreducibleCloseds (closureSingleton)
open IrreducibleClosedsCodim (topCodim)

namespace SGA.SGA2.ExposeVIII

/-- A scheme locally immersible in a regular scheme is covered by affine opens whose ring of
sections is a quotient of a regular ring. -/
theorem exists_regularChart {X : Scheme.{u}} (hX : X.IsLocallyImmersibleInRegular) (x : X) :
    ∃ V : X.Opens, IsAffineOpen V ∧ x ∈ V ∧ ∃ (R : Type u) (_ : CommRing R) (_ : IsRegularRing R)
      (π : R →+* Γ(X, V)), Function.Surjective π := by
  obtain ⟨V₀, hxV₀, X', _, f, hf, hreg⟩ := hX x
  let U' : X'.Opens := f.coborderRange
  let g : V₀.toScheme ⟶ U'.toScheme := f.liftCoborder
  have hg : IsClosedImmersion g := inferInstanceAs (IsClosedImmersion f.liftCoborder)
  have : IsLocallyNoetherian U'.toScheme := isLocallyNoetherian_of_isOpenImmersion U'.ι
  have hregU : ∀ y : U'.toScheme, IsRegularLocalRing (U'.toScheme.presheaf.stalk y) := fun y => by
    have := hreg (U'.ι.base y)
    exact IsRegularLocalRing.of_ringEquiv
      (asIso (U'.ι.stalkMap y)).commRingCatIsoToRingEquiv
  let v : V₀.toScheme := ⟨x, hxV₀⟩
  obtain ⟨W, hW, hgW, -⟩ := exists_isAffineOpen_mem_and_subset (x := g.base v) (U := ⊤) trivial
  have hVaff : IsAffineOpen (g ⁻¹ᵁ W) := hW.preimage g
  have hregW : IsRegularRing Γ(U'.toScheme, W) := hW.isRegularRing hregU
  exact ⟨V₀.ι ''ᵁ (g ⁻¹ᵁ W), hVaff.image_of_isOpenImmersion V₀.ι, ⟨v, hgW, rfl⟩,
    Γ(U'.toScheme, W), inferInstance, hregW, (g.app W).hom, g.app_surjective W hW⟩

/-- For `x ⤳ y`, the codimension of `{y}‾` in `{x}‾` is the dimension of `𝒪_{X,y}/𝔭_x`. -/
theorem topCodim_eq_ringKrullDim_quotient_under {X : Scheme.{u}} {x y : X} (h : x ⤳ y) :
    letI : Algebra (X.presheaf.stalk y) (X.presheaf.stalk x) :=
      (X.presheaf.stalkSpecializes h).hom.toAlgebra
    (topCodim (closureSingleton y) (closureSingleton x) : WithBot ℕ∞) =
      ringKrullDim (X.presheaf.stalk y ⧸
        (maximalIdeal (X.presheaf.stalk x)).under (X.presheaf.stalk y)) := by
  let : Algebra (X.presheaf.stalk y) (X.presheaf.stalk x) :=
    (X.presheaf.stalkSpecializes h).hom.toAlgebra
  refine le_antisymm ?_ (Scheme.ringKrullDim_quotient_under_le_topCodim h)
  set P := (maximalIdeal (X.presheaf.stalk x)).under (X.presheaf.stalk y) with hP
  have hPprime : P.IsPrime := inferInstance
  have hnt : Nontrivial (X.presheaf.stalk y ⧸ P) := Ideal.Quotient.nontrivial_iff.mpr hPprime.ne_top
  obtain ⟨d, hd⟩ := WithBot.ne_bot_iff_exists.mp (bot_lt_iff_ne_bot.mp
    ((WithBot.bot_lt_coe 0).trans_le
      (ringKrullDim_nonneg_of_nontrivial (R := X.presheaf.stalk y ⧸ P))))
  rw [← hd, WithBot.coe_le_coe]
  refine IrreducibleClosedsCodim.topCodim_le_iff.mpr fun p hph hpl => ?_
  have hgen : ∀ i : Fin (p.length + 1), ∃ q : PrimeSpectrum (X.presheaf.stalk y),
      closureSingleton ((X.fromSpecStalk y).base q) = p i := by
    intro i
    obtain ⟨z, hz⟩ := QuasiSober.sober (p i).isIrreducible (p i).isClosed
    have hzi : closureSingleton z = p i := IrreducibleCloseds.ext (isGenericPoint_def.mp hz)
    have hzy : z ⤳ y := by
      refine closureSingleton_le_closureSingleton_iff_specializes.mp ?_
      rw [hzi, ← hph]
      exact p.monotone (Fin.zero_le _)
    obtain ⟨q, rfl⟩ : z ∈ Set.range (X.fromSpecStalk y).base := by
      rw [Scheme.range_fromSpecStalk]; exact hzy
    exact ⟨q, hzi⟩
  choose q hq using hgen
  have hemb : Topology.IsEmbedding (X.fromSpecStalk y).base := (X.fromSpecStalk y).isEmbedding
  have hle : ∀ i, P ≤ (q i).asIdeal := by
    intro i
    have hs : (X.fromSpecStalk y).base ⟨P, hPprime⟩ ⤳ (X.fromSpecStalk y).base (q i) := by
      rw [Scheme.fromSpecStalk_under h]
      refine closureSingleton_le_closureSingleton_iff_specializes.mp ?_
      rw [hq, ← hpl]
      exact p.monotone (Fin.le_last _)
    exact (PrimeSpectrum.le_iff_specializes _ _).mpr (hemb.specializes_iff.mp hs)
  have hanti : StrictAnti q := by
    intro i j hij
    have hlt : closureSingleton ((X.fromSpecStalk y).base (q i)) <
        closureSingleton ((X.fromSpecStalk y).base (q j)) := by
      rw [hq, hq]; exact p.strictMono hij
    obtain ⟨hspec, hne⟩ := closureSingleton_lt_closureSingleton_iff_specializes.mp hlt
    exact lt_of_le_of_ne ((PrimeSpectrum.le_iff_specializes _ _).mpr
      (hemb.specializes_iff.mp hspec)) fun he => hne (congrArg _ he)
  let r : LTSeries (PrimeSpectrum.zeroLocus (P : Set (X.presheaf.stalk y))) :=
    LTSeries.mk p.length (fun i => ⟨q (Fin.rev i), hle _⟩)
      (fun i j hij => hanti (Fin.rev_lt_rev.mpr hij))
  have := Order.LTSeries.length_le_krullDim r
  rw [← ringKrullDim_quotient, ← hd] at this
  exact_mod_cast this

/-- The dimension formula on a chart: let `R` be a regular ring and `S` a local ring, quotient of
`R_q'`. For a prime `P` of `S` with inverse image `q` in `R`, `dim R_q + dim S/P = dim R_q'`. -/
theorem ringKrullDim_localization_add_ringKrullDim_quotient {R S : Type u} [CommRing R]
    [IsRegularRing R] [CommRing S] [IsLocalRing S] [Algebra R S] (q q' : Ideal R) [q.IsPrime]
    [q'.IsPrime] (hq' : q' = (maximalIdeal S).under R)
    (hS : ∀ s : S, ∃ (r t : R), t ∉ q' ∧ algebraMap R S t * s = algebraMap R S r)
    (P : Ideal S) [P.IsPrime] (hq : q = P.under R) :
    ringKrullDim (Localization.AtPrime q) + ringKrullDim (S ⧸ P) =
      ringKrullDim (Localization.AtPrime q') := by
  have hunit : ∀ t : q'.primeCompl, IsUnit (algebraMap R S t) := by
    intro t
    by_contra hnu
    have hmem : (t : R) ∈ (maximalIdeal S).under R :=
      Ideal.mem_comap.mpr ((mem_maximalIdeal _).mpr hnu)
    rw [← hq'] at hmem
    exact t.2 hmem
  let T := Localization.AtPrime q'
  let σ : T →+* S := IsLocalization.lift (M := q'.primeCompl) hunit
  have hσ : ∀ r : R, σ (algebraMap R T r) = algebraMap R S r := IsLocalization.lift_eq hunit
  have hσsurj : Function.Surjective σ := by
    intro s
    obtain ⟨r, t, ht, hs⟩ := hS s
    refine ⟨IsLocalization.mk' T r (⟨t, ht⟩ : q'.primeCompl), ?_⟩
    rw [IsLocalization.lift_mk'_spec]
    exact hs.symm
  let Q : Ideal T := P.comap σ
  have hQ : Q.under R = q := by
    rw [hq]
    ext r
    change σ (algebraMap R T r) ∈ P ↔ algebraMap R S r ∈ P
    rw [hσ]
  have h1 : ringKrullDim (T ⧸ Q) = ringKrullDim (S ⧸ P) :=
    ringKrullDim_eq_of_ringEquiv
      ((Ideal.quotEquivOfEq
        (by ext t; simp [Q, RingHom.mem_ker, Ideal.Quotient.eq_zero_iff_mem])).trans
        (RingHom.quotientKerEquivOfSurjective (f := (Ideal.Quotient.mk P).comp σ)
          (Ideal.Quotient.mk_surjective.comp hσsurj)))
  have h2 : ringKrullDim (Localization.AtPrime Q) = ringKrullDim (Localization.AtPrime q) := by
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height Q,
      IsLocalization.AtPrime.ringKrullDim_eq_height q,
      ← IsLocalization.height_under q'.primeCompl Q, hQ]
  rw [← h1, ← h2]
  exact SGA.SGA2.ExposeV.regularLocal_atPrime_dimension_add_quotient Q

end SGA.SGA2.ExposeVIII
