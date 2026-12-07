/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Analytic.Flatness
import SGA.Foundations.CommAlg.FlatDepth
import SGA.SGA2.ExposeIII.Equidimensionality
import StacksFrontier.AlgebraicGeometry.FibreDimensionBaseChange.LocalRing

/-!
# SGA 2, Exposé XIV, 2.1: the function `δ`

Let `A` be a noetherian local ring and `f : X → Spec A` locally of finite type. For a point `x` of `X` over the prime ideal
`𝔭` of `A`, put `δ(x) = deg.tr. k(x)/k(𝔭) + dim A/𝔭` (`pointDelta`).

Let `A → A'` be a flat local homomorphism of noetherian local rings such that the closed point of `Spec A'` is the only point
over the closed point of `Spec A`. Let `X'` be the fibre product of `X` and `Spec A'`. This is XIV.2.1.1:

* `pointDelta_le`: `δ(x') ≤ δ(x)` if `x'` lies over `x`.
* `pointDelta_eq_iff`: equality holds if and only if both summands are equal.
* `exists_pointDelta_eq`: every `x` has some `x'` over it with `δ(x') = δ(x)`.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry IsLocalRing

namespace SGA.SGA2.ExposeXIV

section Algebra

variable (A B : Type u) [CommRing A] [IsLocalRing A] [IsNoetherianRing A] [CommRing B] [IsLocalRing B] [IsNoetherianRing B]
  [Algebra A B] [IsLocalHom (algebraMap A B)] [Module.Flat A B]
  (hfib : ∀ q : Ideal B, q.IsPrime → (maximalIdeal A).map (algebraMap A B) ≤ q → q = maximalIdeal B)

include hfib in
/-- If the closed fibre is a point, `dim B/𝔭B = dim A/𝔭`. -/
theorem ringKrullDim_quotient_map_eq (p : Ideal A) [p.IsPrime] :
    ringKrullDim (B ⧸ p.map (algebraMap A B)) = ringKrullDim (A ⧸ p) := by
  have hpm : p ≤ maximalIdeal A := le_maximalIdeal Ideal.IsPrime.ne_top'
  have hmap : (maximalIdeal A).map (algebraMap A B) ≤ maximalIdeal B :=
    ((IsLocalRing.local_hom_TFAE (algebraMap A B)).out 1 3).mp ‹_›
  have hpB : p.map (algebraMap A B) ≤ maximalIdeal B := (Ideal.map_mono hpm).trans hmap
  have : Nontrivial (B ⧸ p.map (algebraMap A B)) :=
    Ideal.Quotient.nontrivial_iff.2 fun h ↦ (maximalIdeal.isMaximal B).ne_top (top_le_iff.1 (h ▸ hpB))
  have : IsLocalRing (A ⧸ p) := .of_surjective' _ Ideal.Quotient.mk_surjective
  have : IsLocalRing (B ⧸ p.map (algebraMap A B)) := .of_surjective' _ Ideal.Quotient.mk_surjective
  have : Module.Flat (A ⧸ p) (B ⧸ p.map (algebraMap A B)) := Module.Flat.quotient_map p
  have hlocal : IsLocalHom (algebraMap (A ⧸ p) (B ⧸ p.map (algebraMap A B))) := by
    refine ⟨fun a ha ↦ ?_⟩
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    by_contra hna
    have h1 : a ∈ maximalIdeal A := fun hu ↦ hna (hu.map _)
    have h2 : algebraMap A B a ∈ maximalIdeal B := hmap (Ideal.mem_map_of_mem _ h1)
    have h3 : (Ideal.Quotient.mk (p.map (algebraMap A B)) (algebraMap A B a)) ∈
        maximalIdeal (B ⧸ p.map (algebraMap A B)) := by
      rw [← IsLocalRing.map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective]
      exact Ideal.mem_map_of_mem _ h2
    exact h3 ha
  let J := (maximalIdeal (A ⧸ p)).map (algebraMap (A ⧸ p) (B ⧸ p.map (algebraMap A B)))
  have hJ : J ≤ maximalIdeal (B ⧸ p.map (algebraMap A B)) :=
    ((IsLocalRing.local_hom_TFAE (algebraMap (A ⧸ p) (B ⧸ p.map (algebraMap A B)))).out 1 3).mp hlocal
  let F := (B ⧸ p.map (algebraMap A B)) ⧸ J
  have : Nontrivial F :=
    Ideal.Quotient.nontrivial_iff.2 fun h ↦ (maximalIdeal.isMaximal _).ne_top (top_le_iff.1 (h ▸ hJ))
  have : IsLocalRing F := .of_surjective' _ Ideal.Quotient.mk_surjective
  have h := ringKrullDim_eq_add_of_flat (A := A ⧸ p) (B := B ⧸ p.map (algebraMap A B)) (F := F)
    (φ := Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective Ideal.mk_ker
  -- the ring of the closed fibre has one prime ideal
  have hF : Ring.KrullDimLE 0 F := by
    rw [Ring.krullDimLE_zero_iff]
    intro P hP
    let π : B →+* F := (Ideal.Quotient.mk J).comp (Ideal.Quotient.mk (p.map (algebraMap A B)))
    have hπ : Function.Surjective π := Ideal.Quotient.mk_surjective.comp Ideal.Quotient.mk_surjective
    have hcomap : P.comap π = maximalIdeal B := by
      refine hfib _ (Ideal.comap_isPrime π P) (Ideal.map_le_iff_le_comap.2 fun a ha ↦ ?_)
      rw [Ideal.mem_comap, Ideal.mem_comap]
      have h0 : π (algebraMap A B a) = 0 := by
        refine Ideal.Quotient.eq_zero_iff_mem.2 ?_
        have ha' : Ideal.Quotient.mk p a ∈ maximalIdeal (A ⧸ p) := by
          rw [← IsLocalRing.map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective]
          exact Ideal.mem_map_of_mem _ ha
        exact Ideal.mem_map_of_mem (algebraMap (A ⧸ p) (B ⧸ p.map (algebraMap A B))) ha'
      rw [h0]
      exact zero_mem _
    have hmax : (maximalIdeal B).map π = maximalIdeal F := IsLocalRing.map_maximalIdeal_of_surjective π hπ
    rw [← Ideal.map_comap_of_surjective π hπ P, hcomap, hmax]
    exact maximalIdeal.isMaximal F
  have hF0 : ringKrullDim F = 0 := le_antisymm ((Order.krullDimLE_iff 0 _).1 hF) ringKrullDim_nonneg_of_nontrivial
  rw [h, hF0, add_zero]

include hfib in
/-- If `𝔮` lies over `𝔭`, then `dim B/𝔮 ≤ dim A/𝔭`. -/
theorem ringKrullDim_quotient_le_of_comap_eq (q : Ideal B) [q.IsPrime] (p : Ideal A) [p.IsPrime]
    (h : q.comap (algebraMap A B) = p) : ringKrullDim (B ⧸ q) ≤ ringKrullDim (A ⧸ p) := by
  rw [← ringKrullDim_quotient_map_eq A B hfib p]
  exact ringKrullDim_le_of_surjective (Ideal.Quotient.factor (Ideal.map_le_iff_le_comap.2 h.ge))
    (Ideal.Quotient.factor_surjective _)

include hfib in
/-- Over each `𝔭` there is some `𝔮` with `dim B/𝔮 = dim A/𝔭`. -/
theorem exists_ringKrullDim_quotient_eq (p : Ideal A) [p.IsPrime] :
    ∃ (q : Ideal B) (_ : q.IsPrime), q.comap (algebraMap A B) = p ∧ ringKrullDim (B ⧸ q) = ringKrullDim (A ⧸ p) := by
  have hpm : p ≤ maximalIdeal A := le_maximalIdeal Ideal.IsPrime.ne_top'
  have hmap : (maximalIdeal A).map (algebraMap A B) ≤ maximalIdeal B :=
    ((IsLocalRing.local_hom_TFAE (algebraMap A B)).out 1 3).mp ‹_›
  have : Nontrivial (B ⧸ p.map (algebraMap A B)) :=
    Ideal.Quotient.nontrivial_iff.2 fun h ↦ (maximalIdeal.isMaximal B).ne_top
      (top_le_iff.1 (h ▸ (Ideal.map_mono hpm).trans hmap))
  have : IsLocalRing (B ⧸ p.map (algebraMap A B)) := .of_surjective' _ Ideal.Quotient.mk_surjective
  obtain ⟨Q, hQ, hdim⟩ := ExposeIII.exists_minimalPrime_ringKrullDim_eq (R := B ⧸ p.map (algebraMap A B))
  let π := Ideal.Quotient.mk (p.map (algebraMap A B))
  have hQp : Q.IsPrime := hQ.1.1
  let q := Q.comap π
  have hq : q.IsPrime := Ideal.comap_isPrime π Q
  have hpq : p.map (algebraMap A B) ≤ q := fun b hb ↦ by
    rw [Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.2 hb]
    exact zero_mem _
  have hle : p ≤ q.comap (algebraMap A B) := Ideal.map_le_iff_le_comap.1 hpq
  refine ⟨q, hq, ?_, ?_⟩
  · -- going down
    have : q.LiesOver (q.comap (algebraMap A B)) := ⟨rfl⟩
    have hprime : (q.comap (algebraMap A B)).IsPrime := Ideal.comap_isPrime _ q
    obtain ⟨q₀, hq₀q, hq₀, hover⟩ := Ideal.exists_ideal_le_liesOver_of_le q hle
    have h0 : p.map (algebraMap A B) ≤ q₀ := Ideal.map_le_iff_le_comap.2 hover.over.le
    have hmin : Q ≤ q₀.map π := by
      have hker : RingHom.ker π ≤ q₀ := by rw [Ideal.mk_ker]; exact h0
      have hprime' : (q₀.map π).IsPrime := Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective hker
      refine hQ.2 ⟨hprime', bot_le⟩ ?_
      refine (Ideal.map_mono hq₀q).trans ?_
      rw [Ideal.map_comap_of_surjective π Ideal.Quotient.mk_surjective]
    have hqq₀ : q ≤ q₀ := by
      have h1 : q ≤ (q₀.map π).comap π := Ideal.comap_mono hmin
      rw [Ideal.comap_map_of_surjective π Ideal.Quotient.mk_surjective] at h1
      refine h1.trans (sup_le le_rfl ?_)
      rw [← RingHom.ker_eq_comap_bot, Ideal.mk_ker]
      exact h0
    have hqe : q = q₀ := le_antisymm hqq₀ hq₀q
    rw [hqe]
    exact hover.over.symm
  · rw [← ringKrullDim_quotient_map_eq A B hfib p, ← hdim]
    have hker : RingHom.ker ((Ideal.Quotient.mk Q).comp π) = q := by
      rw [← RingHom.comap_ker, Ideal.mk_ker]
    exact ringKrullDim_eq_of_ringEquiv ((Ideal.quotEquivOfEq hker.symm).trans
      (RingHom.quotientKerEquivOfSurjective
        (f := (Ideal.Quotient.mk Q).comp π) (Ideal.Quotient.mk_surjective.comp Ideal.Quotient.mk_surjective)))

end Algebra

section Delta

/-- The number `δ(x) = deg.tr. k(x)/k(𝔭) + dim A/𝔭`, for `f : X → Spec A` and a point `x` of `X` over `𝔭`. -/
def pointDelta {A : CommRingCat.{u}} {X : Scheme.{u}} (f : X ⟶ Spec A) (x : X) : WithBot ℕ∞ :=
  letI := (f.residueFieldMap x).hom.toAlgebra
  (Cardinal.toENat (Algebra.trdeg ((Spec A).residueField (f x)) (X.residueField x)) : WithBot ℕ∞) +
    ringKrullDim (A ⧸ (f x).asIdeal)

/-- The transcendence degree of the residue field extension at `x`. -/
def pointTrdeg {X S : Scheme.{u}} (f : X ⟶ S) (x : X) : ℕ∞ :=
  letI := (f.residueFieldMap x).hom.toAlgebra
  Cardinal.toENat (Algebra.trdeg (S.residueField (f x)) (X.residueField x))

theorem pointDelta_def {A : CommRingCat.{u}} {X : Scheme.{u}} (f : X ⟶ Spec A) (x : X) :
    pointDelta f x = (pointTrdeg f x : WithBot ℕ∞) + ringKrullDim (A ⧸ (f x).asIdeal) :=
  rfl

/-- The transcendence degree is finite if `f` is locally of finite type. -/
theorem pointTrdeg_ne_top {X S : Scheme.{u}} (f : X ⟶ S) [LocallyOfFiniteType f] (x : X) : pointTrdeg f x ≠ ⊤ := by
  let _ := (f.residueFieldMap x).hom.toAlgebra
  have : Algebra.EssFiniteType (S.residueField (f x)) (X.residueField x) :=
    RingHom.EssFiniteType.residueFieldMap (LocallyOfFiniteType.stalkMap f x)
  exact Cardinal.toENat_ne_top.2 (trdeg_lt_aleph0 (S.residueField (f x)) (X.residueField x))

variable {A A' : CommRingCat.{u}} [IsLocalRing A] [IsNoetherianRing A] [IsLocalRing A'] [IsNoetherianRing A']
  {φ : A ⟶ A'} (hφ : φ.hom.Flat) (hloc : IsLocalHom φ.hom)
  (hfib : ∀ q : PrimeSpectrum A', PrimeSpectrum.comap φ.hom q = closedPoint A → q = closedPoint A')
  {X X' : Scheme.{u}} {f : X ⟶ Spec A} [LocallyOfFiniteType f] {f' : X' ⟶ Spec A'} {h : X' ⟶ X}
  (sq : IsPullback h f' f (Spec.map φ))

include hfib in
omit [IsNoetherianRing A] [IsNoetherianRing A'] in
/-- The condition on the closed fibre, for ideals. -/
theorem eq_maximalIdeal_of_map_le (q : Ideal A') (hq : q.IsPrime) (hle : (maximalIdeal A).map φ.hom ≤ q) :
    q = maximalIdeal A' := by
  have h1 : PrimeSpectrum.comap φ.hom ⟨q, hq⟩ = closedPoint A := by
    refine PrimeSpectrum.ext ?_
    have hc : (q.comap φ.hom).IsPrime := Ideal.comap_isPrime _ q
    exact le_antisymm (le_maximalIdeal hc.ne_top) (Ideal.map_le_iff_le_comap.1 hle)
  exact congrArg PrimeSpectrum.asIdeal (hfib ⟨q, hq⟩ h1)

include hφ hloc hfib sq in
/-- The two summands of `δ` do not grow from `x` to a point `x'` over `x`. -/
theorem pointTrdeg_le_and_ringKrullDim_le (x' : X') :
    pointTrdeg f' x' ≤ pointTrdeg f (h x') ∧
      ringKrullDim (A' ⧸ (f' x').asIdeal) ≤ ringKrullDim (A ⧸ (f (h x')).asIdeal) := by
  refine ⟨Cardinal.toENat.monotone' (trdeg_residueField_le_of_baseChange sq x'), ?_⟩
  algebraize [φ.hom]
  have : IsLocalHom (algebraMap A A') := hloc
  have : (f' x').asIdeal.IsPrime := (f' x').isPrime
  have : (f (h x')).asIdeal.IsPrime := (f (h x')).isPrime
  refine ringKrullDim_quotient_le_of_comap_eq A A' (eq_maximalIdeal_of_map_le hfib) _ _ ?_
  have hw : f (h x') = Spec.map φ (f' x') := by
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, sq.w]
  exact (congrArg PrimeSpectrum.asIdeal hw).symm

include hφ hloc hfib sq in
/-- **XIV.2.1.1**: let `A → A'` be a flat local homomorphism of noetherian local rings, such that the closed point of `Spec A'`
is the only point over the closed point of `Spec A`. Let `f : X → Spec A` be locally of finite type and `X'` the fibre product
of `X` and `Spec A'`. If `x'` lies over `x`, then `δ(x') ≤ δ(x)`. -/
theorem pointDelta_le (x' : X') : pointDelta f' x' ≤ pointDelta f (h x') := by
  obtain ⟨h1, h2⟩ := pointTrdeg_le_and_ringKrullDim_le hφ hloc hfib sq x'
  rw [pointDelta_def, pointDelta_def]
  exact add_le_add (WithBot.coe_le_coe.2 h1) h2

include hφ hloc hfib sq in
/-- **XIV.2.1.1**: under the same conditions, `δ(x') = δ(x)` if and only if both summands of `δ` are equal at `x'` and `x`.
(SGA prints "is an inequality if and only if"; read "equality".) -/
theorem pointDelta_eq_iff (x' : X') : pointDelta f' x' = pointDelta f (h x') ↔
    pointTrdeg f' x' = pointTrdeg f (h x') ∧
      ringKrullDim (A' ⧸ (f' x').asIdeal) = ringKrullDim (A ⧸ (f (h x')).asIdeal) := by
  obtain ⟨h1, h2⟩ := pointTrdeg_le_and_ringKrullDim_le hφ hloc hfib sq x'
  have : LocallyOfFiniteType f' := MorphismProperty.of_isPullback sq inferInstance
  rw [pointDelta_def, pointDelta_def]
  refine ⟨fun heq ↦ ?_, fun ⟨e1, e2⟩ ↦ by rw [e1, e2]⟩
  have hp' : (f' x').asIdeal.IsPrime := (f' x').isPrime
  have hp : (f (h x')).asIdeal.IsPrime := (f (h x')).isPrime
  have : IsLocalRing (A ⧸ (f (h x')).asIdeal) := .of_surjective' _ Ideal.Quotient.mk_surjective
  have : IsLocalRing (A' ⧸ (f' x').asIdeal) := .of_surjective' _ Ideal.Quotient.mk_surjective
  obtain ⟨a, ha⟩ := ENat.ne_top_iff_exists.1 (pointTrdeg_ne_top f (h x'))
  obtain ⟨a', ha'⟩ := ENat.ne_top_iff_exists.1 (pointTrdeg_ne_top f' x')
  obtain ⟨b, hb⟩ : ∃ b : ℕ, ringKrullDim (A ⧸ (f (h x')).asIdeal) = b :=
    exists_natCast_eq_ringKrullDim _
  obtain ⟨b', hb'⟩ : ∃ b : ℕ, ringKrullDim (A' ⧸ (f' x').asIdeal) = b :=
    exists_natCast_eq_ringKrullDim _
  rw [← ha, ← ha'] at h1 heq ⊢
  rw [hb, hb'] at h2 heq ⊢
  have h1' : a' ≤ a := by exact_mod_cast h1
  have h2' : b' ≤ b := by exact_mod_cast h2
  have heq' : a' + b' = a + b := by exact_mod_cast heq
  exact ⟨by exact_mod_cast (show a' = a by omega), by exact_mod_cast (show b' = b by omega)⟩

include hφ hloc hfib sq in
/-- **XIV.2.1.1**: under the same conditions, every point `x` of `X` has a point `x'` of `X'` over it with `δ(x') = δ(x)`. -/
theorem exists_pointDelta_eq (x : X) : ∃ x' : X', h x' = x ∧ pointDelta f' x' = pointDelta f x := by
  algebraize [φ.hom]
  have : IsLocalHom (algebraMap A A') := hloc
  have hp : (f x).asIdeal.IsPrime := (f x).isPrime
  obtain ⟨q, hq, hqp, hdim⟩ := exists_ringKrullDim_quotient_eq A A' (eq_maximalIdeal_of_map_le hfib) (f x).asIdeal
  let s' : Spec A' := (⟨q, hq⟩ : PrimeSpectrum A')
  have hs' : f x = Spec.map φ s' := (PrimeSpectrum.ext hqp).symm
  obtain ⟨x', hx', hs, -, htr⟩ := exists_pullback_point_preserving_fibre_dimension_and_trdeg sq s' x hs'
  refine ⟨x', hx', ?_⟩
  have h1 : pointTrdeg f' x' = pointTrdeg f x :=
    congrArg Cardinal.toENat ((trdeg_residueFieldMap_congr f' x' s' hs).symm.trans
      (htr.symm.trans (trdeg_residueFieldMap_congr f x (Spec.map φ s') hs')))
  have h2 : ringKrullDim (A' ⧸ (f' x').asIdeal) = ringKrullDim (A ⧸ (f x).asIdeal) := by
    rw [hs]
    exact hdim
  rw [pointDelta_def, pointDelta_def, h1, h2]

end Delta

end SGA.SGA2.ExposeXIV
