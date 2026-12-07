/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA2.ExposeV.RegularLocalDimensionFormula
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.Topology.LocallyClosed

/-!
# SGA 2, VII.2.2: the dimensions of the local rings along a connected subset

For a subset `P` of a scheme `X`, let `D(P)` be the set of the dimensions of the local rings of `X`
at the points of `P`. SGA 2 VII.2.2 says that `D(P)` is an interval if `P` is the space of a
connected subscheme of a locally noetherian `X`. This is **false as printed**: let `X` be the union
of a plane and a line meeting it in one point `O`, localized at `O`, and let `P` be the (closed)
line. Then `P` consists of the generic point of the line, where the local ring is a field, and of
`O`, where it has dimension `2`; so `D(P) = {0, 2}`.

The lemma is proved here when the local rings of `X` are regular, the case used in VII.2.3
(`exists_ringKrullDim_eq_of_isPreconnected`). `P` is any locally closed connected subset.

`exists_nhds_common_generization` is the topological input: near a point `x` of a locally closed
subset `P`, every point of `P` is a specialization of a point of `P` which also specializes to `x`.
-/

noncomputable section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry IsLocalRing Topology

namespace SGA.SGA2.ExposeVII

set_option backward.isDefEq.respectTransparency false

open SGA.SGA2.ExposeV

private lemma natCast_withBot_le {a b : ℕ} : ((a : ℕ) : WithBot ℕ∞) ≤ ((b : ℕ) : WithBot ℕ∞) ↔
    a ≤ b := Nat.cast_le

/-- In a regular local ring of dimension `d`, a prime of height at most `p ≤ d` is contained in a
prime of height `p`. (The same as `ExposeVIII.exists_le_height_eq`, which cannot be imported here.)
-/
private theorem exists_le_height_eq' {B : Type u} [CommRing B] [IsRegularLocalRing B] (d : ℕ)
    (hd : ringKrullDim B = d) (w : Ideal B) [hw : w.IsPrime] (p : ℕ) (hwp : w.height ≤ p)
    (hpd : p ≤ d) : ∃ w' : PrimeSpectrum B, w ≤ w'.asIdeal ∧ w'.asIdeal.height = p := by
  have hform : ∀ q : PrimeSpectrum B,
      (q.asIdeal.height : WithBot ℕ∞) + ringKrullDim (B ⧸ q.asIdeal) = d := fun q => by
    rw [← IsLocalization.AtPrime.ringKrullDim_eq_height q.asIdeal (Localization.AtPrime q.asIdeal),
      regularLocal_atPrime_dimension_add_quotient, hd]
  obtain ⟨h, hh⟩ : ∃ h : ℕ, w.height = h :=
    ⟨w.height.toNat, (ENat.natCast_toNat (ne_top_of_le_ne_top (ENat.natCast_ne_top p) hwp)).symm⟩
  have hhp : h ≤ p := by rw [hh] at hwp; exact_mod_cast hwp
  -- the dimension of `B ⧸ w` is `d - h`
  have hquot : ((d - h : ℕ) : WithBot ℕ∞) ≤ ringKrullDim (B ⧸ w) := by
    have h0 := hform ⟨w, hw⟩
    change (w.height : WithBot ℕ∞) + ringKrullDim (B ⧸ w) = d at h0
    rw [hh] at h0
    by_contra hlt
    push Not at hlt
    have hk : ringKrullDim (B ⧸ w) ≠ ⊥ := by
      intro hb
      rw [hb] at h0
      simp at h0
    obtain ⟨k, hk'⟩ := WithBot.ne_bot_iff_exists.mp hk
    rw [← hk'] at h0 hlt
    have hkt : k ≠ ⊤ := by
      rintro rfl
      exact absurd hlt (by simp)
    obtain ⟨m, rfl⟩ := ENat.ne_top_iff_exists.mp hkt
    have h1 : h + m = d := by exact_mod_cast h0
    have h2 : m < d - h := by
      by_contra hge
      exact absurd hlt (not_lt.mpr (natCast_withBot_le.mpr (not_lt.mp hge)))
    omega
  rw [ringKrullDim_quotient] at hquot
  obtain ⟨l, hl⟩ := Order.le_krullDim_iff.mp (show (((d - h : ℕ) : ℕ) : WithBot ℕ∞) ≤
    Order.krullDim (PrimeSpectrum.zeroLocus (w : Set B)) from hquot)
  -- the prime number `p - h` of the chain
  have hlt : p - h < l.length + 1 := by omega
  let j : Fin (l.length + 1) := ⟨p - h, hlt⟩
  let q : PrimeSpectrum B := (l j).1
  have hwq : w ≤ q.asIdeal := (l j).2
  refine ⟨q, hwq, le_antisymm ?_ ?_⟩
  · -- `dim B ⧸ q ≥ d - p`
    have hdq : ((d - p : ℕ) : WithBot ℕ∞) ≤ ringKrullDim (B ⧸ q.asIdeal) := by
      rw [ringKrullDim_quotient]
      let l' : LTSeries (PrimeSpectrum.zeroLocus (q.asIdeal : Set B)) :=
        LTSeries.mk (d - p) (fun i => ⟨(l ⟨p - h + i, by omega⟩).1, by
          change q.asIdeal ≤ ((l ⟨p - h + i, _⟩).1).asIdeal
          exact (l.monotone (show j ≤ ⟨p - h + i, by omega⟩ from by simp [j, Fin.le_def]))⟩)
          (fun a b hab => l.strictMono
            (Fin.mk_lt_mk.mpr (Nat.add_lt_add_left (Fin.lt_def.mp hab) (p - h))))
      exact_mod_cast Order.LTSeries.length_le_krullDim l'
    have h0 := hform q
    have hfin : q.asIdeal.height ≠ ⊤ := by
      intro ht
      rw [ht] at h0
      have : ringKrullDim (B ⧸ q.asIdeal) ≠ ⊥ := by
        intro hb; rw [hb] at hdq; simp at hdq
      obtain ⟨k, hk⟩ := WithBot.ne_bot_iff_exists.mp this
      rw [← hk] at h0
      exact absurd h0 (by norm_cast; simp)
    obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hfin
    rw [← hm] at h0 ⊢
    have h1 : ((m + (d - p) : ℕ) : WithBot ℕ∞) ≤ (d : ℕ) := by
      rw [← h0, Nat.cast_add]; exact add_le_add_right hdq _
    have h2 : m + (d - p) ≤ d := natCast_withBot_le.mp h1
    exact_mod_cast (show m ≤ p by omega)
  · -- `height q ≥ h + (p - h)`
    have hstep : ∀ i : ℕ, ∀ hi : i < l.length + 1,
        ((h + i : ℕ) : ℕ∞) ≤ ((l ⟨i, hi⟩).1).asIdeal.height := by
      intro i
      induction i with
      | zero =>
        intro hi
        rw [Nat.add_zero, ← hh]
        exact Ideal.height_mono (l ⟨0, hi⟩).2
      | succ i ih =>
        intro hi
        have hprev := ih (by omega)
        have hlt' : ((l ⟨i, by omega⟩).1) < ((l ⟨i + 1, hi⟩).1) :=
          l.strictMono (by simp [Fin.lt_def])
        have h1 := Ideal.height_add_one_le_of_lt_of_isPrime
          (I := ((l ⟨i, by omega⟩).1).asIdeal) (J := ((l ⟨i + 1, hi⟩).1).asIdeal) hlt'
        calc ((h + (i + 1) : ℕ) : ℕ∞) = ((h + i : ℕ) : ℕ∞) + 1 := by push_cast; ring
          _ ≤ ((l ⟨i, by omega⟩).1).asIdeal.height + 1 := add_le_add_left hprev 1
          _ ≤ _ := h1
    have := hstep (p - h) hlt
    rwa [show h + (p - h) = p by omega] at this

/-- On a locally noetherian scheme, every point `x` of a locally closed subset `P` has an open
neighbourhood `W` such that each point of `W ∩ P` is a specialization of some `η ∈ P` which also
specializes to `x`. -/
theorem exists_nhds_common_generization {X : Scheme.{u}} [IsLocallyNoetherian X] {P : Set X}
    (hP : IsLocallyClosed P) {x : X} (hx : x ∈ P) :
    ∃ W : X.Opens, x ∈ W ∧ ∀ y ∈ W, y ∈ P → ∃ η ∈ P, η ⤳ x ∧ η ⤳ y := by
  obtain ⟨A, Z, hA, hZ, rfl⟩ := hP
  -- an affine neighbourhood `U` of `x` in `A`
  obtain ⟨U, hU, hxU, hUA⟩ :=
    exists_isAffineOpen_mem_and_subset (X := X) (U := ⟨A, hA⟩) (x := x) hx.1
  have : IsNoetherianRing Γ(X, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  have : NoetherianSpace U := noetherianSpace_of_isAffineOpen U hU
  let T : Set U := Subtype.val ⁻¹' Z
  have hT : IsClosed T := hZ.preimage continuous_subtype_val
  obtain ⟨S, hSf, hSc, hSi, hST⟩ := NoetherianSpace.exists_finite_set_isClosed_irreducible hT
  let bad : Set U := ⋃₀ {t ∈ S | (⟨x, hxU⟩ : U) ∉ t}
  have hbad : IsClosed bad :=
    (hSf.subset (Set.sep_subset _ _)).isClosed_sUnion fun t ht => hSc t ht.1
  let W : X.Opens := ⟨Subtype.val '' badᶜ, U.isOpen.isOpenMap_subtype_val _ hbad.isOpen_compl⟩
  refine ⟨W, ⟨⟨x, hxU⟩, ?_, rfl⟩, ?_⟩
  · rintro ⟨t, ⟨_, hxt⟩, hmem⟩
    exact hxt hmem
  · rintro _ ⟨y, hy, rfl⟩ hyP
    have hyT : y ∈ ⋃₀ S := hST ▸ (hyP.2 : y ∈ T)
    obtain ⟨t, htS, hyt⟩ := hyT
    have hxt : (⟨x, hxU⟩ : U) ∈ t := by
      by_contra hxt
      exact hy ⟨t, ⟨htS, hxt⟩, hyt⟩
    have : QuasiSober U := inferInstanceAs (QuasiSober U.toScheme)
    obtain ⟨η, hη⟩ := QuasiSober.sober (hSi t htS) (hSc t htS)
    have hηT : η ∈ T := by
      have : η ∈ ⋃₀ S := ⟨t, htS, hη.mem⟩
      rwa [← hST] at this
    exact ⟨η.val, ⟨hUA η.property, hηT⟩, (hη.specializes hxt).map continuous_subtype_val,
      (hη.specializes hyt).map continuous_subtype_val⟩

/-- Let `q` be a point with regular local ring and `p` a generization of `q`. Every natural number
`c` between `dim 𝒪_{X,p}` and `dim 𝒪_{X,q}` is `dim 𝒪_{X,r}` for some `r` with `p ⤳ r ⤳ q`. -/
theorem exists_specializes_ringKrullDim_eq {X : Scheme.{u}} {p q : X} (hpq : p ⤳ q)
    (hq : IsRegularLocalRing (X.presheaf.stalk q)) (c : ℕ)
    (hp : ringKrullDim (X.presheaf.stalk p) ≤ c) (hc : (c : WithBot ℕ∞) ≤
      ringKrullDim (X.presheaf.stalk q)) :
    ∃ r : X, p ⤳ r ∧ r ⤳ q ∧ ringKrullDim (X.presheaf.stalk r) = c := by
  obtain ⟨U, hU, hqU, -⟩ := exists_isAffineOpen_mem_and_subset (X := X) (U := ⊤) (x := q) trivial
  have hpU : p ∈ U := hpq.mem_open U.isOpen hqU
  let A := Γ(X, U)
  let P : PrimeSpectrum A := hU.primeIdealOf ⟨p, hpU⟩
  let Q : PrimeSpectrum A := hU.primeIdealOf ⟨q, hqU⟩
  have hP : hU.fromSpec P = p := hU.fromSpec_primeIdealOf ⟨p, hpU⟩
  have hQ : hU.fromSpec Q = q := hU.fromSpec_primeIdealOf ⟨q, hqU⟩
  have hPQ : P.asIdeal ≤ Q.asIdeal := by
    have h : P ⤳ Q := hU.fromSpec.isOpenEmbedding.isInducing.specializes_iff.mp
      (by rw [hP, hQ]; exact hpq)
    exact (PrimeSpectrum.le_iff_specializes _ _).mpr h
  -- the dimension of the local ring at a point of the chart is the height of its prime
  have hdim : ∀ (x : X) (hx : x ∈ U), ringKrullDim (X.presheaf.stalk x) =
      (hU.primeIdealOf ⟨x, hx⟩).asIdeal.height := fun x hx => by
    let : Algebra A (X.presheaf.stalk x) :=
      TopCat.Presheaf.algebra_section_stalk X.presheaf (⟨x, hx⟩ : U)
    have : IsLocalization.AtPrime (X.presheaf.stalk x) (hU.primeIdealOf ⟨x, hx⟩).asIdeal :=
      hU.isLocalization_stalk ⟨x, hx⟩
    exact IsLocalization.AtPrime.ringKrullDim_eq_height (hU.primeIdealOf ⟨x, hx⟩).asIdeal _
  let : Algebra A (X.presheaf.stalk q) :=
    TopCat.Presheaf.algebra_section_stalk X.presheaf (⟨q, hqU⟩ : U)
  have hlq : IsLocalization.AtPrime (X.presheaf.stalk q) Q.asIdeal :=
    hU.isLocalization_stalk ⟨q, hqU⟩
  let B := Localization.AtPrime Q.asIdeal
  let e : X.presheaf.stalk q ≃+* B :=
    (IsLocalization.algEquiv Q.asIdeal.primeCompl (X.presheaf.stalk q) B).toRingEquiv
  have : IsRegularLocalRing B := IsRegularLocalRing.of_ringEquiv e
  obtain ⟨d, hd⟩ : ∃ d : ℕ, ringKrullDim B = d :=
    ⟨_, IsRegularLocalRing.spanFinrank_maximalIdeal.symm⟩
  -- the prime of `B` given by `p`
  let w : Ideal B := P.asIdeal.map (algebraMap A B)
  have hdisj : Disjoint (Q.asIdeal.primeCompl : Set A) P.asIdeal :=
    Set.disjoint_left.mpr fun a ha haP => ha (hPQ haP)
  have hw : w.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint Q.asIdeal.primeCompl B P.asIdeal
    inferInstance hdisj
  have hwc : w.under A = P.asIdeal :=
    IsLocalization.under_map_of_isPrime_disjoint Q.asIdeal.primeCompl B inferInstance hdisj
  have hwh : w.height = P.asIdeal.height := by
    rw [← hwc, IsLocalization.height_under Q.asIdeal.primeCompl]
  have hwc' : w.height ≤ c := by
    have h := hp
    rw [hdim p hpU] at h
    rw [hwh]
    exact WithBot.coe_le_coe.mp h
  have hcd : c ≤ d := by
    rw [ringKrullDim_eq_of_ringEquiv e, hd] at hc
    exact_mod_cast hc
  obtain ⟨w', hww', hw'⟩ := exists_le_height_eq' d hd w c hwc' hcd
  let r : PrimeSpectrum A := PrimeSpectrum.comap (algebraMap A B) w'
  have hPr : P ≤ r := by
    change P.asIdeal ≤ w'.asIdeal.under A
    rw [← hwc]
    exact Ideal.comap_mono hww'
  have hrQ : r ≤ Q := by
    have h1 : w'.asIdeal.under A ≤ (maximalIdeal B).under A :=
      Ideal.comap_mono (IsLocalRing.le_maximalIdeal w'.isPrime.ne_top)
    exact h1.trans (IsLocalization.AtPrime.under_maximalIdeal B Q.asIdeal).le
  have hspec : ∀ {a b : PrimeSpectrum A}, a ≤ b → hU.fromSpec a ⤳ hU.fromSpec b := fun h =>
    ((PrimeSpectrum.le_iff_specializes _ _).mp h).map hU.fromSpec.continuous
  refine ⟨hU.fromSpec r, hP ▸ hspec hPr, hQ ▸ hspec hrQ, ?_⟩
  have hrU : hU.fromSpec r ∈ U := by
    have : hU.fromSpec r ∈ Set.range hU.fromSpec := ⟨r, rfl⟩
    rwa [hU.range_fromSpec] at this
  have hr : hU.primeIdealOf ⟨hU.fromSpec r, hrU⟩ = r :=
    hU.fromSpec.isOpenEmbedding.injective (hU.fromSpec_primeIdealOf ⟨hU.fromSpec r, hrU⟩)
  rw [hdim _ hrU, hr]
  have : r.asIdeal.height = c := by
    rw [← hw']
    exact IsLocalization.height_under Q.asIdeal.primeCompl w'.asIdeal
  rw [this]
  rfl

/-- The dimension of the local ring grows under specialization. -/
theorem ringKrullDim_stalk_le_of_specializes {X : Scheme.{u}} {p q : X} (hpq : p ⤳ q) :
    ringKrullDim (X.presheaf.stalk p) ≤ ringKrullDim (X.presheaf.stalk q) := by
  obtain ⟨U, hU, hqU, -⟩ := exists_isAffineOpen_mem_and_subset (X := X) (U := ⊤) (x := q) trivial
  have hpU : p ∈ U := hpq.mem_open U.isOpen hqU
  let A := Γ(X, U)
  have hdim : ∀ (x : X) (hx : x ∈ U), ringKrullDim (X.presheaf.stalk x) =
      (hU.primeIdealOf ⟨x, hx⟩).asIdeal.height := fun x hx => by
    let : Algebra A (X.presheaf.stalk x) :=
      TopCat.Presheaf.algebra_section_stalk X.presheaf (⟨x, hx⟩ : U)
    have : IsLocalization.AtPrime (X.presheaf.stalk x) (hU.primeIdealOf ⟨x, hx⟩).asIdeal :=
      hU.isLocalization_stalk ⟨x, hx⟩
    exact IsLocalization.AtPrime.ringKrullDim_eq_height (hU.primeIdealOf ⟨x, hx⟩).asIdeal _
  have h : hU.primeIdealOf ⟨p, hpU⟩ ⤳ hU.primeIdealOf ⟨q, hqU⟩ :=
    hU.fromSpec.isOpenEmbedding.isInducing.specializes_iff.mp
      (by rw [hU.fromSpec_primeIdealOf, hU.fromSpec_primeIdealOf]; exact hpq)
  rw [hdim p hpU, hdim q hqU]
  exact WithBot.coe_le_coe.mpr (Ideal.height_mono ((PrimeSpectrum.le_iff_specializes _ _).mpr h))

section Interval

variable {X : Scheme.{u}} [IsLocallyNoetherian X]
  (hX : ∀ x : X, IsRegularLocalRing (X.presheaf.stalk x)) {P : Set X} (hP : IsLocallyClosed P)
  (c : ℕ) (hc : ∀ x ∈ P, ringKrullDim (X.presheaf.stalk x) ≠ c)

omit [IsLocallyNoetherian X] in
include hP in
/-- A locally closed subset contains the points between two of its points. -/
theorem mem_of_specializes_of_specializes {p r q : X} (hp : p ∈ P) (hq : q ∈ P) (hpr : p ⤳ r)
    (hrq : r ⤳ q) : r ∈ P := by
  obtain ⟨A, Z, hA, hZ, rfl⟩ := hP
  exact ⟨hrq.mem_open hA hq.1, hpr.mem_closed hZ hp.2⟩

omit [IsLocallyNoetherian X] in
include hX hP hc in
/-- If no local ring of `X` at a point of `P` has dimension `c`, then along a specialization in `P`
the dimensions are on the same side of `c`. -/
theorem lt_iff_of_specializes {p q : X} (hp : p ∈ P) (hq : q ∈ P) (hpq : p ⤳ q) :
    ringKrullDim (X.presheaf.stalk p) < c ↔ ringKrullDim (X.presheaf.stalk q) < c := by
  refine ⟨fun h => ?_, fun h => (ringKrullDim_stalk_le_of_specializes hpq).trans_lt h⟩
  by_contra hlt
  obtain ⟨r, hpr, hrq, hr⟩ := exists_specializes_ringKrullDim_eq hpq (hX q) c h.le (not_lt.mp hlt)
  exact hc r (mem_of_specializes_of_specializes hP hp hq hpr hrq) hr

include hX hP hc in
/-- If no local ring of `X` at a point of `P` has dimension `c`, then near each point of `P` the
dimensions at the points of `P` are on the same side of `c`. -/
theorem exists_nhds_lt_iff {x : X} (hx : x ∈ P) :
    ∃ W : X.Opens, x ∈ W ∧ ∀ y ∈ W, y ∈ P →
      (ringKrullDim (X.presheaf.stalk y) < c ↔ ringKrullDim (X.presheaf.stalk x) < c) := by
  obtain ⟨W, hxW, h⟩ := exists_nhds_common_generization hP hx
  refine ⟨W, hxW, fun y hy hyP => ?_⟩
  obtain ⟨η, hη, hηx, hηy⟩ := h y hy hyP
  exact (lt_iff_of_specializes hX hP c hc hη hyP hηy).symm.trans
    (lt_iff_of_specializes hX hP c hc hη hx hηx)

end Interval

/-- **SGA 2 VII.2.2, corrected**: let `X` be locally noetherian with regular local rings and `P` a
locally closed connected subset. If `p, q ∈ P` and `dim 𝒪_{X,p} ≤ c ≤ dim 𝒪_{X,q}`, then
`dim 𝒪_{X,r} = c` for some `r ∈ P`: the set `D(P)` is an interval. SGA states this without the
regularity hypothesis, which is false (see the module docstring). -/
theorem exists_ringKrullDim_eq_of_isPreconnected {X : Scheme.{u}} [IsLocallyNoetherian X]
    (hX : ∀ x : X, IsRegularLocalRing (X.presheaf.stalk x)) {P : Set X} (hP : IsLocallyClosed P)
    (hconn : _root_.IsPreconnected P) {p q : X} (hp : p ∈ P) (hq : q ∈ P) (c : ℕ)
    (hpc : ringKrullDim (X.presheaf.stalk p) ≤ c)
    (hcq : (c : WithBot ℕ∞) ≤ ringKrullDim (X.presheaf.stalk q)) :
    ∃ r ∈ P, ringKrullDim (X.presheaf.stalk r) = c := by
  by_contra hno
  push Not at hno
  choose! W hxW hW using fun x (hx : x ∈ P) => exists_nhds_lt_iff hX hP c hno hx
  let u : Set X := ⋃ x ∈ {x ∈ P | ringKrullDim (X.presheaf.stalk x) < c}, (W x : Set X)
  let v : Set X := ⋃ x ∈ {x ∈ P | ¬ ringKrullDim (X.presheaf.stalk x) < c}, (W x : Set X)
  have hu : IsOpen u := isOpen_biUnion fun x _ => (W x).isOpen
  have hv : IsOpen v := isOpen_biUnion fun x _ => (W x).isOpen
  have hcov : P ⊆ u ∪ v := fun x hx => by
    by_cases h : ringKrullDim (X.presheaf.stalk x) < c
    · exact Or.inl (Set.mem_biUnion (x := x) ⟨hx, h⟩ (hxW x hx))
    · exact Or.inr (Set.mem_biUnion (x := x) ⟨hx, h⟩ (hxW x hx))
  have hpu : (P ∩ u).Nonempty :=
    ⟨p, hp, Set.mem_biUnion (x := p) ⟨hp, lt_of_le_of_ne hpc (hno p hp)⟩ (hxW p hp)⟩
  have hqv : (P ∩ v).Nonempty :=
    ⟨q, hq, Set.mem_biUnion (x := q) ⟨hq, not_lt.mpr hcq⟩ (hxW q hq)⟩
  obtain ⟨z, hz, hzu, hzv⟩ := hconn u v hu hv hcov hpu hqv
  obtain ⟨a, ⟨haP, ha⟩, hza⟩ := Set.mem_iUnion₂.mp hzu
  obtain ⟨b, ⟨hbP, hb⟩, hzb⟩ := Set.mem_iUnion₂.mp hzv
  exact hb ((hW b hbP z hzb hz).mp ((hW a haP z hza hz).mpr ha))

end SGA.SGA2.ExposeVII
