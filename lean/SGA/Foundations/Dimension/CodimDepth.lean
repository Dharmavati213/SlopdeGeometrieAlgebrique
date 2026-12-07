/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.AlgebraicGeometry.Stalk
import StacksFrontier.Topology.Dimension.Catenary
import StacksFrontier.Topology.Dimension.SpecializingSurjection
import StacksFrontier.RingTheory.Depth.Localization
import StacksFrontier.AlgebraicGeometry.Modules.RestrictStalkDepth
import StacksFrontier.AlgebraicGeometry.Scheme.Points.ModuleStalkSpecialization
import StacksFrontier.AlgebraicGeometry.Scheme.Points.StalkSpecialization
import StacksFrontier.AlgebraicGeometry.FiberRank.GenericPoint
import StacksFrontier.AlgebraicGeometry.CoherentTFAE.Basic

/-!
# Codimension of `Y ∩ {x}‾` in `{x}‾`, and depth along a specialization

Two pieces of the vocabulary of SGA 2 VIII–XII.

* `TopologicalSpace.codimInClosure Y x`: the codimension `c(x) = codim({x}‾ ∩ Y, {x}‾)` of
  SGA 2 VIII (2.1), as an element of `ℕ∞` (`⊤` when `{x}‾ ∩ Y = ∅`). The codimension of a closed
  subset is the infimum of the codimensions of its irreducible components (EGA 0_IV 14.2.1); in a
  sober space the irreducible closed subsets of `{x}‾ ∩ Y` are the closures of its points, so
  `c(x)` is the infimum over `z ∈ Y ∩ {x}‾` of Stacks' `topCodim ({z}‾) ({x}‾)`.
* `TopologicalSpace.lt_add_codimInClosure_of_forall_codimInClosure_eq_one`: the
  codimension-one reduction of SGA 2 VIII.2.3, (ii) ⇒ (i), for any function `d` on a sober space
  that drops at most by the codimension along specializations: if `d ≥ n` where `c = 1`, then
  `d + c > n` everywhere off `Y`.
* `AlgebraicGeometry.Scheme.Modules.depth_stalk_le_depth_stalk_add_topCodim`: for a coherent
  module `F` on a locally noetherian scheme and a specialization `x ⤳ y`,
  `depth F_y ≤ depth F_x + codim({y}‾, {x}‾)`. This is [Stacks, Tag 0FCC] read on the local ring
  `𝒪_{X,y}`, of which `𝒪_{X,x}` is a localization, together with
  `dim 𝒪_{X,y}/𝔭_x ≤ codim({y}‾, {x}‾)` (`ringKrullDim_quotient_under_le_topCodim`).
-/

universe u

open CategoryTheory IsLocalRing TopologicalSpace
open TopologicalSpace.IrreducibleCloseds (closureSingleton)
open IrreducibleClosedsCodim (topCodim)

namespace TopologicalSpace

variable {X : Type*} [TopologicalSpace X]

/-- `{y}‾ ≤ {x}‾` exactly when `x ⤳ y`. -/
theorem closureSingleton_le_closureSingleton_iff_specializes {x y : X} :
    closureSingleton y ≤ closureSingleton x ↔ x ⤳ y := by
  rw [specializes_iff_closure_subset]
  exact Iff.rfl

/-- In a `T₀` space, `{y}‾ < {x}‾` exactly when `x ⤳ y` and `x ≠ y`. -/
theorem closureSingleton_lt_closureSingleton_iff_specializes [T0Space X] {x y : X} :
    closureSingleton y < closureSingleton x ↔ x ⤳ y ∧ x ≠ y := by
  rw [lt_iff_le_and_ne, closureSingleton_le_closureSingleton_iff_specializes]
  refine and_congr_right fun _ => not_congr ⟨fun h => ?_, fun h => by rw [h]⟩
  have h' : closure ({y} : Set X) = closure {x} :=
    congrArg (fun Z : IrreducibleCloseds X => (Z : Set X)) h
  exact (inseparable_iff_closure_eq.mpr h'.symm).eq

/-- A chain of irreducible closed subsets that starts above `Y` and ends below `Y'` has length
at most `codim(Y, Y')`. -/
theorem length_le_topCodim_of_le_head_of_last_le (p : LTSeries (IrreducibleCloseds X))
    {Y Y' : IrreducibleCloseds X} (h₁ : Y ≤ p.head) (h₂ : p.last ≤ Y') :
    (p.length : ℕ∞) ≤ topCodim Y Y' := by
  classical
  -- extend at the head
  obtain ⟨q, hqh, hql, hqlen⟩ : ∃ q : LTSeries (IrreducibleCloseds X),
      q.head = Y ∧ q.last = p.last ∧ p.length ≤ q.length := by
    rcases h₁.lt_or_eq with h | h
    · exact ⟨p.cons Y h, by simp, by simp, by simp⟩
    · exact ⟨p, h.symm, rfl, le_rfl⟩
  -- extend at the end
  obtain ⟨r, hrh, hrl, hrlen⟩ : ∃ r : LTSeries (IrreducibleCloseds X),
      r.head = Y ∧ r.last = Y' ∧ q.length ≤ r.length := by
    rcases (hql ▸ h₂ : q.last ≤ Y').lt_or_eq with h | h
    · exact ⟨q.snoc Y' h, by simp [hqh], by simp, by simp⟩
    · exact ⟨q, hqh, h, le_rfl⟩
  exact le_trans (by exact_mod_cast hqlen.trans hrlen)
    (IrreducibleClosedsCodim.length_le_topCodim Y Y' r hrh hrl)

/-- **The codimension `c(x) = codim({x}‾ ∩ Y, {x}‾)` of SGA 2 VIII (2.1)**, as the infimum over
the points `z` of `Y ∩ {x}‾` of `codim({z}‾, {x}‾)`; it is `⊤` when `Y ∩ {x}‾` is empty. -/
noncomputable def codimInClosure (Y : Set X) (x : X) : ℕ∞ :=
  ⨅ z : ↥(Y ∩ closure ({x} : Set X)), topCodim (closureSingleton (z : X)) (closureSingleton x)

theorem codimInClosure_le {Y : Set X} {x z : X} (hz : z ∈ Y) (hzx : z ∈ closure ({x} : Set X)) :
    codimInClosure Y x ≤ topCodim (closureSingleton z) (closureSingleton x) :=
  iInf_le (fun z : ↥(Y ∩ closure ({x} : Set X)) =>
    topCodim (closureSingleton (z : X)) (closureSingleton x)) ⟨z, hz, hzx⟩

theorem codimInClosure_eq_top {Y : Set X} {x : X} (h : Y ∩ closure ({x} : Set X) = ∅) :
    codimInClosure Y x = ⊤ := by
  have : IsEmpty ↥(Y ∩ closure ({x} : Set X)) := by rw [h]; infer_instance
  exact iInf_of_empty _

/-- The infimum defining `c(x)` is attained when `Y ∩ {x}‾` is nonempty. -/
theorem exists_codimInClosure_eq {Y : Set X} {x : X} (h : (Y ∩ closure ({x} : Set X)).Nonempty) :
    ∃ z ∈ Y, z ∈ closure ({x} : Set X) ∧
      topCodim (closureSingleton z) (closureSingleton x) = codimInClosure Y x := by
  have : Nonempty ↥(Y ∩ closure ({x} : Set X)) := h.to_subtype
  obtain ⟨z, hz⟩ := ciInf_mem (fun z : ↥(Y ∩ closure ({x} : Set X)) =>
    topCodim (closureSingleton (z : X)) (closureSingleton x))
  exact ⟨z, z.2.1, z.2.2, hz⟩

/-- `(n : ℕ∞) < d + c(x)` exactly when `(n : ℕ∞) < d + codim({z}‾, {x}‾)` for every
`z ∈ Y ∩ {x}‾` (`n` a natural number). -/
theorem lt_add_codimInClosure_iff {Y : Set X} {x : X} (n : ℕ) (d : ℕ∞) :
    (n : ℕ∞) < d + codimInClosure Y x ↔ ∀ z ∈ Y, z ∈ closure ({x} : Set X) →
      (n : ℕ∞) < d + topCodim (closureSingleton z) (closureSingleton x) := by
  refine ⟨fun h z hz hzx => h.trans_le (add_le_add_right (codimInClosure_le hz hzx) d),
    fun h => ?_⟩
  rcases (Y ∩ closure ({x} : Set X)).eq_empty_or_nonempty with he | hne
  · rw [codimInClosure_eq_top he, add_top]
    exact ENat.natCast_lt_top n
  · obtain ⟨z, hz, hzx, heq⟩ := exists_codimInClosure_eq hne
    rw [← heq]
    exact h z hz hzx

/-- The chain `A < B` of length one. -/
private def ltSeriesPair {A B : IrreducibleCloseds X} (h : A < B) :
    LTSeries (IrreducibleCloseds X) :=
  LTSeries.mk 1 ![A, B] (Fin.strictMono_iff_lt_succ.mpr fun i => by fin_cases i; exact h)

/-- `codim(A, B) ≥ 1` when `A < B`. -/
private theorem one_le_topCodim_of_lt_aux {A B : IrreducibleCloseds X} (h : A < B) :
    1 ≤ topCodim A B := by
  exact_mod_cast IrreducibleClosedsCodim.length_le_topCodim A B (ltSeriesPair h) rfl rfl

/-- A finite codimension `codim(A, B) = k`, `A ≤ B`, is realised by a chain of length `k`. -/
theorem exists_ltSeries_length_eq_of_topCodim_eq {A B : IrreducibleCloseds X} {k : ℕ}
    (hk : topCodim A B = k) (hAB : A ≤ B) :
    ∃ p : LTSeries (IrreducibleCloseds X), p.head = A ∧ p.last = B ∧ p.length = k := by
  have hne : Nonempty {p : LTSeries (IrreducibleCloseds X) // p.head = A ∧ p.last = B} := by
    rcases hAB.lt_or_eq with h | h
    · exact ⟨⟨ltSeriesPair h, rfl, rfl⟩⟩
    · exact ⟨⟨RelSeries.singleton _ A, rfl, h⟩⟩
  have hlt : topCodim A B < ⊤ := by rw [hk]; exact ENat.natCast_lt_top k
  obtain ⟨⟨p, hph, hpl⟩, hp⟩ := ENat.exists_eq_iSup_of_lt_top
    (f := fun p : {p : LTSeries (IrreducibleCloseds X) // p.head = A ∧ p.last = B} =>
      (p.1.length : ℕ∞)) hlt
  refine ⟨p, hph, hpl, ?_⟩
  have : (p.length : ℕ∞) = k := hp.trans hk
  exact_mod_cast this

/-- In a sober space, `c(y) ≥ 1` for `y ∉ Y`. -/
theorem one_le_codimInClosure [T0Space X] {Y : Set X} {y : X} (hy : y ∉ Y) :
    1 ≤ codimInClosure Y y := by
  refine le_iInf fun w => ?_
  have hlt : closureSingleton (w : X) < closureSingleton y :=
    closureSingleton_lt_closureSingleton_iff_specializes.mpr
      ⟨specializes_iff_mem_closure.mpr w.2.2, fun h => hy (h ▸ w.2.1)⟩
  exact one_le_topCodim_of_lt_aux hlt

/-- **The codimension-one reduction** behind SGA 2 VIII.2.3, (ii) ⇒ (i). Let `X` be sober,
`Y ⊆ X` and `d : X → ℕ∞` a function on `X ∖ Y` that drops at most by the codimension along a
specialization: `d y ≤ d x + codim({y}‾, {x}‾)` for `x ⤳ y` outside `Y` (e.g. the depth of a
coherent module, `AlgebraicGeometry.Scheme.Modules.depth_stalk_le_depth_stalk_add_topCodim`).
If `d y ≥ n` at every `y ∉ Y` with `c(y) = 1`, then `d x + c(x) > n` at every `x ∉ Y`.

Given `x` with `c(x) = codim({z}‾, {x}‾) = c` finite, the point `x'` with
`{z}‾ ⊊ {x'}‾ ⊆ {x}‾` next to `z` on a chain of length `c` has `c(x') = 1` and
`codim({x'}‾, {x}‾) ≤ c - 1`, and lies outside `Y` by minimality of `c`. -/
theorem lt_add_codimInClosure_of_forall_codimInClosure_eq_one [QuasiSober X] [T0Space X]
    {Y : Set X} (d : X → ℕ∞) (n : ℕ)
    (hd : ∀ x y, x ⤳ y → x ∉ Y → y ∉ Y →
      d y ≤ d x + topCodim (closureSingleton y) (closureSingleton x))
    (h : ∀ y ∉ Y, codimInClosure Y y = 1 → (n : ℕ∞) ≤ d y) {x : X} (hx : x ∉ Y) :
    (n : ℕ∞) < d x + codimInClosure Y x := by
  rcases (Y ∩ closure ({x} : Set X)).eq_empty_or_nonempty with he | hne
  · rw [codimInClosure_eq_top he, add_top]; exact ENat.natCast_lt_top n
  rcases eq_or_ne (d x) ⊤ with hdtop | hdtop
  · rw [hdtop, top_add]; exact ENat.natCast_lt_top n
  rcases eq_or_ne (codimInClosure Y x) ⊤ with hctop | hctop
  · rw [hctop, add_top]; exact ENat.natCast_lt_top n
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hdtop
  obtain ⟨c, hc⟩ := ENat.ne_top_iff_exists.mp hctop
  obtain ⟨z, hzY, hzx, hzc⟩ := exists_codimInClosure_eq hne
  have hzx' : closureSingleton z < closureSingleton x :=
    closureSingleton_lt_closureSingleton_iff_specializes.mpr
      ⟨specializes_iff_mem_closure.mpr hzx, fun h => hx (h ▸ hzY)⟩
  have hcz : topCodim (closureSingleton z) (closureSingleton x) = c := hzc.trans hc.symm
  obtain ⟨p, hph, hpl, hplen⟩ := exists_ltSeries_length_eq_of_topCodim_eq hcz hzx'.le
  have hc1 : c ≠ 0 := by
    rintro rfl
    have : p.head = p.last := by
      simp only [RelSeries.head, RelSeries.last]
      congr 1
      ext
      simp [hplen]
    exact hzx'.ne (hph ▸ hpl ▸ this)
  let i1 : Fin (p.length + 1) := ⟨1, by omega⟩
  obtain ⟨x', hx'⟩ : ∃ x', closureSingleton x' = p i1 := by
    obtain ⟨x', hgen⟩ := QuasiSober.sober (p i1).isIrreducible (p i1).isClosed
    exact ⟨x', IrreducibleCloseds.ext (isGenericPoint_def.mp hgen)⟩
  -- `codim({z}‾, {x'}‾) ≤ 1`
  have hzW : topCodim (closureSingleton z) (closureSingleton x') ≤ 1 := by
    refine IrreducibleClosedsCodim.topCodim_le_iff.mpr fun q hqh hql => ?_
    have hconn : q.last = (p.drop i1).head := by rw [hql, RelSeries.head_drop, hx']
    have hle := IrreducibleClosedsCodim.length_le_topCodim (closureSingleton z)
      (closureSingleton x) (q.smash (p.drop i1) hconn)
      (by rw [RelSeries.head_smash, hqh]) (by rw [RelSeries.last_smash, RelSeries.last_drop, hpl])
    rw [hcz, RelSeries.smash_length, RelSeries.drop_length] at hle
    have : q.length + (p.length - 1) ≤ c := by exact_mod_cast hle
    exact_mod_cast (show q.length ≤ 1 by omega)
  -- `codim({x'}‾, {x}‾) ≤ c - 1`
  have hWx : topCodim (closureSingleton x') (closureSingleton x) ≤ ((c - 1 : ℕ) : ℕ∞) := by
    refine IrreducibleClosedsCodim.topCodim_le_iff.mpr fun r hrh hrl => ?_
    have hconn : (p.take i1).last = r.head := by rw [RelSeries.last_take, hrh, hx']
    have hle := IrreducibleClosedsCodim.length_le_topCodim (closureSingleton z)
      (closureSingleton x) ((p.take i1).smash r hconn)
      (by rw [RelSeries.head_smash, RelSeries.head_take, hph])
      (by rw [RelSeries.last_smash, hrl])
    rw [hcz, RelSeries.smash_length, RelSeries.take_length] at hle
    have : 1 + r.length ≤ c := by exact_mod_cast hle
    exact_mod_cast (show r.length ≤ c - 1 by omega)
  have hxx' : x ⤳ x' := by
    refine closureSingleton_le_closureSingleton_iff_specializes.mp ?_
    rw [hx', ← hpl]
    exact p.monotone (Fin.le_last _)
  have hx'z : x' ⤳ z := by
    refine closureSingleton_le_closureSingleton_iff_specializes.mp ?_
    rw [hx', ← hph]
    exact p.monotone (Fin.zero_le _)
  have hx'Y : x' ∉ Y := by
    intro hY
    have h1 := (codimInClosure_le hY (specializes_iff_mem_closure.mp hxx')).trans hWx
    rw [← hc] at h1
    have : c ≤ c - 1 := by exact_mod_cast h1
    omega
  have hcx' : codimInClosure Y x' = 1 :=
    le_antisymm ((codimInClosure_le hzY (specializes_iff_mem_closure.mp hx'z)).trans hzW)
      (one_le_codimInClosure hx'Y)
  have hn : (n : ℕ∞) ≤ (m : ℕ∞) + ((c - 1 : ℕ) : ℕ∞) := by
    refine (h x' hx'Y hcx').trans ((hd x x' hxx' hx hx'Y).trans ?_)
    rw [← hm]
    exact add_le_add_right hWx _
  rw [← hm, ← hc]
  have : n ≤ m + (c - 1) := by exact_mod_cast hn
  exact_mod_cast (show n < m + c by omega)

/-- The converse of `lt_add_codimInClosure_of_forall_codimInClosure_eq_one` at points with
`c(x) = 1`: `d + 1 > n` means `d ≥ n`. -/
theorem le_of_lt_add_codimInClosure {Y : Set X} {d : ℕ∞} {n : ℕ} {x : X}
    (h : (n : ℕ∞) < d + codimInClosure Y x) (hc : codimInClosure Y x = 1) : (n : ℕ∞) ≤ d := by
  rw [hc] at h
  rcases eq_or_ne d ⊤ with hd | hd
  · rw [hd]; exact le_top
  obtain ⟨m, rfl⟩ := ENat.ne_top_iff_exists.mp hd
  have : n < m + 1 := by exact_mod_cast h
  exact_mod_cast (show n ≤ m by omega)

end TopologicalSpace

namespace AlgebraicGeometry

namespace Scheme

/-- For a specialization `x ⤳ y` in a scheme, with `𝔭_x ⊆ 𝒪_{X,y}` the prime of `x`, the
dimension of `𝒪_{X,y}/𝔭_x` is at most `codim({y}‾, {x}‾)`: a chain of primes of `𝒪_{X,y}`
above `𝔭_x` is a chain of points between `x` and `y`, through `X.fromSpecStalk y`, which is
injective. -/
theorem ringKrullDim_quotient_under_le_topCodim {X : Scheme.{u}} {x y : X} (h : x ⤳ y) :
    letI : Algebra (X.presheaf.stalk y) (X.presheaf.stalk x) :=
      (X.presheaf.stalkSpecializes h).hom.toAlgebra
    ringKrullDim (X.presheaf.stalk y ⧸
        (maximalIdeal (X.presheaf.stalk x)).under (X.presheaf.stalk y)) ≤
      (topCodim (closureSingleton y) (closureSingleton x) : WithBot ℕ∞) := by
  let : Algebra (X.presheaf.stalk y) (X.presheaf.stalk x) :=
    (X.presheaf.stalkSpecializes h).hom.toAlgebra
  set P := (maximalIdeal (X.presheaf.stalk x)).under (X.presheaf.stalk y) with hP
  let f : PrimeSpectrum (X.presheaf.stalk y) → X := (X.fromSpecStalk y).base
  have hf_inj : Function.Injective f := (X.fromSpecStalk y).isEmbedding.injective
  have hf_spec : ∀ {a b}, a ⤳ b → f a ⤳ f b := fun hab => hab.map (X.fromSpecStalk y).continuous
  have hPx : f ⟨P, inferInstance⟩ = x := by
    have e := congrArg (fun g : Spec (X.presheaf.stalk x) ⟶ X => g.base (closedPoint _))
      (SpecMap_stalkSpecializes_fromSpecStalk h)
    simp only [Scheme.Hom.comp_base, fromSpecStalk_closedPoint] at e
    exact Eq.trans rfl e
  have hmy : f (closedPoint (X.presheaf.stalk y)) = y := fromSpecStalk_closedPoint
  rw [ringKrullDim_quotient]
  refine iSup_le fun q => ?_
  let g : PrimeSpectrum.zeroLocus (P : Set (X.presheaf.stalk y)) → IrreducibleCloseds X :=
    fun a => closureSingleton (f a.1)
  have hg : StrictAnti g := by
    intro a b hab
    refine (closureSingleton_lt_closureSingleton_iff_specializes).mpr
      ⟨hf_spec ((PrimeSpectrum.le_iff_specializes _ _).mp hab.le), fun he => hab.ne ?_⟩
    exact Subtype.ext (hf_inj he)
  let p : LTSeries (IrreducibleCloseds X) :=
    LTSeries.mk q.length (fun i => g (q (Fin.rev i)))
      (fun i j hij => hg (q.strictMono (Fin.rev_lt_rev.mpr hij)))
  have hhead : closureSingleton y ≤ p.head := by
    change closureSingleton y ≤ g (q (Fin.rev 0))
    refine closureSingleton_le_closureSingleton_iff_specializes.mpr ?_
    have hs := hf_spec (a := (q (Fin.rev 0)).1) (b := closedPoint (X.presheaf.stalk y))
      ((PrimeSpectrum.le_iff_specializes _ _).mp
        (IsLocalRing.le_maximalIdeal (q (Fin.rev 0)).1.isPrime.ne_top))
    rwa [hmy] at hs
  have hlast : p.last ≤ closureSingleton x := by
    change g (q (Fin.rev (Fin.last _))) ≤ closureSingleton x
    refine closureSingleton_le_closureSingleton_iff_specializes.mpr ?_
    have hs := hf_spec (a := ⟨P, inferInstance⟩) (b := (q (Fin.rev (Fin.last _))).1)
      ((PrimeSpectrum.le_iff_specializes _ _).mp (q (Fin.rev (Fin.last _))).2)
    rwa [hPx] at hs
  have := length_le_topCodim_of_le_head_of_last_le p hhead hlast
  exact_mod_cast this

end Scheme

namespace Scheme.Modules

/-- **Depth along a specialization** ([Stacks, Tag 0FCC] on a scheme). For a coherent module `F`
on a locally noetherian scheme and a specialization `x ⤳ y`,
`depth_{𝒪_{X,y}} F_y ≤ depth_{𝒪_{X,x}} F_x + codim({y}‾, {x}‾)`. -/
theorem depth_stalk_le_depth_stalk_add_topCodim {X : Scheme.{u}} [IsLocallyNoetherian X]
    (F : X.Modules) [F.IsCoherent] {x y : X} (h : x ⤳ y) :
    (Module.depth (X.presheaf.stalk y) (maximalIdeal (X.presheaf.stalk y)) (F.presheaf.stalk y) :
        WithBot ℕ∞) ≤
      (Module.depth (X.presheaf.stalk x) (maximalIdeal (X.presheaf.stalk x))
          (F.presheaf.stalk x) : WithBot ℕ∞) +
        (topCodim (closureSingleton y) (closureSingleton x) : WithBot ℕ∞) := by
  let : Algebra (X.presheaf.stalk y) (X.presheaf.stalk x) :=
    (X.presheaf.stalkSpecializes h).hom.toAlgebra
  let := Stacks.ModuleStalkSpecialization.stalkSpecializesModule F h
  have : F.IsQuasicoherent := isQuasicoherent_of_isCoherent F
  have hfin : Module.Finite (X.presheaf.stalk y) (F.presheaf.stalk y) :=
    Scheme.Modules.finite_stalk_of_isCoherent F y
  have htower : IsScalarTower (X.presheaf.stalk y) (X.presheaf.stalk x) (F.presheaf.stalk x) :=
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have hloc := Stacks.StalkSpecialization.isLocalization_atPrime_stalkSpecializes h
  have hmod := Stacks.ModuleStalkSpecialization.isLocalizedModule_atPrime_stalkSpecializes F h
  have key := Module.depth_le_depth_localized_add_ringKrullDim_quotient
    (F.presheaf.stalk y) ((maximalIdeal (X.presheaf.stalk x)).under (X.presheaf.stalk y))
    (X.presheaf.stalk x) (F.presheaf.stalk x)
    (Stacks.ModuleStalkSpecialization.stalkSpecializesₗ F h)
  exact key.trans (add_le_add_right (Scheme.ringKrullDim_quotient_under_le_topCodim h) _)

end Scheme.Modules

end AlgebraicGeometry
