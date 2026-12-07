/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Analytic.FiniteMapGrauert
import SGA.Foundations.CommAlg.HenselianFiberAlgebra

/-!
# Direct images with one generator, up to a denominator

Let `q : Y → X` be a closed map with a coherent direct image, and let `F` be a function on `Y`. Suppose that over the point `x₀` the powers
`1, F, …, F^(m-1)` satisfy no linear relation, and that they generate the direct image after multiplication by a function `D` on `X`. Then the
same holds over all points near `x₀` (`spread_powers`).

Consequence (`exists_etale_of_powers`): if `F` is a root of a monic polynomial `P` of degree `m`, then near `x₀`, at the points over which `D` and
the discriminant of `P` are not zero, `q` induces isomorphisms of local rings, and the points of the fibre are the roots of `P`.
-/

noncomputable section

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry IsLocalRing

namespace AlgebraicGeometry.LocallyRingedSpace

variable {X Y : LocallyRingedSpace.{0}} {q : Y ⟶ X}

/-- If the germ of a section at a point is zero, then so are the germs at the points near it. -/
lemma exists_le_forall_germ_eq_zero {Z : LocallyRingedSpace.{0}} {W : Opens Z} {x₀ : Z} (hx₀ : x₀ ∈ W) (s : Z.presheaf.obj (op W))
    (h : Z.presheaf.germ W x₀ hx₀ s = 0) : ∃ (O : Opens Z) (hO : O ≤ W) (_ : x₀ ∈ O), ∀ (x : Z) (hx : x ∈ O), Z.presheaf.germ W x (hO hx) s = 0 := by
  obtain ⟨O, hxO, i, i', e⟩ := Z.presheaf.germ_eq x₀ hx₀ hx₀ s 0 (by rw [h, map_zero])
  refine ⟨O, i.le, hxO, fun x hx ↦ ?_⟩
  have h1 := congrArg (Z.presheaf.germ O x hx) e
  rw [map_zero, map_zero] at h1
  exact (Z.presheaf.germ_res_apply i x hx s).symm.trans h1

lemma mem_iInf_opens {Z : LocallyRingedSpace.{0}} {ι : Type*} [Finite ι] {O : ι → Opens Z} {x : Z} (h : ∀ i, x ∈ O i) : x ∈ ⨅ i, O i := by
  rw [← SetLike.mem_coe, Opens.coe_iInf, Set.mem_iInter]
  exact h

/-- Generation by powers up to a denominator, and linear independence of the powers, hold over all points near a given one. -/
theorem spread_powers (hq : IsClosedMap q.base) {x₀ : X} (hcoh : IsDirectImageCoherentAt q x₀) {W : Opens X} (hx₀ : x₀ ∈ W)
    (F : Y.presheaf.obj (op ((Opens.map q.base).obj W))) (D : X.presheaf.obj (op W)) (m : ℕ)
    (h₂ : ∀ u, ∃ d : Fin m → X.presheaf.stalk x₀, fiberHom q x₀ (X.presheaf.germ W x₀ hx₀ D) * u =
      ∑ k, fiberHom q x₀ (d k) * fiberGerm q hx₀ F ^ (k : ℕ))
    (h₃ : ∀ d : Fin m → X.presheaf.stalk x₀, ∑ k, fiberHom q x₀ (d k) * fiberGerm q hx₀ F ^ (k : ℕ) = 0 → d = 0) :
    ∃ (W' : Opens X) (h : W' ≤ W) (_ : x₀ ∈ W'), ∀ (x : X) (hx : x ∈ W'),
      (∀ u, ∃ d : Fin m → X.presheaf.stalk x, fiberHom q x (X.presheaf.germ W x (h hx) D) * u =
        ∑ k, fiberHom q x (d k) * fiberGerm q (h hx) F ^ (k : ℕ)) ∧
      ∀ d : Fin m → X.presheaf.stalk x, ∑ k, fiberHom q x (d k) * fiberGerm q (h hx) F ^ (k : ℕ) = 0 → d = 0 := by
  -- generation
  obtain ⟨W₁, hW₁, hx₁, ι, _, v, hv⟩ := hcoh.1.exists_le W hx₀
  let res (t : Y.presheaf.obj (op ((Opens.map q.base).obj W))) : Y.presheaf.obj (op ((Opens.map q.base).obj W₁)) :=
    Y.presheaf.map ((Opens.map q.base).map (homOfLE hW₁)).op t
  have hres (t) {x : X} (hx : x ∈ W₁) : fiberGerm q hx (res t) = fiberGerm q (hW₁ hx) t := fiberGerm_map q hW₁ hx t
  have hD {x : X} (hx : x ∈ W₁) : fiberGerm q hx (res (q.c.app (op W) D)) = fiberHom q x (X.presheaf.germ W x (hW₁ hx) D) := by
    rw [hres, fiberHom_germ]
  have key (i : ι) : ∃ (W'' : Opens X) (h : W'' ≤ W₁) (_ : x₀ ∈ W'') (a : Fin m → X.presheaf.obj (op W'')), ∀ (x : X) (hx : x ∈ W''),
      fiberGerm q (h hx) (res (q.c.app (op W) D) * v i) =
        ∑ l : Fin m, fiberHom q x (X.presheaf.germ W'' x hx (a l)) * fiberGerm q (h hx) (res F ^ (l : ℕ)) := by
    obtain ⟨d, hd⟩ := h₂ (fiberGerm q hx₁ (v i))
    exact exists_map_eq_sum_of_fiberGerm_eq hq hx₁ (fun k : Fin m ↦ res F ^ (k : ℕ)) (res (q.c.app (op W) D) * v i) d (by
      rw [map_mul, hD, hd]
      simp only [map_pow, hres])
  choose O hO hxO a ha using key
  -- relations
  obtain ⟨W₂, hW₂, hx₂, μ, _, r, hr⟩ := hcoh.2 W hx₀ (Fin m) Unit fun k _ ↦ F ^ (k : ℕ)
  have hr0 (l : μ) (k : Fin m) : X.presheaf.germ W₂ x₀ hx₂ (r l k) = 0 := by
    have h1 := (hr x₀ hx₂ fun i ↦ X.presheaf.germ W₂ x₀ hx₂ (r l i)).mpr (Submodule.subset_span ⟨l, rfl⟩) ()
    simp only [map_pow] at h1
    exact congrFun (h₃ _ h1) k
  choose N hN hxN hN0 using fun l k ↦ exists_le_forall_germ_eq_zero hx₂ (r l k) (hr0 l k)
  let W' : Opens X := (W₁ ⊓ ⨅ i, O i) ⊓ (W₂ ⊓ ⨅ p : μ × Fin m, N p.1 p.2)
  refine ⟨W', (inf_le_left.trans inf_le_left).trans hW₁, ⟨⟨hx₁, mem_iInf_opens hxO⟩, ⟨hx₂, mem_iInf_opens fun p ↦ hxN p.1 p.2⟩⟩,
    fun x hx ↦ ⟨fun u ↦ ?_, fun d hd ↦ ?_⟩⟩
  · have hxO' (i : ι) : x ∈ O i := (iInf_le O i) hx.1.2
    obtain ⟨c, rfl⟩ := hv x hx.1.1 u
    refine ⟨fun k ↦ ∑ i, c i * X.presheaf.germ (O i) x (hxO' i) (a i k), ?_⟩
    have h1 (i : ι) : fiberHom q x (X.presheaf.germ W x (hW₁ hx.1.1) D) * fiberGerm q hx.1.1 (v i) =
        ∑ k : Fin m, fiberHom q x (X.presheaf.germ (O i) x (hxO' i) (a i k)) * fiberGerm q (hW₁ hx.1.1) F ^ (k : ℕ) := by
      have h2 := ha i x (hxO' i)
      rw [map_mul, hD] at h2
      simp only [map_pow, hres] at h2
      exact h2
    calc fiberHom q x (X.presheaf.germ W x (hW₁ hx.1.1) D) * ∑ i, fiberHom q x (c i) * fiberGerm q hx.1.1 (v i)
        = ∑ i, fiberHom q x (c i) * (fiberHom q x (X.presheaf.germ W x (hW₁ hx.1.1) D) * fiberGerm q hx.1.1 (v i)) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
      _ = ∑ i, ∑ k : Fin m, fiberHom q x (c i * X.presheaf.germ (O i) x (hxO' i) (a i k)) * fiberGerm q (hW₁ hx.1.1) F ^ (k : ℕ) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [h1, Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ ↦ by rw [map_mul, mul_assoc]
      _ = _ := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [map_sum, Finset.sum_mul]
  · have h1 := (hr x hx.2.1 d).mp fun _ ↦ by simpa only [map_pow] using hd
    have h2 : Set.range (fun l i ↦ X.presheaf.germ W₂ x hx.2.1 (r l i)) ⊆ {0} := by
      rintro _ ⟨l, rfl⟩
      exact funext fun k ↦ hN0 l k x ((iInf_le (fun p : μ × Fin m ↦ N p.1 p.2) (l, k)) hx.2.2)
    have h3 := Submodule.span_mono (R := X.presheaf.stalk x) h2 h1
    rwa [Submodule.span_zero_singleton, Submodule.mem_bot] at h3

open Polynomial in
/-- **Near `x₀`, a map whose direct image has one generator up to a denominator is étale off the zeros of the denominator and of the
discriminant.** The points of the fibre are the roots of the equation of the generator. The condition `hres` says that the residue fields of the
points of the fibre are those of the base. -/
theorem exists_etale_of_powers (hq : IsClosedMap q.base) (hfin : ∀ x, (q.base ⁻¹' {x}).Finite) {x₀ : X} (hcoh : IsDirectImageCoherentAt q x₀)
    {W : Opens X} (hx₀ : x₀ ∈ W) (hens : ∀ x ∈ W, HenselianLocalRing (X.presheaf.stalk x))
    (hres : ∀ (x : X) (y : q.base ⁻¹' {x}) (b : Y.presheaf.stalk y.1), ∃ a, b - fiberHom q x a y ∈ maximalIdeal (Y.presheaf.stalk y.1))
    (F : Y.presheaf.obj (op ((Opens.map q.base).obj W))) (D : X.presheaf.obj (op W)) (P : (X.presheaf.obj (op W))[X]) (hP : P.Monic)
    (hPF : ∀ (x : X) (hx : x ∈ W), (P.map (X.presheaf.germ W x hx).hom).eval₂ (fiberHom q x) (fiberGerm q hx F) = 0)
    (h₂ : ∀ u, ∃ d : Fin P.natDegree → X.presheaf.stalk x₀, fiberHom q x₀ (X.presheaf.germ W x₀ hx₀ D) * u =
      ∑ k, fiberHom q x₀ (d k) * fiberGerm q hx₀ F ^ (k : ℕ))
    (h₃ : ∀ d : Fin P.natDegree → X.presheaf.stalk x₀, ∑ k, fiberHom q x₀ (d k) * fiberGerm q hx₀ F ^ (k : ℕ) = 0 → d = 0) :
    ∃ (W' : Opens X) (h : W' ≤ W) (_ : x₀ ∈ W'), ∀ (x : X) (hx : x ∈ W'), IsUnit (X.presheaf.germ W x (h hx) D) →
      IsUnit (X.presheaf.germ W x (h hx) (P.resultant (derivative P))) →
      (∀ y : q.base ⁻¹' {x}, Function.Bijective fun a ↦ fiberHom q x a y) ∧
      (∀ (y z : q.base ⁻¹' {x}) (t : X.presheaf.stalk x), fiberGerm q (h hx) F y - fiberHom q x t y ∈ maximalIdeal (Y.presheaf.stalk y.1) →
        fiberGerm q (h hx) F z - fiberHom q x t z ∈ maximalIdeal (Y.presheaf.stalk z.1) → y = z) ∧
      ∀ t : X.presheaf.stalk x, (P.map (X.presheaf.germ W x (h hx)).hom).eval t ∈ maximalIdeal (X.presheaf.stalk x) →
        ∃ y : q.base ⁻¹' {x}, fiberGerm q (h hx) F y - fiberHom q x t y ∈ maximalIdeal (Y.presheaf.stalk y.1) := by
  obtain ⟨W', hW', hx', hspread⟩ := spread_powers hq hcoh hx₀ F D P.natDegree h₂ h₃
  refine ⟨W', hW', hx', fun x hx hDx hRx ↦ ?_⟩
  obtain ⟨hgen, hrel⟩ := hspread x hx
  have := hens x (hW' hx)
  have : Finite (q.base ⁻¹' {x}) := hfin x
  let γ : X.presheaf.obj (op W) →+* X.presheaf.stalk x := (X.presheaf.germ W x (hW' hx)).hom
  let φ (y : q.base ⁻¹' {x}) : X.presheaf.stalk x →+* Y.presheaf.stalk y.1 := (Pi.evalRingHom _ y).comp (fiberHom q x)
  have hloc (y : q.base ⁻¹' {x}) : IsLocalHom (φ y) := by
    have h1 : IsIso (X.presheaf.stalkSpecializes (specializes_of_eq y.2)) := by
      have h2 : Inseparable x (q.base y.1) := Inseparable.of_eq (Set.mem_singleton_iff.mp y.2).symm
      exact (X.presheaf.stalkCongr h2).isIso_hom
    have h2 : IsLocalHom (q.stalkMap y.1).hom := inferInstance
    have h3 : IsLocalHom (X.presheaf.stalkSpecializes (specializes_of_eq y.2)).hom := isLocalHom_of_isIso _
    exact RingHom.isLocalHom_comp (q.stalkMap y.1).hom (X.presheaf.stalkSpecializes (specializes_of_eq y.2)).hom
  let Q := P.map γ
  have hQ : Q.Monic := hP.map γ
  have hQd : Q.natDegree = P.natDegree := hP.natDegree_map γ
  have hQF (y : q.base ⁻¹' {x}) : Q.eval₂ (φ y) (fiberGerm q (hW' hx) F y) = 0 := by
    have h1 := congrFun (hPF x (hW' hx)) y
    have h2 := hom_eval₂ Q (fiberHom q x) (Pi.evalRingHom (fun y : q.base ⁻¹' {x} ↦ Y.presheaf.stalk y.1) y) (fiberGerm q (hW' hx) F)
    exact h2.symm.trans h1
  obtain ⟨a, b, hab⟩ : ∃ a b : (X.presheaf.obj (op W))[X], P * a + derivative P * b = C (P.resultant (derivative P)) ∨
      IsUnit P := by
    by_cases h0 : P.natDegree = 0
    · exact ⟨0, 0, Or.inr (by rw [eq_one_of_monic_natDegree_zero hP h0]; exact isUnit_one)⟩
    · obtain ⟨a, b, -, -, h⟩ := exists_mul_add_mul_eq_C_resultant (m := P.natDegree) (n := (derivative P).natDegree) P (derivative P) le_rfl
        le_rfl (Or.inl h0)
      exact ⟨a, b, Or.inl h⟩
  obtain ⟨a', b', h', hh', hab'⟩ : ∃ (a' b' : (X.presheaf.stalk x)[X]) (h' : X.presheaf.stalk x), IsUnit h' ∧
      a' * Q + b' * derivative Q = C h' := by
    rcases hab with hab | ⟨u, hu⟩
    · refine ⟨a.map γ, b.map γ, γ (P.resultant (derivative P)), hRx, ?_⟩
      have h1 := congrArg (Polynomial.map γ) hab
      rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, map_C, ← derivative_map] at h1
      rw [← h1]
      ring
    · refine ⟨((↑u⁻¹ : (X.presheaf.obj (op W))[X])).map γ, 0, 1, isUnit_one, ?_⟩
      rw [zero_mul, add_zero, C_1, ← Polynomial.map_mul, ← hu, Units.inv_mul, Polynomial.map_one]
  have hgen' : ∀ c : ∀ y : q.base ⁻¹' {x}, Y.presheaf.stalk y.1, ∃ R : (X.presheaf.stalk x)[X], ∀ y,
      c y = R.eval₂ (φ y) (fiberGerm q (hW' hx) F y) := by
    intro c
    obtain ⟨d, hd⟩ := hgen c
    obtain ⟨w, hw⟩ := hDx
    refine ⟨C (↑w⁻¹ : X.presheaf.stalk x) * ∑ k : Fin P.natDegree, C (d k) * Polynomial.X ^ (k : ℕ), fun y ↦ ?_⟩
    have h1 := congrFun hd y
    rw [Pi.mul_apply, Finset.sum_apply] at h1
    rw [eval₂_mul, eval₂_C, eval₂_finsetSum]
    simp only [eval₂_mul, eval₂_C, eval₂_pow, eval₂_X]
    have h2 : φ y (↑w⁻¹ : X.presheaf.stalk x) * φ y (w : X.presheaf.stalk x) = 1 := by
      rw [← map_mul, Units.inv_mul, map_one]
    rw [← hw] at h1
    have h3 : φ y (w : X.presheaf.stalk x) * c y = ∑ k : Fin P.natDegree, φ y (d k) * fiberGerm q (hW' hx) F y ^ (k : ℕ) := h1
    rw [← h3, ← mul_assoc, h2, one_mul]
  have hrel' : ∀ c : Fin Q.natDegree → X.presheaf.stalk x, (∀ y, ∑ k, φ y (c k) * fiberGerm q (hW' hx) F y ^ (k : ℕ) = 0) → c = 0 := by
    rw [hQd]
    intro c hc
    refine hrel c (funext fun y ↦ ?_)
    rw [Finset.sum_apply]
    exact hc y
  refine ⟨fun y ↦ HenselianFiber.bijective φ (hres x) _ hQ hQF hh' hab' hgen' hrel' y, fun y z t hy hz ↦ ?_, fun t ht ↦
    HenselianFiber.exists_root φ _ hQ hQF hh' hab' hrel' ht⟩
  by_contra hne
  have h1 := HenselianFiber.isUnit_sub φ _ hgen' hne hy hz
  rw [sub_self] at h1
  exact not_isUnit_zero h1

end AlgebraicGeometry.LocallyRingedSpace
