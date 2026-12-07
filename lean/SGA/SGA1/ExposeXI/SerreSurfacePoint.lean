/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXI.FermatHypersurfaceSmooth

/-!
# Serre's surface: the point `a` (SGA 1, XI.3)

Let `k` be an algebraically closed field and `F` the Fermat surface `xⁿ + yⁿ + zⁿ + tⁿ = 0` in `ℙ³`,
with the action `(x, y, z, t) ↦ (x, ζ y, ζ² z, ζ³ t)` of `μ_n(k)` (`FermatHypersurface.act` with
four variables). SGA's rational function is `f = (x/y)ⁿ` on `V = F/μ_n`. Its zero and pole
curves are the images of `x = 0` and `y = 0`; on `F` these meet in the base locus `x = y = 0`.

* `mem_baseLocus_iff`: the base locus is the set of the `n` points `[0 : 0 : 1 : c]`, `cⁿ = -1`
  (`linePoint`).
* `exists_act_eq`: these points form one orbit of `μ_n(k)`.
* `exists_point`: so for a quotient `q : F ⟶ V`, the base locus is the fibre of `q` over one closed
  point `a` of `V`. This is the point `a` of SGA.

The point `linePoint hc` is the homogeneous prime `(x, y, t - c z)` (`lineIdeal`), the kernel of the
restriction `toLine hc` of functions to the line `x = y = 0, t = c z`.
-/

universe u

open CategoryTheory AlgebraicGeometry MvPolynomial
open ProjHypersurface (ideal)

noncomputable section

namespace SGA.SGA1.ExposeXI.SerreSurface

open FermatHypersurface ExposeV

/-- The coordinate `x`. -/
abbrev vx : Var.{u} 4 := ⟨0⟩
/-- The coordinate `y`. -/
abbrev vy : Var.{u} 4 := ⟨1⟩
/-- The coordinate `z`. -/
abbrev vz : Var.{u} 4 := ⟨2⟩
/-- The coordinate `t`. -/
abbrev vt : Var.{u} 4 := ⟨3⟩

lemma sum_var_four {M : Type*} [AddCommMonoid M] (g : Var.{u} 4 → M) :
    ∑ i, g i = g vx + g vy + g vz + g vt := by
  rw [← Equiv.sum_comp Equiv.ulift.{u}.symm, Fin.sum_univ_four]
  rfl

variable {k : Type u} [Field k] {n : ℕ}

variable (k n) in
/-- The base locus `x = y = 0` of the pencil `(x : y)` on the Fermat surface. -/
def baseLocus : Set (hypersurface k 4 n) :=
  {p | coord vx ∈ p.asHomogeneousIdeal ∧ coord vy ∈ p.asHomogeneousIdeal}

lemma isClosed_baseLocus : IsClosed (baseLocus k n) := by
  have h : baseLocus k n = ((Proj.basicOpen (Gr k 4 n) (coord vx) ⊔
      Proj.basicOpen (Gr k 4 n) (coord vy) : (hypersurface k 4 n).Opens) : Set _)ᶜ := by
    ext p
    simp only [baseLocus, Set.mem_ofPred_eq, Set.mem_compl_iff, TopologicalSpace.Opens.coe_sup,
      Set.mem_union, SetLike.mem_coe, Proj.mem_basicOpen, not_or, not_not]
  rw [h]
  exact (TopologicalSpace.Opens.isOpen _).isClosed_compl

lemma coord_vz_notMem [NeZero n] {p : hypersurface k 4 n} (hp : p ∈ baseLocus k n) :
    coord vz ∉ p.asHomogeneousIdeal := by
  intro hz
  have ht : coord vt ∈ p.asHomogeneousIdeal.toIdeal := by
    have h1 := sum_coord_pow k 4 n
    rw [sum_var_four] at h1
    have h2 : (coord vt : Coord k 4 n) ^ n = -(coord vx ^ n + coord vy ^ n + coord vz ^ n) := by
      linear_combination h1
    have h3 : (coord vt : Coord k 4 n) ^ n ∈ p.asHomogeneousIdeal.toIdeal := by
      rw [h2]
      have hn := Nat.pos_of_ne_zero (NeZero.ne n)
      exact neg_mem (add_mem (add_mem (Ideal.pow_mem_of_mem _ hp.1 _ hn)
        (Ideal.pow_mem_of_mem _ hp.2 _ hn)) (Ideal.pow_mem_of_mem _ hz _ hn))
    exact p.isPrime.mem_of_pow_mem n h3
  obtain ⟨⟨i⟩, hi⟩ := exists_mem_basicOpen p
  rw [Proj.mem_basicOpen] at hi
  fin_cases i
  exacts [hi hp.1, hi hp.2, hi hz, hi ht]

section Line

/-- The coordinates `(0, 0, X, c X)` of the line `x = y = 0, t = c z`, parametrized by `z = X`. -/
def lineCoords (c : k) : Var.{u} 4 → Polynomial k :=
  fun i ↦ ![0, 0, Polynomial.X, Polynomial.C c * Polynomial.X] i.down

lemma aeval_lineCoords_eqn {c : k} (hc : c ^ n = -1) (hn : n ≠ 0) :
    aeval (lineCoords c) (eqn k 4 n) = 0 := by
  have h : aeval (lineCoords c) (eqn k 4 n) = 0 ^ n + 0 ^ n + Polynomial.X ^ n +
      (Polynomial.C c * Polynomial.X) ^ n := by
    simp only [eqn, map_sum, map_pow, aeval_X]
    rw [sum_var_four]
    rfl
  rw [h, zero_pow hn, mul_pow, ← map_pow, hc, map_neg, map_one]
  ring

/-- Restriction of functions to the line `x = y = 0, t = c z`, parametrized by `z`. -/
def toLine {c : k} (hc : c ^ n = -1) [NeZero n] : Coord k 4 n →ₐ[k] Polynomial k :=
  Ideal.Quotient.liftₐ (ideal (eqn k 4 n) (eqn_isHomogeneous k 4 n)).toIdeal
    (aeval (lineCoords c)) fun a ha ↦ by
      rw [ProjHypersurface.toIdeal_ideal, Ideal.mem_span_singleton'] at ha
      obtain ⟨b, rfl⟩ := ha
      rw [map_mul, aeval_lineCoords_eqn hc (NeZero.ne n), mul_zero]

variable [NeZero n]

lemma toLine_mk {c : k} (hc : c ^ n = -1) (P : MvPolynomial (Var.{u} 4) k) :
    toLine hc (Ideal.Quotient.mk _ P) = aeval (lineCoords c) P :=
  rfl

lemma toLine_coord {c : k} (hc : c ^ n = -1) (i : Var.{u} 4) :
    toLine hc (coord i) = lineCoords c i := by
  rw [coord, toLine_mk, aeval_X]

/-- The ideal `(x, y, t - c z)` of the line. -/
def lineIdeal (c : k) : Ideal (Coord k 4 n) :=
  Ideal.span {coord vx, coord vy, coord vt - algebraMap k _ c * coord vz}

/-- Every function is congruent, modulo the line ideal, to its restriction to the line, read as a
polynomial in `z`. -/
lemma sub_mem_lineIdeal {c : k} (hc : c ^ n = -1) (h : Coord k 4 n) :
    h - Polynomial.aeval (coord vz) (toLine hc h) ∈ lineIdeal (n := n) c := by
  rw [← Ideal.Quotient.eq]
  have hmem (a : Coord k 4 n) (ha : a ∈ ({coord vx, coord vy,
      coord vt - algebraMap k _ c * coord vz} : Set (Coord k 4 n))) : a ∈ lineIdeal (n := n) c :=
    Ideal.subset_span ha
  have key : Ideal.Quotient.mkₐ k (lineIdeal (n := n) c) =
      (Ideal.Quotient.mkₐ k (lineIdeal c)).comp
        ((Polynomial.aeval (coord vz)).comp (toLine hc)) := by
    refine algHom_ext_coord fun ⟨i⟩ ↦ ?_
    rw [AlgHom.comp_apply, AlgHom.comp_apply, toLine_coord, Ideal.Quotient.mkₐ_eq_mk,
      Ideal.Quotient.eq]
    fin_cases i
    · change coord vx - Polynomial.aeval (coord vz) 0 ∈ _
      rw [map_zero, sub_zero]
      exact hmem _ (Set.mem_insert _ _)
    · change coord vy - Polynomial.aeval (coord vz) 0 ∈ _
      rw [map_zero, sub_zero]
      exact hmem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
    · change coord vz - Polynomial.aeval (coord vz) Polynomial.X ∈ _
      rw [Polynomial.aeval_X, sub_self]
      exact zero_mem _
    · change coord vt - Polynomial.aeval (coord vz) (Polynomial.C c * Polynomial.X) ∈ _
      rw [map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
      exact hmem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl))
  have h2 := DFunLike.congr_fun key h
  simpa only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk] using h2

lemma lineIdeal_eq_ker {c : k} (hc : c ^ n = -1) :
    lineIdeal (n := n) c = RingHom.ker (toLine hc) := by
  refine le_antisymm ?_ fun h hh ↦ ?_
  · rw [lineIdeal, Ideal.span_le]
    rintro _ (rfl | rfl | rfl)
    · exact (RingHom.mem_ker).2 (by rw [toLine_coord]; rfl)
    · exact (RingHom.mem_ker).2 (by rw [toLine_coord]; rfl)
    · refine (RingHom.mem_ker).2 ?_
      rw [map_sub, map_mul, AlgHom.commutes, toLine_coord, toLine_coord]
      change Polynomial.C c * Polynomial.X - Polynomial.C c * Polynomial.X = 0
      exact sub_self _
  · have h1 := sub_mem_lineIdeal hc h
    rwa [(RingHom.mem_ker).1 hh, map_zero, sub_zero] at h1

/-- A homogeneous function of degree `d` restricts to a multiple of `zᵈ` on the line. -/
lemma toLine_of_mem {c : k} (hc : c ^ n = -1) {d : ℕ} {h : Coord k 4 n} (hh : h ∈ Gr k 4 n d) :
    ∃ l : k, toLine hc h = algebraMap k _ l * Polynomial.X ^ d := by
  obtain ⟨P, hP, rfl⟩ := hh
  let y : Var.{u} 4 → k := fun i ↦ ![0, 0, 1, c] i.down
  refine ⟨aeval y P, ?_⟩
  have h1 : lineCoords c = fun i ↦ Polynomial.X * (algebraMap k (Polynomial k) ∘ y) i := by
    funext ⟨i⟩
    fin_cases i
    · change (0 : Polynomial k) = Polynomial.X * algebraMap k _ 0
      rw [map_zero, mul_zero]
    · change (0 : Polynomial k) = Polynomial.X * algebraMap k _ 0
      rw [map_zero, mul_zero]
    · change Polynomial.X = Polynomial.X * algebraMap k (Polynomial k) 1
      rw [map_one, mul_one]
    · change Polynomial.C c * Polynomial.X = Polynomial.X * algebraMap k _ c
      rw [Polynomial.algebraMap_eq, mul_comm]
  change toLine hc (Ideal.Quotient.mk _ P) = _
  rw [toLine_mk, h1, aeval_mul_of_isHomogeneous (IndexedProjectiveSpace.mem_grading.mp hP),
    aeval_algebraMap_apply, mul_comm]

end Line

section Points

variable [NeZero n]

omit [NeZero n] in
lemma lineIdeal_le {c : k} {p : hypersurface k 4 n} (hp : p ∈ baseLocus k n)
    (hpc : coord vt - algebraMap k _ c * coord vz ∈ p.asHomogeneousIdeal) :
    lineIdeal (n := n) c ≤ p.asHomogeneousIdeal.toIdeal := by
  rw [lineIdeal, Ideal.span_le]
  rintro _ (rfl | rfl | rfl)
  exacts [hp.1, hp.2, hpc]

/-- On a point of the base locus where `t = c z`, a homogeneous function vanishes if and only if it
lies in the line ideal. -/
lemma mem_iff_mem_lineIdeal {c : k} (hc : c ^ n = -1) {p : hypersurface k 4 n}
    (hp : p ∈ baseLocus k n)
    (hpc : coord vt - algebraMap k _ c * coord vz ∈ p.asHomogeneousIdeal) {d : ℕ}
    {h : Coord k 4 n} (hh : h ∈ Gr k 4 n d) :
    h ∈ p.asHomogeneousIdeal ↔ h ∈ lineIdeal (n := n) c := by
  have hle := lineIdeal_le hp hpc
  refine ⟨fun hmem ↦ ?_, fun hmem ↦ hle hmem⟩
  obtain ⟨l, hl⟩ := toLine_of_mem hc hh
  have h1 := sub_mem_lineIdeal hc h
  rw [hl, map_mul, AlgHom.commutes, map_pow, Polynomial.aeval_X] at h1
  by_cases hl0 : l = 0
  · rwa [hl0, map_zero, zero_mul, sub_zero] at h1
  · exfalso
    have h2 : algebraMap k _ l * coord vz ^ d ∈ p.asHomogeneousIdeal.toIdeal := by
      have h3 := p.asHomogeneousIdeal.toIdeal.sub_mem hmem (hle h1)
      rwa [sub_sub_cancel] at h3
    have h3 := p.asHomogeneousIdeal.toIdeal.mul_mem_left (algebraMap k _ l⁻¹) h2
    rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hl0, map_one, one_mul] at h3
    exact coord_vz_notMem hp (p.isPrime.mem_of_pow_mem d h3)

/-- Two points of the base locus where `t = c z` are equal. -/
lemma eq_of_mem_baseLocus {c : k} (hc : c ^ n = -1) {p p' : hypersurface k 4 n}
    (hp : p ∈ baseLocus k n) (hp' : p' ∈ baseLocus k n)
    (hpc : coord vt - algebraMap k _ c * coord vz ∈ p.asHomogeneousIdeal)
    (hpc' : coord vt - algebraMap k _ c * coord vz ∈ p'.asHomogeneousIdeal) : p = p' := by
  refine ProjectiveSpectrum.ext (HomogeneousIdeal.ext' fun d h hh ↦ ?_)
  rw [mem_iff_mem_lineIdeal hc hp hpc hh, mem_iff_mem_lineIdeal hc hp' hpc' hh]

lemma coord_vz_notMem_lineIdeal {c : k} (hc : c ^ n = -1) :
    coord vz ∉ lineIdeal (n := n) c := by
  rw [lineIdeal_eq_ker hc, RingHom.mem_ker, toLine_coord]
  exact Polynomial.X_ne_zero

omit [NeZero n] in
lemma coord_sub_mem_grading (c : k) :
    coord vt - algebraMap k _ c * coord vz ∈ Gr k 4 n 1 := by
  rw [← Algebra.smul_def]
  exact sub_mem (coord_mem vt) (Submodule.smul_mem _ _ (coord_mem vz))

/-- The point `[0 : 0 : 1 : c]` of the Fermat surface, for `cⁿ = -1`: the homogeneous prime
`(x, y, t - c z)`. -/
def linePoint {c : k} (hc : c ^ n = -1) : hypersurface k 4 n :=
  (⟨⟨lineIdeal c, Ideal.homogeneous_span _ _ (by
      rintro _ (rfl | rfl | rfl)
      exacts [⟨1, coord_mem vx⟩, ⟨1, coord_mem vy⟩, ⟨1, coord_sub_mem_grading c⟩])⟩,
    by
      change (lineIdeal (n := n) c).IsPrime
      rw [lineIdeal_eq_ker hc]
      exact RingHom.ker_isPrime _,
    fun h ↦ coord_vz_notMem_lineIdeal hc (h (by
      rw [HomogeneousIdeal.mem_irrelevant_iff, GradedRing.proj_apply,
        DirectSum.decompose_of_mem_ne _ (coord_mem vz) one_ne_zero]))⟩ :
    ProjectiveSpectrum (Gr k 4 n))

lemma linePoint_mem_baseLocus {c : k} (hc : c ^ n = -1) : linePoint hc ∈ baseLocus k n :=
  ⟨Ideal.subset_span (Set.mem_insert _ _),
    Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert _ _))⟩

lemma sub_mem_linePoint {c : k} (hc : c ^ n = -1) :
    coord vt - algebraMap k _ c * coord vz ∈ (linePoint hc).asHomogeneousIdeal :=
  Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl))

omit [NeZero n] in
/-- A prime ideal is the kernel of a map to a field. -/
lemma exists_ringHom_field_ker {A : Type u} [CommRing A] {I : Ideal A} (hI : I.IsPrime) :
    ∃ (K : Type u) (_ : Field K) (π : A →+* K), ∀ a, π a = 0 ↔ a ∈ I := by
  have := hI
  exact ⟨FractionRing (A ⧸ I), inferInstance, (algebraMap (A ⧸ I) _).comp (Ideal.Quotient.mk I),
    fun a ↦ by
      rw [RingHom.comp_apply, IsFractionRing.to_map_eq_zero_iff, Ideal.Quotient.eq_zero_iff_mem]⟩

/-- On a point of the base locus, `t = c z` for an `n`-th root `c` of `-1`. -/
lemma exists_root [IsAlgClosed k] {p : hypersurface k 4 n} (hp : p ∈ baseLocus k n) :
    ∃ c : k, c ^ n = -1 ∧ coord vt - algebraMap k _ c * coord vz ∈ p.asHomogeneousIdeal := by
  have hz := coord_vz_notMem hp
  have hsum : (coord vt : Coord k 4 n) ^ n + coord vz ^ n ∈ p.asHomogeneousIdeal.toIdeal := by
    have h1 := sum_coord_pow k 4 n
    rw [sum_var_four] at h1
    have h2 : (coord vt : Coord k 4 n) ^ n + coord vz ^ n = -(coord vx ^ n + coord vy ^ n) := by
      linear_combination h1
    rw [h2]
    have hn := Nat.pos_of_ne_zero (NeZero.ne n)
    exact neg_mem (add_mem (Ideal.pow_mem_of_mem _ hp.1 _ hn) (Ideal.pow_mem_of_mem _ hp.2 _ hn))
  obtain ⟨K, _, π, hπ⟩ := exists_ringHom_field_ker p.isPrime
  have hz0 : π (coord vz) ≠ 0 := fun h ↦ hz ((hπ _).1 h)
  let ι : k →+* K := π.comp (algebraMap k _)
  let w : K := π (coord vt) / π (coord vz)
  have hw : w ^ n + 1 = 0 := by
    have h1 : π (coord vt ^ n + coord vz ^ n) = 0 := (hπ _).2 hsum
    rw [map_add, map_pow, map_pow] at h1
    have h2 : w ^ n + 1 = (π (coord vt) ^ n + π (coord vz) ^ n) / π (coord vz) ^ n := by
      rw [div_pow, add_div, div_self (pow_ne_zero _ hz0)]
    rw [h2, h1, zero_div]
  let P : Polynomial k := Polynomial.X ^ n + Polynomial.C 1
  have hmon : P.Monic := Polynomial.monic_X_pow_add_C 1 (NeZero.ne n)
  have hprod := (IsAlgClosed.splits P).eq_prod_roots_of_monic hmon
  have h3 := congrArg (Polynomial.eval₂ ι w) hprod
  rw [Polynomial.eval₂_multiset_prod, Multiset.map_map] at h3
  have h4 : Polynomial.eval₂ ι w P = 0 := by
    simp only [P, Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_one, map_one]
    exact hw
  rw [h4] at h3
  obtain ⟨c, hcP, hcw⟩ := Multiset.mem_map.1 (Multiset.prod_eq_zero_iff.1 h3.symm)
  simp only [Function.comp_apply, Polynomial.eval₂_sub, Polynomial.eval₂_X,
    Polynomial.eval₂_C] at hcw
  have hc : c ^ n = -1 := by
    have h5 := (Polynomial.mem_roots hmon.ne_zero).1 hcP
    simp only [P, Polynomial.IsRoot.def, Polynomial.eval_add, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C] at h5
    linear_combination h5
  refine ⟨c, hc, (hπ _).1 ?_⟩
  have h6 : π (coord vt) = ι c * π (coord vz) := by
    rw [← sub_eq_zero.1 hcw, div_mul_cancel₀ _ hz0]
  rw [map_sub, map_mul, h6]
  exact sub_self _

/-- XI.3: the base locus `x = y = 0` of the Fermat surface is the set of the points
`[0 : 0 : 1 : c]` with `cⁿ = -1`. -/
theorem mem_baseLocus_iff [IsAlgClosed k] (p : hypersurface k 4 n) :
    p ∈ baseLocus k n ↔ ∃ (c : k) (hc : c ^ n = -1), p = linePoint hc := by
  refine ⟨fun hp ↦ ?_, ?_⟩
  · obtain ⟨c, hc, hpc⟩ := exists_root hp
    exact ⟨c, hc, eq_of_mem_baseLocus hc hp (linePoint_mem_baseLocus hc) hpc (sub_mem_linePoint hc)⟩
  · rintro ⟨c, hc, rfl⟩
    exact linePoint_mem_baseLocus hc

lemma act_mem_baseLocus (ζ : _root_.rootsOfUnity n k) {p : hypersurface k 4 n}
    (hp : p ∈ baseLocus k n) : act k 4 n ζ p ∈ baseLocus k n := by
  constructor
  · change scaleCoord (root_pow ζ) (coord vx) ∈ p.asHomogeneousIdeal
    rw [scaleCoord_coord]
    exact p.asHomogeneousIdeal.toIdeal.mul_mem_left _ hp.1
  · change scaleCoord (root_pow ζ) (coord vy) ∈ p.asHomogeneousIdeal
    rw [scaleCoord_coord]
    exact p.asHomogeneousIdeal.toIdeal.mul_mem_left _ hp.2

lemma act_sub_mem (ζ : _root_.rootsOfUnity n k) {c : k} {p : hypersurface k 4 n}
    (hpc : coord vt - algebraMap k _ c * coord vz ∈ p.asHomogeneousIdeal) :
    coord vt - algebraMap k _ (((ζ : kˣ) : k) * c) * coord vz ∈
      (act k 4 n ζ p).asHomogeneousIdeal := by
  change scaleCoord (root_pow ζ) (coord vt - algebraMap k _ (((ζ : kˣ) : k) * c) * coord vz) ∈
    p.asHomogeneousIdeal
  have h : scaleCoord (root_pow ζ) (coord vt - algebraMap k _ (((ζ : kˣ) : k) * c) * coord vz) =
      algebraMap k _ (((ζ : kˣ) : k) ^ 3) * (coord vt - algebraMap k _ c * coord vz) := by
    rw [map_sub, map_mul, AlgHom.commutes, scaleCoord_coord, scaleCoord_coord]
    change algebraMap k _ (((ζ : kˣ) : k) ^ 3) * coord vt -
      algebraMap k _ (((ζ : kˣ) : k) * c) * (algebraMap k _ (((ζ : kˣ) : k) ^ 2) * coord vz) = _
    simp only [map_mul, map_pow]
    ring
  rw [h]
  exact p.asHomogeneousIdeal.toIdeal.mul_mem_left _ hpc

/-- XI.3: the points of the base locus form one orbit of `μ_n(k)`. -/
theorem exists_act_eq [IsAlgClosed k] {p p' : hypersurface k 4 n} (hp : p ∈ baseLocus k n)
    (hp' : p' ∈ baseLocus k n) : ∃ ζ : _root_.rootsOfUnity n k, act k 4 n ζ p = p' := by
  obtain ⟨c, hc, hpc⟩ := exists_root hp
  obtain ⟨c', hc', hpc'⟩ := exists_root hp'
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [zero_pow (NeZero.ne n)] at hc
    exact zero_ne_one (neg_eq_zero.1 hc.symm).symm
  have hζ : (c' / c) ^ n = 1 := by
    rw [div_pow, hc, hc', div_self (neg_ne_zero.2 one_ne_zero)]
  refine ⟨rootsOfUnity.mkOfPowEq (c' / c) hζ,
    eq_of_mem_baseLocus hc' (act_mem_baseLocus _ hp) hp' ?_ hpc'⟩
  have h := act_sub_mem (rootsOfUnity.mkOfPowEq (c' / c) hζ) hpc
  rwa [rootsOfUnity.coe_mkOfPowEq, div_mul_cancel₀ _ hc0] at h

/-- **XI.3, the point `a`.** Let `k` be algebraically closed and `q : F ⟶ V` a quotient of the
Fermat surface `xⁿ + yⁿ + zⁿ + tⁿ = 0` by the action of `μ_n(k)` (as in V.1.3: `q` finite and
`𝒪_V = (q_* 𝒪_F)^G`). Then there is a closed point `a` of `V` whose fibre is the base locus
`x = y = 0` of `F`. SGA says that the zero and pole curves of `f = (x/y)ⁿ` on `V` meet in one
point `a`; this is the statement on `F`. Transversality is `exists_parameters`. -/
theorem exists_point [IsAlgClosed k] {V : Scheme.{u}} {q : hypersurface k 4 n ⟶ V}
    (hTq : ∀ ζ, act k 4 n ζ ≫ q = q) [IsFinite q]
    (hsec : ∀ U, SectionsAreInvariant (act k 4 n) q hTq U) :
    ∃ a : V, IsClosed ({a} : Set V) ∧ ∀ p, p ∈ baseLocus k n ↔ q p = a := by
  have hT := isRightAction_act (k := k) (M := 4) (n := n)
  have horb := (surjective_and_orbit_of_sectionsAreInvariant hT (hTp := hTq)
    (fun U _ ↦ hsec U)).2
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : k) (Nat.pos_of_ne_zero (NeZero.ne n))
  let p₀ := linePoint hc
  have hp₀ := linePoint_mem_baseLocus hc
  have hq (p : hypersurface k 4 n) : p ∈ baseLocus k n ↔ q p = q p₀ := by
    refine ⟨fun hp ↦ ?_, fun hp ↦ ?_⟩
    · obtain ⟨ζ, hζ⟩ := exists_act_eq hp₀ hp
      rw [← hζ, ← Scheme.Hom.comp_apply, hTq]
    · obtain ⟨ζ, hζ⟩ := horb p₀ p hp.symm
      rw [← hζ]
      exact act_mem_baseLocus ζ hp₀
  refine ⟨q p₀, ?_, hq⟩
  have h1 : q '' baseLocus k n = {q p₀} := by
    ext y
    refine ⟨fun ⟨p, hp, hpy⟩ ↦ hpy ▸ (hq p).1 hp, fun hy ↦ ⟨p₀, hp₀, hy.symm⟩⟩
  rw [← h1]
  exact q.isClosedMap _ isClosed_baseLocus

end Points

end SGA.SGA1.ExposeXI.SerreSurface
