/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Projection
import SGA.Foundations.LinearGroup.PolynomialMaps

/-!
# Closed orbits of a linear group in a projective space

Let `k` be an algebraically closed field, and `Γ` a subgroup of `GL n k` that is a closed set of matrices.

* `Subgroup.IsZariskiClosed`: the set of matrices of the group is closed.
* `Subgroup.IsZariskiClosed.of_mapsTo`: the elements that send given vectors into a subspace form a closed subgroup.
* `Subgroup.IsStableCone`: a set of vectors is stable under `Γ`, under scalars that are not zero, and under translations by the elements of a subspace
  `U`. These sets correspond to the sets of points of the projective space of `k ^ n / U` that are stable under `Γ`.
* `Subgroup.exists_closed_orbit`: there is a closed orbit in the projective space of `k ^ n / U`.
-/

open MvPolynomial Matrix

variable {k : Type*} [Field k] {n : Type} [Fintype n] [DecidableEq n]

/-- A subgroup of `GL n k` is closed if the set of its matrices is closed in the space of all matrices. -/
def Subgroup.IsZariskiClosed (Γ : Subgroup (GL n k)) : Prop :=
  MvPolynomial.IsZariskiClosed {x : n × n → k | ∃ g ∈ Γ, ∀ i j, (g : Matrix n n k) i j = x (i, j)}

/-- The coordinates of a matrix. -/
def Matrix.coords (a : Matrix n n k) (p : n × n) : k := a p.1 p.2

lemma Subgroup.mem_matrixSet_iff {Γ : Subgroup (GL n k)} (g : GL n k) :
    (g : Matrix n n k).coords ∈ {x : n × n → k | ∃ g ∈ Γ, ∀ i j, (g : Matrix n n k) i j = x (i, j)} ↔ g ∈ Γ := by
  constructor
  · rintro ⟨h, hh, hgh⟩
    have h1 : h = g := Units.ext (Matrix.ext hgh)
    rwa [← h1]
  · exact fun hg ↦ ⟨g, hg, fun i j ↦ rfl⟩

/-- The intersection of a closed subgroup with the zeros of some polynomials. -/
lemma Subgroup.IsZariskiClosed.of_forall {Γ Γ' : Subgroup (GL n k)} (hΓ : Γ.IsZariskiClosed) {ι : Type*} (f : ι → MvPolynomial (n × n) k)
    (h : ∀ g, g ∈ Γ' ↔ g ∈ Γ ∧ ∀ i, eval (g : Matrix n n k).coords (f i) = 0) : Γ'.IsZariskiClosed := by
  refine Eq.subst (motive := MvPolynomial.IsZariskiClosed) (Set.ext fun x ↦ Iff.symm ?_)
    (MvPolynomial.IsZariskiClosed.inter hΓ (isZariskiClosed_setOf_forall f))
  constructor
  · rintro ⟨g, hg, hgx⟩
    have hx : (g : Matrix n n k).coords = x := funext fun p ↦ hgx p.1 p.2
    subst hx
    exact ⟨⟨g, ((h g).mp hg).1, hgx⟩, ((h g).mp hg).2⟩
  · rintro ⟨⟨g, hg, hgx⟩, hx⟩
    have hx' : (g : Matrix n n k).coords = x := funext fun p ↦ hgx p.1 p.2
    subst hx'
    exact ⟨g, (h g).mpr ⟨hg, hx⟩, hgx⟩

/-- The polynomials that define the conditions `l (g x) = 0`. -/
noncomputable def linearCondition (l : (n → k) →ₗ[k] k) (x : n → k) : MvPolynomial (n × n) k :=
  ∑ i, ∑ j, C (l (Pi.single i 1) * x j) * X (i, j)

lemma eval_linearCondition (l : (n → k) →ₗ[k] k) (x : n → k) (g : Matrix n n k) : eval g.coords (linearCondition l x) = l (g *ᵥ x) := by
  have h1 : g *ᵥ x = ∑ i, (∑ j, g i j * x j) • (Pi.single i 1 : n → k) := by
    refine (pi_eq_sum_univ' (g *ᵥ x)).trans (Finset.sum_congr rfl fun i _ ↦ ?_)
    rfl
  rw [h1, map_sum, linearCondition, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, map_sum, smul_eq_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_mul, eval_C, eval_X]
  change _ * g i j = _
  ring

/-- The elements of a closed subgroup which send the vectors of a set into a subspace `U` form a closed subgroup, if they form a subgroup. -/
lemma Subgroup.IsZariskiClosed.of_mapsTo {Γ Γ' : Subgroup (GL n k)} (hΓ : Γ.IsZariskiClosed) (U : Submodule k (n → k)) (A : Set (n → k))
    (h : ∀ g, g ∈ Γ' ↔ g ∈ Γ ∧ ∀ x ∈ A, (g : Matrix n n k) *ᵥ x ∈ U) : Γ'.IsZariskiClosed := by
  refine hΓ.of_forall (fun p : U.dualAnnihilator × A ↦ linearCondition p.1.1 p.2.1) fun g ↦ ?_
  rw [h]
  refine and_congr_right fun _ ↦ ?_
  simp only [eval_linearCondition]
  constructor
  · rintro hg ⟨⟨l, hl⟩, x, hx⟩
    exact (Submodule.mem_dualAnnihilator l).mp hl _ (hg x hx)
  · intro hg x hx
    rw [← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff]
    exact fun l hl ↦ hg ⟨⟨l, hl⟩, x, hx⟩

namespace Subgroup

/-- A set of vectors which is stable under `Γ`, under nonzero scalars, and under translations by the elements of `U`. -/
structure IsStableCone (Γ : Subgroup (GL n k)) (U : Submodule k (n → k)) (Z : Set (n → k)) : Prop where
  smul_mem (c : k) (hc : c ≠ 0) (x : n → k) : x ∈ Z → c • x ∈ Z
  mulVec_mem (g : GL n k) (hg : g ∈ Γ) (x : n → k) : x ∈ Z → (g : Matrix n n k) *ᵥ x ∈ Z
  add_mem (u : n → k) (hu : u ∈ U) (x : n → k) : x ∈ Z → x + u ∈ Z

/-- The orbit of a vector under `Γ`, the nonzero scalars, and the translations by the elements of `U`. -/
def coneOrbit (Γ : Subgroup (GL n k)) (U : Submodule k (n → k)) (x : n → k) : Set (n → k) :=
  {y | ∃ c : k, c ≠ 0 ∧ ∃ g ∈ Γ, ∃ u ∈ U, y = c • ((g : Matrix n n k) *ᵥ x) + u}

variable {Γ : Subgroup (GL n k)} {U : Submodule k (n → k)}

lemma self_mem_coneOrbit (x : n → k) : x ∈ coneOrbit Γ U x :=
  ⟨1, one_ne_zero, 1, one_mem _, 0, zero_mem _, by simp⟩

lemma isStableCone_coneOrbit (hU : ∀ g ∈ Γ, ∀ u ∈ U, (g : Matrix n n k) *ᵥ u ∈ U) (x : n → k) : IsStableCone Γ U (coneOrbit Γ U x) where
  smul_mem c hc := by
    rintro _ ⟨c', hc', g, hg, u, hu, rfl⟩
    exact ⟨c * c', mul_ne_zero hc hc', g, hg, c • u, U.smul_mem c hu, by rw [smul_add, smul_smul]⟩
  mulVec_mem h hh := by
    rintro _ ⟨c', hc', g, hg, u, hu, rfl⟩
    refine ⟨c', hc', h * g, mul_mem hh hg, _, hU h hh u hu, ?_⟩
    rw [mulVec_add, mulVec_smul, mulVec_mulVec]
    rfl
  add_mem v hv := by
    rintro _ ⟨c', hc', g, hg, u, hu, rfl⟩
    exact ⟨c', hc', g, hg, u + v, add_mem hu hv, by rw [add_assoc]⟩

lemma IsStableCone.coneOrbit_subset {Z : Set (n → k)} (h : IsStableCone Γ U Z) {x : n → k} (hx : x ∈ Z) : coneOrbit Γ U x ⊆ Z := by
  rintro _ ⟨c, hc, g, hg, u, hu, rfl⟩
  exact h.add_mem u hu _ (h.smul_mem c hc _ (h.mulVec_mem g hg x hx))

omit [DecidableEq n] in
/-- The affine map `x ↦ a x + u` is a polynomial map. -/
lemma exists_evalMap_affine (a : Matrix n n k) (u : n → k) : ∃ P : n → MvPolynomial n k, ∀ x, evalMap P x = a *ᵥ x + u := by
  refine ⟨fun i ↦ (∑ j, C (a i j) * X j) + C (u i), fun x ↦ funext fun i ↦ ?_⟩
  simp [evalMap, mulVec, dotProduct]

/-- The closure of a stable set is stable. -/
lemma IsStableCone.closure {Z : Set (n → k)} (h : IsStableCone Γ U Z) : IsStableCone Γ U (zeroLocus k (vanishingIdeal k Z)) := by
  have key (a : Matrix n n k) (u : n → k) (ha : ∀ x ∈ Z, a *ᵥ x + u ∈ Z) (x : n → k) (hx : x ∈ zeroLocus k (vanishingIdeal k Z)) :
      a *ᵥ x + u ∈ zeroLocus k (vanishingIdeal k Z) := by
    obtain ⟨P, hP⟩ := exists_evalMap_affine a u
    have h1 := (isZariskiClosed_zeroLocus (vanishingIdeal k Z)).preimage P
    have h2 : evalMap P x ∈ zeroLocus k (vanishingIdeal k Z) := h1.zeroLocus_subset (Z := Z) (fun y hy ↦ by
      rw [Set.mem_preimage, hP]
      exact zeroLocus_vanishingIdeal_le Z (ha y hy)) hx
    rwa [hP] at h2
  constructor
  · intro c hc x hx
    have h1 := key (c • 1) 0 (fun x hx ↦ by simpa [smul_mulVec] using h.smul_mem c hc x hx) x hx
    simpa [smul_mulVec] using h1
  · intro g hg x hx
    simpa using key g 0 (fun x hx ↦ by simpa using h.mulVec_mem g hg x hx) x hx
  · intro u hu x hx
    simpa using key 1 u (fun x hx ↦ by simpa using h.add_mem u hu x hx) x hx

/-- The polynomial map that parametrizes an orbit. The variables are: a vector, whose projection is the translation; a scalar and its inverse; a matrix. -/
noncomputable def orbitPolynomial (p : Matrix n n k) (x : n → k) (i : n) : MvPolynomial (n ⊕ Bool ⊕ n × n) k :=
  (∑ j, X (Sum.inr (Sum.inl true)) * X (Sum.inr (Sum.inr (i, j))) * C (x j)) + ∑ j, C (p i j) * X (Sum.inl j)

omit [DecidableEq n] in
lemma evalMap_orbitPolynomial (p : Matrix n n k) (x v : n → k) (c : Bool → k) (g : Matrix n n k) :
    evalMap (orbitPolynomial p x) (Sum.elim v (Sum.elim c g.coords)) = c true • (g *ᵥ x) + p *ᵥ v := by
  funext i
  simp only [evalMap, orbitPolynomial, map_add, map_sum, map_mul, eval_X, eval_C, Sum.elim_inl, Sum.elim_inr, Matrix.coords, Pi.add_apply, Pi.smul_apply,
    mulVec, dotProduct, smul_eq_mul, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- The parameters of an orbit. -/
def orbitParameters (Γ : Subgroup (GL n k)) : Set (n ⊕ Bool ⊕ n × n → k) :=
  {y | ∃ (v : n → k) (c : Bool → k) (g : GL n k), g ∈ Γ ∧ c true * c false = 1 ∧ y = Sum.elim v (Sum.elim c (g : Matrix n n k).coords)}

lemma isZariskiClosed_orbitParameters (hΓ : Γ.IsZariskiClosed) : MvPolynomial.IsZariskiClosed (orbitParameters Γ) := by
  have h1 := MvPolynomial.IsZariskiClosed.preimage hΓ (fun p ↦ (X (Sum.inr (Sum.inr p)) : MvPolynomial (n ⊕ Bool ⊕ n × n) k))
  have h2 := isZariskiClosed_setOf_forall fun _ : Unit ↦
    (X (Sum.inr (Sum.inl true)) * X (Sum.inr (Sum.inl false)) - 1 : MvPolynomial (n ⊕ Bool ⊕ n × n) k)
  refine Eq.subst (motive := MvPolynomial.IsZariskiClosed) (Set.ext fun y ↦ ?_) (h1.inter h2)
  constructor
  · rintro ⟨⟨g, hg, hgy⟩, hy⟩
    refine ⟨fun i ↦ y (Sum.inl i), fun b ↦ y (Sum.inr (Sum.inl b)), g, hg, ?_, ?_⟩
    · have h3 := hy ()
      rw [map_sub, map_mul, eval_X, eval_X, map_one, sub_eq_zero] at h3
      exact h3
    · funext s
      rcases s with i | b | ⟨i, j⟩
      · rfl
      · rfl
      · refine Eq.symm ((hgy i j).trans ?_)
        exact eval_X _
  · rintro ⟨v, c, g, hg, hc, rfl⟩
    refine ⟨⟨g, hg, fun i j ↦ ?_⟩, fun _ ↦ ?_⟩
    · change _ = eval _ (X (Sum.inr (Sum.inr (i, j))))
      rw [eval_X]
      rfl
    · rw [map_sub, map_mul, eval_X, eval_X, map_one, sub_eq_zero]
      exact hc

lemma coneOrbit_eq {p : Matrix n n k} (hp : ∀ v, p *ᵥ v ∈ U) (hp' : ∀ u ∈ U, p *ᵥ u = u) (x : n → k) :
    coneOrbit Γ U x = evalMap (orbitPolynomial p x) '' orbitParameters Γ := by
  ext z
  constructor
  · rintro ⟨c, hc, g, hg, u, hu, rfl⟩
    refine ⟨_, ⟨u, fun b ↦ if b then c else c⁻¹, g, hg, mul_inv_cancel₀ hc, rfl⟩, ?_⟩
    rw [evalMap_orbitPolynomial, hp' u hu]
    rfl
  · rintro ⟨_, ⟨v, c, g, hg, hc, rfl⟩, rfl⟩
    rw [evalMap_orbitPolynomial]
    exact ⟨c true, left_ne_zero_of_mul_eq_one hc, g, hg, _, hp v, rfl⟩

/-- Two orbits with the same closure meet, for a closed group over an algebraically closed field. -/
lemma exists_mem_coneOrbit [IsAlgClosed k] (hΓ : Γ.IsZariskiClosed) {x y : n → k}
    (h : vanishingIdeal k (coneOrbit Γ U x) = vanishingIdeal k (coneOrbit Γ U y)) : ∃ z, z ∈ coneOrbit Γ U x ∧ z ∈ coneOrbit Γ U y := by
  obtain ⟨q, hq⟩ := U.exists_isCompl
  let f : (n → k) →ₗ[k] (n → k) := U.subtype ∘ₗ U.projectionOnto q hq
  have hf (v : n → k) : LinearMap.toMatrix' f *ᵥ v = f v := LinearMap.toMatrix'_mulVec f v
  have hp (v : n → k) : LinearMap.toMatrix' f *ᵥ v ∈ U := by
    rw [hf]
    exact (U.projectionOnto q hq v).2
  have hp' (u : n → k) (hu : u ∈ U) : LinearMap.toMatrix' f *ᵥ u = u := by
    rw [hf]
    exact congrArg Subtype.val (Submodule.projectionOnto_apply_left hq ⟨u, hu⟩)
  rw [coneOrbit_eq hp hp', coneOrbit_eq hp hp'] at h ⊢
  have hne : (orbitParameters Γ).Nonempty := ⟨_, 0, 1, 1, one_mem _, mul_one 1, rfl⟩
  have h1 (x : n → k) (P : MvPolynomial n k) : (∀ z ∈ orbitParameters Γ, eval (evalMap (orbitPolynomial (LinearMap.toMatrix' f) x) z) P = 0) ↔
      P ∈ vanishingIdeal k (evalMap (orbitPolynomial (LinearMap.toMatrix' f) x) '' orbitParameters Γ) := by
    rw [mem_vanishingIdeal_iff_eval, Set.forall_mem_image]
  obtain ⟨z, hz, z', hz', hzz'⟩ := exists_evalMap_eq_evalMap (isZariskiClosed_orbitParameters hΓ) (isZariskiClosed_orbitParameters hΓ) hne
    (orbitPolynomial (LinearMap.toMatrix' f) x) (orbitPolynomial (LinearMap.toMatrix' f) y) fun P ↦ by rw [h1, h1, h]
  exact ⟨_, ⟨z, hz, rfl⟩, z', hz', hzz'.symm⟩

/-- There is a closed orbit in the projective space of `k ^ n / U`: a closed stable set `Z` which is not contained in `U`, such that `Z ∖ U` is one orbit of
`Γ`, up to scalars and translations by the elements of `U`. -/
theorem exists_closed_orbit [IsAlgClosed k] (hΓ : Γ.IsZariskiClosed) (hU : ∀ g ∈ Γ, ∀ u ∈ U, (g : Matrix n n k) *ᵥ u ∈ U) (hU' : U ≠ ⊤) :
    ∃ Z : Set (n → k), MvPolynomial.IsZariskiClosed Z ∧ IsStableCone Γ U Z ∧ (∃ x ∈ Z, x ∉ U) ∧
      ∀ x ∈ Z, x ∉ U → ∀ y ∈ Z, y ∉ U → y ∈ coneOrbit Γ U x := by
  let F : Set (Ideal (MvPolynomial n k)) :=
    {I | ∃ Z : Set (n → k), MvPolynomial.IsZariskiClosed Z ∧ IsStableCone Γ U Z ∧ (∃ x ∈ Z, x ∉ U) ∧ I = vanishingIdeal k Z}
  have hne : F.Nonempty := by
    obtain ⟨x, -, hx⟩ := SetLike.exists_of_lt (lt_top_iff_ne_top.mpr hU')
    exact ⟨_, Set.univ, isZariskiClosed_univ, ⟨fun _ _ _ _ ↦ trivial, fun _ _ _ _ ↦ trivial, fun _ _ _ _ ↦ trivial⟩, ⟨x, trivial, hx⟩, rfl⟩
  obtain ⟨I, ⟨Z, hZ, hZs, hZU, rfl⟩, hmax⟩ := set_has_maximal_iff_noetherian.mpr (inferInstance : IsNoetherianRing (MvPolynomial n k)) F hne
  refine ⟨Z, hZ, hZs, hZU, fun x hx hxU y hy hyU ↦ ?_⟩
  -- the closure of an orbit is `Z`
  have key (x : n → k) (hx : x ∈ Z) (hxU : x ∉ U) : vanishingIdeal k (coneOrbit Γ U x) = vanishingIdeal k Z := by
    have h1 : vanishingIdeal k Z ≤ vanishingIdeal k (coneOrbit Γ U x) := vanishingIdeal_anti_mono (hZs.coneOrbit_subset hx)
    have h2 := zeroLocus_vanishingIdeal_le (k := k) (K := k) (coneOrbit Γ U x)
    have h3 : vanishingIdeal k (zeroLocus k (vanishingIdeal k (coneOrbit Γ U x))) = vanishingIdeal k (coneOrbit Γ U x) :=
      zeroLocus_vanishingIdeal_galoisConnection.u_l_u_eq_u (coneOrbit Γ U x)
    have h4 := hmax (vanishingIdeal k (coneOrbit Γ U x)) ⟨_, isZariskiClosed_zeroLocus _, (isStableCone_coneOrbit hU x).closure,
      ⟨x, h2 (self_mem_coneOrbit x), hxU⟩, h3.symm⟩
    exact (eq_of_le_of_not_lt h1 h4).symm
  obtain ⟨z, ⟨c, hc, g, hg, u, hu, hz⟩, c', hc', g', hg', u', hu', hz'⟩ := exists_mem_coneOrbit hΓ ((key x hx hxU).trans (key y hy hyU).symm)
  refine ⟨c'⁻¹ * c, mul_ne_zero (inv_ne_zero hc') hc, g'⁻¹ * g, mul_mem (inv_mem hg') hg, c'⁻¹ • ((g'⁻¹ : GL n k) : Matrix n n k) *ᵥ (u - u'),
    U.smul_mem _ (hU _ (inv_mem hg') _ (sub_mem hu hu')), ?_⟩
  have h1 : c' • ((g' : Matrix n n k) *ᵥ y) = c • ((g : Matrix n n k) *ᵥ x) + (u - u') := by
    rw [← add_sub_assoc, ← hz, hz', add_sub_cancel_right]
  have h2 := congrArg (fun w ↦ c'⁻¹ • (((g'⁻¹ : GL n k) : Matrix n n k) *ᵥ w)) h1
  rw [mulVec_smul, smul_smul, inv_mul_cancel₀ hc', one_smul, mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mulVec] at h2
  rw [h2, mulVec_add, mulVec_smul, smul_add, smul_smul, mulVec_mulVec, ← Units.val_mul]

end Subgroup
