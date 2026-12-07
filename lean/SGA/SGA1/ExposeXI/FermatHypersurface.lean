/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.CommAlg.FermatPolynomial
import SGA.Foundations.Cohomology.RelativeSerre
import SGA.Foundations.Projective.HypersurfaceCone
import SGA.Foundations.Projective.RelativeProj
import SGA.SGA1.ExposeV.QuotientGluing
import SGA.SGA1.ExposeXI.ZariskiExampleLine

/-!
# The free action on the Fermat hypersurface (SGA 1, XI.3)

Let `k` be a field and `n` a prime number. SGA 1, XI.3 (after Serre) uses the surface
`x₀ⁿ + x₁ⁿ + x₂ⁿ + x₃ⁿ = 0` in `ℙ³`, `n ≥ 5`, on which `ℤ/n` acts by multiplying the coordinates
with four distinct characters. We take `M ≤ n` homogeneous coordinates `x₀, …, x_{M-1}`, and the
group `μ_n(k)`, where `ζ` acts by `xᵢ ↦ ζⁱ xᵢ`.

* `isIntegral_hypersurface`: the hypersurface is integral, if `k` is algebraically closed, `M ≥ 3`
  and `n` is not zero in `k`.
* `isRightAction_act`, `isAdmissible_act`: the action and its quotient.
* `act_free`: the action has no fixed points, if `n` is prime and `M ≤ n`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry MvPolynomial IndexedProjectiveSpace
open ProjHypersurface (ideal coordRing toSpec)

noncomputable section

namespace SGA.SGA1.ExposeXI.FermatHypersurface

open ExposeV

/-- The variables. -/
abbrev Var (M : ℕ) : Type u := ULift.{u} (Fin M)

variable (k : Type u) [Field k] (M n : ℕ)

/-- The Fermat polynomial `∑ xᵢⁿ`. -/
def eqn : MvPolynomial (Var.{u} M) k := ∑ i, X i ^ n

lemma eqn_isHomogeneous : (eqn k M n).IsHomogeneous n :=
  IsHomogeneous.sum _ _ _ fun i _ ↦ by simpa using (isHomogeneous_X k i).pow n

/-- The Fermat hypersurface `∑ xᵢⁿ = 0` in the projective space with `M` homogeneous coordinates. -/
abbrev hypersurface : Scheme.{u} := projHypersurface (eqn k M n) (eqn_isHomogeneous k M n)

/-- The homogeneous coordinate ring. -/
abbrev Coord : Type u := coordRing (eqn_isHomogeneous k M n)

/-- The grading of the coordinate ring. -/
abbrev Gr : ℕ → Submodule k (Coord k M n) :=
  (ideal (eqn k M n) (eqn_isHomogeneous k M n)).quotientGrading

variable {k M n}

/-- The coordinates. -/
def coord (i : Var.{u} M) : Coord k M n := Ideal.Quotient.mk _ (X i)

lemma coord_mem (i : Var.{u} M) : coord (k := k) (n := n) i ∈ Gr k M n 1 :=
  HomogeneousIdeal.mk_mem_quotientGrading (X_mem_grading i)

variable (k M n) in
lemma sum_coord_pow : ∑ i : Var.{u} M, coord (k := k) (M := M) (n := n) i ^ n = 0 := by
  have h : Ideal.Quotient.mk (ideal (eqn k M n) (eqn_isHomogeneous k M n)).toIdeal
      (eqn k M n) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)
  refine Eq.trans ?_ h
  rw [show Ideal.Quotient.mk (ideal (eqn k M n) (eqn_isHomogeneous k M n)).toIdeal (eqn k M n) =
    ∑ i : Var.{u} M, Ideal.Quotient.mk _ (X i ^ n) from map_sum _ _ _]
  exact Finset.sum_congr rfl fun i _ ↦ (map_pow _ _ _).symm

section Irreducible

variable [IsAlgClosed k]

lemma isDomain_coord (hM : 3 ≤ M) (hn : 2 ≤ n) (hnk : (n : k) ≠ 0) : IsDomain (Coord k M n) := by
  obtain ⟨N, rfl⟩ := Nat.exists_eq_add_of_le' hM
  have h1 := irreducible_fermatPoly k hn hnk N
  have h2 : renameEquiv k Equiv.ulift.{u}.symm (fermatPoly k (N + 3) n) = eqn k (N + 3) n := by
    simp only [fermatPoly, eqn, renameEquiv_apply, map_sum, map_pow, rename_X]
    exact Fintype.sum_equiv Equiv.ulift.symm _ _ fun i ↦ rfl
  have h3 : Irreducible (eqn k (N + 3) n) := by
    rw [← h2]
    exact (MulEquiv.irreducible_iff (renameEquiv k Equiv.ulift.{u}.symm).toMulEquiv).2 h1
  have h4 : (ideal (eqn k (N + 3) n) (eqn_isHomogeneous k (N + 3) n)).toIdeal.IsPrime :=
    (Ideal.span_singleton_prime h3.ne_zero).2 h3.prime
  exact Ideal.Quotient.isDomain _

omit [IsAlgClosed k] in
lemma coord_ne_zero (hn : 2 ≤ n) (i : Var.{u} M) : coord (k := k) (n := n) i ≠ 0 := by
  intro h
  have h1 : eqn k M n ∣ X i :=
    Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 h)
  obtain ⟨Q, hQ⟩ := h1
  have h2 : (X i : MvPolynomial (Var.{u} M) k).totalDegree = 1 := totalDegree_X i
  have h0 : eqn k M n ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hQ
    exact X_ne_zero i hQ
  have hQ0 : Q ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hQ
    exact X_ne_zero i hQ
  rw [hQ, totalDegree_mul_of_isDomain h0 hQ0, (eqn_isHomogeneous k M n).totalDegree h0] at h2
  omega

lemma isIntegral_hypersurface (hM : 3 ≤ M) (hn : 2 ≤ n) (hnk : (n : k) ≠ 0) :
    IsIntegral (hypersurface k M n) := by
  have := isDomain_coord (k := k) hM hn hnk
  exact Proj.isIntegral_of_isDomain (coord_mem ⟨⟨0, by omega⟩⟩) one_pos (coord_ne_zero hn _)

end Irreducible

section Action

/-- The substitution `xᵢ ↦ cⁱ xᵢ`. -/
def scaleVar (c : k) : MvPolynomial (Var.{u} M) k →ₐ[k] MvPolynomial (Var.{u} M) k :=
  aeval fun i ↦ C (c ^ (i.down : ℕ)) * X i

lemma scaleVar_eqn {c : k} (hc : c ^ n = 1) : scaleVar c (eqn k M n) = eqn k M n := by
  simp only [eqn, scaleVar, map_sum, map_pow, aeval_X, mul_pow]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← pow_mul, mul_comm (i.down : ℕ) n, pow_mul, ← map_pow C c n, hc, map_one,
    one_pow, one_mul]

lemma scaleVar_isHomogeneous (c : k) {P : MvPolynomial (Var.{u} M) k} {d : ℕ}
    (hP : P.IsHomogeneous d) : (scaleVar c P).IsHomogeneous d :=
  mem_grading.mp (ProjHypersurface.aeval_mem_of_isHomogeneous (grading (Var.{u} M) k) _
    (fun _ ↦ mem_grading.mpr ((isHomogeneous_X k _).C_mul _)) hP)

/-- The action on the coordinate ring. -/
def scaleCoord {c : k} (hc : c ^ n = 1) : Coord k M n →ₐ[k] Coord k M n :=
  Ideal.quotientMapₐ _ (scaleVar c) (by
    rw [ProjHypersurface.toIdeal_ideal, Ideal.span_le, Set.singleton_subset_iff]
    change scaleVar c (eqn k M n) ∈ Ideal.span {eqn k M n}
    rw [scaleVar_eqn hc]
    exact Ideal.mem_span_singleton_self _)

lemma scaleCoord_coord {c : k} (hc : c ^ n = 1) (i : Var.{u} M) :
    scaleCoord hc (coord i) = algebraMap k (Coord k M n) (c ^ (i.down : ℕ)) * coord i := by
  change Ideal.Quotient.mk _ (scaleVar c (X i)) = _
  rw [scaleVar, aeval_X, map_mul]
  rfl

/-- The action on the coordinate ring, as a graded homomorphism. -/
def scaleGraded {c : k} (hc : c ^ n = 1) : Gr k M n →+*ᵍ Gr k M n where
  toRingHom := (scaleCoord hc).toRingHom
  map_mem := by
    rintro i _ ⟨P, hP, rfl⟩
    exact ⟨scaleVar c P, mem_grading.mpr (scaleVar_isHomogeneous c (mem_grading.mp hP)), rfl⟩

lemma algHom_ext_coord {B : Type*} [Semiring B] [Algebra k B] {φ ψ : Coord k M n →ₐ[k] B}
    (h : ∀ i, φ (coord i) = ψ (coord i)) : φ = ψ :=
  Ideal.Quotient.algHom_ext _ (MvPolynomial.algHom_ext h)

lemma scaleCoord_mul {c d : k} (hc : c ^ n = 1) (hd : d ^ n = 1) (hcd : (c * d) ^ n = 1) :
    scaleCoord (M := M) hcd = (scaleCoord hc).comp (scaleCoord hd) := by
  refine algHom_ext_coord fun i ↦ ?_
  rw [AlgHom.comp_apply, scaleCoord_coord, scaleCoord_coord, map_mul, AlgHom.commutes,
    scaleCoord_coord, mul_pow, map_mul]
  ring

lemma scaleCoord_one (h1 : (1 : k) ^ n = 1) : scaleCoord (M := M) h1 = AlgHom.id k _ := by
  refine algHom_ext_coord fun i ↦ ?_
  rw [scaleCoord_coord, one_pow, map_one, one_mul, AlgHom.id_apply]

lemma scaleCoord_inv_comp {c d : k} (hc : c ^ n = 1) (hd : d ^ n = 1) (h : c * d = 1)
    (x : Coord k M n) : scaleCoord hc (scaleCoord hd x) = x := by
  have h1 := scaleCoord_mul (M := M) hc hd (by rw [h, one_pow])
  have h2 : scaleCoord (M := M) (n := n) (c := c * d) (by rw [h, one_pow]) = AlgHom.id k _ := by
    refine algHom_ext_coord fun i ↦ ?_
    rw [scaleCoord_coord, h, one_pow, map_one, one_mul, AlgHom.id_apply]
  rw [h2] at h1
  exact (DFunLike.congr_fun h1 x).symm

lemma irrelevant_le [NeZero n] {c : k} (hc : c ^ n = 1) :
    HomogeneousIdeal.irrelevant (Gr k M n) ≤
      (HomogeneousIdeal.irrelevant (Gr k M n)).map (scaleGraded hc) := by
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [zero_pow (NeZero.ne n)] at hc
    exact zero_ne_one hc
  refine Proj.irrelevant_le_map_of_surjective _ fun x ↦ ⟨scaleCoord (c := c⁻¹) (by
    rw [inv_pow, hc, inv_one]) x, scaleCoord_inv_comp hc _ (mul_inv_cancel₀ hc0) x⟩

lemma root_pow (ζ : _root_.rootsOfUnity n k) : ((ζ : kˣ) : k) ^ n = 1 := by
  rw [← Units.val_pow_eq_pow_val, (mem_rootsOfUnity _ _).1 ζ.2, Units.val_one]

variable (k M n) in
/-- The action of `μ_n(k)` on the Fermat hypersurface. -/
def act [NeZero n] (ζ : _root_.rootsOfUnity n k) : hypersurface k M n ⟶ hypersurface k M n :=
  Proj.map (scaleGraded (root_pow ζ)) (irrelevant_le _)

theorem isRightAction_act [NeZero n] : IsRightAction (act k M n) where
  map_one := by
    rw [act, ← Proj.map_id]
    refine Proj.map_congr' (GradedRingHom.ext fun x ↦ ?_) _ _
    exact DFunLike.congr_fun (scaleCoord_one (M := M) (n := n) (one_pow n)) x
  map_mul ζ η := by
    rw [act, act, act, ← Proj.map_comp]
    refine Proj.map_congr' (GradedRingHom.ext fun x ↦ ?_) _ _
    exact DFunLike.congr_fun (scaleCoord_mul (M := M) (root_pow ζ) (root_pow η)
      (root_pow (ζ * η))) x

theorem act_toSpec [NeZero n] (ζ : _root_.rootsOfUnity n k) :
    act k M n ζ ≫ toSpec (eqn k M n) (eqn_isHomogeneous k M n) =
      toSpec (eqn k M n) (eqn_isHomogeneous k M n) := by
  have h := Proj.map_toSpecBase (RingHom.id k) (scaleGraded (M := M) (root_pow ζ))
    (fun r ↦ (scaleCoord (root_pow ζ)).commutes r) (irrelevant_le _)
  rw [CommRingCat.ofHom_id, Spec.map_id, Category.comp_id] at h
  exact h

end Action

section Free

open AlgebraicGeometry.Proj (fracSection)

lemma fracSection_sub {A σ : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A] {𝒜 : ℕ → σ}
    [GradedRing 𝒜] {d : ℕ} {a a' b : A} (ha : a ∈ 𝒜 d) (ha' : a' ∈ 𝒜 d) (hb : b ∈ 𝒜 d)
    (U : (AlgebraicGeometry.Proj 𝒜).Opens) (hU : U ≤ Proj.basicOpen 𝒜 b) :
    fracSection 𝒜 ha hb U hU - fracSection 𝒜 ha' hb U hU =
      fracSection 𝒜 (sub_mem ha ha') hb U hU := by
  refine Proj.section_ext 𝒜 fun x ↦ ?_
  have h1 : ((fracSection 𝒜 ha hb U hU - fracSection 𝒜 ha' hb U hU).1 x).val =
      ((fracSection 𝒜 ha hb U hU).1 x).val - ((fracSection 𝒜 ha' hb U hU).1 x).val :=
    HomogeneousLocalization.val_sub _ _
  rw [h1, Proj.val_fracSection_apply, Proj.val_fracSection_apply, Proj.val_fracSection_apply,
    Localization.sub_mk, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  exact ⟨1, by simp only [OneMemClass.coe_one, one_mul, Submonoid.coe_mul]; ring⟩

variable (k M n) in
lemma iSup_basicOpen_coord : ⨆ i : Var.{u} M, Proj.basicOpen (Gr k M n) (coord i) = ⊤ := by
  refine Proj.iSup_basicOpen_eq_top' _ _ (fun i ↦ ⟨1, coord_mem i⟩) ?_
  rw [eq_top_iff]
  rintro y -
  obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective y
  induction P using MvPolynomial.induction_on with
  | C r =>
    exact Subalgebra.algebraMap_mem _ (⟨Ideal.Quotient.mk _ (C r),
      HomogeneousIdeal.mk_mem_quotientGrading (mem_grading.mpr (isHomogeneous_C _ r))⟩ :
        Gr k M n 0)
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp => rw [map_mul]; exact mul_mem hp (Algebra.subset_adjoin ⟨i, rfl⟩)

lemma exists_mem_basicOpen (x : hypersurface k M n) :
    ∃ i : Var.{u} M, x ∈ Proj.basicOpen (Gr k M n) (coord i) := by
  have hx : x ∈ (⨆ i : Var.{u} M, Proj.basicOpen (Gr k M n) (coord i)) := by
    rw [iSup_basicOpen_coord]
    trivial
  exact TopologicalSpace.Opens.mem_iSup.1 hx

lemma mem_basicOpen_smul {c : k} (hc : c ≠ 0) (y : Coord k M n) (x : hypersurface k M n) :
    x ∈ Proj.basicOpen (Gr k M n) (algebraMap k _ c * y) ↔ x ∈ Proj.basicOpen (Gr k M n) y := by
  rw [Proj.mem_basicOpen, Proj.mem_basicOpen, not_iff_not]
  refine ⟨fun h ↦ ?_, fun h ↦ Ideal.mul_mem_left _ _ h⟩
  have h1 := Ideal.mul_mem_left x.asHomogeneousIdeal.toIdeal (algebraMap k (Coord k M n) c⁻¹) h
  rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc, map_one, one_mul] at h1

lemma root_ne_zero (ζ : _root_.rootsOfUnity n k) : ((ζ : kˣ) : k) ≠ 0 := (ζ : kˣ).ne_zero

/-- The affine open sets `xᵢ ≠ 0` are stable under the action. -/
lemma act_preimage_basicOpen [NeZero n] (ζ : _root_.rootsOfUnity n k) (i : Var.{u} M) :
    act k M n ζ ⁻¹ᵁ Proj.basicOpen (Gr k M n) (coord i) = Proj.basicOpen (Gr k M n) (coord i) := by
  ext x
  change x ∈ Proj.basicOpen (Gr k M n) (scaleCoord (root_pow ζ) (coord i)) ↔ _
  rw [scaleCoord_coord]
  exact mem_basicOpen_smul (pow_ne_zero _ (root_ne_zero ζ)) _ x

theorem isAdmissible_act [NeZero n] : IsAdmissible (act k M n) :=
  isAdmissible_of_forall_exists_isAffineOpen isRightAction_act fun x ↦ by
    obtain ⟨i, hi⟩ := exists_mem_basicOpen x
    exact ⟨_, Proj.isAffineOpen_basicOpen _ _ (coord_mem i) one_pos,
      fun ζ ↦ act_preimage_basicOpen ζ i, hi⟩

/-- A section whose values at the residue field of `x` vanish is not invertible at `x`. -/
lemma notMem_basicOpen_of_appLE_eq_zero {X : Scheme.{u}} {x : X} {U : X.Opens}
    (e : ⊤ ≤ X.fromSpecResidueField x ⁻¹ᵁ U) {s : Γ(X, U)}
    (h : (X.fromSpecResidueField x).appLE U ⊤ e s = 0) : x ∉ X.basicOpen s := by
  intro hx
  have h1 := Scheme.basicOpen_appLE (X.fromSpecResidueField x) ⊤ U e s
  rw [h, Scheme.basicOpen_zero, top_inf_eq] at h1
  obtain ⟨z⟩ : Nonempty (Spec (X.residueField x)) := inferInstance
  have h2 : z ∈ X.fromSpecResidueField x ⁻¹ᵁ X.basicOpen s := by
    change X.fromSpecResidueField x z ∈ X.basicOpen s
    rwa [Scheme.fromSpecResidueField_apply]
  rw [← h1] at h2
  exact h2

/-- An element of the inertia group acts trivially on the values of sections. -/
lemma appLE_sub_eq_zero {X : Scheme.{u}} {G : Type*} {T : G → (X ⟶ X)} {x : X} {g : G}
    (hg : g ∈ inertiaGroup T x) {U : X.Opens} (e : ⊤ ≤ X.fromSpecResidueField x ⁻¹ᵁ U)
    (hU : U ≤ T g ⁻¹ᵁ U) (s : Γ(X, U)) :
    (X.fromSpecResidueField x).appLE U ⊤ e ((T g).appLE U U hU s - s) = 0 := by
  have h1 : (T g).appLE U U hU ≫ (X.fromSpecResidueField x).appLE U ⊤ e =
      (X.fromSpecResidueField x).appLE U ⊤ e := by
    rw [Scheme.Hom.appLE_comp_appLE]
    congr 1
  have h2 := congr($h1 s)
  rw [CommRingCat.comp_apply] at h2
  rw [map_sub, h2, sub_self]

/-- **The action is free** if `n` is prime and there are at most `n` variables. -/
theorem act_free [Fact n.Prime] (hMn : M ≤ n) (x : hypersurface k M n)
    (ζ : _root_.rootsOfUnity n k) (hζ : ζ ∈ inertiaGroup (act k M n) x) : ζ = 1 := by
  by_contra hne
  set c : k := ((ζ : kˣ) : k) with hcdef
  have hc1 : c ≠ 1 := fun h ↦ hne (Subtype.ext (Units.ext h))
  have hord : orderOf c = n := orderOf_eq_prime (root_pow ζ) hc1
  have hpow (a b : Var.{u} M) (hab : a ≠ b) : c ^ (a.down : ℕ) - c ^ (b.down : ℕ) ≠ 0 := by
    intro h
    have ha := a.down.2
    have hb := b.down.2
    have h1 := pow_injOn_Iio_orderOf (x := c) (by rw [Set.mem_Iio, hord]; omega)
      (by rw [Set.mem_Iio, hord]; omega) (sub_eq_zero.1 h)
    exact hab (ULift.ext _ _ (Fin.ext h1))
  obtain ⟨i, hi⟩ := exists_mem_basicOpen x
  -- the other coordinates vanish at `x`
  have hzero (j : Var.{u} M) (hj : j ≠ i) : coord j ∈ x.asHomogeneousIdeal := by
    by_contra hxj
    let U := Proj.basicOpen (Gr k M n) (coord i)
    have e : ⊤ ≤ (hypersurface k M n).fromSpecResidueField x ⁻¹ᵁ U := by
      intro z _
      change (hypersurface k M n).fromSpecResidueField x z ∈ U
      rw [Scheme.fromSpecResidueField_apply]
      exact hi
    let s := fracSection (Gr k M n) (coord_mem j) (coord_mem i) U le_rfl
    have h1 := appLE_sub_eq_zero hζ e (act_preimage_basicOpen ζ i).ge s
    -- the difference of the two sections
    have hΦ (l : Var.{u} M) : scaleGraded (root_pow ζ) (coord l) =
      algebraMap k (Coord k M n) (c ^ (l.down : ℕ)) * coord l :=
      scaleCoord_coord (root_pow ζ) l
    have hmemc (a : k) (l : Var.{u} M) : algebraMap k (Coord k M n) a * coord l ∈ Gr k M n 1 := by
      rw [← Algebra.smul_def]
      exact Submodule.smul_mem _ _ (coord_mem l)
    have hU' : U ≤ Proj.basicOpen (Gr k M n)
        (algebraMap k (Coord k M n) (c ^ (i.down : ℕ)) * coord i) := fun y hy ↦
      (mem_basicOpen_smul (pow_ne_zero _ (root_ne_zero ζ)) _ y).2 hy
    have hT : (act k M n ζ).appLE U U (act_preimage_basicOpen ζ i).ge s =
        fracSection (Gr k M n) (hmemc (c ^ (j.down : ℕ)) j) (hmemc (c ^ (i.down : ℕ)) i) U hU' := by
      refine (CohomologyAux.proj_map_appLE_fracSection _ _ _ _ _ _ _ _).trans ?_
      exact CohomologyAux.fracSection_congr _ _ _ _ (hΦ j) (hΦ i) _ _ _
    have hs : s = fracSection (Gr k M n) (hmemc (c ^ (i.down : ℕ)) j)
        (hmemc (c ^ (i.down : ℕ)) i) U hU' := Proj.fracSection_eq _ _ _ _ _ _ _ (by ring)
    rw [hT, hs, fracSection_sub] at h1
    refine notMem_basicOpen_of_appLE_eq_zero e h1 ?_
    rw [Proj.basicOpen_fracSection]
    refine ⟨hi, ?_⟩
    rw [← sub_mul, ← map_sub]
    exact (mem_basicOpen_smul (hpow j i hj) _ x).2 hxj
  -- so the equation shows that `xᵢ` vanishes
  refine hi ?_
  have h1 := sum_coord_pow k M n
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)] at h1
  have h2 : coord i ^ n ∈ x.asHomogeneousIdeal.toIdeal := by
    rw [eq_neg_of_add_eq_zero_left h1]
    refine neg_mem (sum_mem fun j hj ↦
      Ideal.pow_mem_of_mem _ (hzero j (Finset.ne_of_mem_erase hj)) _ ?_)
    exact (Fact.out : n.Prime).pos
  exact x.isPrime.mem_of_pow_mem n h2

end Free

end SGA.SGA1.ExposeXI.FermatHypersurface
