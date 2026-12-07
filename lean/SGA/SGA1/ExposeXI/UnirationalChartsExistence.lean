/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXI.UnirationalCharts
import SGA.SGA1.ExposeXI.UnirationalForms
import SGA.Foundations.Projective.AmpleAffine
import SGA.Foundations.Projective.ProjectiveSpaceSpec
import SGA.Foundations.Projective.TwistingSheaf

/-!
# Homogeneous coordinates of a projective variety (used for XI.1.4)

Let `X` be an integral scheme, proper and quasi-projective over a field `k`. Then `X` has
homogeneous coordinates `Λᵢ` in the sense of `ChartData` (`exists_chartData`).

We start with a finite morphism `X ⟶ ℙ(σ; k)`. The quotients `x_l / x_i` give elements of the
function field `F` (`exists_coordinates`). The ring of functions on the chart `x_i ≠ 0` of `X` is
of finite type over `k`; for large `N` the products of its generators with `x_i ^ N` and the powers
`x_i ^ N` are the coordinates `Λ`.
-/

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry AlgebraicGeometry.FunctionFieldCharts
  AlgebraicGeometry.IndexedProjectiveSpace

namespace SGA.SGA1.ExposeXI

variable {k : Type u} [Field k] {X : Scheme.{u}} [IsIntegral X]

/-- Elements `λᵢ` of the function field, and affine open sets `V_i` that cover `X`, such that on
`V_i` the quotient `λ_l / λ_i` is defined, and is invertible exactly on `V_i ∩ V_l`. -/
theorem exists_coordinates (f : X ⟶ Spec (.of k)) [IsProper f] [IsQuasiProjectiveMorphism f] :
    ∃ (J : Type u) (_ : Finite J) (lam : J → X.functionField) (V : J → X.Opens),
      (∀ j, genericPoint X ∈ V j) ∧ (∀ j, lam j ≠ 0) ∧ (∀ j, IsAffineOpen (V j)) ∧
      (∀ x, ∃ j, x ∈ V j) ∧
      (∀ j l, ∀ x ∈ V j, lam l / lam j ∈ localRingAt x) ∧
      (∀ j l, ∀ x ∈ V j, lam j / lam l ∈ localRingAt x → x ∈ V l) := by
  obtain ⟨σ, _, φ, hφ, -⟩ := IsQuasiProjectiveMorphism.exists_isFinite_projectiveSpace f
  let j : X ⟶ Proj (grading σ k) := φ ≫ (isoProj σ k).inv
  have hj : IsAffineHom j := inferInstance
  let D (i : σ) : (Proj (grading σ k)).Opens := Proj.basicOpen (grading σ k) (MvPolynomial.X i)
  let V (i : σ) : X.Opens := j ⁻¹ᵁ D i
  let t (i l : σ) : Γ(Proj (grading σ k), D i) := Proj.fracSection (grading σ k)
    (X_mem_grading (R := k) l) (X_mem_grading (R := k) i) (D i) le_rfl
  have hcov (x : X) : ∃ i, x ∈ V i := by
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp ((iSup_basicOpen_X σ k).ge (Set.mem_univ (j x)))
    exact ⟨i, hi⟩
  -- the relation `(x_l / x_i) (x_i / x_m) = x_l / x_m`
  have hrel (i l m : σ) (hi : genericPoint X ∈ V i) (hm : genericPoint X ∈ V m) :
      X.presheaf.germ (V i) (genericPoint X) hi (j.app (D i) (t i l)) *
        X.presheaf.germ (V m) (genericPoint X) hm (j.app (D m) (t m i)) =
      X.presheaf.germ (V m) (genericPoint X) hm (j.app (D m) (t m l)) := by
    have hW : genericPoint X ∈ j ⁻¹ᵁ (D i ⊓ D m) := ⟨hi, hm⟩
    have hres (a b : σ) (ha : genericPoint X ∈ V a) (hab : D i ⊓ D m ≤ D a) :
        X.presheaf.germ (V a) (genericPoint X) ha (j.app (D a) (t a b)) =
          X.presheaf.germ (j ⁻¹ᵁ (D i ⊓ D m)) (genericPoint X) hW (j.app (D i ⊓ D m)
            (Proj.fracSection (grading σ k) (X_mem_grading (R := k) b)
              (X_mem_grading (R := k) a) (D i ⊓ D m) hab)) := by
      have h1 := congr($(j.naturality (homOfLE hab).op) (t a b))
      have h2 : (Proj (grading σ k)).presheaf.map (homOfLE hab).op (t a b) =
        Proj.fracSection (grading σ k) (X_mem_grading (R := k) b)
              (X_mem_grading (R := k) a) (D i ⊓ D m) hab := Proj.map_fracSection _ _ _ _
      rw [CommRingCat.comp_apply, CommRingCat.comp_apply, h2] at h1
      rw [h1]
      exact (TopCat.Presheaf.germ_res_apply X.presheaf _ (genericPoint X) hW _).symm
    rw [hres i l hi inf_le_left, hres m i hm inf_le_right, hres m l hm inf_le_right, ← map_mul,
      ← map_mul, Proj.fracSection_mul]
    congr 2
    exact Proj.fracSection_eq _ _ _ _ _ _ _ (by ring)
  obtain ⟨i₀, hi₀⟩ := hcov (genericPoint X)
  let lam (i : σ) : X.functionField :=
    X.presheaf.germ (V i₀) (genericPoint X) hi₀ (j.app (D i₀) (t i₀ i))
  have hone (i : σ) : t i i = 1 := Proj.fracSection_self _ _ _
  have hlam0 (i : σ) (hi : genericPoint X ∈ V i) : lam i ≠ 0 := by
    intro h0
    have h1 := hrel i i₀ i₀ hi hi₀
    change _ * lam i = _ at h1
    rw [h0, mul_zero, hone, map_one, map_one] at h1
    exact zero_ne_one h1
  have hgerm (i l : σ) (hi : genericPoint X ∈ V i) :
      X.presheaf.germ (V i) (genericPoint X) hi (j.app (D i) (t i l)) = lam l / lam i :=
    eq_div_of_mul_eq (hlam0 i hi) (hrel i l i₀ hi hi₀)
  refine ⟨{i : σ // genericPoint X ∈ V i}, inferInstance, fun i ↦ lam i, fun i ↦ V i,
    fun i ↦ i.2, fun i ↦ hlam0 i i.2, fun i ↦ ?_, fun x ↦ ?_, fun i l x hx ↦ ?_,
    fun i l x hx hxl ↦ ?_⟩
  · exact (Proj.isAffineOpen_basicOpen _ _ (X_mem_grading i.1) one_pos).preimage j
  · obtain ⟨i, hi⟩ := hcov x
    exact ⟨⟨i, genericPoint_mem hi⟩, hi⟩
  · rw [← hgerm i l i.2]
    exact germ_mem_localRingAt hx i.2 _
  · have h1 : x ∈ X.basicOpen (j.app (D i) (t i l)) := by
      refine (mem_basicOpen_iff_inv_mem hx i.2 _).2 ?_
      rw [hgerm i l i.2, inv_div]
      exact ⟨div_ne_zero (hlam0 l l.2) (hlam0 i i.2), hxl⟩
    rw [← Scheme.preimage_basicOpen, Proj.basicOpen_fracSection] at h1
    exact h1.2

/-- Constants lie in all local rings. -/
lemma functionFieldMap_mem_localRingAt (f : X ⟶ Spec (.of k)) (c : k) (x : X) :
    functionFieldMap f c ∈ localRingAt x :=
  germ_mem_localRingAt (U := ⊤) trivial trivial _

/-- The functions on an affine open set are the polynomials in finitely many of them. -/
lemma exists_finset_adjoin (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] {U : X.Opens}
    (hU : IsAffineOpen U) (hη : genericPoint X ∈ U) :
    letI := (functionFieldMap f).toAlgebra
    ∃ S : Finset X.functionField, (∀ b ∈ S, ∀ x ∈ U, b ∈ localRingAt x) ∧
      ∀ g : X.functionField, (∀ x ∈ U, g ∈ localRingAt x) →
        g ∈ Algebra.adjoin k (S : Set X.functionField) := by
  classical
  let _ := (functionFieldMap f).toAlgebra
  have e : U ≤ f ⁻¹ᵁ ⊤ := le_top
  have hft := f.finiteType_appLE (isAffineOpen_top _) hU e
  let _ := (f.appLE ⊤ U e).hom.toAlgebra
  obtain ⟨S, hS⟩ := hft.out
  let γ : Γ(X, U) →+* X.functionField := (X.presheaf.germ U (genericPoint X) hη).hom
  refine ⟨S.image γ, fun b hb x hx ↦ ?_, fun g hg ↦ ?_⟩
  · obtain ⟨s, -, rfl⟩ := Finset.mem_image.1 hb
    exact germ_mem_localRingAt hx hη s
  · obtain ⟨s, rfl⟩ := exists_germ_eq_of_forall_mem hη hg
    have hs : s ∈ Algebra.adjoin Γ(Spec (.of k), ⊤) (S : Set Γ(X, U)) := by
      rw [hS]
      trivial
    change γ s ∈ _
    induction hs using Algebra.adjoin_induction with
    | mem s hs => exact Algebra.subset_adjoin (Finset.mem_coe.2 (Finset.mem_image_of_mem γ hs))
    | algebraMap r =>
      have h1 : γ (algebraMap Γ(Spec (.of k), ⊤) Γ(X, U) r) =
          algebraMap k X.functionField ((Scheme.ΓSpecIso (.of k)).hom r) := by
        change X.presheaf.germ U (genericPoint X) hη (f.appLE ⊤ U e r) =
          X.presheaf.germ ⊤ (genericPoint X) trivial (f.appTop ((Scheme.ΓSpecIso (.of k)).inv
            ((Scheme.ΓSpecIso (.of k)).hom r)))
        rw [Iso.hom_inv_id_apply]
        exact TopCat.Presheaf.germ_res_apply X.presheaf (homOfLE e) (genericPoint X) hη _
      rw [h1]
      exact Subalgebra.algebraMap_mem _ _
    | add a b _ _ ha hb =>
      rw [map_add]
      exact add_mem (ha fun x hx ↦ germ_mem_localRingAt hx hη a)
        (hb fun x hx ↦ germ_mem_localRingAt hx hη b)
    | mul a b _ _ ha hb =>
      rw [map_mul]
      exact mul_mem (ha fun x hx ↦ germ_mem_localRingAt hx hη a)
        (hb fun x hx ↦ germ_mem_localRingAt hx hη b)

/-- An integral scheme that is proper and quasi-projective over a field has homogeneous
coordinates. -/
theorem exists_chartData (f : X ⟶ Spec (.of k)) [IsProper f] [IsQuasiProjectiveMorphism f] :
    letI := (functionFieldMap f).toAlgebra
    ∃ (ι J : Type u) (_ : Fintype ι) (Λ : ι → X.functionField) (e : J → ι) (V : J → X.Opens),
      ChartData k Λ e V := by
  classical
  let _ := (functionFieldMap f).toAlgebra
  obtain ⟨J, _, lam, V, hη, h0, hV, hcov, hdiv, hmem⟩ := exists_coordinates f
  let _ := Fintype.ofFinite J
  choose S hS hSadj using fun j ↦ exists_finset_adjoin f (hV j) (hη j)
  -- the generators become functions on the other charts
  have hN (p : (Σ j : J, S j) × J) : ∃ N : ℕ, ∀ x ∈ V p.2,
      (lam p.1.1 / lam p.2) ^ N * (p.1.2 : X.functionField) ∈ localRingAt x :=
    exists_pow_mul_mem (hV p.2) (hη p.2) (hdiv p.2 p.1.1) (div_ne_zero (h0 _) (h0 _))
      fun x hx hx' ↦ hS p.1.1 _ p.1.2.2 x (hmem p.2 p.1.1 x hx (by rwa [inv_div] at hx'))
  choose N₀ hN₀ using hN
  let N : ℕ := Finset.univ.sup N₀ + 1
  have hNle (p : (Σ j : J, S j) × J) : N₀ p ≤ N :=
    (Finset.le_sup (f := N₀) (Finset.mem_univ p)).trans (Nat.le_succ _)
  have hN' (p : (Σ j : J, S j) × J) (x : X) (hx : x ∈ V p.2) :
      (lam p.1.1 / lam p.2) ^ N * (p.1.2 : X.functionField) ∈ localRingAt x := by
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (hNle p)
    rw [hd, pow_add, mul_assoc, mul_left_comm]
    exact mul_mem (pow_mem (hdiv p.2 p.1.1 x hx) d) (hN₀ p x hx)
  refine ⟨J ⊕ Σ j : J, S j, J, inferInstance,
    Sum.elim (fun j ↦ lam j ^ N) fun p ↦ lam p.1 ^ N * (p.2 : X.functionField), Sum.inl, V, ?_⟩
  refine ⟨fun j ↦ pow_ne_zero _ (h0 j), hV, hcov, fun c x ↦ functionFieldMap_mem_localRingAt f c x,
    fun j x ↦ ⟨fun hx i ↦ ?_, fun hx ↦ ?_⟩, fun j g hg ↦ ?_⟩
  · rcases i with l | p
    · change lam l ^ N / lam j ^ N ∈ _
      rw [← div_pow]
      exact pow_mem (hdiv j l x hx) N
    · change lam p.1 ^ N * (p.2 : X.functionField) / lam j ^ N ∈ _
      rw [mul_div_right_comm, ← div_pow]
      exact hN' (p, j) x hx
  · obtain ⟨l, hl⟩ := hcov x
    refine hmem l j x hl ?_
    have h1 : lam l ^ N / lam j ^ N ∈ localRingAt x := hx (Sum.inl l)
    have h2 := mul_mem (pow_mem (hdiv l j x hl) (N - 1)) h1
    have h3 : (lam j / lam l) ^ (N - 1) * (lam l ^ N / lam j ^ N) = lam l / lam j := by
      have hj := h0 j
      have hl' := h0 l
      obtain ⟨M, hM⟩ : ∃ M, N = M + 1 := ⟨_, rfl⟩
      rw [hM, Nat.add_sub_cancel, div_pow, pow_succ, pow_succ]
      field_simp
    rwa [h3] at h2
  · refine Algebra.adjoin_mono ?_ (hSadj j g hg)
    intro b hb
    refine ⟨Sum.inr ⟨j, ⟨b, hb⟩⟩, ?_⟩
    change lam j ^ N * b / lam j ^ N = b
    rw [mul_div_cancel_left₀ _ (pow_ne_zero _ (h0 j))]

end SGA.SGA1.ExposeXI
