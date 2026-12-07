/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Projective.PowerMap
import SGA.SGA1.ExposeIX.FundamentalGroupDescent
import SGA.SGA1.ExposeX.GenusZero
import SGA.SGA1.ExposeXI.PlaneDegeneration
import SGA.SGA1.ExposeXI.ProjectiveSpaceSimplyConnected
import SGA.SGA1.ExposeXI.UnionSimplyConnected

/-!
# SGA 1, X.2.5: an elliptic curve that degenerates to a conic and a line

Over a discrete valuation ring with uniformizer `π`, we look at two families of plane cubics.

* `z (x y - z²) + π (x³ + y³) = 0`. The special fibre is a conic and a line that meet in two points, and its
  fundamental group is `ẑ` (`secantDegeneration`). The specialization homomorphism is not injective
  (`not_injective_secantDegeneration`).
* `y (x y - z²) + π x³ = 0`. The special fibre is a conic and a tangent line, and it is simply connected
  (`tangentDegeneration`). The specialization homomorphism is not injective
  (`not_injective_tangentDegeneration`).

These are two of the three examples of X.2.5; the third one is in `CuspidalCubic`.
-/

universe u

open CategoryTheory Limits MvPolynomial AlgebraicGeometry
open IndexedProjectiveSpace (grading mem_grading X_mem_grading)
open AlgebraicGeometry.ProjHypersurface

noncomputable section

namespace SGA.SGA1.ExposeXI.ConicAndLine

open PlaneDegeneration

section Components

variable {K : Type u} [Field K] {σ : Type u} {P G : MvPolynomial σ K} {m d : ℕ} (hP : P.IsHomogeneous m)
  (hG : G.IsHomogeneous d)

/-- The homomorphism of coordinate rings, if `P` divides `G`. -/
def dvdHom (h : P ∣ G) : (ideal G hG).quotientGrading →+*ᵍ (ideal P hP).quotientGrading where
  toRingHom := Ideal.Quotient.factor (by
    rw [toIdeal_ideal, toIdeal_ideal]
    exact Ideal.span_singleton_le_span_singleton.mpr h)
  map_mem := by
    rintro i _ ⟨Q, hQ, rfl⟩
    exact ⟨Q, hQ, rfl⟩

lemma dvdHom_mk (h : P ∣ G) (Q : MvPolynomial σ K) :
    dvdHom hP hG h (Ideal.Quotient.mk _ Q) = Ideal.Quotient.mk _ Q := rfl

lemma dvdHom_surjective (h : P ∣ G) : Function.Surjective (dvdHom hP hG h) := by
  intro x
  obtain ⟨Q, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact ⟨Ideal.Quotient.mk _ Q, rfl⟩

/-- If `P` divides `G`, the curve `P = 0` is a closed subscheme of the curve `G = 0`. -/
def component (h : P ∣ G) : projHypersurface P hP ⟶ projHypersurface G hG :=
  Proj.map (dvdHom hP hG h) (HomogeneousIdeal.irrelevant_le_map_of_surjective _
    (dvdHom_surjective hP hG h))

instance (h : P ∣ G) : IsClosedImmersion (component hP hG h) :=
  Proj.isClosedImmersion_map' _ (dvdHom_surjective hP hG h) _

lemma component_toSpec (h : P ∣ G) : component hP hG h ≫ toSpec G hG = toSpec P hP := by
  rw [component]
  exact (Proj.map_toSpecBase (RingHom.id K) _ (fun r ↦ rfl) _).trans (by
    rw [CommRingCat.ofHom_id, Spec.map_id, Category.comp_id])

/-- A point of the curve, with its coordinates in a field. -/
lemma exists_coordinates (p : projHypersurface G hG) :
    ∃ (F : Type u) (_ : Field F) (i : σ) (Φ : coordRing hG →+* F) (h1 : Φ (coord hG i) = 1),
      Proj.fieldPoint (ideal G hG).quotientGrading Φ (coord_mem hG i) (Proj.isUnit_of_eq_one' h1)
        default = p ∧
      ∀ (e : ℕ) (a : coordRing hG), a ∈ (ideal G hG).quotientGrading e → 0 < e →
        (a ∈ p.asHomogeneousIdeal ↔ Φ a = 0) := by
  obtain ⟨F, hF, γ, hγ⟩ : ∃ (F : Type u) (_ : Field F) (γ : Spec (.of F) ⟶ projHypersurface G hG),
      γ default = p := by
    refine ⟨(projHypersurface G hG).residueField p, inferInstance,
      (projHypersurface G hG).fromSpecResidueField p, ?_⟩
    have : (projHypersurface G hG).fromSpecResidueField p default ∈
      Set.range ((projHypersurface G hG).fromSpecResidueField p) := ⟨_, rfl⟩
    rwa [Scheme.range_fromSpecResidueField] at this
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp
    ((iSup_basicOpen_coord hG).ge (Set.mem_univ p))
  obtain ⟨Φ, h1, hΦ⟩ := Proj.exists_eq_fieldPoint (ideal G hG).quotientGrading γ (coord_mem hG i)
    (by rw [hγ]; exact hi)
  refine ⟨F, hF, i, Φ, h1, by rw [← hΦ, hγ], fun e a ha he ↦ ?_⟩
  have h2 := Proj.mem_basicOpen_fieldPoint (ideal G hG).quotientGrading Φ (coord_mem hG i)
    (Proj.isUnit_of_eq_one' h1) h1 ha he
  rw [← hΦ, hγ] at h2
  exact not_iff_not.mp h2

/-- The points of the component `P = 0`. -/
lemma mem_range_component (hm : 0 < m) (h : P ∣ G) (p : projHypersurface G hG) :
    p ∈ Set.range (component hP hG h) ↔
      Ideal.Quotient.mk (ideal G hG).toIdeal P ∈ p.asHomogeneousIdeal := by
  have hPm : Ideal.Quotient.mk (ideal G hG).toIdeal P ∈ (ideal G hG).quotientGrading m :=
    HomogeneousIdeal.mk_mem_quotientGrading (mem_grading.mpr hP)
  constructor
  · rintro ⟨q, rfl⟩
    by_contra hc
    have h1 : q ∈ Proj.basicOpen (ideal P hP).quotientGrading
        (dvdHom hP hG h (Ideal.Quotient.mk _ P)) := hc
    rw [dvdHom_mk, mk_self, Proj.basicOpen_zero] at h1
    exact h1
  · intro hp
    obtain ⟨F, hF, i, Φ, h1, hΦ, hmem⟩ := exists_coordinates hG p
    have hΦP : Φ (Ideal.Quotient.mk _ P) = 0 := (hmem m _ hPm hm).mp hp
    obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : coordRing hP →+* F, Ψ.comp (dvdHom hP hG h).toRingHom = Φ := by
      refine ⟨Ideal.Quotient.lift _ (Φ.comp (Ideal.Quotient.mk _)) fun Q hQ ↦ ?_,
        Ideal.Quotient.ringHom_ext (RingHom.ext fun _ ↦ rfl)⟩
      obtain ⟨R, rfl⟩ := Ideal.mem_span_singleton.mp hQ
      rw [RingHom.comp_apply, map_mul, map_mul, hΦP, zero_mul]
    have h2 : Ψ (dvdHom hP hG h (coord hG i)) = 1 := (RingHom.congr_fun hΨ _).trans h1
    have h3 := Proj.fieldPoint_map (ideal G hG).quotientGrading (ideal P hP).quotientGrading
      (dvdHom hP hG h) (HomogeneousIdeal.irrelevant_le_map_of_surjective _ (dvdHom_surjective hP hG h))
      Ψ (coord_mem hG i) (Proj.isUnit_of_eq_one' h2)
    refine ⟨Proj.fieldPoint (ideal P hP).quotientGrading Ψ ((dvdHom hP hG h).map_mem (coord_mem hG i))
      (Proj.isUnit_of_eq_one' h2) default, ?_⟩
    refine Eq.trans ?_ hΦ
    refine (congrArg (fun f : Spec (.of F) ⟶ projHypersurface G hG ↦ f default) h3).trans ?_
    subst hΨ
    rfl

/-- If `G = P Q`, the curve `G = 0` is the union of `P = 0` and `Q = 0`. -/
lemma range_component_union {Q : MvPolynomial σ K} {n : ℕ} (hQ : Q.IsHomogeneous n) (hm : 0 < m)
    (hn : 0 < n) (hPG : P ∣ G) (hQG : Q ∣ G) (hPQ : G ∣ P * Q) :
    Set.range (component hP hG hPG) ∪ Set.range (component hQ hG hQG) = Set.univ := by
  refine Set.eq_univ_of_forall fun p ↦ ?_
  have h : Ideal.Quotient.mk (ideal G hG).toIdeal P * Ideal.Quotient.mk (ideal G hG).toIdeal Q ∈
      p.asHomogeneousIdeal := by
    have h0 : Ideal.Quotient.mk (ideal G hG).toIdeal (P * Q) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr hPQ)
    rw [← map_mul, h0]
    exact zero_mem _
  rcases p.isPrime.mem_or_mem h with h | h
  · exact Or.inl ((mem_range_component hP hG hm hPG p).mpr h)
  · exact Or.inr ((mem_range_component hQ hG hn hQG p).mpr h)

section Vertex

variable [DecidableEq σ] (i : σ) (hi : eval (Pi.single i (1 : K)) G = 0)

/-- The coordinates `(0 : … : 1 : … : 0)`. -/
def vertexHom : coordRing hG →ₐ[K] K := lift hG (Pi.single i 1) (by rw [aeval_eq_eval]; exact hi)

lemma vertexHom_coord (j : σ) : vertexHom hG i hi (coord hG j) = Pi.single (M := fun _ ↦ K) i 1 j :=
  lift_coord _ _ _ _

lemma vertexHom_self : (vertexHom hG i hi : coordRing hG →+* K) (coord hG i) = 1 :=
  (vertexHom_coord hG i hi i).trans (Pi.single_eq_same _ _)

/-- The point `(0 : … : 1 : … : 0)` with values in `K`. -/
def vertexPoint : Spec (.of K) ⟶ projHypersurface G hG :=
  Proj.fieldPoint (ideal G hG).quotientGrading (vertexHom hG i hi : coordRing hG →+* K)
    (coord_mem hG i) (Proj.isUnit_of_eq_one' (vertexHom_self hG i hi))

/-- The point `(0 : … : 1 : … : 0)`. -/
def vertex : projHypersurface G hG := vertexPoint hG i hi default

lemma mem_vertex {e : ℕ} {a : coordRing hG} (ha : a ∈ (ideal G hG).quotientGrading e) (he : 0 < e) :
    a ∈ (vertex hG i hi).asHomogeneousIdeal ↔ vertexHom hG i hi a = 0 :=
  not_iff_not.mp (Proj.mem_basicOpen_fieldPoint (ideal G hG).quotientGrading
    (vertexHom hG i hi : coordRing hG →+* K) (coord_mem hG i) _ (vertexHom_self hG i hi) ha he)

/-- A point at which all coordinates except one are zero. -/
lemma eq_vertex (p : projHypersurface G hG) (hp : ∀ j ≠ i, coord hG j ∈ p.asHomogeneousIdeal) :
    p = vertex hG i hi := by
  obtain ⟨F, hF, j, Φ, h1, hΦ, hmem⟩ := exists_coordinates hG p
  have hj : j = i := by
    by_contra hne
    have h2 := (hmem 1 _ (coord_mem hG j) one_pos).mp (hp j hne)
    rw [h1] at h2
    exact one_ne_zero h2
  subst hj
  let ι : K →+* F := Φ.comp (algebraMap K (coordRing hG))
  have hι : ι.comp (vertexHom hG j hi : coordRing hG →+* K) = Φ := by
    refine Ideal.Quotient.ringHom_ext (ringHom_ext (fun r ↦ ?_) fun l ↦ ?_)
    · exact congrArg ι ((vertexHom hG j hi).commutes r)
    · refine (congrArg ι (vertexHom_coord hG j hi l)).trans ?_
      by_cases hl : l = j
      · subst hl
        rw [Pi.single_eq_same, map_one]
        exact h1.symm
      · rw [Pi.single_eq_of_ne hl, map_zero]
        exact ((hmem 1 _ (coord_mem hG l) one_pos).mp (hp l hl)).symm
  have h2 := Proj.SpecMap_fieldPoint (ideal G hG).quotientGrading ι
    (vertexHom hG j hi : coordRing hG →+* K) (coord_mem hG j)
    (Proj.isUnit_of_eq_one' (vertexHom_self hG j hi))
  have h3 : Proj.fieldPoint (ideal G hG).quotientGrading Φ (coord_mem hG j)
      (Proj.isUnit_of_eq_one' h1) = Spec.map (CommRingCat.ofHom ι) ≫ vertexPoint hG j hi := by
    refine Eq.trans ?_ h2.symm
    clear_value ι
    subst hι
    rfl
  refine hΦ.symm.trans ?_
  rw [h3, Scheme.Hom.comp_apply, vertex]
  exact congrArg (vertexPoint hG j hi) (Subsingleton.elim _ _)

/-- The coordinates that vanish at the point. -/
lemma coord_mem_vertex {j : σ} (hj : j ≠ i) : coord hG j ∈ (vertex hG i hi).asHomogeneousIdeal := by
  rw [mem_vertex hG i hi (coord_mem hG j) one_pos, vertexHom_coord, Pi.single_eq_of_ne hj]

/-- The point is closed. -/
lemma isClosed_vertex : IsClosed ({vertex hG i hi} : Set (projHypersurface G hG)) := by
  have h : ({vertex hG i hi} : Set (projHypersurface G hG)) =
      ⋂ j : {j // j ≠ i}, ((Proj.basicOpen (ideal G hG).quotientGrading (coord hG j.1) :
        TopologicalSpace.Opens _) : Set (projHypersurface G hG))ᶜ := by
    ext p
    rw [Set.mem_singleton_iff, Set.mem_iInter]
    constructor
    · rintro rfl j h
      exact h (coord_mem_vertex hG i hi j.2)
    · exact fun h ↦ eq_vertex hG i hi p fun j hj ↦ not_not.mp (h ⟨j, hj⟩)
  rw [h]
  exact isClosed_iInter fun j ↦ (TopologicalSpace.Opens.isOpen _).isClosed_compl

end Vertex

end Components

section Line

variable (K : Type u) [Field K] (i : Var.{u})

/-- The line where a coordinate is zero. -/
abbrev line : Scheme.{u} := projHypersurface (X i : MvPolynomial Var.{u} K) (isHomogeneous_X K i)

/-- The variables that remain. -/
abbrev Rest : Type u := {j : Var.{u} // j ≠ i}

instance : Nontrivial (Rest i) := by
  revert i
  refine forall_var ⟨⟨vy, by simp⟩, ⟨vz, by simp⟩, by simp⟩ ⟨⟨vx, by simp⟩, ⟨vz, by simp⟩, by simp⟩
    ⟨⟨vx, by simp⟩, ⟨vy, by simp⟩, by simp⟩

/-- The functions on the line: the coordinate is zero. -/
def lineForms (j : Var.{u}) : MvPolynomial (Rest i) K :=
  open Classical in if h : j ≠ i then X ⟨j, h⟩ else 0

/-- The coordinate ring of the line is a polynomial ring in two variables. -/
def lineHom : coordRing (isHomogeneous_X K i) →ₐ[K] MvPolynomial (Rest i) K :=
  lift _ (lineForms K i) (by rw [aeval_X]; simp [lineForms])

/-- The inverse homomorphism. -/
def lineInv : MvPolynomial (Rest i) K →ₐ[K] coordRing (isHomogeneous_X K i) :=
  aeval fun j ↦ coord _ j.1

lemma lineHom_bijective : Function.Bijective (lineHom K i) := by
  refine Function.bijective_iff_has_inverse.mpr ⟨lineInv K i, fun x ↦ ?_, fun x ↦ ?_⟩
  · have h : (lineInv K i).comp (lineHom K i) = AlgHom.id K _ := by
      refine algHom_ext_coord _ fun j ↦ ?_
      rw [AlgHom.comp_apply, lineHom, lift_coord, AlgHom.id_apply]
      by_cases hj : j = i
      · subst hj
        simp only [lineForms, ne_eq, not_true_eq_false, dite_false, map_zero]
        exact (mk_self (isHomogeneous_X K j)).symm
      · simp only [lineForms, ne_eq, hj, not_false_eq_true, dite_true, lineInv, aeval_X]
    exact DFunLike.congr_fun h x
  · have h : (lineHom K i).comp (lineInv K i) = AlgHom.id K _ := by
      refine algHom_ext fun j ↦ ?_
      rw [AlgHom.comp_apply, lineInv, aeval_X, lineHom, lift_coord, AlgHom.id_apply, lineForms,
        dite_eq_left j.2]
    exact DFunLike.congr_fun h x

/-- The homomorphism as a graded homomorphism. -/
def lineGraded : (ideal (X i : MvPolynomial Var.{u} K) (isHomogeneous_X K i)).quotientGrading →+*ᵍ
    grading (Rest i) K where
  toRingHom := (lineHom K i).toRingHom
  map_mem := by
    rintro d _ ⟨P, hP, rfl⟩
    refine ProjHypersurface.aeval_mem_of_isHomogeneous (grading (Rest i) K) (lineForms K i) (fun j ↦ ?_)
      (mem_grading.mp hP)
    by_cases hj : j = i
    · simp only [lineForms, ne_eq, hj, not_true_eq_false, dite_false]
      exact zero_mem _
    · simp only [lineForms, ne_eq, hj, not_false_eq_true, dite_true]
      exact X_mem_grading _

/-- A line is simply connected. -/
theorem isSimplyConnected_line [IsAlgClosed K] : IsSimplyConnected (line K i) := by
  have hirr := Proj.irrelevant_le_map_of_surjective' (lineGraded K i) (lineHom_bijective K i)
  have := Proj.isIso_map_of_bijective (lineGraded K i) (lineHom_bijective K i) hirr
  exact ProjectiveSpace.isSimplyConnected_of_iso (asIso (Proj.map (lineGraded K i) hirr))
    (ProjectiveSpace.isSimplyConnected_proj K (Rest i))

end Line

section Conic

variable (K : Type u) [Field K]

/-- The equation `x y - z²`. -/
def conicEqn : MvPolynomial Var.{u} K := X vx * X vy - X vz ^ 2

lemma conicEqn_isHomogeneous : (conicEqn K).IsHomogeneous 2 := by
  have h (i : Var.{u}) : (X i : MvPolynomial Var.{u} K).IsHomogeneous 1 := isHomogeneous_X K i
  exact (by simpa using (h vx).mul (h vy) : (X vx * X vy : MvPolynomial Var.{u} K).IsHomogeneous 2).sub
    (by simpa using (h vz).pow 2)

lemma conicEqn_ne_zero : conicEqn K ≠ 0 := by
  intro h
  have := congrArg (eval fun i : Var.{u} ↦ if i = vz then (1 : K) else 0) h
  simp [conicEqn] at this

lemma jacobianCondition_conicEqn : JacobianCondition (conicEqn K) := by
  have hx : (X vy : MvPolynomial Var.{u} K) ∈
      Ideal.span (insert (conicEqn K) (Set.range fun j ↦ pderiv j (conicEqn K))) := by
    have h : pderiv vx (conicEqn K) = X vy := by simp [conicEqn, pderiv_X]
    rw [← h]
    exact Ideal.subset_span (Set.mem_insert_of_mem _ ⟨vx, rfl⟩)
  have hy : (X vx : MvPolynomial Var.{u} K) ∈
      Ideal.span (insert (conicEqn K) (Set.range fun j ↦ pderiv j (conicEqn K))) := by
    have h : pderiv vy (conicEqn K) = X vx := by simp [conicEqn, pderiv_X]
    rw [← h]
    exact Ideal.subset_span (Set.mem_insert_of_mem _ ⟨vy, rfl⟩)
  refine forall_var ⟨1, by rwa [pow_one]⟩ ⟨1, by rwa [pow_one]⟩ ⟨2, ?_⟩
  have h := sub_mem (Ideal.mul_mem_left _ (X vx) hx)
    (Ideal.subset_span (Set.mem_insert (conicEqn K) (Set.range fun j ↦ pderiv j (conicEqn K))))
  convert h using 1
  rw [conicEqn]
  ring

/-- The conic `x y = z²`. -/
abbrev conic : Scheme.{u} := projHypersurface (conicEqn K) (conicEqn_isHomogeneous K)

/-- The conic is simply connected: it is a smooth curve of genus `0`. -/
theorem isSimplyConnected_conic [IsAlgClosed K] : IsSimplyConnected (conic K) := by
  have hJ := jacobianCondition_conicEqn K
  have h0 := conicEqn_ne_zero K
  have hirr := irreducible_of_jacobianCondition (conicEqn_isHomogeneous K) two_pos h0 hJ
  have := smooth_toSpec_of_jacobianCondition (conicEqn_isHomogeneous K) hJ
  have := isIntegral_of_jacobianCondition (conicEqn_isHomogeneous K) le_rfl h0 hJ
  have := ExposeX.PlaneCurve.smoothOfRelativeDimension_toSpec Equiv.ulift (conicEqn_isHomogeneous K) hirr
    le_rfl
  have hcon : ConnectedSpace (conic K) := inferInstance
  have hcurve := ExposeX.isCurve_of_smooth (toSpec (conicEqn K) (conicEqn_isHomogeneous K))
  have hg := genus_toSpec (conicEqn_isHomogeneous K) le_rfl h0 hJ
  obtain ⟨p⟩ : Nonempty (conic K) := inferInstance
  let Ω := AlgebraicClosure ((conic K).residueField p)
  let s : Spec (.of Ω) ⟶ conic K := ExposeV.geometricPointAt (conic K) p
  exact (isSimplyConnected_iff_subsingleton Ω s).2
    (ExposeX.subsingleton_etaleFundamentalGroup_of_genus_eq_zero K _ hg Ω s)

end Conic

section Equations

variable {R : Type u} [CommRing R]

/-- The equation `z (x y - z²) + π (x³ + y³)`. -/
def secantEqn (π : R) : MvPolynomial Var.{u} R :=
  X vz * (X vx * X vy - X vz ^ 2) + C π * (X vx ^ 3 + X vy ^ 3)

/-- The equation `y (x y - z²) + π x³`. -/
def tangentEqn (π : R) : MvPolynomial Var.{u} R :=
  X vy * (X vx * X vy - X vz ^ 2) + C π * X vx ^ 3

lemma secantEqn_isHomogeneous (π : R) : (secantEqn π).IsHomogeneous 3 := by
  have h (i : Var.{u}) : (X i : MvPolynomial Var.{u} R).IsHomogeneous 1 := isHomogeneous_X R i
  have h2 : (X vx * X vy - X vz ^ 2 : MvPolynomial Var.{u} R).IsHomogeneous 2 :=
    (by simpa using (h vx).mul (h vy) : (X vx * X vy : MvPolynomial Var.{u} R).IsHomogeneous 2).sub
      (by simpa using (h vz).pow 2)
  have h3 (i : Var.{u}) : (X i ^ 3 : MvPolynomial Var.{u} R).IsHomogeneous 3 := by
    simpa using (h i).pow 3
  exact ((h vz).mul h2).add (IsHomogeneous.C_mul ((h3 vx).add (h3 vy)) π)

lemma tangentEqn_isHomogeneous (π : R) : (tangentEqn π).IsHomogeneous 3 := by
  have h (i : Var.{u}) : (X i : MvPolynomial Var.{u} R).IsHomogeneous 1 := isHomogeneous_X R i
  have h2 : (X vx * X vy - X vz ^ 2 : MvPolynomial Var.{u} R).IsHomogeneous 2 :=
    (by simpa using (h vx).mul (h vy) : (X vx * X vy : MvPolynomial Var.{u} R).IsHomogeneous 2).sub
      (by simpa using (h vz).pow 2)
  exact ((h vy).mul h2).add (IsHomogeneous.C_mul (by simpa using (h vx).pow 3) π)

lemma map_secantEqn {R' : Type u} [CommRing R'] (φ : R →+* R') (π : R) :
    map φ (secantEqn π) = secantEqn (φ π) := by
  simp [secantEqn]

lemma map_tangentEqn {R' : Type u} [CommRing R'] (φ : R →+* R') (π : R) :
    map φ (tangentEqn π) = tangentEqn (φ π) := by
  simp [tangentEqn]

end Equations

section Derivatives

variable {K : Type u} [Field K] (π : K)

/-- The ideal of an equation and its derivatives. -/
abbrev jac (G : MvPolynomial Var.{u} K) : Ideal (MvPolynomial Var.{u} K) :=
  Ideal.span (insert G (Set.range fun j ↦ pderiv j G))

lemma pderiv_mem (G : MvPolynomial Var.{u} K) (i : Var.{u}) : pderiv i G ∈ jac G :=
  Ideal.subset_span (Set.mem_insert_of_mem _ ⟨i, rfl⟩)

lemma mem_of_C_mul_mem {I : Ideal (MvPolynomial Var.{u} K)} {c : K} (hc : c ≠ 0)
    {P : MvPolynomial Var.{u} K} (h : C c * P ∈ I) : P ∈ I := by
  have h1 := Ideal.mul_mem_left I (C c⁻¹) h
  rwa [← mul_assoc, ← C_mul, inv_mul_cancel₀ hc, C_1, one_mul] at h1

lemma secant_x : (X vy * X vz + 3 * C π * X vx ^ 2 : MvPolynomial Var.{u} K) ∈ jac (secantEqn π) := by
  have h : pderiv vx (secantEqn π) = X vy * X vz + 3 * C π * X vx ^ 2 := by
    simp [secantEqn, pderiv_X]
    ring
  rw [← h]
  exact pderiv_mem _ _

lemma secant_y : (X vx * X vz + 3 * C π * X vy ^ 2 : MvPolynomial Var.{u} K) ∈ jac (secantEqn π) := by
  have h : pderiv vy (secantEqn π) = X vx * X vz + 3 * C π * X vy ^ 2 := by
    simp [secantEqn, pderiv_X]
    ring
  rw [← h]
  exact pderiv_mem _ _

lemma secant_z : (X vx * X vy - 3 * X vz ^ 2 : MvPolynomial Var.{u} K) ∈ jac (secantEqn π) := by
  have h : pderiv vz (secantEqn π) = X vx * X vy - 3 * X vz ^ 2 := by
    simp [secantEqn, pderiv_X]
    ring
  rw [← h]
  exact pderiv_mem _ _

/-- `z⁴` is a combination of the derivatives, if `3` and `1 - 27 π²` are not zero. -/
lemma secant_z4 (h3 : (3 : K) ≠ 0) (hπ : 1 - 27 * π ^ 2 ≠ 0) :
    (X vz ^ 4 : MvPolynomial Var.{u} K) ∈ jac (secantEqn π) := by
  have a := secant_x π
  have b := secant_y π
  have c := secant_z π
  refine mem_of_C_mul_mem (mul_ne_zero h3 hπ) ?_
  have e : (C (3 * (1 - 27 * π ^ 2)) : MvPolynomial Var.{u} K) = 3 * (1 - 27 * C π ^ 2) := by
    simp [map_ofNat]
  rw [e]
  have h := add_mem (add_mem (Ideal.mul_mem_left _ (X vx * X vz + 3 * C π * X vy ^ 2 - 3 * C π * X vy ^ 2) a)
    (Ideal.mul_mem_left _ (-(3 * C π * X vx ^ 2)) b))
    (Ideal.mul_mem_left _ (9 * C π ^ 2 * (X vx * X vy + 3 * X vz ^ 2) - X vz ^ 2) c)
  convert h using 1
  ring

lemma jacobianCondition_secantEqn (h3 : (3 : K) ≠ 0) (hπ : π ≠ 0) (hπ' : 1 - 27 * π ^ 2 ≠ 0) :
    JacobianCondition (secantEqn π) := by
  have a := secant_x π
  have b := secant_y π
  have c := secant_z π
  have e : (C (3 * π * (1 - 27 * π ^ 2)) : MvPolynomial Var.{u} K) =
      3 * C π * (1 - 27 * C π ^ 2) := by simp [map_ofNat]
  have hne : 3 * π * (1 - 27 * π ^ 2) ≠ 0 := mul_ne_zero (mul_ne_zero h3 hπ) hπ'
  refine forall_var ⟨4, mem_of_C_mul_mem hne ?_⟩ ⟨4, mem_of_C_mul_mem hne ?_⟩ ⟨4, secant_z4 π h3 hπ'⟩
  · rw [e]
    have h := add_mem (add_mem (Ideal.mul_mem_left _ (X vx ^ 2 + 9 * C π *
      (X vy * X vz + 3 * C π * X vx ^ 2 - 6 * C π * X vx ^ 2)) a)
      (Ideal.mul_mem_left _ (-(3 * X vz ^ 2)) b)) (Ideal.mul_mem_left _ (-(X vx * X vz)) c)
    convert h using 1
    ring
  · rw [e]
    have h := add_mem (add_mem (Ideal.mul_mem_left _ (X vy ^ 2 + 9 * C π *
      (X vx * X vz + 3 * C π * X vy ^ 2 - 6 * C π * X vy ^ 2)) b)
      (Ideal.mul_mem_left _ (-(3 * X vz ^ 2)) a)) (Ideal.mul_mem_left _ (-(X vy * X vz)) c)
    convert h using 1
    ring

lemma secantEqn_ne_zero : secantEqn π ≠ 0 := by
  intro h
  have := congrArg (eval fun i : Var.{u} ↦ if i = vz then (1 : K) else 0) h
  simp [secantEqn] at this

lemma tangent_x : (X vy ^ 2 + 3 * C π * X vx ^ 2 : MvPolynomial Var.{u} K) ∈ jac (tangentEqn π) := by
  have h : pderiv vx (tangentEqn π) = X vy ^ 2 + 3 * C π * X vx ^ 2 := by
    simp [tangentEqn, pderiv_X]
    ring
  rw [← h]
  exact pderiv_mem _ _

lemma tangent_y : (2 * X vx * X vy - X vz ^ 2 : MvPolynomial Var.{u} K) ∈ jac (tangentEqn π) := by
  have h : pderiv vy (tangentEqn π) = 2 * X vx * X vy - X vz ^ 2 := by
    simp [tangentEqn, pderiv_X]
    ring
  rw [← h]
  exact pderiv_mem _ _

lemma tangent_z : (-(2 * X vy * X vz) : MvPolynomial Var.{u} K) ∈ jac (tangentEqn π) := by
  have h : pderiv vz (tangentEqn π) = -(2 * X vy * X vz) := by
    simp [tangentEqn, pderiv_X]
    ring
  rw [← h]
  exact pderiv_mem _ _

lemma jacobianCondition_tangentEqn (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (hπ : π ≠ 0) :
    JacobianCondition (tangentEqn π) := by
  have a := tangent_x π
  have b := tangent_y π
  have c := tangent_z π
  have e2 : (C 2 : MvPolynomial Var.{u} K) = 2 := map_ofNat C 2
  have e3 : (C 3 : MvPolynomial Var.{u} K) = 3 := map_ofNat C 3
  -- `z³` and `y⁴`
  have hz : (X vz ^ 3 : MvPolynomial Var.{u} K) ∈ jac (tangentEqn π) := by
    have h := add_mem (Ideal.mul_mem_left _ (-X vx) c) (Ideal.mul_mem_left _ (-X vz) b)
    convert h using 1
    ring
  have hyz : (X vy * X vz : MvPolynomial Var.{u} K) ∈ jac (tangentEqn π) := by
    refine mem_of_C_mul_mem h2 ?_
    rw [e2]
    have h := neg_mem c
    convert h using 1
    ring
  have hy : (X vy ^ 4 : MvPolynomial Var.{u} K) ∈ jac (tangentEqn π) := by
    refine mem_of_C_mul_mem (mul_ne_zero h2 h2) ?_
    rw [C_mul, e2]
    have h := sub_mem (sub_mem (Ideal.mul_mem_left _ (4 * X vy ^ 2) a)
      (Ideal.mul_mem_left _ (3 * C π * (2 * X vx * X vy + X vz ^ 2)) b))
      (Ideal.mul_mem_left _ (3 * C π * X vz) hz)
    convert h using 1
    ring
  refine forall_var ⟨4, ?_⟩ ⟨4, hy⟩ ⟨3, hz⟩
  refine mem_of_C_mul_mem (mul_ne_zero (mul_ne_zero h3 hπ) (mul_ne_zero h3 hπ)) ?_
  have h := sub_mem (Ideal.mul_mem_left _ (3 * C π * X vx ^ 2 - X vy ^ 2) a)
    (Ideal.mul_mem_left _ (-1) hy)
  convert h using 1
  simp only [C_mul, e3]
  ring

lemma tangentEqn_ne_zero : tangentEqn π ≠ 0 := by
  intro h
  have := congrArg (eval fun i : Var.{u} ↦ if i = vx then (0 : K) else 1) h
  simp [tangentEqn] at this

/-- The equation `z (x y - z²)` has no multiple factor. -/
lemma squarefree_secantEqn (h3 : (3 : K) ≠ 0) : Squarefree (secantEqn (0 : K)) := by
  refine squarefree_of_isRelPrime (a := X vz ^ 4) (secant_z4 0 h3 (by simp)) (secant_z 0)
    (isRelPrime_X_pow 4 ?_)
  rintro ⟨Q, hQ⟩
  have := congrArg (eval fun i : Var.{u} ↦ if i = vz then (0 : K) else 1) hQ
  simp at this

/-- The equation `y (x y - z²)` has no multiple factor. -/
lemma squarefree_tangentEqn : Squarefree (tangentEqn (0 : K)) := by
  have a := tangent_x (0 : K)
  have b := tangent_y (0 : K)
  have a' : (X vy ^ 2 : MvPolynomial Var.{u} K) ∈ jac (tangentEqn (0 : K)) := by simpa using a
  refine squarefree_of_isRelPrime a' b (isRelPrime_X_pow 2 ?_)
  rintro ⟨Q, hQ⟩
  have := congrArg (eval fun i : Var.{u} ↦ if i = vz then (1 : K) else 0) hQ
  simp at this

end Derivatives

section SpecialFibres

variable (K : Type u) [Field K]

lemma secantEqn_zero : secantEqn (0 : K) = X vz * conicEqn K := by simp [secantEqn, conicEqn]

lemma tangentEqn_zero : tangentEqn (0 : K) = X vy * conicEqn K := by simp [tangentEqn, conicEqn]

/-- The conic and the line that meet in two points: `z (x y - z²) = 0`. -/
abbrev secantCurve : Scheme.{u} := projHypersurface (secantEqn (0 : K)) (secantEqn_isHomogeneous 0)

/-- The conic and the tangent line: `y (x y - z²) = 0`. -/
abbrev tangentCurve : Scheme.{u} := projHypersurface (tangentEqn (0 : K)) (tangentEqn_isHomogeneous 0)

/-- The product of two coordinates, at a point of the conic where the third one is zero. -/
lemma mk_mul_mem {G : MvPolynomial Var.{u} K} {d : ℕ} (hG : G.IsHomogeneous d) {p : projHypersurface G hG}
    (h : Ideal.Quotient.mk (ideal G hG).toIdeal (conicEqn K) ∈ p.asHomogeneousIdeal) :
    coord hG vz ∈ p.asHomogeneousIdeal ↔ coord hG vx * coord hG vy ∈ p.asHomogeneousIdeal := by
  have h1 : Ideal.Quotient.mk (ideal G hG).toIdeal (conicEqn K) =
      coord hG vx * coord hG vy - coord hG vz ^ 2 := by
    rw [conicEqn, map_sub, map_mul, map_pow]
    rfl
  rw [h1] at h
  constructor
  · intro hz
    have := p.asHomogeneousIdeal.toIdeal.add_mem h (Ideal.pow_mem_of_mem _ hz 2 two_pos)
    rwa [sub_add_cancel] at this
  · intro hxy
    refine p.isPrime.mem_of_pow_mem 2 ?_
    have := p.asHomogeneousIdeal.toIdeal.sub_mem hxy h
    rwa [sub_sub_cancel] at this

section Tangent

/-- The line and the conic of the tangent curve. -/
abbrev tangentLine : line K vy ⟶ tangentCurve K :=
  component (isHomogeneous_X K vy) (tangentEqn_isHomogeneous 0) ⟨conicEqn K, tangentEqn_zero K⟩

/-- The line and the conic of the tangent curve. -/
abbrev tangentConic : conic K ⟶ tangentCurve K :=
  component (conicEqn_isHomogeneous K) (tangentEqn_isHomogeneous 0)
    ⟨X vy, (tangentEqn_zero K).trans (mul_comm _ _)⟩

/-- The point where the line touches the conic. -/
def contact : tangentCurve K :=
  vertex (tangentEqn_isHomogeneous 0) vx (by simp [tangentEqn])

lemma tangent_inter : Set.range (tangentLine K) ∩ Set.range (tangentConic K) = {contact K} := by
  ext p
  rw [Set.mem_inter_iff, mem_range_component _ _ one_pos, mem_range_component _ _ two_pos,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨hy, hc⟩
    have hz := (mk_mul_mem K (tangentEqn_isHomogeneous (0 : K)) hc).mpr (Ideal.mul_mem_left _ _ hy)
    refine eq_vertex _ vx _ p (forall_var (fun h ↦ (h rfl).elim) (fun _ ↦ hy) fun _ ↦ hz)
  · rintro rfl
    have hv (j : Var.{u}) (hj : j ≠ vx) := coord_mem_vertex (tangentEqn_isHomogeneous (0 : K)) vx
      (by simp [tangentEqn]) hj
    refine ⟨hv vy (by simp), ?_⟩
    have h1 : Ideal.Quotient.mk (ideal (tangentEqn (0 : K)) (tangentEqn_isHomogeneous 0)).toIdeal
        (conicEqn K) = coord (tangentEqn_isHomogeneous (0 : K)) vx *
          coord (tangentEqn_isHomogeneous (0 : K)) vy - coord (tangentEqn_isHomogeneous (0 : K)) vz ^ 2 := by
      rw [conicEqn, map_sub, map_mul, map_pow]
      rfl
    rw [h1]
    exact Ideal.sub_mem (contact K).asHomogeneousIdeal.toIdeal (Ideal.mul_mem_left _ _ (hv vy (by simp)))
      (Ideal.pow_mem_of_mem _ (hv vz (by simp)) 2 two_pos)

/-- **X.2.5.** A conic and a tangent line: the curve is simply connected. -/
theorem isSimplyConnected_tangentCurve [IsAlgClosed K] : IsSimplyConnected (tangentCurve K) :=
  isSimplyConnected_of_union (tangentLine K) (tangentConic K) (isSimplyConnected_line K vy)
    (isSimplyConnected_conic K)
    (range_component_union _ _ _ one_pos two_pos _ _ (tangentEqn_zero K).dvd) (contact K)
    (tangent_inter K)

end Tangent

section Secant

/-- The line and the conic of the secant curve. -/
abbrev secantLine : line K vz ⟶ secantCurve K :=
  component (isHomogeneous_X K vz) (secantEqn_isHomogeneous 0) ⟨conicEqn K, secantEqn_zero K⟩

/-- The line and the conic of the secant curve. -/
abbrev secantConic : conic K ⟶ secantCurve K :=
  component (conicEqn_isHomogeneous K) (secantEqn_isHomogeneous 0)
    ⟨X vz, (secantEqn_zero K).trans (mul_comm _ _)⟩

/-- A point where the line meets the conic: `(1 : 0 : 0)`. -/
def meet₀ : secantCurve K :=
  vertex (secantEqn_isHomogeneous 0) vx (by simp [secantEqn])

/-- A point where the line meets the conic: `(0 : 1 : 0)`. -/
def meet₁ : secantCurve K :=
  vertex (secantEqn_isHomogeneous 0) vy (by simp [secantEqn])

lemma meet_ne : meet₀ K ≠ meet₁ K := by
  intro h
  have h1 := coord_mem_vertex (secantEqn_isHomogeneous (0 : K)) vx (by simp [secantEqn])
    (show vy ≠ vx by simp)
  have h2 : coord (secantEqn_isHomogeneous (0 : K)) vy ∈ (meet₁ K).asHomogeneousIdeal := by
    rw [← h]
    exact h1
  have h3 := (mem_vertex (secantEqn_isHomogeneous (0 : K)) vy (by simp [secantEqn])
    (coord_mem _ vy) one_pos).mp h2
  rw [vertexHom_coord, Pi.single_eq_same] at h3
  exact one_ne_zero h3

lemma secant_inter : Set.range (secantLine K) ∩ Set.range (secantConic K) = {meet₀ K, meet₁ K} := by
  ext p
  rw [Set.mem_inter_iff, mem_range_component _ _ one_pos, mem_range_component _ _ two_pos,
    Set.mem_insert_iff, Set.mem_singleton_iff]
  have h1 : Ideal.Quotient.mk (ideal (secantEqn (0 : K)) (secantEqn_isHomogeneous 0)).toIdeal
      (conicEqn K) = coord (secantEqn_isHomogeneous (0 : K)) vx *
        coord (secantEqn_isHomogeneous (0 : K)) vy - coord (secantEqn_isHomogeneous (0 : K)) vz ^ 2 := by
    rw [conicEqn, map_sub, map_mul, map_pow]
    rfl
  constructor
  · rintro ⟨hz, hc⟩
    have hxy := (mk_mul_mem K (secantEqn_isHomogeneous (0 : K)) hc).mp hz
    rcases p.isPrime.mem_or_mem hxy with hx | hy
    · exact Or.inr (eq_vertex _ vy _ p (forall_var (fun _ ↦ hx) (fun h ↦ (h rfl).elim) fun _ ↦ hz))
    · exact Or.inl (eq_vertex _ vx _ p (forall_var (fun h ↦ (h rfl).elim) (fun _ ↦ hy) fun _ ↦ hz))
  · rw [h1]
    rintro (rfl | rfl)
    · have hv (j : Var.{u}) (hj : j ≠ vx) := coord_mem_vertex (secantEqn_isHomogeneous (0 : K)) vx
        (by simp [secantEqn]) hj
      exact ⟨hv vz (by simp), Ideal.sub_mem (meet₀ K).asHomogeneousIdeal.toIdeal
        (Ideal.mul_mem_left _ _ (hv vy (by simp))) (Ideal.pow_mem_of_mem _ (hv vz (by simp)) 2 two_pos)⟩
    · have hv (j : Var.{u}) (hj : j ≠ vy) := coord_mem_vertex (secantEqn_isHomogeneous (0 : K)) vy
        (by simp [secantEqn]) hj
      exact ⟨hv vz (by simp), Ideal.sub_mem (meet₁ K).asHomogeneousIdeal.toIdeal
        (Ideal.mul_mem_right _ _ (hv vx (by simp))) (Ideal.pow_mem_of_mem _ (hv vz (by simp)) 2 two_pos)⟩

/-- **X.2.5.** A conic and a line that meet in two points: the fundamental group is the free profinite
group on one generator, i.e. `ẑ`. -/
theorem nonempty_freeProfiniteGroup_equiv_secantCurve [IsAlgClosed K] (Ω : Type u) [Field Ω]
    [IsSepClosed Ω] (t : Spec (.of Ω) ⟶ secantCurve K) :
    Nonempty (ExposeIX.FreeProfiniteGroup (ULift.{u} (Fin 1)) ≃ₜ*
      ExposeV.etaleFundamentalGroup Ω t) := by
  have hp : IsProper (secantLine K ≫ toSpec (secantEqn (0 : K)) (secantEqn_isHomogeneous 0)) := by
    rw [component_toSpec]
    infer_instance
  exact nonempty_freeProfiniteGroup_equiv_of_union
    (toSpec (secantEqn (0 : K)) (secantEqn_isHomogeneous 0)) (secantLine K) (secantConic K)
    (isSimplyConnected_line K vz) (isSimplyConnected_conic K)
    (range_component_union _ _ _ one_pos two_pos _ _ (secantEqn_zero K).dvd) (meet₀ K) (meet₁ K)
    (meet_ne K) (secant_inter K) (isClosed_vertex _ _ _) (isClosed_vertex _ _ _) Ω t

/-- The secant curve is connected. -/
lemma connectedSpace_secantCurve [IsAlgClosed K] : ConnectedSpace (secantCurve K) := by
  have c₁ := (isSimplyConnected_line K vz).1
  have c₂ := (isSimplyConnected_conic K).1
  have h0 : meet₀ K ∈ Set.range (secantLine K) ∩ Set.range (secantConic K) := by
    rw [secant_inter]
    exact Or.inl rfl
  rw [connectedSpace_iff_univ, ← range_component_union (isHomogeneous_X K vz)
    (secantEqn_isHomogeneous 0) (conicEqn_isHomogeneous K) one_pos two_pos
    ⟨conicEqn K, secantEqn_zero K⟩ ⟨X vz, (secantEqn_zero K).trans (mul_comm _ _)⟩
    (secantEqn_zero K).dvd]
  exact (isConnected_range (secantLine K).continuous).union ⟨meet₀ K, h0⟩
    (isConnected_range (secantConic K).continuous)

end Secant

end SpecialFibres

section Families

variable {A : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] {π : A}

omit [IsDomain A] [IsDiscreteValuationRing A] in
lemma ofNat_ne_zero_of_isUnit {n : ℕ} (h : IsUnit (n : A)) {K : Type u} [Field K] (φ : A →+* K) :
    (n : K) ≠ 0 := by
  have := (h.map φ).ne_zero
  rwa [map_natCast] at this

/-- The family `y (x y - z²) + π x³ = 0`. -/
abbrev tangentFamily (π : A) : projHypersurface (tangentEqn π) (tangentEqn_isHomogeneous π) ⟶
    Spec (.of A) :=
  toSpec (tangentEqn π) (tangentEqn_isHomogeneous π)

/-- The family `z (x y - z²) + π (x³ + y³) = 0`. -/
abbrev secantFamily (π : A) : projHypersurface (secantEqn π) (secantEqn_isHomogeneous π) ⟶
    Spec (.of A) :=
  toSpec (secantEqn π) (secantEqn_isHomogeneous π)

/-- **X.2.5: an elliptic curve that degenerates to two tangent rational curves.** Let `A` be a discrete
valuation ring in which `2` and `3` are units, with uniformizer `π`. The family of cubics
`y (x y - z²) + π x³ = 0` is proper and separable with geometrically connected fibres. The generic fibre
over an algebraically closed field is a smooth curve of genus `1`, and it is not simply connected. The
special fibre over an algebraically closed field consists of a conic and a tangent line, and it is simply
connected. -/
theorem tangentDegeneration (hπ : Irreducible π) (h2 : IsUnit (2 : A)) (h3 : IsUnit (3 : A)) :
    IsProper (tangentFamily π) ∧ ExposeX.IsSeparable (tangentFamily π) ∧
      GeometricallyConnected (tangentFamily π) ∧
      (∀ (K : Type u) [Field K] [IsAlgClosed K] (φ : A →+* K), Function.Injective φ →
        Smooth (toSpec (map φ (tangentEqn π)) (isHomogeneous_map φ (tangentEqn_isHomogeneous π))) ∧
        IsIntegral (fibre (tangentEqn_isHomogeneous π) φ) ∧
        AlgebraicGeometry.genus
          (toSpec (map φ (tangentEqn π)) (isHomogeneous_map φ (tangentEqn_isHomogeneous π))) = 1 ∧
        ¬ IsSimplyConnected (fibre (tangentEqn_isHomogeneous π) φ)) ∧
      ∀ (K : Type u) [Field K] [IsAlgClosed K] (φ : A →+* K), ¬ Function.Injective φ →
        Nonempty (fibre (tangentEqn_isHomogeneous π) φ ≅ tangentCurve K) ∧
        IsSimplyConnected (fibre (tangentEqn_isHomogeneous π) φ) := by
  have hsc : ∀ (K : Type u) [Field K] [IsAlgClosed K] (φ : A →+* K), ¬ Function.Injective φ →
      Nonempty (fibre (tangentEqn_isHomogeneous π) φ ≅ tangentCurve K) ∧
        IsSimplyConnected (fibre (tangentEqn_isHomogeneous π) φ) := by
    intro K _ _ φ hφ
    obtain ⟨e⟩ : Nonempty (fibre (tangentEqn_isHomogeneous π) φ ≅ tangentCurve K) :=
      nonempty_iso_of_eq _ _ (by rw [map_tangentEqn, map_uniformizer_eq_zero hπ φ hφ])
    exact ⟨⟨e⟩, ProjectiveSpace.isSimplyConnected_of_iso e.symm (isSimplyConnected_tangentCurve K)⟩
  obtain ⟨e1, e2, e3, e4⟩ := planeDegeneration (tangentEqn_isHomogeneous π) le_rfl
    (fun K _ φ hφ ↦ by
      rw [map_tangentEqn]
      refine ⟨tangentEqn_ne_zero _, jacobianCondition_tangentEqn _
        (by simpa using ofNat_ne_zero_of_isUnit (n := 2) (by simpa using h2) φ)
        (by simpa using ofNat_ne_zero_of_isUnit (n := 3) (by simpa using h3) φ)
        fun h ↦ hπ.ne_zero (hφ ?_)⟩
      rw [h, map_zero])
    (fun K _ φ hφ ↦ by
      rw [map_tangentEqn, map_uniformizer_eq_zero hπ φ hφ]
      exact squarefree_tangentEqn)
    (fun K _ _ φ hφ ↦ (hsc K φ hφ).2.1)
  exact ⟨e1, e2, e3, e4, hsc⟩

/-- **X.2.5.** In the family of `tangentDegeneration`, no homomorphism from the fundamental group of a
geometric generic fibre to that of a geometric special fibre is injective. This applies to the
specialization homomorphism of X.2.4. -/
theorem not_injective_tangentDegeneration (hπ : Irreducible π) (h2 : IsUnit (2 : A))
    (h3 : IsUnit (3 : A)) {K₀ K₁ : Type u} [Field K₀] [IsAlgClosed K₀] [Field K₁] [IsAlgClosed K₁]
    (φ₀ : A →+* K₀) (φ₁ : A →+* K₁) (h₀ : ¬ Function.Injective φ₀) (h₁ : Function.Injective φ₁)
    (a₀ : Spec (.of K₀) ⟶ fibre (tangentEqn_isHomogeneous π) φ₀)
    (a₁ : Spec (.of K₁) ⟶ fibre (tangentEqn_isHomogeneous π) φ₁)
    (sp : ExposeV.etaleFundamentalGroup K₁ a₁ →* ExposeV.etaleFundamentalGroup K₀ a₀) :
    ¬ Function.Injective sp := by
  obtain ⟨-, -, -, h4, h5⟩ := tangentDegeneration hπ h2 h3
  intro hinj
  have hc₀ := (h5 K₀ φ₀ h₀).2.1
  have hint := (h4 K₁ φ₁ h₁).2.1
  have hs := (isSimplyConnected_iff_subsingleton K₀ a₀).1 (h5 K₀ φ₀ h₀).2
  exact (h4 K₁ φ₁ h₁).2.2.2 ((isSimplyConnected_iff_subsingleton K₁ a₁).2 hinj.subsingleton)

lemma one_sub_ne_zero (hπ : Irreducible π) {K : Type u} [Field K] (φ : A →+* K) :
    1 - 27 * φ π ^ 2 ≠ 0 := by
  have h : IsUnit (1 - 27 * π ^ 2) := by
    by_contra hn
    have h1 : 1 - 27 * π ^ 2 ∈ IsLocalRing.maximalIdeal A := (IsLocalRing.mem_maximalIdeal _).mpr hn
    have h2 : π ∈ IsLocalRing.maximalIdeal A := (IsLocalRing.mem_maximalIdeal _).mpr hπ.not_isUnit
    have h3 : (1 : A) ∈ IsLocalRing.maximalIdeal A := by
      have := add_mem h1 (Ideal.mul_mem_left _ 27 (Ideal.pow_mem_of_mem _ h2 2 two_pos))
      rwa [sub_add_cancel] at this
    exact (IsLocalRing.mem_maximalIdeal _).mp h3 isUnit_one
  have h1 := (h.map φ).ne_zero
  rwa [map_sub, map_one, map_mul, map_pow, map_ofNat] at h1

omit [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] in
/-- A continuous bijective homomorphism of compact Hausdorff groups is an isomorphism. -/
def continuousMulEquivOfBijective {G H : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] [Group H]
    [TopologicalSpace H] [T2Space H] (φ : G →* H) (hφ : Continuous φ) (hb : Function.Bijective φ) :
    G ≃ₜ* H :=
  { MulEquiv.ofBijective φ hb with
    continuous_toFun := hφ
    continuous_invFun := (hφ.homeoOfEquivCompactToT2 (f := Equiv.ofBijective φ hb)).symm.continuous }

/-- **X.2.5: an elliptic curve that degenerates to two rational curves that meet in two points.** Let `A`
be a discrete valuation ring in which `3` is a unit, with uniformizer `π`. The family of cubics
`z (x y - z²) + π (x³ + y³) = 0` is proper and separable with geometrically connected fibres. The generic
fibre over an algebraically closed field is a smooth curve of genus `1`, and it is not simply connected. The
special fibre over an algebraically closed field consists of a conic and a line that meet in two points, and
its fundamental group is the free profinite group on one generator, i.e. `ẑ`. -/
theorem secantDegeneration (hπ : Irreducible π) (h3 : IsUnit (3 : A)) :
    IsProper (secantFamily π) ∧ ExposeX.IsSeparable (secantFamily π) ∧
      GeometricallyConnected (secantFamily π) ∧
      (∀ (K : Type u) [Field K] [IsAlgClosed K] (φ : A →+* K), Function.Injective φ →
        Smooth (toSpec (map φ (secantEqn π)) (isHomogeneous_map φ (secantEqn_isHomogeneous π))) ∧
        IsIntegral (fibre (secantEqn_isHomogeneous π) φ) ∧
        AlgebraicGeometry.genus
          (toSpec (map φ (secantEqn π)) (isHomogeneous_map φ (secantEqn_isHomogeneous π))) = 1 ∧
        ¬ IsSimplyConnected (fibre (secantEqn_isHomogeneous π) φ)) ∧
      ∀ (K : Type u) [Field K] [IsAlgClosed K] (φ : A →+* K), ¬ Function.Injective φ →
        Nonempty (fibre (secantEqn_isHomogeneous π) φ ≅ secantCurve K) ∧
        ∀ (Ω : Type u) [Field Ω] [IsSepClosed Ω] (t : Spec (.of Ω) ⟶ fibre (secantEqn_isHomogeneous π) φ),
          Nonempty (ExposeIX.FreeProfiniteGroup (ULift.{u} (Fin 1)) ≃ₜ*
            ExposeV.etaleFundamentalGroup Ω t) := by
  have hiso : ∀ (K : Type u) [Field K] [IsAlgClosed K] (φ : A →+* K), ¬ Function.Injective φ →
      Nonempty (fibre (secantEqn_isHomogeneous π) φ ≅ secantCurve K) := fun K _ _ φ hφ ↦
    nonempty_iso_of_eq _ _ (by rw [map_secantEqn, map_uniformizer_eq_zero hπ φ hφ])
  obtain ⟨e1, e2, e3, e4⟩ := planeDegeneration (secantEqn_isHomogeneous π) le_rfl
    (fun K _ φ hφ ↦ by
      rw [map_secantEqn]
      refine ⟨secantEqn_ne_zero _, jacobianCondition_secantEqn _
        (by simpa using ofNat_ne_zero_of_isUnit (n := 3) (by simpa using h3) φ)
        (fun h ↦ hπ.ne_zero (hφ ?_)) (one_sub_ne_zero hπ φ)⟩
      rw [h, map_zero])
    (fun K _ φ hφ ↦ by
      rw [map_secantEqn, map_uniformizer_eq_zero hπ φ hφ]
      exact squarefree_secantEqn (by simpa using ofNat_ne_zero_of_isUnit (n := 3) (by simpa using h3) φ))
    (fun K _ _ φ hφ ↦ by
      obtain ⟨e⟩ := hiso K φ hφ
      exact (Scheme.homeoOfIso e).connectedSpace_iff.mpr (connectedSpace_secantCurve K))
  refine ⟨e1, e2, e3, e4, fun K _ _ φ hφ ↦ ⟨hiso K φ hφ, fun Ω _ _ t ↦ ?_⟩⟩
  obtain ⟨e⟩ := hiso K φ hφ
  obtain ⟨E⟩ := nonempty_freeProfiniteGroup_equiv_secantCurve K Ω (t ≫ e.hom)
  have : ConnectedSpace (secantCurve K) := connectedSpace_secantCurve K
  have hb := ExposeIX.bijective_etaleFundamentalGroup_map_of_isFinite e.hom Ω t
  exact ⟨E.trans (continuousMulEquivOfBijective _
    (ExposeV.etaleFundamentalGroup.continuous_map Ω e.hom t) hb).symm⟩

/-- **X.2.5.** In the family of `secantDegeneration`, a continuous surjective homomorphism from the
fundamental group of a geometric generic fibre to that of a geometric special fibre is not injective. This
applies to the specialization homomorphism of X.2.4, which is continuous and surjective.

For `n = 3` the first group has `9` homomorphisms to the cyclic group of order `n`, and the second one has
`3`. -/
theorem not_injective_secantDegeneration (hπ : Irreducible π) (h3 : IsUnit (3 : A)) {K₀ K₁ : Type u}
    [Field K₀] [IsAlgClosed K₀] [Field K₁] [IsAlgClosed K₁] (φ₀ : A →+* K₀) (φ₁ : A →+* K₁)
    (h₀ : ¬ Function.Injective φ₀) (h₁ : Function.Injective φ₁)
    (a₀ : Spec (.of K₀) ⟶ fibre (secantEqn_isHomogeneous π) φ₀)
    (a₁ : Spec (.of K₁) ⟶ fibre (secantEqn_isHomogeneous π) φ₁)
    (sp : ExposeV.etaleFundamentalGroup K₁ a₁ →* ExposeV.etaleFundamentalGroup K₀ a₀)
    (hc : Continuous sp) (hs : Function.Surjective sp) : ¬ Function.Injective sp := by
  intro hinj
  obtain ⟨E⟩ := ((secantDegeneration hπ h3).2.2.2.2 K₀ φ₀ h₀).2 K₀ a₀
  let e := (continuousMulEquivOfBijective sp hc ⟨hinj, hs⟩).trans E.symm
  let C := ULift.{u} (Multiplicative (ZMod 3))
  let _ : TopologicalSpace C := ⊥
  have : DiscreteTopology C := ⟨rfl⟩
  have hK : ((3 : ℕ) : K₁) ≠ 0 := ofNat_ne_zero_of_isUnit (n := 3) (by simpa using h3) φ₁
  have h9 : Nat.card {ρ : ExposeV.etaleFundamentalGroup K₁ a₁ →* C // Continuous ρ} = 9 := by
    have hJ : JacobianCondition (map φ₁ (secantEqn π)) := by
      rw [map_secantEqn]
      refine jacobianCondition_secantEqn _ (by simpa using hK) (fun h ↦ hπ.ne_zero (h₁ ?_))
        (one_sub_ne_zero hπ φ₁)
      rw [h, map_zero]
    have h0 : map φ₁ (secantEqn π) ≠ 0 := by
      rw [map_secantEqn]
      exact secantEqn_ne_zero _
    exact natCard_monoidHom (isHomogeneous_map φ₁ (secantEqn_isHomogeneous π)) (by norm_num) h0 hJ 3 hK C
      MulEquiv.ulift K₁ a₁
  have hcardC : Nat.card C = 3 := by
    rw [Nat.card_congr (Equiv.ulift.trans Multiplicative.toAdd), Nat.card_zmod]
  have : Finite C := Finite.of_equiv _ (Equiv.ulift.trans Multiplicative.toAdd).symm
  -- a homomorphism is determined by the image of the generator
  let g : ExposeV.etaleFundamentalGroup K₁ a₁ := e.symm (ExposeIX.FreeProfiniteGroup.of ⟨0⟩)
  have hinj' : Function.Injective
      fun ρ : {ρ : ExposeV.etaleFundamentalGroup K₁ a₁ →* C // Continuous ρ} ↦ ρ.1 g := by
    rintro ⟨ρ, hρ⟩ ⟨ρ', hρ'⟩ h
    let r : ExposeIX.FreeProfiniteGroup (ULift.{u} (Fin 1)) →ₜ* C :=
      ⟨ρ.comp e.symm.toMulEquiv.toMonoidHom, hρ.comp e.symm.continuous⟩
    let r' : ExposeIX.FreeProfiniteGroup (ULift.{u} (Fin 1)) →ₜ* C :=
      ⟨ρ'.comp e.symm.toMulEquiv.toMonoidHom, hρ'.comp e.symm.continuous⟩
    have hr : r = r' := ExposeIX.FreeProfiniteGroup.hom_ext fun x ↦ by
      obtain ⟨x⟩ := x
      obtain rfl : x = 0 := Subsingleton.elim _ _
      exact h
    refine Subtype.ext (MonoidHom.ext fun y ↦ ?_)
    have := DFunLike.congr_fun hr (e y)
    change ρ (e.symm (e y)) = ρ' (e.symm (e y)) at this
    rwa [e.symm_apply_apply] at this
  have h39 := Nat.card_le_card_of_injective _ hinj'
  rw [h9, hcardC] at h39
  omega

end Families

end SGA.SGA1.ExposeXI.ConicAndLine
