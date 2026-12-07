/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.CommAlg.HenselianGroupLike
import SGA.Foundations.StrictHenselization
import SGA.SGA3.ExposeIX.Algebraization
import SGA.SGA3.ExposeX.SeparablyClosed

/-!
# SGA 3, Exposé X, 4.6 for finite groups: strictly henselian local rings

* `isDiagonalizable_of_isFinite`: over a strictly henselian local ring, every finite group of multiplicative type is diagonalizable.

Proof: let `N = Spec B`. Over the residue field, `N` is `D(Q)`, and the elements of `Q` form a basis of group-like elements. They lift to a
basis of `B` by group-like elements, because the ring is henselian (`HopfAlgebra.exists_basis_isGroupLike`).
-/

set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open MonObj SGA.SGA3.ExposeVIII SGA.SGA3.ExposeIX GroupScheme GroupPoints IsLocalRing
open scoped TensorProduct

namespace SGA.SGA3.ExposeX

section Split

variable {R : Type u} [CommRing R] {B : Type u} [CommRing B] [HopfAlgebra R B]

/-- If `B` is isomorphic to a group algebra as a bialgebra, the group `Spec B` is diagonalizable. -/
lemma isSplitBy_of_bijective {N : Type u} [CommGroup N] (φ : MonoidAlgebra R N →ₐc[R] B) (hφ : Function.Bijective φ) :
    IsSplitBy (specGrp R B) N := by
  let ψ : MonoidAlgebra R N →ₐ[R] B := φ
  let v : (Spec (.of B)).asOver (Spec (.of R)) ⟶ (specGrp R (MonoidAlgebra R N)).X := specPt ψ
  have hcom : (Bialgebra.comulAlgHom R B).comp ψ =
      (Algebra.TensorProduct.lift ((Algebra.TensorProduct.includeLeft : B →ₐ[R] B ⊗[R] B).comp ψ)
        (Algebra.TensorProduct.includeRight.comp ψ) fun _ _ ↦ Commute.all _ _).comp (Bialgebra.comulAlgHom R (MonoidAlgebra R N)) := by
    have h1 : Algebra.TensorProduct.lift ((Algebra.TensorProduct.includeLeft : B →ₐ[R] B ⊗[R] B).comp ψ)
        (Algebra.TensorProduct.includeRight.comp ψ) (fun _ _ ↦ Commute.all _ _) = Algebra.TensorProduct.map ψ ψ := by
      ext x <;> simp
    rw [h1]
    refine AlgHom.ext fun x ↦ ?_
    exact (CoalgHomClass.map_comp_comul_apply φ x).symm
  have hv : IsMonHom v := isMonHom_of_pt_comul v (by
    change pt (algPoints (specGrp R (MonoidAlgebra R N)).X) _ (specPt ψ) = pt (algPoints (specGrp R (MonoidAlgebra R N)).X) _ (specPt ψ) *
      pt (algPoints (specGrp R (MonoidAlgebra R N)).X) _ (specPt ψ)
    rw [pt_specPt, pt_specPt, pt_specPt, specPt_mul, hcom])
  have hiso : IsIso v.left := by
    let ε : MonoidAlgebra R N ≃+* B := RingEquiv.ofBijective ψ.toRingHom hφ
    have h6 : IsIso (CommRingCat.ofHom ψ.toRingHom) := inferInstanceAs (IsIso ε.toCommRingCatIso.hom)
    exact inferInstanceAs (IsIso (Scheme.Spec.map (CommRingCat.ofHom ψ.toRingHom).op))
  have h4 : IsIso ((Over.forget _).map v) := hiso
  have h5 : IsIso v := isIso_of_reflects_iso v (Over.forget _)
  let E : specGrp R B ≅ Grp.mk (specMonoidAlgebra R N) := Grp.mkIso' (asIso v)
  exact ⟨E ≪≫ (diagonalizableGroupSpecIso R).symm⟩

/-- The Hopf algebra of a commutative affine group is cocommutative. -/
lemma isCocomm_of_isCommMonObj [IsCommMonObj (specGrp R B).X] : Coalgebra.IsCocomm R B := by
  let l : B →ₐ[R] B ⊗[R] B := Algebra.TensorProduct.includeLeft
  let r : B →ₐ[R] B ⊗[R] B := Algebra.TensorProduct.includeRight
  let pl : Pt (algPoints (specGrp R B).X) (B ⊗[R] B) := specPt l
  let pr : Pt (algPoints (specGrp R B).X) (B ⊗[R] B) := specPt r
  have h1 : pl * pr = pr * pl := mul_comm (ptHom pl) (ptHom pr)
  have e1 : pl * pr = specPt ((Algebra.TensorProduct.lift l r fun _ _ ↦ Commute.all _ _).comp (Bialgebra.comulAlgHom R B)) := specPt_mul l r
  have e2 : pr * pl = specPt ((Algebra.TensorProduct.lift r l fun _ _ ↦ Commute.all _ _).comp (Bialgebra.comulAlgHom R B)) := specPt_mul r l
  have h2 := specPt_injective (e1.symm.trans (h1.trans e2))
  have f1 : Algebra.TensorProduct.lift l r (fun _ _ ↦ Commute.all _ _) = AlgHom.id R _ := by
    ext x <;> simp [l, r]
  have f2 : Algebra.TensorProduct.lift r l (fun _ _ ↦ Commute.all _ _) = (Algebra.TensorProduct.comm R B B : B ⊗[R] B →ₐ[R] B ⊗[R] B) := by
    ext x <;> simp [l, r]
  rw [f1, f2] at h2
  exact ⟨LinearMap.ext fun b ↦ (congr($h2 b)).symm⟩

end Split

section Characters

variable {R : Type u} [CommRing R] {B : Type u} [CommRing B] [HopfAlgebra R B] {J : Ideal R} {Q : Type u} [CommGroup Q]

/-- If `Spec C` maps to `Spec (R / J)`, homomorphisms `B → C` factor through `B / J B`. -/
lemma exists_comp_red {C : Type u} [CommRing C] [Algebra R C] (t : (Spec (.of C)).asOver (Spec (.of R)) ⟶ closedOver J) (φ : B →ₐ[R] C) :
    ∃ ψ : (B ⧸ extIdeal J B) →ₐ[R] C, ψ.comp (red J B) = φ := by
  let l : Spec (.of C) ⟶ Spec (.of (R ⧸ J)) := t.left
  have hl : l ≫ Spec.map (CommRingCat.ofHom (algebraMap R (R ⧸ J))) = Spec.map (CommRingCat.ofHom (algebraMap R C)) := Over.w t
  obtain ⟨g, hg⟩ := Spec.map_surjective l
  rw [← hg, ← Spec.map_comp, Spec.map_inj] at hl
  have hJ (r : R) (hr : r ∈ J) : algebraMap R C r = 0 := by
    have h1 : g.hom (Ideal.Quotient.mk J r) = algebraMap R C r := congr(($hl).hom r)
    rw [← h1, Ideal.Quotient.eq_zero_iff_mem.mpr hr, map_zero]
  have hle : extIdeal J B ≤ RingHom.ker φ.toRingHom := by
    rw [Ideal.map_le_iff_le_comap]
    intro r hr
    change φ (algebraMap R B r) = 0
    rw [AlgHom.commutes, hJ r hr]
  exact ⟨Ideal.Quotient.liftₐ _ φ fun a ha ↦ hle ha, AlgHom.ext fun x ↦ rfl⟩

/-- The structure morphism of an algebra which is killed by `J`. -/
lemma nonempty_closed_hom {C : Type u} [CommRing C] [Algebra R C] (h : ∀ r ∈ J, algebraMap R C r = 0) :
    Nonempty ((Spec (.of C)).asOver (Spec (.of R)) ⟶ closedOver J) := by
  let g : R ⧸ J →+* C := Ideal.Quotient.lift J (algebraMap R C) h
  refine ⟨Over.homMk (Spec.map (CommRingCat.ofHom g)) ?_⟩
  change Spec.map _ ≫ Spec.map _ = Spec.map _
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  rfl

lemma nonempty_closed_hom_quotient (C : Type u) [CommRing C] [Algebra R C] :
    Nonempty ((Spec (.of (C ⧸ extIdeal J C))).asOver (Spec (.of R)) ⟶ closedOver J) :=
  nonempty_closed_hom fun _ hr ↦ Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ hr)

variable (e : (GroupScheme.baseChange (closedOver J).hom).obj (specGrp R B) ≅ Grp.mk (diagonalizableGroup (closedOver J).left Q))

lemma specCharacter_injective {C : Type u} [CommRing C] {χ χ' : Q →* C} (h : specCharacter χ = specCharacter χ') : χ = χ' := by
  refine MonoidHom.ext fun q ↦ ?_
  have h1 : (Scheme.ΓSpecIso (.of C)).inv.hom (χ q) = (Scheme.ΓSpecIso (.of C)).inv.hom (χ' q) :=
    congrArg Units.val (DFunLike.congr_fun h q)
  exact (Scheme.ΓSpecIso (.of C)).symm.commRingCatIsoToRingEquiv.injective h1

/-- The characters of `N = Spec B` over `R / J`, as elements of `B / J B`. The value of a character at a point is computed by them. -/
lemma exists_charElements : ∃ w : Q →* B ⧸ extIdeal J B, ∀ (C : Type u) [CommRing C] [Algebra R C]
    (t : (Spec (.of C)).asOver (Spec (.of R)) ⟶ closedOver J) (ψ : (B ⧸ extIdeal J B) →ₐ[R] C),
    pointCharEquiv e t (specPt (ψ.comp (red J B)) : (Spec (.of C)).asOver (Spec (.of R)) ⟶ (specGrp R B).X) =
      specCharacter ((ψ : (B ⧸ extIdeal J B) →* C).comp w) := by
  obtain ⟨t₀⟩ := nonempty_closed_hom_quotient (J := J) B
  obtain ⟨w, hw⟩ := exists_specCharacter (pointCharEquiv e t₀
    (specPt (red J B) : (Spec (.of (B ⧸ extIdeal J B))).asOver (Spec (.of R)) ⟶ (specGrp R B).X))
  refine ⟨w, fun C _ _ t ψ ↦ ?_⟩
  have h1 : t = specHom ψ ≫ t₀ := closedOver_hom_ext _ _
  rw [h1, ← specHom_comp_specPt]
  refine (pointCharEquiv_comp e t₀ (specHom ψ) _).trans ?_
  rw [← hw]
  exact units_map_specCharacter ψ.toRingHom w

variable {e} {w : Q →* B ⧸ extIdeal J B} (hw : ∀ (C : Type u) [CommRing C] [Algebra R C]
    (t : (Spec (.of C)).asOver (Spec (.of R)) ⟶ closedOver J) (ψ : (B ⧸ extIdeal J B) →ₐ[R] C),
    pointCharEquiv e t (specPt (ψ.comp (red J B)) : (Spec (.of C)).asOver (Spec (.of R)) ⟶ (specGrp R B).X) =
      specCharacter ((ψ : (B ⧸ extIdeal J B) →* C).comp w))

include hw in
/-- A homomorphism `B / J B → C` is determined by its values on the characters. -/
lemma algHom_eq_of_chars {C : Type u} [CommRing C] [Algebra R C] (t : (Spec (.of C)).asOver (Spec (.of R)) ⟶ closedOver J)
    {ψ ψ' : (B ⧸ extIdeal J B) →ₐ[R] C} (h : ∀ q, ψ (w q) = ψ' (w q)) : ψ = ψ' := by
  have h1 : (specPt (ψ.comp (red J B)) : Pt (algPoints (specGrp R B).X) C) = specPt (ψ'.comp (red J B)) := by
    refine (pointCharEquiv e t).injective ((hw C t ψ).trans (Eq.trans ?_ (hw C t ψ').symm))
    exact congrArg specCharacter (MonoidHom.ext h)
  have h2 := specPt_injective h1
  refine AlgHom.ext fun x ↦ ?_
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact congr($h2 y)

include hw in
/-- A homomorphism from `B / J B` to `(R / J)[Q]` which sends the characters to the elements of `Q`. -/
lemma exists_toGroupAlgebra : ∃ ψ : (B ⧸ extIdeal J B) →ₐ[R] MonoidAlgebra (R ⧸ J) Q, ∀ q, ψ (w q) = MonoidAlgebra.single q 1 := by
  obtain ⟨t⟩ := nonempty_closed_hom (J := J) (C := MonoidAlgebra (R ⧸ J) Q) fun r hr ↦ by
    have h1 : algebraMap R (MonoidAlgebra (R ⧸ J) Q) r = MonoidAlgebra.single 1 (Ideal.Quotient.mk J r) := rfl
    rw [h1, Ideal.Quotient.eq_zero_iff_mem.mpr hr, MonoidAlgebra.single_zero]
  obtain ⟨φ, hφ⟩ := exists_specPt_eq (A := B) ((pointCharEquiv e t).symm (specCharacter (MonoidAlgebra.of (R ⧸ J) Q)))
  obtain ⟨ψ, rfl⟩ := exists_comp_red t φ
  have h1 := hw _ t ψ
  have h2 : pointCharEquiv e t (specPt (ψ.comp (red J B)) :
      (Spec (.of (MonoidAlgebra (R ⧸ J) Q))).asOver (Spec (.of R)) ⟶ (specGrp R B).X) = specCharacter (MonoidAlgebra.of (R ⧸ J) Q) := by
    rw [hφ]
    exact MulEquiv.apply_symm_apply _ _
  have h3 := specCharacter_injective (h1.symm.trans h2)
  exact ⟨ψ, fun q ↦ DFunLike.congr_fun h3 q⟩

include hw in
/-- The characters generate `B / J B` as an `R`-module. -/
lemma exists_sum_chars [Fintype Q] (x : B ⧸ extIdeal J B) : ∃ a : Q → R, x = ∑ q, a q • w q := by
  classical
  obtain ⟨t⟩ := nonempty_closed_hom_quotient (J := J) B
  obtain ⟨ψ, hψ⟩ := exists_toGroupAlgebra hw
  let l : MonoidAlgebra R Q →ₐ[R] B ⧸ extIdeal J B := MonoidAlgebra.lift R (B ⧸ extIdeal J B) Q w
  have hl (q : Q) (r : R) : l (MonoidAlgebra.single q r) = r • w q := MonoidAlgebra.lift_single _ _ _
  obtain ⟨Λ, hΛ⟩ := exists_comp_redAlg t l
  have h1 : Λ.comp ψ = AlgHom.id R _ := algHom_eq_of_chars hw t fun q ↦ by
    have h2 : redAlg Q J (MonoidAlgebra.single q 1) = MonoidAlgebra.single q 1 := by rw [redAlg_single, map_one]
    rw [AlgHom.comp_apply, hψ, ← h2, ← AlgHom.comp_apply, hΛ, hl, one_smul]
    rfl
  let a (q : Q) : R := (Ideal.Quotient.mk_surjective ((ψ x).coeff q)).choose
  have ha (q : Q) : Ideal.Quotient.mk J (a q) = (ψ x).coeff q := (Ideal.Quotient.mk_surjective ((ψ x).coeff q)).choose_spec
  have h3 : ψ x = redAlg Q J (∑ q, MonoidAlgebra.single q (a q)) := by
    rw [map_sum]
    ext p
    rw [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    simp only [redAlg_single, ha]
    refine Eq.symm ((Finset.sum_eq_single p (fun q _ hq ↦ ?_) (fun h ↦ (h (Finset.mem_univ p)).elim)).trans ?_)
    · exact Finsupp.single_eq_of_ne (Ne.symm hq)
    · exact Finsupp.single_eq_same
  refine ⟨a, ?_⟩
  have h4 : x = Λ (ψ x) := (congr($h1 x)).symm
  rw [h4, h3, ← AlgHom.comp_apply, hΛ, map_sum]
  exact Finset.sum_congr rfl fun q _ ↦ hl q (a q)

include hw in
/-- The characters are linearly independent over `R / J`. -/
lemma mem_of_sum_chars_eq_zero [Fintype Q] {a : Q → R} (h : ∑ q, a q • w q = 0) (p : Q) : a p ∈ J := by
  classical
  obtain ⟨ψ, hψ⟩ := exists_toGroupAlgebra hw
  have h1 := congr((ψ $h).coeff p)
  rw [map_sum, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, map_zero] at h1
  simp only [map_smul, hψ] at h1
  rw [Finset.sum_eq_single p (fun q _ hq ↦ ?_) (fun h ↦ (h (Finset.mem_univ p)).elim)] at h1
  · have h2 : (a p • (MonoidAlgebra.single p 1 : MonoidAlgebra (R ⧸ J) Q)).coeff p = Ideal.Quotient.mk J (a p) := by
      change a p • (MonoidAlgebra.single p (1 : R ⧸ J)).coeff p = _
      have h3 : (MonoidAlgebra.single p (1 : R ⧸ J)).coeff p = 1 := Finsupp.single_eq_same
      rw [h3, Algebra.smul_def, _root_.mul_one]
      rfl
    rw [h2] at h1
    exact Ideal.Quotient.eq_zero_iff_mem.mp h1
  · change a q • (MonoidAlgebra.single q (1 : R ⧸ J)).coeff p = 0
    have h3 : (MonoidAlgebra.single q (1 : R ⧸ J)).coeff p = 0 := Finsupp.single_eq_of_ne (Ne.symm hq)
    rw [h3, smul_zero]

include hw in
/-- Lifts of the characters to `B` are group-like modulo `J`. -/
lemma comul_sub_mem (b : B) (q : Q) (hb : red J B b = w q) :
    Coalgebra.comul (R := R) b - b ⊗ₜ[R] b ∈ extIdeal J (B ⊗[R] B) := by
  let C := (B ⊗[R] B) ⧸ extIdeal J (B ⊗[R] B)
  obtain ⟨t⟩ := nonempty_closed_hom_quotient (J := J) (B ⊗[R] B)
  let l : B →ₐ[R] B ⊗[R] B := Algebra.TensorProduct.includeLeft
  let r : B →ₐ[R] B ⊗[R] B := Algebra.TensorProduct.includeRight
  let π : (B ⊗[R] B) →ₐ[R] C := red J (B ⊗[R] B)
  obtain ⟨ψ₁, h₁⟩ := exists_comp_red t (π.comp l)
  obtain ⟨ψ₂, h₂⟩ := exists_comp_red t (π.comp r)
  obtain ⟨ψ₃, h₃⟩ := exists_comp_red t (π.comp (Bialgebra.comulAlgHom R B))
  have hmul : (specPt (π.comp (Bialgebra.comulAlgHom R B)) : Pt (algPoints (specGrp R B).X) C) = specPt (π.comp l) * specPt (π.comp r) := by
    have e1 := specPt_comul (R := R) (A := B)
    have e2 := congrArg (pt (algPoints (specGrp R B).X) π) e1
    rw [map_mul, pt_specPt, pt_specPt, pt_specPt] at e2
    exact e2
  rw [← h₁, ← h₂, ← h₃] at hmul
  have h4 := congrArg (pointCharEquiv e t) hmul
  have h5 : specCharacter ((ψ₃ : (B ⧸ extIdeal J B) →* C).comp w) =
      specCharacter ((ψ₁ : (B ⧸ extIdeal J B) →* C).comp w) * specCharacter ((ψ₂ : (B ⧸ extIdeal J B) →* C).comp w) := by
    rw [← hw C t ψ₃, ← hw C t ψ₁, ← hw C t ψ₂]
    exact h4.trans (map_mul (pointCharEquiv e t) _ _)
  rw [← specCharacter_mul] at h5
  have h6 : ψ₃ (w q) = ψ₁ (w q) * ψ₂ (w q) := DFunLike.congr_fun (specCharacter_injective h5) q
  rw [← hb] at h6
  have e1 : ψ₁ (red J B b) = π (b ⊗ₜ 1) := congr($h₁ b)
  have e2 : ψ₂ (red J B b) = π (1 ⊗ₜ b) := congr($h₂ b)
  have e3 : ψ₃ (red J B b) = π (Coalgebra.comul (R := R) b) := congr($h₃ b)
  rw [e1, e2, e3, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul, _root_.mul_one, _root_.one_mul] at h6
  exact Ideal.Quotient.eq.mp h6

include hw in
/-- Lifts of the characters to `B` have counit `1` modulo `J`. -/
lemma counit_sub_mem (b : B) (q : Q) (hb : red J B b = w q) : Coalgebra.counit (R := R) b - 1 ∈ extIdeal J R := by
  obtain ⟨t⟩ := nonempty_closed_hom_quotient (J := J) R
  let π : R →ₐ[R] R ⧸ extIdeal J R := red J R
  obtain ⟨ψ, h⟩ := exists_comp_red t (π.comp (Bialgebra.counitAlgHom R B))
  have hone : (specPt (Bialgebra.counitAlgHom R B) : Pt (algPoints (specGrp R B).X) R) = 1 := by
    have e1 : (Bialgebra.counitAlgHom R B) = (Algebra.ofId R R).comp (Bialgebra.counitAlgHom R B) := AlgHom.ext fun _ ↦ rfl
    exact (congrArg specPt e1).trans (map_one (Spec.mapMulEquiv (R := R) (S := B) (T := R)))
  have h1 : (specPt (ψ.comp (red J B)) : Pt (algPoints (specGrp R B).X) _) = 1 := by
    rw [h, ← pt_specPt, hone, map_one]
  have h2 := hw _ t ψ
  have h3 : pointCharEquiv e t (specPt (ψ.comp (red J B)) :
      (Spec (.of (R ⧸ extIdeal J R))).asOver (Spec (.of R)) ⟶ (specGrp R B).X) = 1 := by
    rw [h1]
    exact map_one (pointCharEquiv e t)
  have h4 : specCharacter ((ψ : (B ⧸ extIdeal J B) →* _).comp w) = specCharacter (1 : Q →* R ⧸ extIdeal J R) := by
    rw [← h2, h3]
    refine MonoidHom.ext fun q ↦ Units.ext ?_
    exact (map_one (Scheme.ΓSpecIso (.of (R ⧸ extIdeal J R))).inv.hom).symm
  have h5 : ψ (w q) = 1 := DFunLike.congr_fun (specCharacter_injective h4) q
  rw [← hb] at h5
  have e1 : ψ (red J B b) = π (Coalgebra.counit (R := R) b) := congr($h b)
  rw [e1, ← map_one π] at h5
  exact Ideal.Quotient.eq.mp h5

end Characters

section Basis

variable {A : Type u} [CommRing A] [IsLocalRing A] {B : Type u} [CommRing B] [HopfAlgebra A B] [Module.Finite A B] [Module.Free A B]
  {Q : Type u} [CommGroup Q] [Fintype Q]
  {e : (GroupScheme.baseChange (closedOver (maximalIdeal A)).hom).obj (specGrp A B) ≅
    Grp.mk (diagonalizableGroup (closedOver (maximalIdeal A)).left Q)}
  {w : Q →* B ⧸ extIdeal (maximalIdeal A) B} (hw : ∀ (C : Type u) [CommRing C] [Algebra A C]
    (t : (Spec (.of C)).asOver (Spec (.of A)) ⟶ closedOver (maximalIdeal A)) (ψ : (B ⧸ extIdeal (maximalIdeal A) B) →ₐ[A] C),
    pointCharEquiv e t (specPt (ψ.comp (red (maximalIdeal A) B)) : (Spec (.of C)).asOver (Spec (.of A)) ⟶ (specGrp A B).X) =
      specCharacter ((ψ : (B ⧸ extIdeal (maximalIdeal A) B) →* C).comp w))

omit [Module.Finite A B] [Module.Free A B] in
/-- An element of `B` is zero in `k ⊗ B` if and only if it lies in `𝔪 B`. -/
lemma one_tmul_eq_zero_iff_mem (x : B) : (1 : ResidueField A) ⊗ₜ[A] x = 0 ↔ red (maximalIdeal A) B x = 0 := by
  constructor
  · intro h
    let C := B ⧸ extIdeal (maximalIdeal A) B
    let κ : ResidueField A →ₐ[A] C := Ideal.Quotient.liftₐ (maximalIdeal A) (Algebra.ofId A C) fun a ha ↦
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ ha)
    let θ : ResidueField A ⊗[A] B →ₐ[A] C := Algebra.TensorProduct.lift κ (red (maximalIdeal A) B) fun _ _ ↦ Commute.all _ _
    have h1 : θ ((1 : ResidueField A) ⊗ₜ[A] x) = red (maximalIdeal A) B x := by
      rw [Algebra.TensorProduct.lift_tmul, map_one, _root_.one_mul]
    rw [← h1, h, map_zero]
  · intro h
    have h1 : x ∈ (maximalIdeal A) • (⊤ : Submodule A B) := by
      rw [Ideal.smul_top_eq_map]
      exact Ideal.Quotient.eq_zero_iff_mem.mp h
    refine Submodule.smul_induction_on (p := fun y ↦ (1 : ResidueField A) ⊗ₜ[A] y = 0) h1 (fun a ha y _ ↦ ?_) (fun y z hy hz ↦ ?_)
    · rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', Algebra.smul_def, _root_.mul_one]
      have h2 : algebraMap A (ResidueField A) a = 0 := (residue_eq_zero_iff _).mpr ha
      rw [h2, TensorProduct.zero_tmul]
    · rw [TensorProduct.tmul_add, hy, hz, add_zero]

omit [Module.Finite A B] [Module.Free A B] [CommGroup Q] in
lemma sum_residue_smul (a : Q → A) (b : Q → B) : ∑ q, residue A (a q) • ((1 : ResidueField A) ⊗ₜ[A] b q) =
    (1 : ResidueField A) ⊗ₜ[A] ∑ q, a q • b q := by
  rw [TensorProduct.tmul_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [TensorProduct.smul_tmul', TensorProduct.tmul_smul, TensorProduct.smul_tmul', smul_eq_mul, Algebra.smul_def]
  rfl

include hw in
/-- Lifts of the characters form a basis of `B`. -/
lemma exists_basis_of_chars (b : Q → B) (hb : ∀ q, Ideal.Quotient.mk _ (b q) = w q) :
    ∃ β : Module.Basis Q A B, ∀ q, β q = b q := by
  have hfp : Module.FinitePresentation A B := Module.finitePresentation_of_projective A _
  have hred (a : Q → A) : red (maximalIdeal A) B (∑ q, a q • b q) = ∑ q, a q • w q := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun q _ ↦ by rw [map_smul, ← hb q]; rfl
  refine Module.exists_basis_of_basis_baseChange b ?_ ?_ (Module.Flat.rTensor_preserves_injective_linearMap _ Subtype.val_injective)
  · rw [Fintype.linearIndependent_iff]
    intro c hc q
    choose a ha using fun q ↦ residue_surjective (c q)
    have h1 : ∑ q, residue A (a q) • ((1 : ResidueField A) ⊗ₜ[A] b q) = 0 := by
      rw [← hc]
      exact Finset.sum_congr rfl fun q _ ↦ by rw [ha]; rfl
    rw [sum_residue_smul, one_tmul_eq_zero_iff_mem, hred] at h1
    rw [← ha q]
    exact (residue_eq_zero_iff _).mpr (mem_of_sum_chars_eq_zero hw h1 q)
  · refine top_unique fun z _ ↦ ?_
    induction z using TensorProduct.induction_on with
    | zero => exact zero_mem _
    | add y z hy hz => exact add_mem (hy trivial) (hz trivial)
    | tmul c x =>
      obtain ⟨a, ha⟩ := exists_sum_chars hw (red (maximalIdeal A) B x)
      have h1 : (1 : ResidueField A) ⊗ₜ[A] x = ∑ q, residue A (a q) • ((1 : ResidueField A) ⊗ₜ[A] b q) := by
        rw [sum_residue_smul, ← sub_eq_zero, ← TensorProduct.tmul_sub, one_tmul_eq_zero_iff_mem, map_sub, hred, ha, sub_self]
      have h2 : c ⊗ₜ[A] x = c • ((1 : ResidueField A) ⊗ₜ[A] x) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, _root_.mul_one]
      rw [h2, h1]
      exact Submodule.smul_mem _ _ (sum_mem fun q _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨q, rfl⟩))

end Basis

section Theorem

variable {A : Type u} [CommRing A] [IsStrictlyHenselian A]

/-- X.4.6, for finite groups over a strictly henselian local ring `A`: a finite group of multiplicative type over `Spec A` is diagonalizable.
(SGA: groups of finite type over any henselian local ring, and "isotrivial".) -/
theorem isDiagonalizable_of_isFinite {N : Grp (Over (Spec (.of A)))} (hN : IsMultiplicativeType N) [IsFinite N.X.hom] :
    IsDiagonalizable N := by
  classical
  have haff : IsAffineHom N.X.hom := inferInstance
  obtain ⟨B, _, _, ⟨j⟩⟩ := exists_specGrp_iso N
  have hB : IsMultiplicativeType (specGrp A B) := hN.of_iso j.symm
  have hcomm := hB.isCommMonObj
  have := isCocomm_of_isCommMonObj (R := A) (B := B)
  -- `B` is finite and free
  have hfinB : IsFinite (specGrp A B).X.hom := by
    have := (hom_iff_of_iso @IsFinite j).mp ‹_›
    exact this
  have hflatB : Flat (specGrp A B).X.hom := hB.flat
  have hmf : Module.Finite A B := RingHom.finite_algebraMap.mp ((IsFinite.SpecMap_iff (CommRingCat.ofHom (algebraMap A B))).mp hfinB)
  have hmfl : Module.Flat A B := RingHom.flat_algebraMap_iff.mp (Flat.SpecMap_iff.mp hflatB)
  have hfree : Module.Free A B := Module.free_of_flat_of_isLocalRing
  -- the closed fibre is diagonalizable
  let J := maximalIdeal A
  obtain ⟨Q, _, ⟨e⟩⟩ : IsDiagonalizable ((GroupScheme.baseChange (closedOver J).hom).obj (specGrp A B)) :=
    isDiagonalizable_of_isSepClosed (k := ResidueField A) (hB.baseChange (specBase A (A ⧸ J)))
  have hQ : Finite Q := by
    let t : Spec (.of (A ⧸ J)) := closedPoint (ResidueField A)
    exact hB.isFinite_iff.mp hfinB _ Q (IsSplitBy.hasType (f := specBase A (A ⧸ J)) ⟨e⟩ t)
  have : Fintype Q := Fintype.ofFinite Q
  obtain ⟨w, hw⟩ := exists_charElements e
  choose b hb using fun q ↦ Ideal.Quotient.mk_surjective (w q)
  -- lifts of the characters form a basis of `B`
  obtain ⟨β, hβ⟩ := exists_basis_of_chars hw b hb
  have hc (q : Q) : red J B (β q) = w q := by rw [hβ]; exact hb q
  obtain ⟨g, hg⟩ := HopfAlgebra.exists_basis_isGroupLike β
    (fun q ↦ by
      have h1 := comul_sub_mem hw (β q) q (hc q)
      rw [Ideal.smul_top_eq_map]
      exact h1)
    (fun q ↦ by
      have h1 := counit_sub_mem hw (β q) q (hc q)
      rwa [extIdeal, Algebra.algebraMap_self, Ideal.map_id] at h1)
  exact (isSplitBy_of_bijective _ (HopfAlgebra.bijective_liftGroupLike g hg)).isDiagonalizable.of_iso j

end Theorem

end SGA.SGA3.ExposeX
