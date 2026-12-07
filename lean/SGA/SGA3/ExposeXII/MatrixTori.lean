/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.LinearGroup.TriangularTori
import SGA.SGA3.ExposeXII.SolvableGroups
import SGA.SGA3.ExposeXII.ReductiveCentre

/-!
# SGA 3, Exposé XII: tori of matrices are subtori of the group scheme

Let `G = Spec C` be an affine group of finite type over an algebraically closed field `Ω`. Its points form a closed group of matrices (`LinearPoints`).

* `exists_groupAlgHom_of_torusHom`: a torus of matrices (`IsTorusHom`) with values in this group comes from a homomorphism of algebras `C → Ω[ℤ ^ r]`.
* `exists_homSections_of_groupAlgHom`: such a homomorphism of algebras comes from a homomorphism `D(ℤ ^ r) ⟶ G`.
* `exists_torus_of_homSections`: the values of a homomorphism `D(ℤ ^ r) ⟶ G` are in a subtorus of `G`.

These are the converse of `exists_torusHom`. They are not numbered in SGA 3.
-/

set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory TensorProduct Matrix IsLocalRing
open MonObj SGA.SGA3.ExposeVIII SGA.SGA3.ExposeIX SGA.SGA3.ExposeX SGA.SGA3.ExposeXI GroupScheme GroupPoints

namespace SGA.SGA3.ExposeXII

section Algebra

variable {k : Type u} [Field k] {C : Type u} [CommRing C] [HopfAlgebra k C] {r : ℕ}

/-- The character of `ℤ ^ r` of a vector of integers. -/
def toTorusChar (v : Fin r → ℤ) : TorusChar.{u} r := Multiplicative.ofAdd fun c ↦ v c.down

lemma torusChar_toTorusChar (t : Fin r → kˣ) (v : Fin r → ℤ) : torusChar t (toTorusChar.{u} v) = torusWeight t v := rfl

/-- An element of the group algebra of `ℤ ^ r` over an infinite field, which is zero at all points of the torus, is zero. -/
lemma eq_zero_of_torusEval_eq_zero [Infinite k] {x : MonoidAlgebra k (TorusChar.{u} r)} (h : ∀ t : Fin r → kˣ, torusEval t x = 0) : x = 0 := by
  classical
  let Χ (m : TorusChar.{u} r) : (Fin r → kˣ) →* k := (Units.coeHom k).comp
    { toFun := fun t ↦ torusChar t m
      map_one' := torusWeight_one _
      map_mul' := fun t t' ↦ torusChar_mul t t' m }
  have hinj : Function.Injective Χ := fun m m' hmm ↦ by
    refine Multiplicative.toAdd.injective (funext fun c ↦ ?_)
    by_contra hne
    have hne' : (m.toAdd c - m'.toAdd c).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (sub_ne_zero.mpr hne)
    have h1 (s : kˣ) : s ^ (m.toAdd c - m'.toAdd c).natAbs = 1 := by
      have h2 : torusWeight (Function.update 1 c.down s) (fun c ↦ m.toAdd ⟨c⟩) = torusWeight (Function.update 1 c.down s) fun c ↦ m'.toAdd ⟨c⟩ :=
        Units.ext congr($hmm (Function.update 1 c.down s))
      rw [torusWeight_update, torusWeight_update] at h2
      have h3 : s ^ (m.toAdd c - m'.toAdd c) = 1 := by
        rw [_root_.zpow_sub, show s ^ m.toAdd c = s ^ m'.toAdd c from h2, mul_inv_cancel]
      rcases Int.natAbs_eq (m.toAdd c - m'.toAdd c) with h4 | h4
      · rwa [h4, zpow_natCast] at h3
      · rwa [h4, _root_.zpow_neg, zpow_natCast, inv_eq_one] at h3
    have h2 : (Polynomial.X ^ (m.toAdd c - m'.toAdd c).natAbs - 1 : Polynomial k) = 0 :=
      Polynomial.eq_zero_of_infinite_isRoot _ ((Set.finite_singleton (0 : k)).infinite_compl.mono fun s hs ↦ by
        have h3 := congrArg Units.val (h1 (Units.mk0 s hs))
        rw [Units.val_pow_eq_pow_val, Units.val_one] at h3
        change s ^ _ = 1 at h3
        change Polynomial.eval s _ = 0
        rw [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one, h3, sub_self])
    exact (Polynomial.monic_X_pow_sub_C (1 : k) hne').ne_zero (by rw [Polynomial.C_1]; exact h2)
  have hlin := (linearIndependent_monoidHom (Fin r → kˣ) k).comp Χ hinj
  have h1 : ∑ m ∈ x.coeff.support, x.coeff m • (fun t : Fin r → kˣ ↦ (torusChar t m : k)) = 0 := funext fun t ↦ by
    have h2 := torusEval_eq_sum t x x.coeff.support subset_rfl
    rw [h t] at h2
    rw [Finset.sum_apply, Pi.zero_apply]
    exact h2.symm
  have h2 (m : TorusChar.{u} r) : x.coeff m = 0 := by
    by_contra hm
    exact hm (linearIndependent_iff'.mp hlin _ _ h1 m (Finsupp.mem_support_iff.mpr hm))
  exact MonoidAlgebra.ext (Finsupp.ext h2)

variable {N : ℕ} {a : Matrix (Fin N) (Fin N) C} (ha : ∀ i j, Coalgebra.comul (R := k) (a i j) = ∑ l, a i l ⊗ₜ[k] a l j)
  (hgen : Algebra.adjoin k (Set.range fun p : Fin N × Fin N ↦ a p.1 p.2) = ⊤) {ρ : FieldPoints k C →* GL (Fin N) k}
  (hρ : ∀ (x : C →ₐ[k] k) (i j : Fin N), (ρ (algPoint x) : Matrix (Fin N) (Fin N) k) i j = x (a i j))

include ha hgen hρ in
/-- A torus of matrices with values in the group of points of `Spec C` comes from a homomorphism of algebras `C → k[ℤ ^ r]` which respects the
comultiplications. -/
theorem exists_groupAlgHom_of_torusHom [Infinite k] {τ : (Fin r → kˣ) →* GL (Fin N) k} (hτ : IsTorusHom τ) (hτρ : ∀ t, τ t ∈ ρ.range) :
    ∃ ψ : C →ₐ[k] MonoidAlgebra k (TorusChar.{u} r), IsGroupAlgHom ψ ∧ ∀ t, τ t = ρ (algPoint ((torusEval t).comp ψ)) := by
  classical
  obtain ⟨b, χ, hb⟩ := hτ
  -- the projections to the eigenspaces
  let P (i : Fin N) : Matrix (Fin N) (Fin N) k := LinearMap.toMatrix' ((b.coord i).smulRight (b i))
  have hP (i i' : Fin N) : P i *ᵥ b i' = if i' = i then b i else 0 := by
    rw [LinearMap.toMatrix'_mulVec, LinearMap.smulRight_apply, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
    split_ifs
    · rw [one_smul]
    · rw [zero_smul]
  have hext {a a' : Matrix (Fin N) (Fin N) k} (h : ∀ i, a *ᵥ b i = a' *ᵥ b i) : a = a' := by
    have h1 : mulVecLin a = mulVecLin a' := b.ext h
    exact Matrix.mulVec_injective (funext fun v ↦ LinearMap.congr_fun h1 v)
  have hPP (i j : Fin N) : P i * P j = if i = j then P i else 0 := hext fun l ↦ by
    rw [← mulVec_mulVec, hP]
    by_cases hij : i = j
    · subst hij
      rw [ite_eq_left rfl, hP]
      split_ifs with hl
      · rw [hP, ite_eq_left rfl]
      · rw [mulVec_zero]
    · rw [ite_eq_right hij, zero_mulVec]
      split_ifs with hl
      · rw [hP, ite_eq_right (Ne.symm hij)]
      · rw [mulVec_zero]
  have hτP (t : Fin r → kˣ) : (τ t : Matrix (Fin N) (Fin N) k) = ∑ i, (torusWeight t (χ i) : k) • P i := hext fun i' ↦ by
    rw [hb, sum_mulVec, Finset.sum_eq_single i' (fun i _ hi ↦ by rw [smul_mulVec, hP, ite_eq_right hi.symm, smul_zero])
      (fun h ↦ (h (Finset.mem_univ _)).elim), smul_mulVec, hP, ite_eq_left rfl]
  -- the homomorphism on polynomials
  let e (p : Fin N × Fin N) : MonoidAlgebra k (TorusChar.{u} r) := ∑ i, MonoidAlgebra.single (toTorusChar.{u} (χ i)) (P i p.1 p.2)
  let ψ₀ : MvPolynomial (Fin N × Fin N) k →ₐ[k] MonoidAlgebra k (TorusChar.{u} r) := MvPolynomial.aeval e
  let A : MvPolynomial (Fin N × Fin N) k →ₐ[k] C := MvPolynomial.aeval fun p ↦ a p.1 p.2
  have hA : Function.Surjective A := by
    rw [← AlgHom.range_eq_top, ← Algebra.adjoin_range_eq_range_aeval, hgen]
  have he (t : Fin r → kˣ) (p : Fin N × Fin N) : torusEval t (e p) = (τ t : Matrix (Fin N) (Fin N) k) p.1 p.2 := by
    rw [map_sum, hτP, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [torusEval_single, torusChar_toTorusChar, Matrix.smul_apply, smul_eq_mul, mul_comm]
  have hker (f : MvPolynomial (Fin N × Fin N) k) (hf : f ∈ RingHom.ker A) : ψ₀ f = 0 := by
    refine eq_zero_of_torusEval_eq_zero fun t ↦ ?_
    obtain ⟨p, hp⟩ := hτρ t
    obtain ⟨x, rfl⟩ := exists_algPoint_eq p
    have h1 : (torusEval t).comp ψ₀ = x.comp A := MvPolynomial.algHom_ext fun q ↦ by
      rw [AlgHom.comp_apply, AlgHom.comp_apply, MvPolynomial.aeval_X, MvPolynomial.aeval_X, he, ← hp, hρ]
    have h2 := congr($h1 f)
    rw [AlgHom.comp_apply, AlgHom.comp_apply, show A f = 0 from hf, map_zero] at h2
    exact h2
  let ψ : C →ₐ[k] MonoidAlgebra k (TorusChar.{u} r) := (Ideal.Quotient.liftₐ (RingHom.ker A) ψ₀ hker).comp
    (Ideal.quotientKerAlgEquivOfSurjective hA).symm.toAlgHom
  have hψ (i j : Fin N) : ψ (a i j) = e (i, j) := by
    have h1 : A (MvPolynomial.X (i, j)) = a i j := MvPolynomial.aeval_X _ _
    have h2 : (Ideal.quotientKerAlgEquivOfSurjective hA).symm (A (MvPolynomial.X (i, j))) = Ideal.Quotient.mk _ (MvPolynomial.X (i, j)) := by
      rw [AlgEquiv.symm_apply_eq]
      rfl
    rw [← h1]
    change (Ideal.Quotient.liftₐ (RingHom.ker A) ψ₀ hker) ((Ideal.quotientKerAlgEquivOfSurjective hA).symm _) = _
    rw [h2]
    exact MvPolynomial.aeval_X _ _
  refine ⟨ψ, AlgHom.ext_of_adjoin_eq_top hgen ?_, fun t ↦ Units.ext (Matrix.ext fun i j ↦ ?_)⟩
  · rintro _ ⟨⟨i, j⟩, rfl⟩
    let M := TorusChar.{u} r
    have h1 : mapChar (R := k) k (diagChar M) (e (i, j)) = ∑ l, MonoidAlgebra.single ((toTorusChar.{u} (χ l), toTorusChar.{u} (χ l)) : M × M) (P l i j) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      exact mapChar_single (R := k) (diagChar M) _ _
    have h2 : (pairMap ((mapChar (R := k) k (MonoidHom.inl M M)).comp ψ) ((mapChar (R := k) k (MonoidHom.inr M M)).comp ψ)) (Coalgebra.comul (R := k) (a i j)) =
        ∑ l, mapChar (R := k) k (MonoidHom.inl M M) (e (i, l)) * mapChar (R := k) k (MonoidHom.inr M M) (e (l, j)) := by
      rw [ha, map_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      refine (Algebra.TensorProduct.lift_tmul _ _ _ _ _).trans ?_
      exact congrArg₂ (fun u v ↦ mapChar (R := k) k (MonoidHom.inl M M) u * mapChar (R := k) k (MonoidHom.inr M M) v) (hψ i l) (hψ l j)
    refine ((congrArg (mapChar (R := k) k (diagChar M)) (hψ i j)).trans h1).trans (Eq.trans ?_ h2.symm)
    have h3 (l : Fin N) : mapChar (R := k) k (MonoidHom.inl M M) (e (i, l)) * mapChar (R := k) k (MonoidHom.inr M M) (e (l, j)) =
        ∑ s, ∑ s', MonoidAlgebra.single ((toTorusChar.{u} (χ s), toTorusChar.{u} (χ s')) : M × M) (P s i l * P s' l j) := by
      rw [map_sum, map_sum, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun s' _ ↦ ?_
      refine (congrArg₂ (· * ·) (mapChar_single (R := k) (MonoidHom.inl M M) _ _) (mapChar_single (R := k) (MonoidHom.inr M M) _ _)).trans ?_
      rw [MonoidAlgebra.single_mul_single]
      simp
    simp only [h3]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.sum_comm]
    have h4 (s' : Fin N) : ∑ l, MonoidAlgebra.single ((toTorusChar.{u} (χ s), toTorusChar.{u} (χ s')) : M × M) (P s i l * P s' l j) =
        MonoidAlgebra.single ((toTorusChar.{u} (χ s), toTorusChar.{u} (χ s')) : M × M) ((P s * P s') i j) := by
      rw [Matrix.mul_apply]
      exact (map_sum (MonoidAlgebra.singleAddHom ((toTorusChar.{u} (χ s), toTorusChar.{u} (χ s')) : M × M)) _ _).symm
    simp only [h4, hPP]
    rw [Finset.sum_eq_single s (fun s' _ hs' ↦ by rw [ite_eq_right hs'.symm, Matrix.zero_apply, MonoidAlgebra.single_zero])
      (fun h ↦ (h (Finset.mem_univ _)).elim), ite_eq_left rfl]
  · rw [hρ, AlgHom.comp_apply, hψ, he]

end Algebra

section Sections

variable {Ω : Type u} [Field Ω] {G : Grp (Over (Spec (.of Ω)))} {C : Type u} [CommRing C] [HopfAlgebra Ω C] (eG : G ≅ specGrp Ω C) {r : ℕ}

/-- The group `D(ℤ ^ r)` in two spellings. -/
noncomputable abbrev torusIso (Ω : Type u) [Field Ω] (r : ℕ) : specGrp Ω (MonoidAlgebra Ω (TorusChar.{u} r)) ≅
    Grp.mk (diagonalizableGroup (Spec (.of Ω)) (TorusChar.{u} r)) := (diagonalizableGroupSpecIso Ω).symm

/-- A homomorphism of algebras `C → Ω[ℤ ^ r]` that respects the comultiplications comes from a homomorphism `D(ℤ ^ r) ⟶ G`. -/
theorem exists_homSections_of_groupAlgHom (ψ : C →ₐ[Ω] MonoidAlgebra Ω (TorusChar.{u} r)) (hψ : IsGroupAlgHom ψ) :
    ∃ φ : HomSections (Grp.mk (diagonalizableGroup (Spec (.of Ω)) (TorusChar.{u} r))) G (Over.mk (𝟙 (Spec (.of Ω)))),
      coefHom (toDiagHom eG (torusIso Ω r) φ) = ψ := by
  obtain ⟨φ₀, hφ₀⟩ := exists_coefHom_eq ψ hψ
  let φ := (precompSections (torusIso Ω r).inv (postcompSections eG.inv φ₀)).res fieldOverIso.inv
  refine ⟨φ, ?_⟩
  rw [← hφ₀]
  congr 1
  refine HomSections.ext_app fun Z f x ↦ ?_
  rw [toDiagHom_app, HomSections.res_app, precompSections_app, postcompSections_app]
  have hi : (torusIso Ω r).hom.hom.hom ≫ (torusIso Ω r).inv.hom.hom = 𝟙 _ := congr(($((torusIso Ω r).hom_inv_id)).hom.hom)
  have he : eG.inv.hom.hom ≫ eG.hom.hom.hom = 𝟙 _ := congr(($(eG.inv_hom_id)).hom.hom)
  rw [Category.assoc, Category.assoc, Category.assoc, hi, he, Category.comp_id, Category.comp_id, Iso.hom_inv_id, Category.comp_id]

/-- The point of `D(ℤ ^ r)` defined by a point of the torus. -/
noncomputable def torusPoint (t : Fin r → Ωˣ) :
    Over.mk (𝟙 (Spec (.of Ω))) ⟶ (Grp.mk (diagonalizableGroup (Spec (.of Ω)) (TorusChar.{u} r))).X :=
  fieldOverIso.inv ≫ (algPoint (torusEval t) : FieldPoints Ω (MonoidAlgebra Ω (TorusChar.{u} r))) ≫ (torusIso Ω r).hom.hom.hom

/-- The value of a homomorphism `D(ℤ ^ r) ⟶ G` at a point of the torus. -/
lemma app_torusPoint (φ : HomSections (Grp.mk (diagonalizableGroup (Spec (.of Ω)) (TorusChar.{u} r))) G (Over.mk (𝟙 (Spec (.of Ω)))))
    (t : Fin r → Ωˣ) : φ.app (𝟙 _) (torusPoint t) = fieldPointsHom eG (algPoint ((torusEval t).comp (coefHom (toDiagHom eG (torusIso Ω r) φ)))) := by
  have h1 := app_specHom_specPt (toDiagHom eG (torusIso Ω r) φ) (torusEval t)
  have h2 : (torusEval t).comp (univAlg Ω (TorusChar.{u} r) Ω) = torusEval t := algHom_ext_single fun m c ↦
    congrArg (torusEval t) (mapCoef_single (R := Ω) (Algebra.ofId Ω Ω) m c)
  rw [h2] at h1
  have h4 := toDiagHom_app eG (torusIso Ω r) φ (specHom ((torusEval t).comp (constAlg Ω (TorusChar.{u} r) Ω))) (algPoint (torusEval t))
  rw [fieldPoint_hom_ext (_ ≫ fieldOverIso.hom) fieldOverIso.hom] at h4
  have h5 : φ.app fieldOverIso.hom ((algPoint (torusEval t) : FieldPoints Ω (MonoidAlgebra Ω (TorusChar.{u} r))) ≫ (torusIso Ω r).hom.hom.hom) ≫
      eG.hom.hom.hom = algPoint ((torusEval t).comp (coefHom (toDiagHom eG (torusIso Ω r) φ))) := h4.symm.trans h1
  have he : eG.hom.hom.hom ≫ eG.inv.hom.hom = 𝟙 _ := congr(($(eG.hom_inv_id)).hom.hom)
  have h6 : φ.app (𝟙 _) (torusPoint t) = fieldOverIso.inv ≫
      φ.app fieldOverIso.hom ((algPoint (torusEval t) : FieldPoints Ω (MonoidAlgebra Ω (TorusChar.{u} r))) ≫ (torusIso Ω r).hom.hom.hom) := by
    rw [← φ.app_comp, Iso.inv_hom_id]
    rfl
  rw [fieldPointsHom_apply, ← h5, Category.assoc, he, Category.comp_id, h6]

/-- The values of a homomorphism from a torus are in a subtorus. Every point of the subtorus is a value, after an epimorphism. -/
theorem exists_torus_of_homSections [IsAlgClosed Ω] [IsAffineHom G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    (φ : HomSections (Grp.mk (diagonalizableGroup (Spec (.of Ω)) (TorusChar.{u} r))) G (Over.mk (𝟙 (Spec (.of Ω))))) :
    ∃ L : SubgroupSections G (Over.mk (𝟙 (Spec (.of Ω)))), IsTorusSubgroup L ∧ (∀ ⦃Z : Over (Spec (.of Ω))⦄ (f : Z ⟶ Over.mk (𝟙 (Spec (.of Ω))))
      (y : Z ⟶ diagonalizableGroup (Spec (.of Ω)) (TorusChar.{u} r)), φ.app f y ∈ L.carrier f) ∧
      ∀ ⦃Z : Over (Spec (.of Ω))⦄ (f : Z ⟶ Over.mk (𝟙 (Spec (.of Ω)))) (x : Z ⟶ G.X), x ∈ L.carrier f → ∃ (Z' : Over (Spec (.of Ω))) (j : Z' ⟶ Z)
        (y : Z' ⟶ diagonalizableGroup (Spec (.of Ω)) (TorusChar.{u} r)), Epi j ∧ φ.app (j ≫ f) y = j ≫ x := by
  let T : Over (Spec (.of Ω)) := Over.mk (𝟙 (Spec (.of Ω)))
  let D : Grp (Over (Spec (.of Ω))) := Grp.mk (diagonalizableGroup (Spec (.of Ω)) (TorusChar.{u} r))
  have hD : IsMultiplicativeType ((GroupScheme.baseChange T.hom).obj D) := (isMultiplicativeType_diagonalizableGroup _ _).baseChange _
  have i1 : LocallyOfFiniteType ((GroupScheme.baseChange T.hom).obj D).X.hom :=
    inferInstanceAs (LocallyOfFiniteType (pullback.snd (diagonalizableGroup (Spec (.of Ω)) (TorusChar.{u} r)).hom T.hom))
  obtain ⟨I, hI, hle, hepi⟩ := exists_multImage (T := T) hD (homOfSectionsOver φ)
  have hval ⦃Z : Over (Spec (.of Ω))⦄ (f : Z ⟶ T) (y : Z ⟶ diagonalizableGroup (Spec (.of Ω)) (TorusChar.{u} r)) : φ.app f y ∈ I.carrier f :=
    hle f ⟨leftPoints D f y, leftPoints_app φ f y⟩
  have hsurj ⦃Z : Over (Spec (.of Ω))⦄ (f : Z ⟶ T) (x : Z ⟶ G.X) (hx : x ∈ I.carrier f) : ∃ (Z' : Over (Spec (.of Ω))) (j : Z' ⟶ Z)
      (y : Z' ⟶ diagonalizableGroup (Spec (.of Ω)) (TorusChar.{u} r)), Epi j ∧ φ.app (j ≫ f) y = j ≫ x := by
    obtain ⟨Z', j, hj, y, hy⟩ := hepi f x hx
    let y' : Z' ⟶ D.X := (leftPoints D (j ≫ f)).symm y
    refine ⟨Z', j, y', hj, (leftPoints G (j ≫ f)).injective ?_⟩
    rw [← leftPoints_app, ← hy]
    exact congrArg (· ≫ (homOfSectionsOver φ).hom.hom) ((leftPoints D (j ≫ f)).apply_symm_apply y)
  refine ⟨I, isTorusSubgroup_of_epi (fun b n hn hbn ↦ ?_) hI φ hval hsurj, hval, hsurj⟩
  refine Multiplicative.toAdd.injective (funext fun i ↦ ?_)
  have h1 : n • (Multiplicative.toAdd b) i = 0 := congrFun (congrArg Multiplicative.toAdd hbn) i
  exact (smul_eq_zero.mp h1).resolve_left hn.ne'

end Sections

end SGA.SGA3.ExposeXII
