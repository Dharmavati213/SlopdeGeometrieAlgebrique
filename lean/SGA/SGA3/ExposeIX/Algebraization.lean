/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.CommAlg.FormalGroupAlgebra
import SGA.Foundations.GroupScheme.DiagonalizableCharacters
import SGA.SGA3.ExposeIX.Agreement

/-!
# SGA 3, Exposé IX, 7.1 and 7.2: homomorphisms over a complete ring

Let `R` be a noetherian ring, complete for the topology of an ideal `I`, and `G` an affine group scheme over `Spec R`.

* `exists_hom_of_formal_split`: 7.1 for `H = D(M)`. A compatible family of homomorphisms `H ⟶ G` over the schemes `Spec (R / I ^ n)`
  comes from a homomorphism over `Spec R`.
* `eq_of_agreeOver_pow_split`: two homomorphisms `D(M) ⟶ G` which agree over all `Spec (R / I ^ n)` are equal.

7.2 is `finite_support_of_decomposable`. The case of an isotrivial group `H` is in `SGA.SGA3.ExposeIX.AlgebraizationIsotrivial`.
-/

set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open MonObj SGA.SGA3.ExposeVIII SGA.SGA3.ExposeX GroupScheme GroupPoints
open scoped TensorProduct

namespace SGA.SGA3.ExposeIX

variable {R : Type u} [CommRing R]

section SpecPoints

variable {A : Type u} [CommRing A] [HopfAlgebra R A] {B : Type u} [CommRing B] [Algebra R B]

lemma specPt_injective {x y : A →ₐ[R] B} (h : specPt x = specPt y) : x = y := by
  have h1 : Spec.map (CommRingCat.ofHom x.toRingHom) = Spec.map (CommRingCat.ofHom y.toRingHom) := congrArg ptLeft h
  rw [Spec.map_inj] at h1
  exact AlgHom.ext fun a ↦ congr(($h1).hom a)

/-- The product of two points of `Spec A` with values in an algebra. -/
lemma specPt_mul (x y : A →ₐ[R] B) : specPt x * specPt y =
    specPt ((Algebra.TensorProduct.lift x y fun _ _ ↦ Commute.all _ _).comp (Bialgebra.comulAlgHom R A)) := by
  let κ : A ⊗[R] A →ₐ[R] B := Algebra.TensorProduct.lift x y fun _ _ ↦ Commute.all _ _
  have h1 := congrArg (pt (algPoints (specGrp R A).X) κ) (specPt_comul (R := R) (A := A))
  rw [pt_specPt, map_mul, pt_specPt, pt_specPt] at h1
  rw [h1]
  congr 2
  · exact (Algebra.TensorProduct.lift_comp_includeLeft x y fun _ _ ↦ Commute.all _ _).symm
  · exact (Algebra.TensorProduct.lift_comp_includeRight x y fun _ _ ↦ Commute.all _ _).symm

end SpecPoints

section Core

variable {M : Type u} [CommGroup M] (I : Ideal R)

/-- The reduction `R[M] → (R / I)[M]`. -/
noncomputable def redAlg (M : Type u) [CommGroup M] (I : Ideal R) : MonoidAlgebra R M →ₐ[R] MonoidAlgebra (R ⧸ I) M :=
  { MonoidAlgebra.mapRingHom M (Ideal.Quotient.mk I) with
    commutes' := fun r ↦ by
      ext m
      simp }

lemma redAlg_apply (f : MonoidAlgebra R M) : redAlg M I f = MonoidAlgebra.mapRingHom M (Ideal.Quotient.mk I) f := rfl

/-- The homomorphism of group algebras over `R / I` defined by a homomorphism of groups. -/
noncomputable def domAlg {N : Type u} [CommGroup N] (I : Ideal R) (f : M →* N) :
    MonoidAlgebra (R ⧸ I) M →ₐ[R] MonoidAlgebra (R ⧸ I) N :=
  (MonoidAlgebra.mapDomainAlgHom (R ⧸ I) (R ⧸ I) f).restrictScalars R

lemma domAlg_apply {N : Type u} [CommGroup N] (f : M →* N) (x : MonoidAlgebra (R ⧸ I) M) :
    domAlg I f x = MonoidAlgebra.mapDomainRingHom (R ⧸ I) f x := rfl

/-- `R[M] ⊗ R[M] → (R / I)[M × M]`. -/
noncomputable def pairAlg (M : Type u) [CommGroup M] (I : Ideal R) :
    MonoidAlgebra R M ⊗[R] MonoidAlgebra R M →ₐ[R] MonoidAlgebra (R ⧸ I) (M × M) :=
  Algebra.TensorProduct.lift ((domAlg I (MonoidHom.inl M M)).comp (redAlg M I)) ((domAlg I (MonoidHom.inr M M)).comp (redAlg M I))
    fun _ _ ↦ Commute.all _ _

lemma redAlg_single (m : M) (r : R) : redAlg M I (MonoidAlgebra.single m r) = MonoidAlgebra.single m (Ideal.Quotient.mk I r) :=
  MonoidAlgebra.mapRingHom_single _ _ _

lemma domAlg_single {N : Type u} [CommGroup N] (f : M →* N) (m : M) (r : R ⧸ I) :
    domAlg I f (MonoidAlgebra.single m r) = MonoidAlgebra.single (f m) r := MonoidAlgebra.mapDomain_single

lemma pairAlg_single (m m' : M) : pairAlg M I (MonoidAlgebra.single m 1 ⊗ₜ MonoidAlgebra.single m' 1) =
    MonoidAlgebra.single (m, m') 1 := by
  refine (Algebra.TensorProduct.lift_tmul _ _ _ _ _).trans ?_
  rw [AlgHom.comp_apply, AlgHom.comp_apply, redAlg_single, redAlg_single, domAlg_single, domAlg_single, map_one,
    MonoidAlgebra.single_mul_single]
  simp

lemma pairAlg_comp_comul : (pairAlg M I).comp (Bialgebra.comulAlgHom R (MonoidAlgebra R M)) =
    (domAlg I ((MonoidHom.id M).prod (MonoidHom.id M))).comp (redAlg M I) := by
  apply MonoidAlgebra.algHom_ext
  swap
  · exact Subsingleton.elim (α := R →ₐ[R] MonoidAlgebra (R ⧸ I) (M × M)) _ _
  intro m
  have h1 : Bialgebra.comulAlgHom R (MonoidAlgebra R M) (MonoidAlgebra.single m 1) =
      MonoidAlgebra.single m 1 ⊗ₜ MonoidAlgebra.single m 1 := by
    refine (MonoidAlgebra.comul_single m (1 : R)).trans ?_
    rw [CommSemiring.comul_apply, TensorProduct.map_tmul]
    rfl
  rw [AlgHom.comp_apply, AlgHom.comp_apply, h1, pairAlg_single, redAlg_single, domAlg_single, map_one]
  rfl

/-- The coefficients of the image in `(R / I)[M × M]`. -/
lemma coeff_pairAlg (z : MonoidAlgebra R M ⊗[R] MonoidAlgebra R M) (p : M × M) : (pairAlg M I z).coeff p =
    Ideal.Quotient.mk I (((MonoidAlgebra.basis M R).tensorProduct (MonoidAlgebra.basis M R)).repr z p) := by
  classical
  let l₁ : MonoidAlgebra R M ⊗[R] MonoidAlgebra R M →ₗ[R] R ⧸ I :=
    { toFun := fun z ↦ (pairAlg M I z).coeff p
      map_add' := fun x y ↦ by rw [map_add]; rfl
      map_smul' := fun r x ↦ by rw [map_smul]; rfl }
  let l₂ : MonoidAlgebra R M ⊗[R] MonoidAlgebra R M →ₗ[R] R ⧸ I :=
    { toFun := fun z ↦ Ideal.Quotient.mk I (((MonoidAlgebra.basis M R).tensorProduct (MonoidAlgebra.basis M R)).repr z p)
      map_add' := fun x y ↦ by rw [map_add, Finsupp.add_apply, map_add]
      map_smul' := fun r x ↦ by rw [map_smul, Finsupp.smul_apply, smul_eq_mul, map_mul]; rfl }
  have h : l₁ = l₂ := by
    refine ((MonoidAlgebra.basis M R).tensorProduct (MonoidAlgebra.basis M R)).ext fun q ↦ ?_
    change (pairAlg M I (((MonoidAlgebra.basis M R).tensorProduct (MonoidAlgebra.basis M R)) q)).coeff p =
      Ideal.Quotient.mk I (((MonoidAlgebra.basis M R).tensorProduct (MonoidAlgebra.basis M R)).repr
        (((MonoidAlgebra.basis M R).tensorProduct (MonoidAlgebra.basis M R)) q) p)
    rw [Module.Basis.repr_self, Module.Basis.tensorProduct_apply, MonoidAlgebra.basis_apply, MonoidAlgebra.basis_apply, pairAlg_single,
      Finsupp.single_apply]
    refine (Finsupp.single_apply (a := (q.1, q.2)) (a' := p) (b := (1 : R ⧸ I))).trans ?_
    split_ifs with h
    · exact (map_one _).symm
    · exact (map_zero _).symm
  exact congr($h z)

/-- The maps `R[M] ⊗ R[M] → (R / I ^ n)[M × M]` are jointly injective, if `R` is separated. -/
lemma ext_of_pairAlg [IsHausdorff I R] {x y : MonoidAlgebra R M ⊗[R] MonoidAlgebra R M}
    (h : ∀ n, pairAlg M (I ^ n) x = pairAlg M (I ^ n) y) : x = y := by
  refine ((MonoidAlgebra.basis M R).tensorProduct (MonoidAlgebra.basis M R)).repr.injective (Finsupp.ext fun p ↦ ?_)
  refine eq_of_forall_mk_eq I fun n ↦ ?_
  rw [← coeff_pairAlg, ← coeff_pairAlg, h n]

end Core

section Family

/-- The structure morphism `Spec B ⟶ Spec (R / I)` of an algebra over `R / I`. -/
noncomputable def specToClosed (I : Ideal R) (B : Type u) [CommRing B] [Algebra R B] [Algebra (R ⧸ I) B] [IsScalarTower R (R ⧸ I) B] :
    (Spec (.of B)).asOver (Spec (.of R)) ⟶ closedOver I :=
  Over.homMk (Spec.map (CommRingCat.ofHom (algebraMap (R ⧸ I) B))) (by
    change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq])

/-- The morphism of spectra defined by a homomorphism of algebras. -/
noncomputable def specHom {B B' : Type u} [CommRing B] [Algebra R B] [CommRing B'] [Algebra R B'] (f : B →ₐ[R] B') :
    (Spec (.of B')).asOver (Spec (.of R)) ⟶ (Spec (.of B)).asOver (Spec (.of R)) :=
  Over.homMk (Spec.map (CommRingCat.ofHom f.toRingHom)) (by
    change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    exact congrArg (fun g ↦ Spec.map (CommRingCat.ofHom g)) f.comp_algebraMap)

/-- The inclusion of `Spec (R / I ^ n)` in `Spec (R / I ^ (n + 1))`. -/
noncomputable def closedStep (I : Ideal R) (n : ℕ) : closedOver (I ^ n) ⟶ closedOver (I ^ (n + 1)) :=
  Over.homMk (Spec.map (CommRingCat.ofHom (Ideal.Quotient.factor (Ideal.pow_le_pow_right n.le_succ)))) (by
    change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    rfl)

/-- There is at most one map to a closed subscheme. -/
lemma closedOver_hom_ext {J : Ideal R} {T : Over (Spec (.of R))} (f g : T ⟶ closedOver J) : f = g := by
  have : Mono (specBase R (R ⧸ J)) := by
    have : IsClosedImmersion (specBase R (R ⧸ J)) := IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
    infer_instance
  refine Over.OverMorphism.ext ((cancel_mono (specBase R (R ⧸ J))).mp ?_)
  exact (Over.w f).trans (Over.w g).symm

variable {H G : Grp (Over (Spec (.of R)))} {I : Ideal R}

/-- A compatible family of homomorphisms `H ⟶ G` over the schemes `Spec (R / I ^ n)`. -/
def IsCompatibleFamily (φ : ∀ n, HomSections H G (closedOver (I ^ n))) : Prop :=
  ∀ n, (φ (n + 1)).res (closedStep I n) = φ n

variable {M : Type u} [CommGroup M] {C : Type u} [CommRing C] [HopfAlgebra R C]
  (φ : ∀ n, HomSections (specGrp R (MonoidAlgebra R M)) (specGrp R C) (closedOver (I ^ n)))

/-- The universal point of `D(M)` over `R / I`. -/
noncomputable def univPt (M : Type u) [CommGroup M] (I : Ideal R) :
    (Spec (.of (MonoidAlgebra (R ⧸ I) M))).asOver (Spec (.of R)) ⟶ (specGrp R (MonoidAlgebra R M)).X :=
  (specPt (redAlg M I) : Pt (algPoints (specGrp R (MonoidAlgebra R M)).X) _)

lemma exists_ringHom (n : ℕ) : ∃ ψ : C →ₐ[R] MonoidAlgebra (R ⧸ I ^ n) M,
    (specPt ψ : Pt (algPoints (specGrp R C).X) _) = (φ n).app (specToClosed (I ^ n) _) (univPt M (I ^ n)) := exists_specPt_eq _

/-- Composition of a point of `Spec A` with a morphism of spectra. -/
lemma specHom_comp_specPt {A : Type u} [CommRing A] [HopfAlgebra R A] {B B' : Type u} [CommRing B] [Algebra R B] [CommRing B']
    [Algebra R B'] (f : B →ₐ[R] B') (x : A →ₐ[R] B) :
    specHom f ≫ (specPt x : (Spec (.of B)).asOver (Spec (.of R)) ⟶ (specGrp R A).X) = specPt (f.comp x) := by
  refine Over.OverMorphism.ext ?_
  change Spec.map _ ≫ Spec.map _ = Spec.map _
  rw [← Spec.map_comp]
  rfl

variable {φ} (ψ : ∀ n, C →ₐ[R] MonoidAlgebra (R ⧸ I ^ n) M)
  (hψ : ∀ n, (specPt (ψ n) : Pt (algPoints (specGrp R C).X) _) = (φ n).app (specToClosed (I ^ n) _) (univPt M (I ^ n)))

include hψ in
/-- The value of `φ n` on any point is computed by `ψ n`. -/
lemma app_eq_specPt (n : ℕ) {B : Type u} [CommRing B] [Algebra R B] (f : MonoidAlgebra (R ⧸ I ^ n) M →ₐ[R] B)
    (t : (Spec (.of B)).asOver (Spec (.of R)) ⟶ closedOver (I ^ n)) :
    (φ n).app t (specPt (f.comp (redAlg M (I ^ n))) : Pt (algPoints (specGrp R (MonoidAlgebra R M)).X) _) =
      (specPt (f.comp (ψ n)) : Pt (algPoints (specGrp R C).X) _) := by
  have h1 : t = specHom f ≫ specToClosed (I ^ n) _ := closedOver_hom_ext _ _
  rw [h1, ← specHom_comp_specPt, ← specHom_comp_specPt, hψ]
  exact (φ n).app_comp (specToClosed (I ^ n) _) (specHom f) (univPt M (I ^ n))

include hψ in
/-- `ψ n` respects the comultiplications. -/
lemma comul_family (n : ℕ) : (domAlg (I ^ n) ((MonoidHom.id M).prod (MonoidHom.id M))).comp (ψ n) =
    (Algebra.TensorProduct.lift ((domAlg (I ^ n) (MonoidHom.inl M M)).comp (ψ n))
      ((domAlg (I ^ n) (MonoidHom.inr M M)).comp (ψ n)) fun _ _ ↦ Commute.all _ _).comp (Bialgebra.comulAlgHom R C) := by
  apply specPt_injective (A := C)
  rw [← specPt_mul]
  let t := specToClosed (I ^ n) (MonoidAlgebra (R ⧸ I ^ n) (M × M))
  rw [← app_eq_specPt ψ hψ n _ t, ← app_eq_specPt ψ hψ n _ t, ← app_eq_specPt ψ hψ n _ t]
  refine Eq.trans ?_ ((φ n).app_mul t _ _)
  refine congrArg ((φ n).app t) ?_
  refine Eq.trans ?_ (specPt_mul _ _).symm
  exact congrArg specPt (pairAlg_comp_comul (I ^ n)).symm

include hψ in
/-- The condition on coefficients in `exists_algHom_of_compatible`. -/
lemma coeff_family [DecidableEq M] (n : ℕ) (c : C) (r : Coalgebra.Repr R c (C × C)) (m m' : M) :
    (if m = m' then (ψ n c).coeff m else 0) = ∑ i ∈ r.index, (ψ n (r.left i)).coeff m * (ψ n (r.right i)).coeff m' := by
  have h := congr(($(comul_family ψ hψ n) c).coeff (m, m'))
  have hl : (domAlg (I ^ n) ((MonoidHom.id M).prod (MonoidHom.id M)) (ψ n c)).coeff (m, m') =
      if m = m' then (ψ n c).coeff m else 0 := MonoidAlgebra.coeff_mapDomain_diag (ψ n c) m m'
  refine hl.symm.trans (h.trans ?_)
  rw [AlgHom.comp_apply, Bialgebra.comulAlgHom_apply, ← r.eq, map_sum, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Algebra.TensorProduct.lift_tmul]
  exact MonoidAlgebra.coeff_mapDomain_inl_mul_mapDomain_inr (ψ n (r.left i)) (ψ n (r.right i)) m m'

include hψ in
/-- The family `ψ` is compatible. -/
lemma factor_family (hφ : IsCompatibleFamily φ) (n : ℕ) (c : C) (m : M) :
    Ideal.Quotient.factor (Ideal.pow_le_pow_right n.le_succ) ((ψ (n + 1) c).coeff m) = (ψ n c).coeff m := by
  let f : MonoidAlgebra (R ⧸ I ^ (n + 1)) M →ₐ[R] MonoidAlgebra (R ⧸ I ^ n) M :=
    { MonoidAlgebra.mapRingHom M (Ideal.Quotient.factor (Ideal.pow_le_pow_right n.le_succ)) with
      commutes' := fun r ↦ by
        ext m
        simp }
  have hf : f.comp (redAlg M (I ^ (n + 1))) = redAlg M (I ^ n) := by
    refine AlgHom.ext fun x ↦ MonoidAlgebra.ext (Finsupp.ext fun m ↦ ?_)
    change (MonoidAlgebra.mapRingHom M _ (MonoidAlgebra.mapRingHom M _ x)).coeff m = (MonoidAlgebra.mapRingHom M _ x).coeff m
    rw [MonoidAlgebra.coeff_mapRingHom, MonoidAlgebra.coeff_mapRingHom, MonoidAlgebra.coeff_mapRingHom, Ideal.Quotient.factor_mk]
  have h1 := app_eq_specPt ψ hψ (n + 1) f (specToClosed (I ^ n) _ ≫ closedStep I n)
  have h2 : specPt (f.comp (ψ (n + 1))) = specPt (ψ n) := by
    refine h1.symm.trans (Eq.trans ?_ (hψ n).symm)
    rw [hf, ← hφ n]
    rfl
  have h3 : f (ψ (n + 1) c) = ψ n c := congr($(specPt_injective h2) c)
  rw [← h3]
  exact (MonoidAlgebra.coeff_mapRingHom _ _ _).symm

end Family

section Split

variable {M : Type u} [CommGroup M] {I : Ideal R} {C : Type u} [CommRing C] [HopfAlgebra R C]

/-- If `Spec B` maps to `Spec (R / J)`, homomorphisms `R[M] → B` factor through `(R / J)[M]`. -/
lemma exists_comp_redAlg {J : Ideal R} {B : Type u} [CommRing B] [Algebra R B]
    (t : (Spec (.of B)).asOver (Spec (.of R)) ⟶ closedOver J) (χ : MonoidAlgebra R M →ₐ[R] B) :
    ∃ f : MonoidAlgebra (R ⧸ J) M →ₐ[R] B, f.comp (redAlg M J) = χ := by
  let l : Spec (.of B) ⟶ Spec (.of (R ⧸ J)) := t.left
  have hl : l ≫ Spec.map (CommRingCat.ofHom (algebraMap R (R ⧸ J))) = Spec.map (CommRingCat.ofHom (algebraMap R B)) := Over.w t
  obtain ⟨g, hg⟩ := Spec.map_surjective l
  rw [← hg, ← Spec.map_comp, Spec.map_inj] at hl
  have hgR (r : R) : g.hom (Ideal.Quotient.mk J r) = algebraMap R B r := congr(($hl).hom r)
  let f : MonoidAlgebra (R ⧸ J) M →ₐ[R] B :=
    { MonoidAlgebra.liftNCRingHom g.hom ((χ : MonoidAlgebra R M →* B).comp (MonoidAlgebra.of R M)) fun _ _ ↦ Commute.all _ _ with
      commutes' := fun r ↦ by
        have h1 : algebraMap R (MonoidAlgebra (R ⧸ J) M) r = MonoidAlgebra.single 1 (Ideal.Quotient.mk J r) := rfl
        change MonoidAlgebra.liftNCRingHom g.hom _ _ (algebraMap R (MonoidAlgebra (R ⧸ J) M) r) = _
        rw [h1, MonoidAlgebra.liftNCRingHom_single, hgR, map_one, _root_.mul_one] }
  refine ⟨f, ?_⟩
  apply MonoidAlgebra.algHom_ext
  swap
  · exact Subsingleton.elim (α := R →ₐ[R] B) _ _
  intro m
  rw [AlgHom.comp_apply, redAlg_single, map_one]
  change MonoidAlgebra.liftNCRingHom g.hom ((χ : MonoidAlgebra R M →* B).comp (MonoidAlgebra.of R M)) (fun _ _ ↦ Commute.all _ _)
    (MonoidAlgebra.single m 1) = χ (MonoidAlgebra.single m 1)
  rw [MonoidAlgebra.liftNCRingHom_single, map_one, _root_.one_mul]
  rfl

/-- The values of a family on affine points, if all `ψ n` come from `Φ`. -/
lemma app_eq_comp_specPt {φ : ∀ n, HomSections (specGrp R (MonoidAlgebra R M)) (specGrp R C) (closedOver (I ^ n))}
    (ψ : ∀ n, C →ₐ[R] MonoidAlgebra (R ⧸ I ^ n) M)
    (hψ : ∀ n, (specPt (ψ n) : Pt (algPoints (specGrp R C).X) _) = (φ n).app (specToClosed (I ^ n) _) (univPt M (I ^ n)))
    {Φ : C →ₐ[R] MonoidAlgebra R M} (hΦ : ∀ n, (redAlg M (I ^ n)).comp Φ = ψ n) (n : ℕ) {B : Type u} [CommRing B] [Algebra R B]
    (t : (Spec (.of B)).asOver (Spec (.of R)) ⟶ closedOver (I ^ n))
    (x : (Spec (.of B)).asOver (Spec (.of R)) ⟶ (specGrp R (MonoidAlgebra R M)).X) :
    (φ n).app t x = x ≫ (specPt Φ : (Spec (.of (MonoidAlgebra R M))).asOver (Spec (.of R)) ⟶ (specGrp R C).X) := by
  obtain ⟨χ, hχ⟩ := exists_specPt_eq (A := MonoidAlgebra R M) x
  obtain ⟨f, hf⟩ := exists_comp_redAlg t χ
  rw [← hχ, ← hf]
  refine (app_eq_specPt ψ hψ n f t).trans ?_
  rw [← hΦ n, ← AlgHom.comp_assoc, hf]
  exact (specHom_comp_specPt χ Φ).symm

/-- Every point with values in `T` is determined by its restrictions to affine schemes over `T`. -/
lemma hom_ext_affine {T Y : Over (Spec (.of R))} {f g : T ⟶ Y}
    (h : ∀ (B : Type u) [CommRing B] [Algebra R B] (a : (Spec (.of B)).asOver (Spec (.of R)) ⟶ T), a ≫ f = a ≫ g) : f = g := by
  refine Over.OverMorphism.ext (T.left.affineCover.hom_ext _ _ fun j ↦ ?_)
  let B : CommRingCat.{u} := T.left.affineOpenCover.X j
  let a₀ : Spec (.of B) ⟶ T.left := T.left.affineCover.f j
  obtain ⟨ρ, hρ⟩ := Spec.map_surjective (a₀ ≫ T.hom)
  let : Algebra R B := ρ.hom.toAlgebra
  exact congr(($(h B (Over.homMk a₀ hρ.symm))).left)

/-- IX.7.1 for `H = Spec R[M]` and `G = Spec C`. -/
lemma exists_hom_of_formal_spec [IsNoetherianRing R] [IsAdicComplete I R]
    (φ : ∀ n, HomSections (specGrp R (MonoidAlgebra R M)) (specGrp R C) (closedOver (I ^ n))) (hφ : IsCompatibleFamily φ) :
    ∃ u : specGrp R (MonoidAlgebra R M) ⟶ specGrp R C, ∀ n ⦃T : Over (Spec (.of R))⦄ (t : T ⟶ closedOver (I ^ n))
      (x : T ⟶ (specGrp R (MonoidAlgebra R M)).X), x ≫ u.hom.hom = (φ n).app t x := by
  classical
  choose ψ hψ using exists_ringHom φ
  obtain ⟨Φ, hΦ⟩ := exists_algHom_of_compatible I ψ (factor_family ψ hψ hφ) (coeff_family ψ hψ)
  have hΦ' (n : ℕ) : (redAlg M (I ^ n)).comp Φ = ψ n := AlgHom.ext (hΦ n)
  -- `Φ` respects the comultiplications
  have hcom : (Bialgebra.comulAlgHom R (MonoidAlgebra R M)).comp Φ =
      (Algebra.TensorProduct.lift ((Algebra.TensorProduct.includeLeft : MonoidAlgebra R M →ₐ[R] _).comp Φ)
        (Algebra.TensorProduct.includeRight.comp Φ) fun _ _ ↦ Commute.all _ _).comp (Bialgebra.comulAlgHom R C) := by
    refine AlgHom.ext fun c ↦ ext_of_pairAlg I fun n ↦ ?_
    have h1 : (pairAlg M (I ^ n)).comp ((Bialgebra.comulAlgHom R (MonoidAlgebra R M)).comp Φ) =
        (domAlg (I ^ n) ((MonoidHom.id M).prod (MonoidHom.id M))).comp (ψ n) := by
      rw [← AlgHom.comp_assoc, pairAlg_comp_comul, AlgHom.comp_assoc, hΦ']
    have h2 : (pairAlg M (I ^ n)).comp (Algebra.TensorProduct.lift
        ((Algebra.TensorProduct.includeLeft : MonoidAlgebra R M →ₐ[R] _).comp Φ)
        (Algebra.TensorProduct.includeRight.comp Φ) fun _ _ ↦ Commute.all _ _) =
        Algebra.TensorProduct.lift ((domAlg (I ^ n) (MonoidHom.inl M M)).comp (ψ n))
          ((domAlg (I ^ n) (MonoidHom.inr M M)).comp (ψ n)) fun _ _ ↦ Commute.all _ _ := by
      rw [← hΦ']
      ext x <;> simp [pairAlg]
    have h3 := comul_family ψ hψ n
    rw [← h1, ← h2, AlgHom.comp_assoc] at h3
    exact congr($h3 c)
  let w : (Spec (.of (MonoidAlgebra R M))).asOver (Spec (.of R)) ⟶ (specGrp R C).X := specPt Φ
  have hw : IsMonHom w := isMonHom_of_pt_comul w (by
    change pt (algPoints (specGrp R C).X) _ (specPt Φ) = pt (algPoints (specGrp R C).X) _ (specPt Φ) *
      pt (algPoints (specGrp R C).X) _ (specPt Φ)
    rw [pt_specPt, pt_specPt, pt_specPt, specPt_mul, hcom])
  refine ⟨Grp.ofHom w, fun n T t x ↦ ?_⟩
  refine hom_ext_affine fun B _ _ a ↦ ?_
  rw [← (φ n).app_comp, ← Category.assoc]
  exact (app_eq_comp_specPt ψ hψ hΦ' n (a ≫ t) (a ≫ x)).symm

/-- IX.7.1, injectivity, for `H = Spec R[M]` and `G = Spec C`. -/
lemma eq_of_agreeOver_pow_spec [IsHausdorff I R] {u v : specGrp R (MonoidAlgebra R M) ⟶ specGrp R C}
    (h : ∀ n, AgreeOver u v (closedOver (I ^ n))) : u = v := by
  obtain ⟨Φ, hΦ⟩ := exists_specPt_eq (A := C) (u.hom.hom : (Spec (.of (MonoidAlgebra R M))).asOver (Spec (.of R)) ⟶ (specGrp R C).X)
  obtain ⟨Φ', hΦ'⟩ := exists_specPt_eq (A := C) (v.hom.hom : (Spec (.of (MonoidAlgebra R M))).asOver (Spec (.of R)) ⟶ (specGrp R C).X)
  have h1 : Φ = Φ' := by
    refine AlgHom.ext fun c ↦ MonoidAlgebra.ext_of_mapRingHom I fun n ↦ ?_
    have h2 := h n (specToClosed (I ^ n) _) (univPt M (I ^ n))
    have h3 : (specPt ((redAlg M (I ^ n)).comp Φ) : (Spec (.of (MonoidAlgebra (R ⧸ I ^ n) M))).asOver (Spec (.of R)) ⟶
        (specGrp R C).X) = specPt ((redAlg M (I ^ n)).comp Φ') := by
      rw [← specHom_comp_specPt, ← specHom_comp_specPt, hΦ, hΦ']
      exact h2
    exact congr($(specPt_injective h3) c)
  refine Grp.hom_ext _ _ ?_
  rw [h1] at hΦ
  exact hΦ.symm.trans hΦ'

end Split

end SGA.SGA3.ExposeIX
