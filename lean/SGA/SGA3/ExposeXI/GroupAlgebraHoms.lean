/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeIX.Algebraization
import SGA.SGA3.ExposeXI.HomLifting

/-!
# SGA 3, Exposé XI, §4: homomorphisms from a diagonalizable group, as maps of algebras

Let `R` be a ring, `M` a commutative group, and `C` a commutative Hopf algebra over `R`. Let `B` be an `R`-algebra. A homomorphism
`D(M) ⟶ Spec C` over `Spec B` is the same as a map of algebras `C → B[M]` that respects the comultiplications.

* `IsGroupAlgHom`: the condition on the map `C → B[M]`.
* `coefHom`: the map `C → B[M]` of a homomorphism over `Spec B`.
* `coefHom_res`, `coefHom_precomp`: it is compatible with a change of `B` and with maps `M → N`.
* `coefHom_injective`, `exists_coefHom_eq`: this is a bijection.
* `exists_res_eq_of_injective`: let `B₀ ⊆ B`, and `φ` a homomorphism over `Spec B`. If its restriction to `D(M / M ^ n)` is defined over `B₀`, for a
  suitable `n`, then `φ` is defined over `B₀`.
-/

set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open MonObj SGA.SGA3.ExposeVIII SGA.SGA3.ExposeIX SGA.SGA3.ExposeX GroupScheme GroupPoints
open scoped TensorProduct

namespace SGA.SGA3.ExposeXI

variable {R : Type u} [CommRing R] {M N : Type u} [CommGroup M] [CommGroup N] {C : Type u} [CommRing C] [HopfAlgebra R C]
  {B B' B'' : Type u} [CommRing B] [Algebra R B] [CommRing B'] [Algebra R B'] [CommRing B''] [Algebra R B'']

section Maps

/-- The map `B[M] → B'[M]` defined by a map `B → B'`. -/
noncomputable def mapCoef (M : Type u) [CommGroup M] (b : B →ₐ[R] B') : MonoidAlgebra B M →ₐ[R] MonoidAlgebra B' M :=
  { MonoidAlgebra.mapRingHom M b.toRingHom with
    commutes' := fun r ↦ by
      ext m
      simp }

lemma mapCoef_single (b : B →ₐ[R] B') (m : M) (r : B) : mapCoef M b (MonoidAlgebra.single m r) = MonoidAlgebra.single m (b r) :=
  MonoidAlgebra.mapRingHom_single _ _ _

lemma coeff_mapCoef (b : B →ₐ[R] B') (x : MonoidAlgebra B M) (m : M) : (mapCoef M b x).coeff m = b (x.coeff m) :=
  MonoidAlgebra.coeff_mapRingHom _ _ _

lemma mapCoef_injective {b : B →ₐ[R] B'} (hb : Function.Injective b) : Function.Injective (mapCoef M b) := fun x y h ↦
  MonoidAlgebra.ext (Finsupp.ext fun m ↦ hb (by rw [← coeff_mapCoef, ← coeff_mapCoef, h]))

/-- The map `B[M] → B[N]` defined by a map `M → N`. -/
noncomputable def mapChar (B : Type u) [CommRing B] [Algebra R B] (f : M →* N) : MonoidAlgebra B M →ₐ[R] MonoidAlgebra B N :=
  MonoidAlgebra.mapDomainAlgHom R B f

lemma mapChar_single (f : M →* N) (m : M) (r : B) : mapChar (R := R) B f (MonoidAlgebra.single m r) = MonoidAlgebra.single (f m) r :=
  MonoidAlgebra.mapDomain_single

/-- The map `B[M] → B'` defined by a map `B → B'` and a character of `M`. -/
noncomputable def evalChar (b : B →ₐ[R] B') (χ : M →* B') : MonoidAlgebra B M →ₐ[R] B' :=
  { MonoidAlgebra.liftNCRingHom b.toRingHom χ fun _ _ ↦ Commute.all _ _ with
    commutes' := fun r ↦ by
      have h1 : algebraMap R (MonoidAlgebra B M) r = MonoidAlgebra.single 1 (algebraMap R B r) := rfl
      change MonoidAlgebra.liftNCRingHom b.toRingHom χ _ (algebraMap R (MonoidAlgebra B M) r) = _
      rw [h1, MonoidAlgebra.liftNCRingHom_single, map_one, _root_.mul_one]
      exact b.commutes r }

lemma evalChar_single (b : B →ₐ[R] B') (χ : M →* B') (m : M) (r : B) : evalChar b χ (MonoidAlgebra.single m r) = b r * χ m :=
  MonoidAlgebra.liftNCRingHom_single b.toRingHom χ (fun _ _ ↦ Commute.all _ _) m r

/-- Maps of algebras from `B[M]` are equal if they agree on the elements `r m`. -/
lemma algHom_ext_single {f g : MonoidAlgebra B M →ₐ[R] B'} (h : ∀ m r, f (MonoidAlgebra.single m r) = g (MonoidAlgebra.single m r)) : f = g := by
  refine AlgHom.ext fun x ↦ ?_
  induction x using MonoidAlgebra.induction_linear with
  | zero => rw [map_zero, map_zero]
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | single m r => exact h m r

lemma mapChar_comp_mapCoef (b : B →ₐ[R] B') (f : M →* N) : (mapChar B' f).comp (mapCoef M b) = (mapCoef N b).comp (mapChar B f) :=
  algHom_ext_single fun m r ↦ by
    rw [AlgHom.comp_apply, AlgHom.comp_apply, mapCoef_single, mapChar_single, mapChar_single, mapCoef_single]

lemma mapCoef_comp (b : B →ₐ[R] B') (b' : B' →ₐ[R] B'') : (mapCoef M b').comp (mapCoef M b) = mapCoef M (b'.comp b) :=
  algHom_ext_single fun m r ↦ by
    rw [AlgHom.comp_apply, mapCoef_single, mapCoef_single, mapCoef_single]
    rfl

/-- The diagonal map `M → M × M`. -/
def diagChar (M : Type u) [CommGroup M] : M →* M × M := (MonoidHom.id M).prod (MonoidHom.id M)

/-- The map `C ⊗ C → D` defined by two maps `C → D`. -/
noncomputable def pairMap {D : Type u} [CommRing D] [Algebra R D] (x y : C →ₐ[R] D) : C ⊗[R] C →ₐ[R] D :=
  Algebra.TensorProduct.lift x y fun _ _ ↦ Commute.all _ _

omit [HopfAlgebra R C] in
lemma comp_pairMap [Algebra R C] {D D' : Type u} [CommRing D] [Algebra R D] [CommRing D'] [Algebra R D'] (f : D →ₐ[R] D') (x y : C →ₐ[R] D) :
    f.comp (Algebra.TensorProduct.lift x y fun _ _ ↦ Commute.all _ _) =
      Algebra.TensorProduct.lift (f.comp x) (f.comp y) fun _ _ ↦ Commute.all _ _ := by
  ext z <;> simp

/-- A map of algebras `C → B[M]` that respects the comultiplications. -/
def IsGroupAlgHom (ψ : C →ₐ[R] MonoidAlgebra B M) : Prop :=
  (mapChar B (diagChar M)).comp ψ =
    (pairMap ((mapChar B (MonoidHom.inl M M)).comp ψ) ((mapChar B (MonoidHom.inr M M)).comp ψ)).comp (Bialgebra.comulAlgHom R C)

/-- The condition can be checked after an injective change of coefficients. -/
lemma isGroupAlgHom_of_injective {b : B →ₐ[R] B'} (hb : Function.Injective b) {ψ : C →ₐ[R] MonoidAlgebra B M}
    (h : IsGroupAlgHom ((mapCoef M b).comp ψ)) : IsGroupAlgHom ψ := by
  refine AlgHom.ext fun c ↦ mapCoef_injective (M := M × M) hb ?_
  have e (f : M →* M × M) : (mapCoef (M × M) b).comp ((mapChar B f).comp ψ) = (mapChar B' f).comp ((mapCoef M b).comp ψ) := by
    rw [← AlgHom.comp_assoc, ← mapChar_comp_mapCoef, AlgHom.comp_assoc]
  have h1 : ((mapChar B' (diagChar M)).comp ((mapCoef M b).comp ψ)) c = ((pairMap ((mapChar B' (MonoidHom.inl M M)).comp ((mapCoef M b).comp ψ))
    ((mapChar B' (MonoidHom.inr M M)).comp ((mapCoef M b).comp ψ))).comp (Bialgebra.comulAlgHom R C)) c := congr($h c)
  rw [← e, ← e, ← e] at h1
  have h2 : pairMap ((mapCoef (M × M) b).comp ((mapChar B (MonoidHom.inl M M)).comp ψ))
      ((mapCoef (M × M) b).comp ((mapChar B (MonoidHom.inr M M)).comp ψ)) =
      (mapCoef (M × M) b).comp (pairMap ((mapChar B (MonoidHom.inl M M)).comp ψ) ((mapChar B (MonoidHom.inr M M)).comp ψ)) :=
    (comp_pairMap _ _ _).symm
  rw [h2] at h1
  exact h1

end Maps

section Homs

/-- The spectrum of an `R`-algebra, as a scheme over `Spec R`. -/
noncomputable abbrev specOver (R : Type u) [CommRing R] (B : Type u) [CommRing B] [Algebra R B] : Over (Spec (.of R)) :=
  (Spec (.of B)).asOver (Spec (.of R))

variable (R B M) in
/-- The map `B → B[M]`. -/
noncomputable def constAlg : B →ₐ[R] MonoidAlgebra B M := IsScalarTower.toAlgHom R B (MonoidAlgebra B M)

variable (R B M) in
/-- The map `R[M] → B[M]`. -/
noncomputable def univAlg : MonoidAlgebra R M →ₐ[R] MonoidAlgebra B M := mapCoef M (Algebra.ofId R B)

lemma constAlg_apply (r : B) : constAlg R M B r = MonoidAlgebra.single 1 r := rfl

/-- A homomorphism from `D(M)` to `Spec C` over `Spec B`. -/
abbrev DiagHom (M : Type u) [CommGroup M] (C : Type u) [CommRing C] [HopfAlgebra R C] (T : Over (Spec (.of R))) : Type (u + 1) :=
  HomSections (specGrp R (MonoidAlgebra R M)) (specGrp R C) T

lemma exists_coefHom (φ : DiagHom M C (specOver R B)) : ∃ ψ : C →ₐ[R] MonoidAlgebra B M,
    (specPt ψ : Pt (algPoints (specGrp R C).X) _) = φ.app (specHom (constAlg R M B)) (specPt (univAlg R M B)) := exists_specPt_eq _

/-- The map of algebras `C → B[M]` of a homomorphism `D(M) ⟶ Spec C` over `Spec B`. -/
noncomputable def coefHom (φ : DiagHom M C (specOver R B)) : C →ₐ[R] MonoidAlgebra B M := (exists_coefHom φ).choose

lemma specPt_coefHom (φ : DiagHom M C (specOver R B)) :
    (specPt (coefHom φ) : Pt (algPoints (specGrp R C).X) _) = φ.app (specHom (constAlg R M B)) (specPt (univAlg R M B)) :=
  (exists_coefHom φ).choose_spec

lemma specHom_comp_specHom (b : B →ₐ[R] B') (b' : B' →ₐ[R] B'') : specHom b' ≫ specHom b = specHom (b'.comp b) := by
  refine Over.OverMorphism.ext ?_
  change Spec.map _ ≫ Spec.map _ = Spec.map _
  rw [← Spec.map_comp]
  rfl

lemma exists_specHom_eq (f : specOver R B' ⟶ specOver R B) : ∃ b : B →ₐ[R] B', specHom b = f := by
  obtain ⟨g, hg⟩ := Spec.map_surjective f.left
  have h1 : Spec.map g ≫ Spec.map (CommRingCat.ofHom (algebraMap R B)) = Spec.map (CommRingCat.ofHom (algebraMap R B')) := by
    rw [hg]
    exact Over.w f
  rw [← Spec.map_comp, Spec.map_inj] at h1
  exact ⟨{ g.hom with commutes' := fun r ↦ congr(($h1).hom r) }, Over.OverMorphism.ext hg⟩

lemma specHom_injective {b b' : B →ₐ[R] B'} (h : specHom b = specHom b') : b = b' := by
  have h1 : Spec.map (CommRingCat.ofHom b.toRingHom) = Spec.map (CommRingCat.ofHom b'.toRingHom) := congrArg CommaMorphism.left h
  rw [Spec.map_inj] at h1
  exact AlgHom.ext fun a ↦ congr(($h1).hom a)

/-- The value of a homomorphism at a point with values in a ring. -/
lemma app_specHom_specPt (φ : DiagHom M C (specOver R B)) (f : MonoidAlgebra B M →ₐ[R] B') :
    φ.app (specHom (f.comp (constAlg R M B))) (specPt (f.comp (univAlg R M B))) =
      (specPt (f.comp (coefHom φ)) : Pt (algPoints (specGrp R C).X) B') := by
  rw [← specHom_comp_specHom, ← specHom_comp_specPt, ← specHom_comp_specPt, specPt_coefHom]
  exact φ.app_comp _ _ _

/-- Two maps `f` from `B[M]` are equal if they agree on `B` and on `R[M]`. -/
lemma algHom_ext_const_univ {f g : MonoidAlgebra B M →ₐ[R] B'} (h₁ : f.comp (constAlg R M B) = g.comp (constAlg R M B))
    (h₂ : f.comp (univAlg R M B) = g.comp (univAlg R M B)) : f = g := by
  refine algHom_ext_single fun m r ↦ ?_
  have e : MonoidAlgebra.single m r = constAlg R M B r * univAlg R M B (MonoidAlgebra.single m 1) := by
    rw [constAlg_apply, univAlg, mapCoef_single, map_one, MonoidAlgebra.single_mul_single, _root_.one_mul, _root_.mul_one]
  rw [e, map_mul, map_mul]
  exact congrArg₂ (· * ·) congr($h₁ r) congr($h₂ (MonoidAlgebra.single m 1))

lemma evalChar_comp_constAlg (b : B →ₐ[R] B') (χ : M →* B') : (evalChar b χ).comp (constAlg R M B) = b := AlgHom.ext fun r ↦ by
  rw [AlgHom.comp_apply, constAlg_apply, evalChar_single, map_one, _root_.mul_one]

lemma exists_evalChar (b : B →ₐ[R] B') (χ : MonoidAlgebra R M →ₐ[R] B') :
    (evalChar b ((χ : MonoidAlgebra R M →* B').comp (MonoidAlgebra.of R M))).comp (univAlg R M B) = χ := by
  refine algHom_ext_single fun m r ↦ ?_
  have e : MonoidAlgebra.single m r = algebraMap R (MonoidAlgebra R M) r * MonoidAlgebra.single m 1 := by
    change _ = MonoidAlgebra.single 1 r * _
    rw [MonoidAlgebra.single_mul_single, _root_.one_mul, _root_.mul_one]
  rw [e, map_mul, map_mul, AlgHom.commutes, AlgHom.commutes]
  congr 1
  rw [AlgHom.comp_apply, univAlg, mapCoef_single, map_one, evalChar_single, map_one, _root_.one_mul]
  rfl

/-- Every point with values in a ring, over a point of `Spec B`, comes from a map `B[M] → B'`. -/
lemma exists_algHom_point (f : specOver R B' ⟶ specOver R B) (x : specOver R B' ⟶ (specGrp R (MonoidAlgebra R M)).X) :
    ∃ p : MonoidAlgebra B M →ₐ[R] B', specHom (p.comp (constAlg R M B)) = f ∧ specPt (p.comp (univAlg R M B)) = x := by
  obtain ⟨b, rfl⟩ := exists_specHom_eq f
  obtain ⟨χ, rfl⟩ := exists_specPt_eq (A := MonoidAlgebra R M) x
  exact ⟨evalChar b ((χ : MonoidAlgebra R M →* B').comp (MonoidAlgebra.of R M)), by rw [evalChar_comp_constAlg], by rw [exists_evalChar]⟩

/-- A homomorphism is determined by its map of algebras. -/
theorem coefHom_injective {φ φ' : DiagHom M C (specOver R B)} (h : coefHom φ = coefHom φ') : φ = φ' := by
  refine HomSections.ext_app fun Z f x ↦ hom_ext_affine fun D _ _ a ↦ ?_
  obtain ⟨p, hp, hp'⟩ := exists_algHom_point (a ≫ f) (a ≫ x)
  rw [← φ.app_comp, ← φ'.app_comp, ← hp, ← hp']
  refine (app_specHom_specPt φ p).trans (Eq.trans ?_ (app_specHom_specPt φ' p).symm)
  rw [h]

/-- The map of algebras of the restriction along `B → B'`. -/
theorem coefHom_res (φ : DiagHom M C (specOver R B)) (b : B →ₐ[R] B') : coefHom (φ.res (specHom b)) = (mapCoef M b).comp (coefHom φ) := by
  apply specPt_injective (A := C)
  refine (specPt_coefHom _).trans (Eq.trans ?_ (app_specHom_specPt φ (mapCoef M b)))
  have h1 : (mapCoef M b).comp (constAlg R M B) = (constAlg R M B').comp b := AlgHom.ext fun r ↦ mapCoef_single b 1 r
  have h2 : (mapCoef M b).comp (univAlg R M B) = univAlg R M B' := by
    rw [univAlg, mapCoef_comp, univAlg]
    congr 1
    exact Subsingleton.elim _ _
  rw [HomSections.res_app, h1, h2, specHom_comp_specHom]

lemma specPt_mul_eq (x y : C →ₐ[R] B) : (specPt x * specPt y : Pt (algPoints (specGrp R C).X) B) =
    specPt ((pairMap x y).comp (Bialgebra.comulAlgHom R C)) := specPt_mul x y

variable (R) in
lemma comul_mapChar (q : M →* N) : (Bialgebra.comulAlgHom R (MonoidAlgebra R N)).comp (mapChar R q) =
    (pairMap ((Algebra.TensorProduct.includeLeft : MonoidAlgebra R N →ₐ[R] _).comp (mapChar R q))
      (Algebra.TensorProduct.includeRight.comp (mapChar R q))).comp (Bialgebra.comulAlgHom R (MonoidAlgebra R M)) := by
  have h (K : Type u) [CommGroup K] (k : K) : Bialgebra.comulAlgHom R (MonoidAlgebra R K) (MonoidAlgebra.single k 1) =
      MonoidAlgebra.single k 1 ⊗ₜ MonoidAlgebra.single k 1 := by
    refine (MonoidAlgebra.comul_single k (1 : R)).trans ?_
    rw [CommSemiring.comul_apply, TensorProduct.map_tmul]
    rfl
  apply MonoidAlgebra.algHom_ext
  swap
  · exact Subsingleton.elim (α := R →ₐ[R] _) _ _
  intro m
  rw [AlgHom.comp_apply, AlgHom.comp_apply, mapChar_single, h, h]
  refine Eq.symm ((Algebra.TensorProduct.lift_tmul _ _ _ _ _).trans ?_)
  rw [AlgHom.comp_apply, AlgHom.comp_apply, mapChar_single, Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.includeRight_apply,
    Algebra.TensorProduct.tmul_mul_tmul, _root_.one_mul, _root_.mul_one]

variable (R) in
/-- The homomorphism `D(N) ⟶ D(M)` defined by a map `M → N`. -/
noncomputable def diagMap (q : M →* N) : specGrp R (MonoidAlgebra R N) ⟶ specGrp R (MonoidAlgebra R M) :=
  have : IsMonHom (show specOver R (MonoidAlgebra R N) ⟶ (specGrp R (MonoidAlgebra R M)).X from specPt (mapChar R q)) :=
    isMonHom_of_pt_comul _ (by
      change pt (algPoints (specGrp R (MonoidAlgebra R M)).X) _ (specPt (mapChar R q)) =
        pt (algPoints (specGrp R (MonoidAlgebra R M)).X) _ (specPt (mapChar R q)) *
          pt (algPoints (specGrp R (MonoidAlgebra R M)).X) _ (specPt (mapChar R q))
      rw [pt_specPt, pt_specPt, pt_specPt, specPt_mul_eq, comul_mapChar])
  Grp.ofHom (show specOver R (MonoidAlgebra R N) ⟶ (specGrp R (MonoidAlgebra R M)).X from specPt (mapChar R q))

lemma specPt_comp_diagMap (q : M →* N) (x : MonoidAlgebra R N →ₐ[R] B) :
    (specPt x : specOver R B ⟶ (specGrp R (MonoidAlgebra R N)).X) ≫ (diagMap R q).hom.hom = specPt (x.comp (mapChar R q)) := by
  refine Over.OverMorphism.ext ?_
  change Spec.map _ ≫ Spec.map _ = Spec.map _
  rw [← Spec.map_comp]
  rfl

lemma diagMap_comp {K : Type u} [CommGroup K] (q : M →* N) (q' : N →* K) : diagMap R q' ≫ diagMap R q = diagMap R (q'.comp q) := by
  refine Grp.hom_ext _ _ ?_
  refine (specPt_comp_diagMap q (mapChar R q')).trans ?_
  congr 1
  exact algHom_ext_single fun m r ↦ by
    rw [AlgHom.comp_apply, mapChar_single, mapChar_single, mapChar_single]
    rfl

/-- The map of algebras of the restriction along `D(N) ⟶ D(M)`. -/
theorem coefHom_precomp (φ : DiagHom M C (specOver R B)) (q : M →* N) :
    coefHom (precompSections (diagMap R q) φ) = (mapChar B q).comp (coefHom φ) := by
  apply specPt_injective (A := C)
  refine (specPt_coefHom _).trans (Eq.trans ?_ (app_specHom_specPt φ (mapChar B q)))
  have h1 : (mapChar B q).comp (constAlg R M B) = constAlg R N B := AlgHom.ext fun r ↦ by
    rw [AlgHom.comp_apply, constAlg_apply, mapChar_single, map_one, constAlg_apply]
  have h2 : (univAlg R N B).comp (mapChar R q) = (mapChar B q).comp (univAlg R M B) := (mapChar_comp_mapCoef _ _).symm
  rw [precompSections_app, h1]
  exact congrArg (φ.app _) ((specPt_comp_diagMap q _).trans (congrArg specPt h2))

/-- The map of algebras of a homomorphism respects the comultiplications. -/
theorem isGroupAlgHom_coefHom (φ : DiagHom M C (specOver R B)) : IsGroupAlgHom (coefHom φ) := by
  apply specPt_injective (A := C)
  rw [← specPt_mul_eq, ← app_specHom_specPt φ, ← app_specHom_specPt φ, ← app_specHom_specPt φ]
  have hc (f : M →* M × M) : (mapChar B f).comp (constAlg R M B) = constAlg R (M × M) B := AlgHom.ext fun r ↦ by
    rw [AlgHom.comp_apply, constAlg_apply, mapChar_single, map_one, constAlg_apply]
  rw [hc, hc, hc]
  refine Eq.trans ?_ (φ.app_mul _ _ _)
  refine congrArg (φ.app _) (Eq.symm ((specPt_mul_eq _ _).trans ?_))
  congr 1
  apply MonoidAlgebra.algHom_ext
  swap
  · exact Subsingleton.elim (α := R →ₐ[R] _) _ _
  intro m
  have h1 : Bialgebra.comulAlgHom R (MonoidAlgebra R M) (MonoidAlgebra.single m 1) =
      MonoidAlgebra.single m 1 ⊗ₜ MonoidAlgebra.single m 1 := by
    refine (MonoidAlgebra.comul_single m (1 : R)).trans ?_
    rw [CommSemiring.comul_apply, TensorProduct.map_tmul]
    rfl
  rw [AlgHom.comp_apply, AlgHom.comp_apply, h1]
  refine (Algebra.TensorProduct.lift_tmul _ _ _ _ _).trans ?_
  rw [AlgHom.comp_apply, AlgHom.comp_apply, univAlg, mapCoef_single, map_one, mapChar_single, mapChar_single, mapChar_single,
    MonoidAlgebra.single_mul_single, _root_.one_mul]
  simp [diagChar]

open scoped AlgebraMonoidAlgebra in
/-- `Spec B[M]` is the product of `Spec B` and `D(M)`. -/
lemma exists_unique_pair {Z : Over (Spec (.of R))} (f : Z ⟶ specOver R B) (x : Z ⟶ (specGrp R (MonoidAlgebra R M)).X) :
    ∃! p : Z ⟶ specOver R (MonoidAlgebra B M), p ≫ specHom (constAlg R M B) = f ∧
      p ≫ (specPt (univAlg R M B) : specOver R (MonoidAlgebra B M) ⟶ (specGrp R (MonoidAlgebra R M)).X) = x := by
  let a : CommRingCat.of R ⟶ .of B := CommRingCat.ofHom (algebraMap R B)
  let b : CommRingCat.of R ⟶ .of (MonoidAlgebra R M) := CommRingCat.ofHom (algebraMap R _)
  let c : CommRingCat.of B ⟶ .of (MonoidAlgebra B M) := CommRingCat.ofHom (constAlg R M B).toRingHom
  let d : CommRingCat.of (MonoidAlgebra R M) ⟶ .of (MonoidAlgebra B M) := CommRingCat.ofHom (univAlg R M B).toRingHom
  have h : IsPushout a b c d := CommRingCat.isPushout_of_isPushout R B (MonoidAlgebra R M) (MonoidAlgebra B M)
  have h' : IsPullback (Spec.map c) (Spec.map d) (Spec.map a) (Spec.map b) := isPullback_SpecMap_of_isPushout _ _ _ _ h
  let fl : Z.left ⟶ Spec (.of B) := f.left
  let xl : Z.left ⟶ Spec (.of (MonoidAlgebra R M)) := x.left
  have hf : fl ≫ Spec.map a = Z.hom := Over.w f
  have hx : xl ≫ Spec.map b = Z.hom := Over.w x
  refine ⟨Over.homMk (h'.lift fl xl (hf.trans hx.symm)) ?_, ⟨Over.OverMorphism.ext (h'.lift_fst _ _ _), Over.OverMorphism.ext (h'.lift_snd _ _ _)⟩,
    fun p hp ↦ Over.OverMorphism.ext (h'.hom_ext ?_ ?_)⟩
  · change _ ≫ Spec.map (CommRingCat.ofHom (algebraMap R (MonoidAlgebra B M))) = _
    have e : CommRingCat.ofHom (algebraMap R (MonoidAlgebra B M)) = a ≫ c :=
      CommRingCat.hom_ext (RingHom.ext fun r ↦ ((constAlg R M B).commutes r).symm)
    rw [e, Spec.map_comp, ← Category.assoc, h'.lift_fst, hf]
  · exact (congrArg CommaMorphism.left hp.1).trans (h'.lift_fst _ _ _).symm
  · exact (congrArg CommaMorphism.left hp.2).trans (h'.lift_snd _ _ _).symm

/-- The character of `M × M` defined by two characters of `M`. -/
lemma evalChar_coprod (b : B →ₐ[R] B') (χ χ' : M →* B') :
    (evalChar b (χ.coprod χ')).comp (mapChar B (MonoidHom.inl M M)) = evalChar b χ ∧
    (evalChar b (χ.coprod χ')).comp (mapChar B (MonoidHom.inr M M)) = evalChar b χ' ∧
    (evalChar b (χ.coprod χ')).comp (mapChar B (diagChar M)) = evalChar b (χ * χ') := by
  refine ⟨algHom_ext_single fun m r ↦ ?_, algHom_ext_single fun m r ↦ ?_, algHom_ext_single fun m r ↦ ?_⟩ <;>
  rw [AlgHom.comp_apply, mapChar_single, evalChar_single, evalChar_single] <;> simp [diagChar]

/-- Every map of algebras `C → B[M]` that respects the comultiplications comes from a homomorphism over `Spec B`. -/
theorem exists_coefHom_eq (ψ : C →ₐ[R] MonoidAlgebra B M) (hψ : IsGroupAlgHom ψ) : ∃ φ : DiagHom M C (specOver R B), coefHom φ = ψ := by
  choose P hP hP' using fun (Z : Over (Spec (.of R))) (f : Z ⟶ specOver R B) (x : Z ⟶ (specGrp R (MonoidAlgebra R M)).X) ↦ exists_unique_pair f x
  let g : specOver R (MonoidAlgebra B M) ⟶ (specGrp R C).X := specPt ψ
  have hcomp {Z Z' : Over (Spec (.of R))} (f : Z ⟶ specOver R B) (h : Z' ⟶ Z) (x : Z ⟶ (specGrp R (MonoidAlgebra R M)).X) :
      P Z' (h ≫ f) (h ≫ x) = h ≫ P Z f x :=
    (hP' Z' (h ≫ f) (h ≫ x) (h ≫ P Z f x) ⟨by rw [Category.assoc, (hP Z f x).1], by rw [Category.assoc, (hP Z f x).2]⟩).symm
  -- the values on affine points
  have haff {D : Type u} [CommRing D] [Algebra R D] (b : B →ₐ[R] D) (χ : M →* D) :
      P (specOver R D) (specHom b) (specPt ((evalChar b χ).comp (univAlg R M B))) ≫ g = specPt ((evalChar b χ).comp ψ) := by
    have h1 := hP' (specOver R D) (specHom b) (specPt ((evalChar b χ).comp (univAlg R M B))) (specHom (evalChar b χ)) ⟨by
      rw [specHom_comp_specHom, evalChar_comp_constAlg], specHom_comp_specPt _ _⟩
    rw [← h1]
    exact specHom_comp_specPt _ _
  refine ⟨HomSections.mk' (fun Z f x ↦ P Z f x ≫ g) (fun Z f x y ↦ ?_) (fun Z Z' f h x ↦ ?_), ?_⟩
  · refine hom_ext_affine fun D _ _ a ↦ ?_
    rw [MonObj.comp_mul, ← Category.assoc, ← Category.assoc, ← Category.assoc, ← hcomp, ← hcomp, ← hcomp, MonObj.comp_mul]
    obtain ⟨b, hb⟩ := exists_specHom_eq (a ≫ f)
    obtain ⟨χ, hχ⟩ := exists_specPt_eq (A := MonoidAlgebra R M) (a ≫ x)
    obtain ⟨χ', hχ'⟩ := exists_specPt_eq (A := MonoidAlgebra R M) (a ≫ y)
    let c : M →* D := (χ : MonoidAlgebra R M →* D).comp (MonoidAlgebra.of R M)
    let c' : M →* D := (χ' : MonoidAlgebra R M →* D).comp (MonoidAlgebra.of R M)
    have hc : (evalChar b c).comp (univAlg R M B) = χ := exists_evalChar b χ
    have hc' : (evalChar b c').comp (univAlg R M B) = χ' := exists_evalChar b χ'
    have hcc' : (specPt χ * specPt χ' : Pt (algPoints (specGrp R (MonoidAlgebra R M)).X) D) =
        specPt ((evalChar b (c * c')).comp (univAlg R M B)) := by
      rw [specPt_mul_eq]
      congr 1
      apply MonoidAlgebra.algHom_ext
      swap
      · exact Subsingleton.elim (α := R →ₐ[R] _) _ _
      intro m
      have h1 : Bialgebra.comulAlgHom R (MonoidAlgebra R M) (MonoidAlgebra.single m 1) =
          MonoidAlgebra.single m 1 ⊗ₜ MonoidAlgebra.single m 1 := by
        refine (MonoidAlgebra.comul_single m (1 : R)).trans ?_
        rw [CommSemiring.comul_apply, TensorProduct.map_tmul]
        rfl
      rw [AlgHom.comp_apply, AlgHom.comp_apply, h1, univAlg, mapCoef_single, map_one, evalChar_single, map_one, _root_.one_mul]
      exact Algebra.TensorProduct.lift_tmul _ _ _ _ _
    have e1 : (a ≫ x) * (a ≫ y) = (specPt ((evalChar b (c * c')).comp (univAlg R M B)) : specOver R D ⟶ (specGrp R (MonoidAlgebra R M)).X) :=
      (congrArg₂ (fun p q : specOver R D ⟶ (specGrp R (MonoidAlgebra R M)).X ↦ p * q) hχ.symm hχ'.symm).trans hcc'
    have e2 : a ≫ x = (specPt ((evalChar b c).comp (univAlg R M B)) : specOver R D ⟶ (specGrp R (MonoidAlgebra R M)).X) :=
      hχ.symm.trans (congrArg specPt hc.symm)
    have e3 : a ≫ y = (specPt ((evalChar b c').comp (univAlg R M B)) : specOver R D ⟶ (specGrp R (MonoidAlgebra R M)).X) :=
      hχ'.symm.trans (congrArg specPt hc'.symm)
    have e4 := congrArg₂ (fun (f' : specOver R D ⟶ specOver R B) (x' : specOver R D ⟶ (specGrp R (MonoidAlgebra R M)).X) ↦ P _ f' x' ≫ g) hb.symm e1
    have e5 := congrArg₂ (fun (f' : specOver R D ⟶ specOver R B) (x' : specOver R D ⟶ (specGrp R (MonoidAlgebra R M)).X) ↦ P _ f' x' ≫ g) hb.symm e2
    have e6 := congrArg₂ (fun (f' : specOver R D ⟶ specOver R B) (x' : specOver R D ⟶ (specGrp R (MonoidAlgebra R M)).X) ↦ P _ f' x' ≫ g) hb.symm e3
    refine (e4.trans (haff b (c * c'))).trans (Eq.symm ((congrArg₂ (fun p q : specOver R D ⟶ (specGrp R C).X ↦ p * q) (e5.trans (haff b c))
      (e6.trans (haff b c'))).trans ?_))
    refine (specPt_mul_eq ((evalChar b c).comp ψ) ((evalChar b c').comp ψ)).trans (Eq.symm ?_)
    obtain ⟨k₁, k₂, k₃⟩ := evalChar_coprod b c c'
    congr 1
    rw [← k₁, ← k₂, ← k₃, AlgHom.comp_assoc, hψ, ← AlgHom.comp_assoc]
    congr 1
    exact comp_pairMap _ _ _
  · rw [hcomp, Category.assoc]
  · apply specPt_injective (A := C)
    refine (specPt_coefHom _).trans ?_
    rw [HomSections.mk'_app]
    have h1 := hP' _ (specHom (constAlg R M B)) (specPt (univAlg R M B)) (𝟙 _) ⟨Category.id_comp _, Category.id_comp _⟩
    rw [← h1]
    exact Category.id_comp _

end Homs

end SGA.SGA3.ExposeXI
