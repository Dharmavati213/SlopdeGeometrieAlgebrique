/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import SGA.Foundations.GroupScheme.DiagonalizableHom
import SGA.Foundations.GroupScheme.GroupFunctor

/-!
# Exactness of the functor `M ↦ D_S(M)`

* `MonoidAlgebra.basisOfInjective`: if `u : M' → M` is an injective homomorphism of commutative
  groups, `R[M]` is a free module over `R[M']`, with basis indexed by `M / M'`.
* `characterFunctorMap_injective`, `mem_range_characterFunctorMap_iff`: an exact sequence
  `M' → M → M'' → 0` gives an exact sequence `0 → D_S(M'') → D_S(M) → D_S(M')`.
* `flat_diagonalizableMap`, `surjective_diagonalizableMap`: if `u` is injective, `D_S(u)` is flat
  and surjective. It is always affine (`isAffineHom_diagonalizableMap`).
* `isClosedImmersion_diagonalizableMap`: if `u` is surjective, `D_S(u)` is a closed immersion.
* `surjective_of_injective_characterFunctorMap`: conversely, if `S` is nonempty and `D_S(u)` is a
  monomorphism, then `u` is surjective.

## References

* SGA 3, Exposé VIII, 3.1, 3.2.
-/

universe u

open CategoryTheory Limits Opposite MonoidalCategory CartesianMonoidalCategory

namespace MonoidAlgebra

variable {R M M' : Type*} [CommRing R] [CommGroup M] [CommGroup M'] (u : M' →* M)

/-- `R[M]` as a module over `R[M']`, for a homomorphism `u : M' → M`. -/
noncomputable abbrev moduleOfHom : Module (MonoidAlgebra R M') (MonoidAlgebra R M) :=
  (mapDomainRingHom R u).toModule

variable {u}

/-- A representative of a class modulo the image of `u`. -/
noncomputable abbrev rep (q : M ⧸ u.range) : M := q.out

/-- The decomposition of `M` in classes modulo the image of an injective homomorphism `u`. -/
noncomputable def classEquiv (hu : Function.Injective u) : (M ⧸ u.range) × M' ≃ M :=
  Equiv.ofBijective (fun p ↦ u p.2 * rep p.1) (by
    have hmk (m' : M') (q : M ⧸ u.range) : (QuotientGroup.mk (u m' * rep q) : M ⧸ u.range) = q := by
      rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff (u m')).mpr
        (MonoidHom.mem_range.mpr ⟨m', rfl⟩), one_mul]
      exact Quotient.out_eq q
    constructor
    · rintro ⟨q, m'⟩ ⟨q', n'⟩ h
      have hq : q = q' := by
        rw [← hmk m' q, ← hmk n' q']
        exact congrArg QuotientGroup.mk h
      subst hq
      exact Prod.ext rfl (hu (mul_right_cancel h))
    · intro m
      have hm : m * (rep (QuotientGroup.mk m : M ⧸ u.range))⁻¹ ∈ u.range := by
        rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_inv]
        rw [show (QuotientGroup.mk (rep (QuotientGroup.mk m : M ⧸ u.range)) : M ⧸ u.range) =
          QuotientGroup.mk m from Quotient.out_eq _, mul_inv_cancel]
      obtain ⟨m', hm'⟩ := hm
      exact ⟨(QuotientGroup.mk m, m'), by simp [hm']⟩)

/-- If `u : M' → M` is injective, `R[M]` is a free `R[M']`-module, with basis given by
representatives of `M` modulo `M'`. -/
noncomputable def basisOfInjective (hu : Function.Injective u) :
    letI := moduleOfHom (R := R) u
    Module.Basis (M ⧸ u.range) (MonoidAlgebra R M') (MonoidAlgebra R M) :=
  letI := moduleOfHom (R := R) u
  let Φ : ((M ⧸ u.range) →₀ MonoidAlgebra R M') →ₗ[MonoidAlgebra R M'] MonoidAlgebra R M :=
    Finsupp.linearCombination (MonoidAlgebra R M') fun q ↦ single (rep q) 1
  let E : ((M ⧸ u.range) →₀ MonoidAlgebra R M') ≃+ MonoidAlgebra R M :=
    (Finsupp.mapRange.addEquiv (coeffAddEquiv (R := R) (M := M'))).trans
      ((Finsupp.curryAddEquiv (α := M ⧸ u.range) (β := M') (M := R)).symm.trans
        ((Finsupp.domCongr (classEquiv hu)).trans (coeffAddEquiv (R := R) (M := M)).symm))
  have hΦ : ∀ x, Φ x = E x := by
    intro x
    induction x using Finsupp.induction_linear with
    | zero => rw [map_zero, map_zero]
    | add x y hx hy => rw [map_add, map_add, hx, hy]
    | single q a =>
      induction a using MonoidAlgebra.induction_linear with
      | zero => rw [Finsupp.single_zero, map_zero, map_zero]
      | add a b ha hb => rw [Finsupp.single_add, map_add, map_add, ha, hb]
      | single m' r =>
        have h₁ : Φ (Finsupp.single q (single m' r)) = single (u m' * rep q) r := by
          rw [Finsupp.linearCombination_single]
          change mapDomainRingHom R u (single m' r) * single (rep q) 1 = _
          rw [mapDomainRingHom_apply, mapDomain_single, single_mul_single, mul_one]
        rw [h₁]
        ext m
        simp [E, classEquiv, Finsupp.domCongr]
        rfl
  Module.Basis.ofRepr (LinearEquiv.ofBijective Φ (by
    have : (Φ : _ → _) = E := funext hΦ
    rw [this]
    exact E.bijective)).symm

lemma mapDomainRingHom_surjective (hu : Function.Surjective u) :
    Function.Surjective (mapDomainRingHom R u) := by
  intro a
  induction a using MonoidAlgebra.induction_linear with
  | zero => exact ⟨0, map_zero _⟩
  | add a b ha hb =>
    obtain ⟨x, rfl⟩ := ha
    obtain ⟨y, rfl⟩ := hb
    exact ⟨x + y, map_add _ _ _⟩
  | single m r =>
    obtain ⟨m', rfl⟩ := hu m
    exact ⟨single m' r, by simp⟩

end MonoidAlgebra

namespace AlgebraicGeometry

variable {S : Scheme.{u}} {M M' M'' : Type u} [CommGroup M] [CommGroup M'] [CommGroup M'']

/-- If `v : M → M''` is surjective, the map `Hom(M'', Γ(T)ˣ) → Hom(M, Γ(T)ˣ)` is injective
(SGA 3 VIII 3.1). -/
lemma characterFunctorMap_injective {v : M →* M''} (hv : Function.Surjective v)
    (T : (Over S)ᵒᵖ) : Function.Injective ((characterFunctorMap (S := S) v).app T).hom :=
  fun χ χ' h ↦ (MonoidHom.cancel_right hv).mp
    (show MonoidHom.comp (show M'' →* Γ(T.unop.left, ⊤)ˣ from χ) v =
      MonoidHom.comp (show M'' →* Γ(T.unop.left, ⊤)ˣ from χ') v from h)

/-- If `M' → M → M'' → 0` is exact, `D_S(M'')` is the kernel of `D_S(M) ⟶ D_S(M')`
(SGA 3 VIII 3.1). -/
lemma mem_range_characterFunctorMap_iff {u : M' →* M} {v : M →* M''}
    (hv : Function.Surjective v) (huv : v.ker = u.range) (T : (Over S)ᵒᵖ)
    (χ : (characterFunctor S M).obj T) :
    χ ∈ (SubgroupFunctor.ker (characterFunctorMap (S := S) u)).obj T ↔
      ∃ ψ : M'' →* Γ(T.unop.left, ⊤)ˣ, ψ.comp v = (show M →* Γ(T.unop.left, ⊤)ˣ from χ) := by
  rw [SubgroupFunctor.mem_ker_obj]
  constructor
  · intro h
    let χ : M →* Γ(T.unop.left, ⊤)ˣ := χ
    have h : χ.comp u = 1 := h
    have hle : v.ker ≤ χ.ker := by
      rw [huv]
      rintro _ ⟨m', rfl⟩
      exact congr($h m')
    refine ⟨v.liftOfSurjective hv ⟨χ, hle⟩, ?_⟩
    exact MonoidHom.liftOfRightInverse_comp v _ (Function.rightInverse_surjInv hv) ⟨χ, hle⟩
  · rintro ⟨ψ, hψ⟩
    refine (congrArg ((characterFunctorMap (S := S) u).app T).hom hψ.symm).trans ?_
    refine MonoidHom.ext fun m' ↦ ?_
    change ψ (v (u m')) = 1
    have hm : u m' ∈ v.ker := huv ▸ ⟨m', rfl⟩
    rw [show v (u m') = 1 from hm, map_one]

section Morphism

variable (S) (u : M' →* M)

/-- The morphism `D_S(M) ⟶ D_S(M')` defined by a homomorphism `u : M' → M`. -/
noncomputable def diagonalizableMap : diagonalizableGroup S M ⟶ diagonalizableGroup S M' :=
  ((diagonalizableGroupFunctor S).map (CommGrpCat.ofHom u).op).hom.hom

/-- The morphism `Spec ℤ[M] ⟶ Spec ℤ[M']` defined by a homomorphism `u : M' → M`. -/
noncomputable def specMonoidAlgebraMap (R : Type u) [CommRing R] :
    specMonoidAlgebra R M ⟶ specMonoidAlgebra R M' :=
  Over.homMk (V := specMonoidAlgebra R M')
    (Spec.map (CommRingCat.ofHom (MonoidAlgebra.mapDomainRingHom R u))) (by
      change Spec.map _ ≫ Spec.map _ = Spec.map _
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
      congr 2
      ext r
      simp)

lemma specMonoidAlgebraPoints_comp_map (R : Type u) [CommRing R] {T : Over (Spec (.of R))}
    (φ : T ⟶ specMonoidAlgebra R M) :
    specMonoidAlgebraPoints T (φ ≫ specMonoidAlgebraMap u R) =
      (specMonoidAlgebraPoints T φ).comp u := by
  ext m'
  have e : (φ ≫ specMonoidAlgebraMap u R).left.toRingHom =
      φ.left.toRingHom.comp (MonoidAlgebra.mapDomainRingHom R u) :=
    Scheme.Hom.toRingHom_comp_specMap (A := .of (MonoidAlgebra R M))
      (B := .of (MonoidAlgebra R M')) φ.left
      (CommRingCat.ofHom (MonoidAlgebra.mapDomainRingHom R u))
  rw [specMonoidAlgebraPoints_apply, e]
  simp [specMonoidAlgebraPoints_apply]

open MonObj in
/-- The morphism `D_S(u)` is the base change of `Spec ℤ[M] ⟶ Spec ℤ[M']`. -/
lemma diagonalizableMap_eq : diagonalizableMap S u =
    (Over.pullback (toSpecULiftInt S)).map (specMonoidAlgebraMap u (ULift.{u} ℤ)) := by
  let β : diagonalizableGroup S M ⟶ diagonalizableGroup S M' :=
    (Over.pullback (toSpecULiftInt S)).map (specMonoidAlgebraMap u (ULift.{u} ℤ))
  have key : diagonalizableMap S u = β := by
    refine (Category.id_comp _).symm.trans (Eq.trans ?_ (Category.id_comp β))
    refine (diagonalizableGroupPoints (diagonalizableGroup S M)).injective ?_
    refine (diagonalizableGroupPoints_comp_map u (𝟙 (diagonalizableGroup S M))).trans ?_
    refine (specMonoidAlgebraPoints_comp_map u (ULift.{u} ℤ)
      (GroupScheme.pointsMulEquiv (toSpecULiftInt S) (specMonoidAlgebra (ULift.{u} ℤ) M)
        (diagonalizableGroup S M) (𝟙 _))).symm.trans ?_
    refine congrArg (specMonoidAlgebraPoints _) ?_
    exact ((Over.mapPullbackAdj (toSpecULiftInt S)).homEquiv_naturality_right_symm
      (𝟙 (diagonalizableGroup S M)) (specMonoidAlgebraMap u (ULift.{u} ℤ))).symm
  exact key

instance isAffineHom_diagonalizableMap : IsAffineHom (diagonalizableMap S u).left := by
  rw [diagonalizableMap_eq]
  exact MorphismProperty.overPullbackMap (P := @IsAffineHom) (toSpecULiftInt S) _
    (inferInstanceAs (IsAffineHom (Spec.map _)))

variable {u}

/-- If `u` is injective, `D_S(u)` is flat (SGA 3 VIII 3.2 a)). -/
lemma flat_diagonalizableMap (hu : Function.Injective u) : Flat (diagonalizableMap S u).left := by
  rw [diagonalizableMap_eq]
  refine MorphismProperty.overPullbackMap (P := @Flat) (toSpecULiftInt S) _ ?_
  refine Flat.SpecMap_iff.mpr ?_
  let := MonoidAlgebra.moduleOfHom (R := ULift.{u} ℤ) u
  have := Module.Free.of_basis (MonoidAlgebra.basisOfInjective (R := ULift.{u} ℤ) hu)
  exact (inferInstance : Module.Flat (MonoidAlgebra (ULift.{u} ℤ) M')
    (MonoidAlgebra (ULift.{u} ℤ) M))

/-- If `u` is injective, `D_S(u)` is surjective (SGA 3 VIII 3.2 a)). -/
lemma surjective_diagonalizableMap (hu : Function.Injective u) :
    Surjective (diagonalizableMap S u).left := by
  rw [diagonalizableMap_eq]
  refine MorphismProperty.overPullbackMap (P := @Surjective) (toSpecULiftInt S) _ ?_
  let := (MonoidAlgebra.mapDomainRingHom (ULift.{u} ℤ) u).toAlgebra
  let b := MonoidAlgebra.basisOfInjective (R := ULift.{u} ℤ) hu
  have : Module.Free (MonoidAlgebra (ULift.{u} ℤ) M') (MonoidAlgebra (ULift.{u} ℤ) M) :=
    Module.Free.of_basis b
  have : Module.FaithfullyFlat (MonoidAlgebra (ULift.{u} ℤ) M') (MonoidAlgebra (ULift.{u} ℤ) M) :=
    inferInstance
  exact ⟨PrimeSpectrum.comap_surjective_of_faithfullyFlat⟩

/-- If `u` is surjective, `D_S(u)` is a closed immersion (SGA 3 VIII 3.2 b)). -/
lemma isClosedImmersion_diagonalizableMap (hu : Function.Surjective u) :
    IsClosedImmersion (diagonalizableMap S u).left := by
  rw [diagonalizableMap_eq]
  refine MorphismProperty.overPullbackMap (P := @IsClosedImmersion) (toSpecULiftInt S) _ ?_
  exact IsClosedImmersion.spec_of_surjective _ (MonoidAlgebra.mapDomainRingHom_surjective hu)

end Morphism

/-- If `S` is nonempty and `D_S(u)` is injective on points, then `u` is surjective
(SGA 3 VIII 3.2 b)). -/
theorem surjective_of_injective_characterFunctorMap [Nonempty S] {u : M' →* M}
    (h : ∀ T : (Over S)ᵒᵖ, Function.Injective ((characterFunctorMap (S := S) u).app T).hom) :
    Function.Surjective u := by
  let s : S := Classical.arbitrary S
  let K := S.residueField s
  let B := MonoidAlgebra K (M ⧸ u.range)
  let k : Spec (.of B) ⟶ S :=
    Spec.map (CommRingCat.ofHom (algebraMap K B)) ≫ S.fromSpecResidueField s
  let T : Over S := Over.mk k
  let χ : M →* Γ(T.left, ⊤)ˣ :=
    specCharacter ((MonoidAlgebra.of K (M ⧸ u.range)).comp (QuotientGroup.mk' u.range))
  have hχ : χ = 1 := by
    refine h (op T) (MonoidHom.ext fun m' ↦ Units.ext ?_)
    change (Scheme.ΓSpecIso (.of B)).inv.hom
      (MonoidAlgebra.of K (M ⧸ u.range) (QuotientGroup.mk (u m'))) = 1
    rw [(QuotientGroup.eq_one_iff (u m')).mpr (MonoidHom.mem_range.mpr ⟨m', rfl⟩), map_one, map_one]
  intro m
  have e := congrArg (fun a : Γ(Spec (.of B), ⊤)ˣ ↦ (Scheme.ΓSpecIso (.of B)).hom.hom a.1)
    (DFunLike.congr_fun hχ m)
  have hid (b : B) : (Scheme.ΓSpecIso (.of B)).hom.hom
      ((Scheme.ΓSpecIso (.of B)).inv.hom b) = b :=
    congr(($((Scheme.ΓSpecIso (.of B)).inv_hom_id)).hom b)
  have e' : MonoidAlgebra.of K (M ⧸ u.range) (QuotientGroup.mk m) = 1 :=
    (hid _).symm.trans (e.trans (map_one _))
  have e'' : (QuotientGroup.mk m : M ⧸ u.range) = 1 :=
    MonoidAlgebra.of_injective (R := K) (e'.trans (map_one _).symm)
  exact (QuotientGroup.eq_one_iff m).mp e''

end AlgebraicGeometry
