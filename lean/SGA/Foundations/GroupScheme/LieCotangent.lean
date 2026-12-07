/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.RingTheory.Ideal.Cotangent
import SGA.Foundations.GroupScheme.LieAffineScheme
import SGA.Foundations.GroupScheme.MulNCotangent

/-!
# The Lie algebra and the cotangent space at the unit

* `augmentationIdeal R A`: the ideal `I` of functions of the bialgebra `A` that vanish at the unit
  (the kernel of the counit).
* `pointDerivationsEquivCotangent`: derivations at the unit with values in `B` are the `R`-linear
  maps `I/I² → B`. With `LieAffineScheme.lieEquiv` this gives `Lie(G)(T) = Hom_R(I/I², Γ(T, 𝒪_T))`
  for `G = Spec A` (SGA 3 II 3.3, 4.11.3, 4.11.4 c)).
* `LieField.lieMulEquiv`: for a group scheme `G` over a field `k`, the group `Lie(G)(k)` is the
  group `TangentAt G k` of tangent vectors at the origin of
  `SGA.Foundations.GroupScheme.MulNCotangent`.

## References

* SGA 3, Exposé II, 3.3, 4.11.3, 4.11.4.
-/

universe u v w

section Affine

variable (R : Type u) (A : Type v) [CommRing R] [CommRing A] [Bialgebra R A]

/-- The augmentation ideal: the kernel of the counit. -/
def augmentationIdeal : Ideal A := RingHom.ker (Bialgebra.counitAlgHom R A)

variable {R A}

lemma mem_augmentationIdeal {a : A} : a ∈ augmentationIdeal R A ↔ Coalgebra.counit (R := R) a = 0 :=
  Iff.rfl

variable (B : Type w) [CommRing B] [Algebra R B]

/-- `a - ε(a)` is in the augmentation ideal. -/
def subCounit : A →ₗ[R] augmentationIdeal R A where
  toFun a := ⟨a - algebraMap R A (Coalgebra.counit a), by
    rw [mem_augmentationIdeal, map_sub, Bialgebra.counit_algebraMap, sub_self]⟩
  map_add' a b := Subtype.ext (by
    simp only [map_add, Submodule.coe_add]
    ring)
  map_smul' r a := Subtype.ext (by
    change r • a - algebraMap R A (Coalgebra.counit (r • a)) =
      r • (a - algebraMap R A (Coalgebra.counit a))
    rw [map_smul, smul_sub, smul_eq_mul, map_mul, Algebra.smul_def r (algebraMap R A _)])

lemma subCounit_coe (a : augmentationIdeal R A) : subCounit (R := R) (a : A) = a := by
  refine Subtype.ext ?_
  change (a : A) - algebraMap R A (Coalgebra.counit (a : A)) = a
  rw [mem_augmentationIdeal.mp a.2, map_zero, sub_zero]

variable {B}

lemma pointDerivations_one {D : A →ₗ[R] B} (hD : D ∈ pointDerivations R A B) : D 1 = 0 := by
  have := hD 1 1
  rw [Bialgebra.counit_one, map_one, one_mul, one_mul] at this
  exact left_eq_add.mp this

/-- The linear map `I/I² → B` defined by a derivation at the unit. -/
def pointDerivationsToCotangent (D : pointDerivations R A B) :
    (augmentationIdeal R A).Cotangent →ₗ[R] B :=
  Ideal.Cotangent.lift (D.1 ∘ₗ ((augmentationIdeal R A).subtype.restrictScalars R)) fun x y ↦ by
    change D.1 ((x : A) * (y : A)) = 0
    rw [D.2 x y, mem_augmentationIdeal.mp x.2, mem_augmentationIdeal.mp y.2, map_zero, zero_mul,
      zero_mul, add_zero]

lemma pointDerivationsToCotangent_toCotangent (D : pointDerivations R A B)
    (x : augmentationIdeal R A) :
    pointDerivationsToCotangent D ((augmentationIdeal R A).toCotangent x) = D.1 x := rfl

/-- Derivations at the unit with values in `B` are the `R`-linear maps `I/I² → B`, where `I` is the
augmentation ideal. -/
noncomputable def pointDerivationsEquivCotangent :
    pointDerivations R A B ≃ₗ[B] ((augmentationIdeal R A).Cotangent →ₗ[R] B) :=
  .ofBijective
    { toFun := pointDerivationsToCotangent
      map_add' := fun D E ↦ LinearMap.ext fun x ↦ by
        obtain ⟨x, rfl⟩ := (augmentationIdeal R A).toCotangent_surjective x
        rfl
      map_smul' := fun c D ↦ LinearMap.ext fun x ↦ by
        obtain ⟨x, rfl⟩ := (augmentationIdeal R A).toCotangent_surjective x
        rfl }
    ⟨fun D E h ↦ Subtype.ext (LinearMap.ext fun a ↦ by
      have h' : D.1 (subCounit (R := R) a : A) = E.1 (subCounit (R := R) a : A) :=
        congr($h ((augmentationIdeal R A).toCotangent (subCounit a)))
      have e (F : pointDerivations R A B) : F.1 (subCounit (R := R) a : A) = F.1 a := by
        change F.1 (a - algebraMap R A (Coalgebra.counit a)) = _
        rw [map_sub, Algebra.algebraMap_eq_smul_one, map_smul, pointDerivations_one F.2, smul_zero,
          sub_zero]
      rw [← e D, h', e E]), fun f ↦ by
      let D : A →ₗ[R] B := f ∘ₗ
        ((augmentationIdeal R A).toCotangent.restrictScalars R) ∘ₗ subCounit
      refine ⟨⟨D, fun a b ↦ ?_⟩, LinearMap.ext fun x ↦ ?_⟩
      · have key : (augmentationIdeal R A).toCotangent (subCounit (R := R) (a * b)) =
            Coalgebra.counit (R := R) a • (augmentationIdeal R A).toCotangent (subCounit b) +
            Coalgebra.counit (R := R) b • (augmentationIdeal R A).toCotangent (subCounit a) := by
          have h₀ : (augmentationIdeal R A).toCotangent
              ((subCounit (R := R) a : A) • subCounit (R := R) b) = 0 := by
            rw [Ideal.toCotangent_eq_zero, pow_two]
            exact Ideal.mul_mem_mul (subCounit a).2 (subCounit b).2
          have h₁ : subCounit (R := R) (a * b) = (subCounit (R := R) a : A) • subCounit (R := R) b +
              (Coalgebra.counit (R := R) a • subCounit b +
                Coalgebra.counit (R := R) b • subCounit a) := by
            refine Subtype.ext ?_
            change a * b - algebraMap R A (Coalgebra.counit (a * b)) =
              (a - algebraMap R A (Coalgebra.counit a)) *
                (b - algebraMap R A (Coalgebra.counit b)) +
              (Coalgebra.counit (R := R) a • (b - algebraMap R A (Coalgebra.counit b)) +
                Coalgebra.counit (R := R) b • (a - algebraMap R A (Coalgebra.counit a)))
            rw [Bialgebra.counit_mul, map_mul, Algebra.smul_def, Algebra.smul_def]
            ring
          rw [h₁, map_add, h₀, zero_add, map_add]
          rfl
        change f ((augmentationIdeal R A).toCotangent (subCounit (a * b))) =
          algebraMap R B (Coalgebra.counit a) *
            f ((augmentationIdeal R A).toCotangent (subCounit b)) +
          algebraMap R B (Coalgebra.counit b) *
            f ((augmentationIdeal R A).toCotangent (subCounit a))
        rw [key, map_add, map_smul, map_smul, Algebra.smul_def, Algebra.smul_def]
      · obtain ⟨x, rfl⟩ := (augmentationIdeal R A).toCotangent_surjective x
        change f ((augmentationIdeal R A).toCotangent (subCounit (x : A))) = _
        rw [subCounit_coe]⟩

end Affine

namespace AlgebraicGeometry

open CategoryTheory Opposite SquareZero MonoidalCategory CartesianMonoidalCategory MonObj

/-- A morphism of affine schemes that is bijective on functions is an isomorphism. -/
lemma isIso_of_bijective_appTop {X Y : Scheme.{u}} [IsAffine X] [IsAffine Y] (f : X ⟶ Y)
    (hf : Function.Bijective f.appTop) : IsIso f := by
  have : IsIso f.appTop := (ConcreteCategory.isIso_iff_bijective _).mpr hf
  have h : f ≫ Y.isoSpec.hom = X.isoSpec.hom ≫ Spec.map f.appTop :=
    (Scheme.isoSpec_hom_naturality f).symm
  have : IsIso (f ≫ Y.isoSpec.hom) := by
    rw [h]
    infer_instance
  exact IsIso.of_isIso_comp_right f Y.isoSpec.hom

namespace LieField

open GroupScheme LieAffineScheme

variable (k : Type u) [Field k]

/-- The structure map of `Spec(k ⊕ k)`, as a map to the base. -/
noncomputable def toBase : specOver k (TrivSqZeroExt k k) ⟶ base k :=
  Over.homMk (specOver k (TrivSqZeroExt k k)).hom (Category.comp_id _)

/-- The ring `k ⊕ k` as functions on its spectrum. -/
noncomputable def toFunctions : TrivSqZeroExt k k →+*
    (structureRing (Spec (.of k))).obj (op (specOver k (TrivSqZeroExt k k))) :=
  (Scheme.ΓSpecIso (.of (TrivSqZeroExt k k))).inv.hom

lemma toFunctions_bijective : Function.Bijective (toFunctions k) :=
  ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of (TrivSqZeroExt k k))).inv

/-- The function `ε` on `Spec(k ⊕ k)`. -/
noncomputable def eps :
    (structureRing (Spec (.of k))).obj (op (specOver k (TrivSqZeroExt k k))) :=
  toFunctions k (TrivSqZeroExt.inr 1)

lemma eps_mul_eps : eps k * eps k = 0 := by
  rw [eps, ← map_mul, TrivSqZeroExt.inr_mul_inr, map_zero]

/-- The comparison of `Spec(k ⊕ k)` with the dual numbers over the base. -/
noncomputable def toDualBase :
    specOver k (TrivSqZeroExt k k) ⟶ dual (structureRing (Spec (.of k))) (base k) :=
  toDual _ (toBase k) (eps k) (eps_mul_eps k)

lemma algebraMap_specOver (a : k) :
    algebraMap k ((structureRing (Spec (.of k))).obj (op (specOver k (TrivSqZeroExt k k)))) a =
      toFunctions k (TrivSqZeroExt.inl a) := by
  rw [algebraMap_eq]
  exact (congr($(Scheme.ΓSpecIso_inv_naturality
    (CommRingCat.ofHom (algebraMap k (TrivSqZeroExt k k)))) a)).symm

lemma toFunctions_inr (b : k) : toFunctions k (TrivSqZeroExt.inr b) =
    toFunctions k (TrivSqZeroExt.inl b) * eps k := by
  rw [eps, ← map_mul, TrivSqZeroExt.inl_mul_inr, smul_eq_mul, _root_.mul_one]

lemma res_toDualBase (a b : k) : res (structureRing (Spec (.of k))) (toDualBase k)
    (res _ (ρ _ (base k) _) (baseRingEquiv k a) + coord (base k) _ (baseRingEquiv k b)) =
    toFunctions k (TrivSqZeroExt.inl a + TrivSqZeroExt.inr b) := by
  have hr (c : k) : baseRingEquiv k c = algebraMap k _ c := rfl
  have ht : res (structureRing (Spec (.of k))) (toDualBase k) (t _ (base k)) = eps k :=
    res_toDual_t ..
  rw [map_add, coord_eq, map_mul, ht, hr, hr, AffineLie.res_algebraMap, AffineLie.res_algebraMap,
    AffineLie.res_algebraMap, AffineLie.res_algebraMap, algebraMap_specOver, algebraMap_specOver,
    map_add, toFunctions_inr]

instance : IsAffine (specOver k (TrivSqZeroExt k k)).left :=
  inferInstanceAs (IsAffine (Spec (.of (TrivSqZeroExt k k))))

instance : IsAffine (base k).left := inferInstanceAs (IsAffine (Spec (.of k)))

/-- `Spec(k ⊕ k)` is the scheme of dual numbers over `Spec k`. -/
instance : IsIso (toDualBase k) := by
  have hb : Function.Bijective (res (structureRing (Spec (.of k))) (toDualBase k)) := by
    have hs (s : (structureRing (Spec (.of k))).obj
        (op (dual (structureRing (Spec (.of k))) (base k)))) : ∃ a b : k,
        s = res _ (ρ _ (base k) _) (baseRingEquiv k a) + coord (base k) _ (baseRingEquiv k b) := by
      obtain ⟨⟨a, b⟩, h⟩ := (IsSplit.bijective (O := structureRing (Spec (.of k))) (base k)
        ((structureRing (Spec (.of k))).obj (op (base k)))).2 s
      obtain ⟨a, rfl⟩ := (baseRingEquiv k).surjective a
      obtain ⟨b, rfl⟩ := (baseRingEquiv k).surjective b
      exact ⟨a, b, h.symm⟩
    constructor
    · intro s s' hss
      obtain ⟨a, b, rfl⟩ := hs s
      obtain ⟨a', b', rfl⟩ := hs s'
      rw [res_toDualBase, res_toDualBase] at hss
      have h := (toFunctions_bijective k).1 hss
      have h₁ := congrArg TrivSqZeroExt.fst h
      have h₂ := congrArg TrivSqZeroExt.snd h
      simp only [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero]
        at h₁
      simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add]
        at h₂
      rw [h₁, h₂]
    · intro s
      obtain ⟨x, rfl⟩ := (toFunctions_bijective k).2 s
      refine ⟨_, (res_toDualBase k x.fst x.snd).trans ?_⟩
      rw [TrivSqZeroExt.inl_fst_add_inr_snd_eq]
  have : IsIso ((Over.forget _).map (toDualBase k)) :=
    isIso_of_bijective_appTop (toDualBase k).left hb
  exact isIso_of_reflects_iso (toDualBase k) (Over.forget _)

/-- The unit section `Spec k ⟶ Spec(k ⊕ k)`, as a map from the base. -/
noncomputable def zeroPt : base k ⟶ specOver k (TrivSqZeroExt k k) :=
  specOverPt (TrivSqZeroExt.fstHom k k k)

lemma res_zeroPt_toFunctions (x : TrivSqZeroExt k k) :
    res (structureRing (Spec (.of k))) (zeroPt k) (toFunctions k x) =
      (Scheme.ΓSpecIso (.of k)).inv x.fst :=
  (congr($(Scheme.ΓSpecIso_inv_naturality
    (CommRingCat.ofHom (TrivSqZeroExt.fstHom k k k).toRingHom)) x)).symm

lemma zeroPt_toDualBase : zeroPt k ≫ toDualBase k =
    zero (structureRing (Spec (.of k))) (base k) _ := by
  refine dual_hom_ext ?_ ?_
  · rw [Category.assoc, toDualBase, toDual_ρ, zero_ρ]
    exact toUnit_unique (C := Over (Spec (.of k))) (X := base k) _ _
  · rw [res_comp, toDualBase, res_toDual_t, res_zero_t, eps, res_zeroPt_toFunctions,
      TrivSqZeroExt.fst_inr]
    exact map_zero (Scheme.ΓSpecIso (.of k)).inv.hom

variable {k} (G : Over (Spec (.of k))) [GrpObj G]

/-- For a group scheme `G` over a field `k`, the group `Lie(G)(k)` is the group of tangent vectors
at the origin of `SGA.Foundations.GroupScheme.MulNCotangent`. -/
noncomputable def lieMulEquiv :
    Multiplicative (Lie (structureRing (Spec (.of k))) (yonedaGrpObj G) (base k)
      ((structureRing (Spec (.of k))).obj (op (base k)))) ≃* TangentAt G k where
  toFun x :=
    let y : dual (structureRing (Spec (.of k))) (base k) ⟶ G := x.toAdd.val
    ⟨toDualBase k ≫ y, by
      have h : zero (structureRing (Spec (.of k))) (base k) _ ≫ y = (1 : base k ⟶ G) :=
        x.toAdd.res_zero_val
      rw [← zeroPt_toDualBase, Category.assoc] at h
      exact h.trans (MonObj.one_eq_one (M := G)).symm⟩
  invFun v := Multiplicative.ofAdd (Lie.mk (G := yonedaGrpObj G) (inv (toDualBase k) ≫ v.1) (by
    have h : zeroPt k ≫ v.1 = (1 : base k ⟶ G) :=
      (show specOverPt (TrivSqZeroExt.fstHom k k k) ≫ v.1 = η[G] from v.2).trans
        (MonObj.one_eq_one (M := G))
    change zero (structureRing (Spec (.of k))) (base k) _ ≫ inv (toDualBase k) ≫ v.1 =
      (1 : base k ⟶ G)
    rw [← zeroPt_toDualBase, Category.assoc, IsIso.hom_inv_id_assoc, h]))
  left_inv x := Multiplicative.toAdd.injective (Lie.ext (IsIso.inv_hom_id_assoc (toDualBase k)
    (show dual (structureRing (Spec (.of k))) (base k) ⟶ G from x.toAdd.val)))
  right_inv v := Subtype.ext (IsIso.hom_inv_id_assoc (toDualBase k) v.1)
  map_mul' x y := Subtype.ext (MonObj.comp_mul (toDualBase k)
    (show dual (structureRing (Spec (.of k))) (base k) ⟶ G from x.toAdd.val)
    (show dual (structureRing (Spec (.of k))) (base k) ⟶ G from y.toAdd.val))

end LieField

end AlgebraicGeometry
