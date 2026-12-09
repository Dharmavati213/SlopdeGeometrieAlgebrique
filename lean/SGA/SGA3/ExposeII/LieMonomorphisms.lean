/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.GroupScheme.LieCotangent
import Mathlib.Algebra.TrivSqZeroExt.Basic
import SGA.SGA3.ExposeI.VectorBaseChange


/-!
# SGA 3, Exposé II, 4.11.8 (i) on Hopf algebras

Let `φ : B → A` be a map of bialgebras over `R`, that is a homomorphism `G = Spec A → H = Spec B`
of affine groups over `Spec R`. The Lie algebras are the derivations at the unit
(`pointDerivations`), `ω_G = I_A / I_A²`, and `φ` induces `ω_H → ω_G`.

* `surjective_mapCotangent_of_injective`: **4.11.8 (i)** on Hopf algebras: if `D ↦ D ∘ φ` is
  injective on the derivations at the unit with values in every `R`-algebra (this holds when
  `G → H` is a monomorphism, since `Lie(G)(T) ⊆ G(I_T)`), then `ω_H → ω_G` is surjective. The
  proof tests injectivity on `C = R ⊕ Q` (square-zero), with `Q` the cokernel.
* `isClosedImmersion_lieVectorFibrationMap`: so `𝕃ie(G) = V(ω_G) → V(ω_H) = 𝕃ie(H)` is a closed
  immersion.
* `exists_leftInverse_lcomp_mapCotangent`: **4.11.8 (ii)**, for `ω_G` projective (SGA: locally free
  of finite type), `Hom(ω_G, C) → Hom(ω_H, C)` has a linear left inverse: `Lie(G)` is a direct
  factor of `Lie(H)`.

* `isClosedImmersion_lieVectorFibrationMap_of_mono`: **4.11.8 (i)** when `Spec φ` is a
  monomorphism of schemes. The hypothesis on derivations follows: `Spec φ` mono makes `g ↦ g ∘ φ`
  injective on algebra maps (`injective_comp_of_mono`), and a derivation `D` at the unit is the
  algebra map `ε + D ε` to the dual numbers (`dualNumberAlgHom`, `injective_pointDerivations_comp`).
-/

universe u

namespace SGA.SGA3.ExposeII

variable {R A B : Type u} [CommRing R] [CommRing A] [CommRing B] [Bialgebra R A] [Bialgebra R B]

/-- A map of bialgebras `φ : B → A` (a homomorphism `Spec A → Spec B`) sends the augmentation ideal
into the augmentation ideal. -/
lemma augmentationIdeal_le_comap (φ : B →ₐ[R] A)
    (hφ : ∀ b, Coalgebra.counit (R := R) (φ b) = Coalgebra.counit (R := R) b) :
    augmentationIdeal R B ≤ (augmentationIdeal R A).comap φ := fun b hb ↦ by
  change Coalgebra.counit (R := R) (φ b) = 0
  rw [hφ]
  exact hb

/-- **II 4.11.8 (i)**, on Hopf algebras: let `φ : B → A` be a map of bialgebras (a homomorphism
`G = Spec A → H = Spec B`). If `D ↦ D ∘ φ` is injective on the derivations at the unit with values
in every `R`-algebra (`Lie(G) → Lie(H)` is injective on points), then `ω_H → ω_G` is surjective. -/
theorem surjective_mapCotangent_of_injective (φ : B →ₐ[R] A)
    (hφ : ∀ b, Coalgebra.counit (R := R) (φ b) = Coalgebra.counit (R := R) b)
    (hinj : ∀ (C : Type u) [CommRing C] [Algebra R C],
      Function.Injective fun D : pointDerivations R A C ↦ D.1 ∘ₗ φ.toLinearMap) :
    Function.Surjective (Ideal.mapCotangent (augmentationIdeal R B) (augmentationIdeal R A) φ
      (augmentationIdeal_le_comap φ hφ)) := by
  set f := Ideal.mapCotangent (augmentationIdeal R B) (augmentationIdeal R A) φ
    (augmentationIdeal_le_comap φ hφ)
  let Q := (augmentationIdeal R A).Cotangent ⧸ LinearMap.range f
  let _ : Module Rᵐᵒᵖ Q := Module.compHom Q ((RingEquiv.toOpposite R).symm : Rᵐᵒᵖ →+* R)
  have : IsCentralScalar R Q := ⟨fun _ _ ↦ rfl⟩
  let L : (augmentationIdeal R A).Cotangent →ₗ[R] TrivSqZeroExt R Q :=
    (TrivSqZeroExt.inrHom R Q) ∘ₗ (LinearMap.range f).mkQ
  obtain ⟨D, hD⟩ := (pointDerivationsEquivCotangent (R := R) (A := A)).surjective L
  have hD' (x : augmentationIdeal R A) : D.1 x = L ((augmentationIdeal R A).toCotangent x) :=
    congr($hD ((augmentationIdeal R A).toCotangent x))
  have h0 : D.1 ∘ₗ φ.toLinearMap =
      (0 : pointDerivations R A (TrivSqZeroExt R Q)).1 ∘ₗ φ.toLinearMap := by
    refine LinearMap.ext fun b ↦ ?_
    have hb : (subCounit (R := R) (φ b) : A) = φ (subCounit (R := R) b : B) := by
      change φ b - algebraMap R A (Coalgebra.counit (φ b)) =
        φ (b - algebraMap R B (Coalgebra.counit b))
      rw [map_sub, AlgHom.commutes, hφ]
    have e : D.1 (φ b) = D.1 (subCounit (R := R) (φ b) : A) := by
      change _ = D.1 (φ b - algebraMap R A (Coalgebra.counit (φ b)))
      rw [map_sub, Algebra.algebraMap_eq_smul_one, map_smul, pointDerivations_one D.2, smul_zero,
        sub_zero]
    change D.1 (φ b) = 0
    rw [e, hD']
    have hmem :
        (augmentationIdeal R A).toCotangent (subCounit (R := R) (φ b)) ∈ LinearMap.range f :=
      ⟨(augmentationIdeal R B).toCotangent (subCounit b), by
        rw [Ideal.mapCotangent_toCotangent]
        exact congrArg _ (Subtype.ext hb.symm)⟩
    change TrivSqZeroExt.inr ((LinearMap.range f).mkQ _) = 0
    rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero _).mpr hmem, TrivSqZeroExt.inr_zero]
  have hD0 : D = 0 := hinj _ h0
  intro w
  have hw : L w = 0 := by
    rw [← hD, hD0, map_zero, LinearMap.zero_apply]
  have : (LinearMap.range f).mkQ w = 0 := TrivSqZeroExt.inr_injective (R := R) (by
    rw [TrivSqZeroExt.inr_zero]
    exact hw)
  rwa [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, LinearMap.mem_range] at this

/-- **II 4.11.8 (ii)** on Hopf algebras: if moreover `ω_G` is projective (SGA: locally free of
finite type), the map `Lie(G) = Hom(ω_G, -) → Hom(ω_H, -) = Lie(H)` (composition with
`ω_H → ω_G`) has a linear left inverse, so `Lie(G)` is a direct factor of `Lie(H)`. -/
theorem exists_leftInverse_lcomp_mapCotangent (φ : B →ₐ[R] A)
    (hφ : ∀ b, Coalgebra.counit (R := R) (φ b) = Coalgebra.counit (R := R) b)
    (hinj : ∀ (C : Type u) [CommRing C] [Algebra R C],
      Function.Injective fun D : pointDerivations R A C ↦ D.1 ∘ₗ φ.toLinearMap)
    [Module.Projective R (augmentationIdeal R A).Cotangent]
    (C : Type*) [AddCommGroup C] [Module R C] :
    ∃ r : ((augmentationIdeal R B).Cotangent →ₗ[R] C) →ₗ[R]
        ((augmentationIdeal R A).Cotangent →ₗ[R] C),
      r ∘ₗ LinearMap.lcomp R C (Ideal.mapCotangent (augmentationIdeal R B) (augmentationIdeal R A)
        φ (augmentationIdeal_le_comap φ hφ)) = LinearMap.id := by
  obtain ⟨s, hs⟩ := Module.projective_lifting_property
    (Ideal.mapCotangent (augmentationIdeal R B) (augmentationIdeal R A) φ
      (augmentationIdeal_le_comap φ hφ)) LinearMap.id
    (surjective_mapCotangent_of_injective φ hφ hinj)
  refine ⟨LinearMap.lcomp R C s, LinearMap.ext fun g ↦ LinearMap.ext fun x ↦ ?_⟩
  change g ((Ideal.mapCotangent (augmentationIdeal R B) (augmentationIdeal R A) φ
    (augmentationIdeal_le_comap φ hφ)) (s x)) = g x
  rw [← LinearMap.comp_apply _ s, hs, LinearMap.id_apply]

/-- **II 4.11.8 (i)** on Hopf algebras: under the hypothesis of
`surjective_mapCotangent_of_injective`, `𝕃ie(G) = V(ω_G) → V(ω_H) = 𝕃ie(H)` is a closed
immersion. -/
theorem isClosedImmersion_lieVectorFibrationMap (φ : B →ₐ[R] A)
    (hφ : ∀ b, Coalgebra.counit (R := R) (φ b) = Coalgebra.counit (R := R) b)
    (hinj : ∀ (C : Type u) [CommRing C] [Algebra R C],
      Function.Injective fun D : pointDerivations R A C ↦ D.1 ∘ₗ φ.toLinearMap) :
    AlgebraicGeometry.IsClosedImmersion (ExposeI.vectorFibrationMap R
      (Ideal.mapCotangent (augmentationIdeal R B) (augmentationIdeal R A) φ
        (augmentationIdeal_le_comap φ hφ))).left :=
  ExposeI.isClosedImmersion_vectorFibrationMap R (surjective_mapCotangent_of_injective φ hφ hinj)

section Mono

open CategoryTheory AlgebraicGeometry

/-- The algebra map `a ↦ ε(a) + D(a) ε` to the dual numbers `C[ε] = C ⊕ C` defined by a derivation
at the unit `D : A → C`. -/
noncomputable def dualNumberAlgHom {C : Type u} [CommRing C] [Algebra R C]
    (D : pointDerivations R A C) : A →ₐ[R] TrivSqZeroExt C C where
  toFun a := (show TrivSqZeroExt C C from (algebraMap R C (Coalgebra.counit (R := R) a), D.1 a))
  map_one' := by
    refine TrivSqZeroExt.ext ?_ ?_
    · change algebraMap R C (Coalgebra.counit (R := R) (1 : A)) = 1
      rw [Bialgebra.counit_one, map_one]
    · exact pointDerivations_one D.2
  map_mul' a b := by
    refine TrivSqZeroExt.ext ?_ ?_
    · change algebraMap R C (Coalgebra.counit (R := R) (a * b)) = _ * _
      rw [Bialgebra.counit_mul, map_mul]
    · change D.1 (a * b) = _
      rw [D.2 a b, TrivSqZeroExt.snd_mul]
      change _ = algebraMap R C _ • D.1 b + MulOpposite.op (algebraMap R C _) • D.1 a
      rw [smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
      ring
  map_zero' := by
    refine TrivSqZeroExt.ext ?_ ?_
    · change algebraMap R C (Coalgebra.counit (R := R) (0 : A)) = 0
      rw [map_zero, map_zero]
    · exact map_zero D.1
  map_add' a b := by
    refine TrivSqZeroExt.ext ?_ ?_
    · change algebraMap R C (Coalgebra.counit (R := R) (a + b)) = _ + _
      rw [map_add, map_add]
    · exact map_add D.1 a b
  commutes' r := by
    refine TrivSqZeroExt.ext ?_ ?_
    · change algebraMap R C (Coalgebra.counit (R := R) (algebraMap R A r)) = _
      rw [Bialgebra.counit_algebraMap]
      rfl
    · change D.1 (algebraMap R A r) = 0
      rw [Algebra.algebraMap_eq_smul_one, map_smul, pointDerivations_one D.2, smul_zero]

variable (φ : B →ₐ[R] A)
  (hφ : ∀ b, Coalgebra.counit (R := R) (φ b) = Coalgebra.counit (R := R) b)

/-- If `g ↦ g ∘ φ` is injective on algebra maps `A → C` (`Spec A → Spec B` is a monomorphism on
affine points), then `D ↦ D ∘ φ` is injective on derivations at the unit: test on `C[ε]`. -/
theorem injective_pointDerivations_comp
    (hepi : ∀ (C : Type u) [CommRing C] [Algebra R C],
      Function.Injective fun g : A →ₐ[R] C ↦ g.comp φ)
    (C : Type u) [CommRing C] [Algebra R C] :
    Function.Injective fun D : pointDerivations R A C ↦ D.1 ∘ₗ φ.toLinearMap := by
  intro D D' h
  have h₁ : (dualNumberAlgHom D).comp φ = (dualNumberAlgHom D').comp φ :=
    AlgHom.ext fun b ↦ TrivSqZeroExt.ext rfl (congr($h b))
  have h₂ := hepi (TrivSqZeroExt C C) h₁
  exact Subtype.ext (LinearMap.ext fun a ↦ congrArg TrivSqZeroExt.snd (congr($h₂ a)))

/-- If `Spec φ : Spec A → Spec B` is a monomorphism of schemes, `g ↦ g ∘ φ` is injective on algebra
maps `A → C`. -/
theorem injective_comp_of_mono [Mono (Spec.map (CommRingCat.ofHom (φ : B →+* A)))]
    (C : Type u) [CommRing C] [Algebra R C] :
    Function.Injective fun g : A →ₐ[R] C ↦ g.comp φ := by
  intro g g' h
  have h' : Spec.map (CommRingCat.ofHom (g : A →+* C)) ≫
        Spec.map (CommRingCat.ofHom (φ : B →+* A)) =
      Spec.map (CommRingCat.ofHom (g' : A →+* C)) ≫
        Spec.map (CommRingCat.ofHom (φ : B →+* A)) := by
    rw [← Spec.map_comp, ← Spec.map_comp]
    congr 1
    ext b
    exact congr($h b)
  have h'' := Spec.map_injective ((cancel_mono _).1 h')
  exact AlgHom.ext fun a ↦ congr(($h'').hom a)

include hφ in
/-- **II 4.11.8 (i)** for affine groups over `Spec R`: if `Spec A → Spec B` (given by the map of
bialgebras `φ`) is a monomorphism, then `ω_H → ω_G` is surjective, and
`𝕃ie(G) → 𝕃ie(H)` is a closed immersion. -/
theorem isClosedImmersion_lieVectorFibrationMap_of_mono
    [Mono (Spec.map (CommRingCat.ofHom (φ : B →+* A)))] :
    IsClosedImmersion (ExposeI.vectorFibrationMap R
      (Ideal.mapCotangent (augmentationIdeal R B) (augmentationIdeal R A) φ
        (augmentationIdeal_le_comap φ hφ))).left :=
  isClosedImmersion_lieVectorFibrationMap φ hφ fun C _ _ ↦
    injective_pointDerivations_comp φ (fun C' _ _ ↦ injective_comp_of_mono φ C') C

end Mono

end SGA.SGA3.ExposeII
