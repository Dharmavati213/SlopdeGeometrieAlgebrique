/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.RingTheory.Etale.Basic

/-!
# The scheme of solutions of a system of polynomial equations

Let `E` be a set of polynomials with coefficients in a ring `R`.

* `EquationSystem.Solutions E φ`: the solutions of the equations `g = 0` (`g ∈ E`) in a ring `B`, where `φ : R →+* B`.
* `EquationSystem.scheme E`: the spectrum of `R[X] / (E)`, as a scheme over `Spec R`.
* `EquationSystem.pointEquiv`: the points of this scheme with values in `T` are the solutions in `Γ(T, 𝒪)`.
* `EquationSystem.etale_scheme`: if there are finitely many variables and equations, and every solution modulo an
  ideal `I` with `I² = 0` lifts in exactly one way, then this scheme is étale over `Spec R`.
-/

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry MvPolynomial

namespace AlgebraicGeometry.EquationSystem

variable {R : Type u} [CommRing R] {σ : Type} (E : Set (MvPolynomial σ R))

section Algebra

variable {B B' : Type*} [CommRing B] [CommRing B']

/-- The solutions in `B` of the equations `g = 0`, for `g ∈ E`. -/
def Solutions (φ : R →+* B) : Type _ := {x : σ → B // ∀ g ∈ E, eval₂ φ x g = 0}

/-- The image of a solution by a ring homomorphism. -/
def Solutions.map {E : Set (MvPolynomial σ R)} {φ : R →+* B} {φ' : R →+* B'} (χ : B →+* B') (h : χ.comp φ = φ')
    (x : Solutions E φ) : Solutions E φ' :=
  ⟨fun i ↦ χ (x.1 i), fun g hg ↦ by
    have e := congrArg χ (x.2 g hg)
    rw [map_zero, MvPolynomial.hom_eval₂, h] at e
    exact e⟩

/-- The ring `R[X] / (E)`. -/
abbrev Ring : Type u := MvPolynomial σ R ⧸ Ideal.span E

/-- The homomorphisms `R[X] / (E) → B` are the solutions in `B`. -/
noncomputable def homEquiv (φ : R →+* B) : {ψ : Ring E →+* B // ψ.comp (algebraMap R (Ring E)) = φ} ≃ Solutions E φ where
  toFun ψ := ⟨fun i ↦ ψ.1 (Ideal.Quotient.mk _ (X i)), fun g hg ↦ by
    have h : eval₂ φ (fun i ↦ ψ.1 (Ideal.Quotient.mk _ (X i))) g =
        (ψ.1.comp (Ideal.Quotient.mk (Ideal.span E))) g := by
      rw [← coe_eval₂Hom]
      congr 1
      refine MvPolynomial.ringHom_ext (fun r ↦ ?_) fun i ↦ ?_
      · rw [coe_eval₂Hom, eval₂_C]
        exact (RingHom.congr_fun ψ.2 r).symm
      · rw [coe_eval₂Hom, eval₂_X]
        rfl
    rw [h, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span hg), map_zero]⟩
  invFun x := ⟨Ideal.Quotient.lift _ (eval₂Hom φ x.1) fun a ha ↦ by
      have h : Ideal.span E ≤ RingHom.ker (eval₂Hom φ x.1) := Ideal.span_le.2 fun g hg ↦ x.2 g hg
      exact h ha, by
    ext r
    exact eval₂_C φ x.1 r⟩
  left_inv ψ := Subtype.ext <| Ideal.Quotient.ringHom_ext <| MvPolynomial.ringHom_ext
    (fun r ↦ (eval₂_C φ _ r).trans (RingHom.congr_fun ψ.2 r).symm) fun i ↦ eval₂_X φ _ i
  right_inv x := Subtype.ext <| funext fun i ↦ eval₂_X φ x.1 i

end Algebra

section Scheme

/-- The map `R → Γ(T, 𝒪)` for a scheme `T` over `Spec R`. -/
noncomputable def structMap (T : Over (Spec (.of R))) : R →+* Γ(T.left, ⊤) :=
  ((Scheme.ΓSpecIso (.of R)).inv ≫ T.hom.appTop).hom

lemma comp_structMap {T T' : Over (Spec (.of R))} (a : T' ⟶ T) :
    a.left.appTop.hom.comp (structMap T) = structMap T' := by
  have h : T.hom.appTop ≫ a.left.appTop = T'.hom.appTop := by
    rw [← Scheme.Hom.comp_appTop, Over.w a]
  rw [structMap, structMap, ← h, ← CommRingCat.hom_comp, Category.assoc]

lemma eq_toSpecΓ_comp_map {X : Scheme.{u}} {A : CommRingCat.{u}} (f : X ⟶ Spec A) :
    f = X.toSpecΓ ≫ Spec.map ((Scheme.ΓSpecIso A).inv ≫ f.appTop) := by
  rw [Spec.map_comp, ← Scheme.toSpecΓ_naturality_assoc, toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]

lemma inv_comp_appTop_comp {X : Scheme.{u}}{A A' : CommRingCat.{u}} (φ : A ⟶ A') (f : X ⟶ Spec A') (g : X ⟶ Spec A)
    (h : f ≫ Spec.map φ = g) :
    φ ≫ (Scheme.ΓSpecIso A').inv ≫ f.appTop = (Scheme.ΓSpecIso A).inv ≫ g.appTop := by
  rw [Scheme.ΓSpecIso_inv_naturality_assoc, ← Scheme.Hom.comp_appTop, h]

/-- The scheme of solutions of the equations `g = 0`, for `g ∈ E`. -/
noncomputable def scheme: Over (Spec (.of R)) :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R (Ring E))))

instance : IsAffine (scheme E).left := inferInstanceAs (IsAffine (Spec _))

instance : IsAffineHom (scheme E).hom := inferInstanceAs (IsAffineHom (Spec.map _))

/-- The morphisms from `T` to the scheme of solutions are the homomorphisms from its ring to `Γ(T, 𝒪)`. -/
noncomputable def homRingEquiv (T : Over (Spec (.of R))) :
    (T ⟶ scheme E) ≃ {ψ : Ring E →+* Γ(T.left, ⊤) // ψ.comp (algebraMap R (Ring E)) = structMap T} where
  toFun f := ⟨((Scheme.ΓSpecIso (.of (Ring E))).inv ≫ f.left.appTop).hom,
    congrArg CommRingCat.Hom.hom (inv_comp_appTop_comp (CommRingCat.ofHom (algebraMap R (Ring E))) f.left T.hom (Over.w f))⟩
  invFun ψ := Over.homMk (T.left.toSpecΓ ≫ Spec.map (CommRingCat.ofHom ψ.1)) (by
    change (T.left.toSpecΓ ≫ Spec.map (CommRingCat.ofHom ψ.1)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap R (Ring E))) = T.hom
    have h : CommRingCat.ofHom (algebraMap R (Ring E)) ≫ CommRingCat.ofHom ψ.1 =
        (Scheme.ΓSpecIso (.of R)).inv ≫ T.hom.appTop := by
      ext r
      exact RingHom.congr_fun ψ.2 r
    rw [Category.assoc, ← Spec.map_comp, h]
    exact (eq_toSpecΓ_comp_map _).symm)
  left_inv f := by
    ext1
    exact (eq_toSpecΓ_comp_map (A := .of (Ring E)) f.left).symm
  right_inv ψ := by
    refine Subtype.ext (RingHom.ext fun a ↦ ?_)
    have h : (Scheme.ΓSpecIso (.of (Ring E))).inv ≫ (T.left.toSpecΓ ≫ Spec.map (CommRingCat.ofHom ψ.1)).appTop =
        CommRingCat.ofHom ψ.1 := by
      rw [Scheme.Hom.comp_appTop, ← Scheme.ΓSpecIso_inv_naturality_assoc, Scheme.toSpecΓ_appTop, Iso.inv_hom_id,
        Category.comp_id]
    exact congrArg (fun χ : CommRingCat.of (Ring E) ⟶ Γ(T.left, ⊤) ↦ χ.hom a) h

/-- The points of the scheme of solutions with values in `T` are the solutions in `Γ(T, 𝒪)`. -/
noncomputable def pointEquiv (T : Over (Spec (.of R))) : (T ⟶ scheme E) ≃ Solutions E (structMap T) :=
  (homRingEquiv E T).trans (homEquiv E (structMap T))

lemma pointEquiv_comp {T T' : Over (Spec (.of R))} (a : T' ⟶ T) (f : T ⟶ scheme E) :
    pointEquiv E T' (a ≫ f) = (pointEquiv E T f).map a.left.appTop.hom (comp_structMap a) := by
  refine Subtype.ext (funext fun i ↦ ?_)
  have h : (Scheme.ΓSpecIso (.of (Ring E))).inv ≫ (a ≫ f).left.appTop =
      ((Scheme.ΓSpecIso (.of (Ring E))).inv ≫ f.left.appTop) ≫ a.left.appTop :=
    (congrArg ((Scheme.ΓSpecIso (.of (Ring E))).inv ≫ ·) (Scheme.Hom.comp_appTop a.left f.left)).trans
      (Category.assoc _ _ _).symm
  exact congrArg (fun χ : CommRingCat.of (Ring E) ⟶ Γ(T'.left, ⊤) ↦ χ.hom (Ideal.Quotient.mk _ (X i))) h

end Scheme

section Etale

variable {E}

/-- If there are finitely many variables and equations, and every solution modulo an ideal `I` with `I² = 0` lifts in
exactly one way, then the ring of the equations is étale. -/
theorem etale_ring [Finite σ] (hE : E.Finite)
    (h : ∀ (B : Type u) [CommRing B] (φ : R →+* B) (I : Ideal B), I ^ 2 = ⊥ →
      Function.Bijective (Solutions.map (E := E) (Ideal.Quotient.mk I) (rfl : (Ideal.Quotient.mk I).comp φ = _))) :
    Algebra.Etale R (Ring E) where
  finitePresentation := Algebra.FinitePresentation.quotient ⟨hE.toFinset, by rw [Set.Finite.coe_toFinset]⟩
  formallyEtale := by
    refine Algebra.FormallyEtale.iff_comp_bijective.mpr fun B _ _ I hI ↦ ?_
    have hb := h B (algebraMap R B) I hI
    refine ⟨fun ψ ψ' e ↦ ?_, fun ψ ↦ ?_⟩
    · have e' : homEquiv E (algebraMap R B) ⟨ψ.toRingHom, ψ.comp_algebraMap⟩ =
          homEquiv E (algebraMap R B) ⟨ψ'.toRingHom, ψ'.comp_algebraMap⟩ :=
        hb.1 (Subtype.ext (funext fun i ↦ DFunLike.congr_fun e (Ideal.Quotient.mk _ (X i))))
      have e'' := congrArg Subtype.val ((homEquiv E (algebraMap R B)).injective e')
      exact AlgHom.coe_ringHom_injective e''
    · obtain ⟨x, hx⟩ := hb.2 (homEquiv E _ ⟨ψ.toRingHom, ψ.comp_algebraMap⟩)
      let χ := (homEquiv E (algebraMap R B)).symm x
      refine ⟨⟨χ.1, fun r ↦ RingHom.congr_fun χ.2 r⟩, ?_⟩
      refine Ideal.Quotient.algHom_ext _ (MvPolynomial.algHom_ext fun i ↦ ?_)
      have hi : Ideal.Quotient.mk I (x.1 i) = ψ (Ideal.Quotient.mk _ (X i)) :=
        congrArg (fun y ↦ y.1 i) hx
      refine Eq.trans ?_ hi
      exact congrArg (Ideal.Quotient.mk I) (eval₂_X (algebraMap R B) x.1 i)

/-- If there are finitely many variables and equations, and every solution modulo an ideal `I` with `I² = 0` lifts in
exactly one way, then the scheme of solutions is étale over the base. -/
theorem etale_scheme [Finite σ] (hE : E.Finite)
    (h : ∀ (B : Type u) [CommRing B] (φ : R →+* B) (I : Ideal B), I ^ 2 = ⊥ →
      Function.Bijective (Solutions.map (E := E) (Ideal.Quotient.mk I) (rfl : (Ideal.Quotient.mk I).comp φ = _))) :
    Etale (scheme E).hom := by
  refine (HasRingHomProperty.Spec_iff (P := @Etale)).2 ?_
  exact RingHom.etale_algebraMap.2 (etale_ring hE h)

end Etale

end AlgebraicGeometry.EquationSystem
