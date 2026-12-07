/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXI.ArtinSchreier
import SGA.SGA1.ExposeXIII.GaloisQuotientTorsor

/-!
# The Artin–Schreier covering as a torsor on the étale site

Let `A` be a ring of characteristic `p`, `a` an element of `A`, and `c : T ⟶ Spec A` a scheme over `A`.

* `artinSchreierEtale`: the étale scheme over `T` given by the equation `rᵖ - r + a = 0`.
* `isTorsorAction_artinSchreier`: the group `ℤ/p` acts on it by `r ↦ r + k`, and it is a torsor.
* `exists_root_iff`: it has a section over `W ⟶ T` if and only if the equation has a solution in the functions on `W`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite
open AlgebraicGeometry.Scheme.ConstantGroup (IsTorsorAction)
open SGA.SGA1.ExposeXI (ArtinSchreierAlgebra)

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA1.ExposeXIII

section Root

variable (A : CommRingCat.{u}) (p : ℕ) (a : A)

/-- The ring `A[T]/(Tᵖ - T + a)`. -/
noncomputable abbrev artinSchreierRing : CommRingCat.{u} := .of (ArtinSchreierAlgebra A p a)

/-- The root of the equation. -/
noncomputable abbrev artinSchreierRoot : artinSchreierRing A p a := AdjoinRoot.root (Polynomial.X ^ p - Polynomial.X + Polynomial.C a : Polynomial A)

/-- The map from `A` to `A[T]/(Tᵖ - T + a)`. -/
noncomputable abbrev artinSchreierRingMap : A ⟶ artinSchreierRing A p a := CommRingCat.ofHom (algebraMap A (ArtinSchreierAlgebra A p a))

/-- The covering of `Spec A`. -/
noncomputable abbrev artinSchreierProj : Spec (artinSchreierRing A p a) ⟶ Spec A := Spec.map (artinSchreierRingMap A p a)

variable {A p a}

/-- The equation of the root. -/
lemma artinSchreierRoot_relation {B : CommRingCat.{u}} (φ : artinSchreierRing A p a ⟶ B) :
    φ (artinSchreierRoot A p a) ^ p - φ (artinSchreierRoot A p a) + (artinSchreierRingMap A p a ≫ φ) a = 0 := by
  have h₁ := AdjoinRoot.eval₂_root (Polynomial.X ^ p - Polynomial.X + Polynomial.C a : Polynomial A)
  rw [Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C] at h₁
  have h₂ := congrArg φ.hom h₁
  rw [map_add, map_sub, map_pow, map_zero] at h₂
  exact h₂

/-- Two maps from `A[T]/(Tᵖ - T + a)` which agree on `A` and at the root are equal. -/
lemma artinSchreierRing_hom_ext {B : CommRingCat.{u}} {φ ψ : artinSchreierRing A p a ⟶ B} (h : artinSchreierRingMap A p a ≫ φ = artinSchreierRingMap A p a ≫ ψ)
    (hr : φ (artinSchreierRoot A p a) = ψ (artinSchreierRoot A p a)) : φ = ψ := by
  refine CommRingCat.hom_ext (AdjoinRoot.ringHom_ext (RingHom.ext fun c ↦ ?_) hr)
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom h) c

/-- A map from `A[T]/(Tᵖ - T + a)` with a given value at the root. -/
lemma exists_artinSchreierRing_hom {B : CommRingCat.{u}} (φ : A ⟶ B) (r : B) (hr : r ^ p - r + φ a = 0) :
    ∃ ψ : artinSchreierRing A p a ⟶ B, artinSchreierRingMap A p a ≫ ψ = φ ∧ ψ (artinSchreierRoot A p a) = r := by
  have h : (Polynomial.X ^ p - Polynomial.X + Polynomial.C a : Polynomial A).eval₂ φ.hom r = 0 := by
    rw [Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C]
    exact hr
  refine ⟨CommRingCat.ofHom (AdjoinRoot.lift φ.hom r h), CommRingCat.hom_ext (RingHom.ext fun c ↦ ?_), ?_⟩
  · exact AdjoinRoot.lift_of h
  · exact AdjoinRoot.lift_root h

/-- The functions on `W` given by elements of `A`. -/
noncomputable def functionMap {W : Scheme.{u}} (c : W ⟶ Spec A) : A ⟶ Γ(W, ⊤) := (Scheme.ΓSpecIso A).inv ≫ c.appTop

lemma toSpecΓ_functionMap {W : Scheme.{u}} (c : W ⟶ Spec A) : W.toSpecΓ ≫ Spec.map (functionMap c) = c := by
  rw [functionMap, Spec.map_comp, ← Scheme.toSpecΓ_naturality_assoc]
  have h := AlgebraicGeometry.toSpecΓ_SpecMap_ΓSpecIso_inv A
  rw [h, Category.comp_id]

lemma functionMap_toSpecΓ {W : Scheme.{u}} (φ : A ⟶ Γ(W, ⊤)) : functionMap (W.toSpecΓ ≫ Spec.map φ) = φ := by
  apply Spec.map_injective
  rw [← cancel_epi (𝟙 _)]
  have h₁ : functionMap (W.toSpecΓ ≫ Spec.map φ) = (Scheme.ΓSpecIso A).inv ≫ (Spec.map φ).appTop ≫ W.toSpecΓ.appTop := by
    rw [functionMap, Scheme.Hom.comp_appTop]
  rw [h₁, ← Scheme.ΓSpecIso_inv_naturality_assoc, Scheme.toSpecΓ_appTop, Iso.inv_hom_id, Category.comp_id]

/-- The covering has a section over `c : W ⟶ Spec A` if and only if the equation has a solution in the functions on `W`. -/
theorem exists_root_iff {W : Scheme.{u}} (c : W ⟶ Spec A) :
    (∃ σ : W ⟶ Spec (artinSchreierRing A p a), σ ≫ artinSchreierProj A p a = c) ↔ ∃ r : Γ(W, ⊤), r ^ p - r + functionMap c a = 0 := by
  constructor
  · rintro ⟨σ, hσ⟩
    refine ⟨functionMap σ (artinSchreierRoot A p a), ?_⟩
    have h₁ : artinSchreierRingMap A p a ≫ functionMap σ = functionMap c := by
      rw [← functionMap_toSpecΓ (artinSchreierRingMap A p a ≫ functionMap σ), Spec.map_comp, ← Category.assoc, toSpecΓ_functionMap, hσ]
    rw [← h₁]
    exact artinSchreierRoot_relation _
  · rintro ⟨r, hr⟩
    obtain ⟨ψ, hψ, -⟩ := exists_artinSchreierRing_hom (functionMap c) r hr
    exact ⟨W.toSpecΓ ≫ Spec.map ψ, by rw [Category.assoc, ← Spec.map_comp, hψ, toSpecΓ_functionMap]⟩

end Root

section Torsor

variable (A : CommRingCat.{u}) (p : ℕ) (a : A) [hp : Fact p.Prime] [CharP A p]

/-- The group `ℤ/p`, as a multiplicative group in the universe `u`. -/
abbrev PrimeOrderGroup : Type u := Multiplicative (ULift.{u} (ZMod p))

instance etale_artinSchreierProj : Etale (artinSchreierProj A p a) := by
  rw [HasRingHomProperty.Spec_iff (P := @Etale)]
  have := SGA.SGA1.ExposeXI.ArtinSchreier.etale hp.out (CharP.cast_eq_zero A p) a
  exact RingHom.etale_algebraMap.mpr inferInstance

omit [CharP A p] in
lemma surjective_artinSchreierProj : Surjective (artinSchreierProj A p a) :=
  ⟨PrimeSpectrum.comap_surjective_of_faithfullyFlat (A := A) (B := ArtinSchreierAlgebra A p a)⟩

/-- The ring map which adds `k` to the root. -/
noncomputable def artinSchreierShift (k : ZMod p) : artinSchreierRing A p a ⟶ artinSchreierRing A p a :=
  CommRingCat.ofHom (SGA.SGA1.ExposeXI.ArtinSchreier.translateEquiv p a k).toRingEquiv.toRingHom

lemma artinSchreierRingMap_shift (k : ZMod p) : artinSchreierRingMap A p a ≫ artinSchreierShift A p a k = artinSchreierRingMap A p a :=
  CommRingCat.hom_ext (RingHom.ext fun c ↦ (SGA.SGA1.ExposeXI.ArtinSchreier.translateEquiv p a k).commutes c)

lemma artinSchreierShift_root (k : ZMod p) : artinSchreierShift A p a k (artinSchreierRoot A p a) =
    artinSchreierRoot A p a + artinSchreierRingMap A p a (ZMod.castHom (dvd_refl p) A k) := SGA.SGA1.ExposeXI.ArtinSchreier.translateEquiv_root p a k

variable {A p a}

/-- The value of a map at the shifted root. -/
lemma shift_comp_root {B : CommRingCat.{u}} (ψ : artinSchreierRing A p a ⟶ B) (k : ZMod p) :
    (artinSchreierShift A p a k ≫ ψ) (artinSchreierRoot A p a) = ψ (artinSchreierRoot A p a) +
      (artinSchreierRingMap A p a ≫ ψ) (ZMod.castHom (dvd_refl p) A k) := by
  rw [CommRingCat.comp_apply, artinSchreierShift_root, map_add]
  rfl

lemma shift_zero : artinSchreierShift A p a 0 = 𝟙 _ := by
  refine artinSchreierRing_hom_ext ?_ ?_
  · rw [artinSchreierRingMap_shift, Category.comp_id]
  · rw [artinSchreierShift_root, map_zero, map_zero, add_zero]
    rfl

lemma shift_add (k l : ZMod p) : artinSchreierShift A p a (k + l) = artinSchreierShift A p a k ≫ artinSchreierShift A p a l := by
  refine artinSchreierRing_hom_ext ?_ ?_
  · rw [artinSchreierRingMap_shift, ← Category.assoc, artinSchreierRingMap_shift, artinSchreierRingMap_shift]
  · rw [shift_comp_root, artinSchreierRingMap_shift, artinSchreierShift_root, artinSchreierShift_root, map_add, map_add, add_assoc, add_comm (artinSchreierRingMap A p a _)]

/-- Two points over the same point of `Spec A`, with values in a field, differ by an element of the group. -/
lemma exists_comp_shift_eq {K : Type u} [Field K] (z z' : Spec (.of K) ⟶ Spec (artinSchreierRing A p a))
    (h : z ≫ artinSchreierProj A p a = z' ≫ artinSchreierProj A p a) : ∃ k : ZMod p, z ≫ Spec.map (artinSchreierShift A p a k) = z' := by
  obtain ⟨ψ, rfl⟩ := Spec.map_surjective z
  obtain ⟨ψ', rfl⟩ := Spec.map_surjective z'
  have hφ : artinSchreierRingMap A p a ≫ ψ = artinSchreierRingMap A p a ≫ ψ' := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_comp, h]
  let φ : A →+* K := (artinSchreierRingMap A p a ≫ ψ).hom
  have hpK : (p : K) = 0 := by rw [← map_natCast φ, CharP.cast_eq_zero A p, map_zero]
  have hcK : CharP K p := (CharP.charP_iff_prime_eq_zero hp.out).2 hpK
  let r : K := ψ (artinSchreierRoot A p a)
  let r' : K := ψ' (artinSchreierRoot A p a)
  have hr : r ^ p - r + φ a = 0 := artinSchreierRoot_relation ψ
  have hr' : r' ^ p - r' + φ a = 0 := by
    have h₁ := artinSchreierRoot_relation ψ'
    rw [← hφ] at h₁
    exact h₁
  have hd : (r' - r) ^ p - (r' - r) = 0 := by
    rw [sub_pow_char]
    linear_combination hr' - hr
  obtain ⟨k, hk⟩ : ∃ k : ZMod p, r' - r = ZMod.castHom (dvd_refl p) K k := by
    have h₁ := congrArg (Polynomial.eval (r' - r)) (SGA.SGA1.ExposeXI.ArtinSchreier.X_pow_sub_X_eq_prod (A := K) (p := p))
    rw [Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, add_zero, hd] at h₁
    obtain ⟨k, -, hk⟩ := Finset.prod_eq_zero_iff.1 h₁.symm
    rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hk
    exact ⟨k, hk⟩
  refine ⟨k, ?_⟩
  rw [← Spec.map_comp]
  congr 1
  refine artinSchreierRing_hom_ext ?_ ?_
  · rw [← Category.assoc, artinSchreierRingMap_shift, hφ]
  · rw [shift_comp_root]
    have h₁ : φ (ZMod.castHom (dvd_refl p) A k) = ZMod.castHom (dvd_refl p) K k :=
      DFunLike.congr_fun (RingHom.ext_zmod (φ.comp (ZMod.castHom (dvd_refl p) A)) (ZMod.castHom (dvd_refl p) K)) k
    refine (congrArg (r + ·) h₁).trans ?_
    change r + _ = r'
    rw [← hk, add_sub_cancel]

/-- The group acts freely on the points with values in a field. -/
lemma eq_zero_of_comp_shift {K : Type u} [Field K] (z : Spec (.of K) ⟶ Spec (artinSchreierRing A p a)) {k : ZMod p}
    (h : z ≫ Spec.map (artinSchreierShift A p a k) = z) : k = 0 := by
  obtain ⟨ψ, rfl⟩ := Spec.map_surjective z
  let φ : A →+* K := (artinSchreierRingMap A p a ≫ ψ).hom
  have hpK : (p : K) = 0 := by rw [← map_natCast φ, CharP.cast_eq_zero A p, map_zero]
  have hcK : CharP K p := (CharP.charP_iff_prime_eq_zero hp.out).2 hpK
  have h₁ : artinSchreierShift A p a k ≫ ψ = ψ := by
    apply Spec.map_injective
    rw [Spec.map_comp]
    exact h
  have h₂ := shift_comp_root ψ k
  rw [h₁, left_eq_add] at h₂
  have h₃ : φ (ZMod.castHom (dvd_refl p) A k) = ZMod.castHom (dvd_refl p) K k :=
    DFunLike.congr_fun (RingHom.ext_zmod (φ.comp (ZMod.castHom (dvd_refl p) A)) (ZMod.castHom (dvd_refl p) K)) k
  exact (map_eq_zero_iff _ (ZMod.castHom_injective K)).1 (h₃.symm.trans h₂)

variable {T : Scheme.{u}} (c : T ⟶ Spec A)

variable (p a) in
/-- The étale scheme over `T` given by the equation `rᵖ - r + a = 0`. -/
noncomputable def artinSchreierEtale : T.Etale := Scheme.Etale.mk (pullback.snd (artinSchreierProj A p a) c)

/-- The projection to the covering of `Spec A`. -/
noncomputable abbrev artinSchreierFst : (artinSchreierEtale p a c).left ⟶ Spec (artinSchreierRing A p a) := pullback.fst (artinSchreierProj A p a) c

omit hp [CharP A p] in
lemma artinSchreierFst_comp [Fact p.Prime] [CharP A p] : artinSchreierFst (p := p) (a := a) c ≫ artinSchreierProj A p a = (artinSchreierEtale p a c).hom ≫ c :=
  pullback.condition

/-- Two maps to the covering which agree after the projection are equal. -/
lemma artinSchreierEtale_hom_ext {U : T.Etale} {x y : U ⟶ artinSchreierEtale p a c} (h : x.left ≫ artinSchreierFst c = y.left ≫ artinSchreierFst c) :
    x = y :=
  MorphismProperty.Over.Hom.ext (pullback.hom_ext h ((MorphismProperty.Over.w x).trans (MorphismProperty.Over.w y).symm))

/-- The shift of the covering of `T`. -/
noncomputable def artinSchreierAct (g : PrimeOrderGroup.{u} p) : artinSchreierEtale p a c ⟶ artinSchreierEtale p a c :=
  MorphismProperty.Over.homMk (pullback.lift (artinSchreierFst c ≫ Spec.map (artinSchreierShift A p a g.toAdd.down)) (artinSchreierEtale p a c).hom (by
    rw [Category.assoc, ← Spec.map_comp, artinSchreierRingMap_shift]
    exact artinSchreierFst_comp c)) (pullback.lift_snd _ _ _)

lemma artinSchreierAct_fst (g : PrimeOrderGroup.{u} p) : (artinSchreierAct (a := a) c g).left ≫ artinSchreierFst c =
    artinSchreierFst c ≫ Spec.map (artinSchreierShift A p a g.toAdd.down) := pullback.lift_fst _ _ _

variable (p a) in
/-- The Artin–Schreier covering is a torsor under `ℤ/p`. -/
theorem isTorsorAction_artinSchreier : IsTorsorAction (artinSchreierEtale p a c) (artinSchreierAct c) where
  one := by
    refine artinSchreierEtale_hom_ext c ?_
    rw [artinSchreierAct_fst]
    change artinSchreierFst c ≫ Spec.map (artinSchreierShift A p a 0) = 𝟙 _ ≫ artinSchreierFst c
    rw [shift_zero, Spec.map_id, Category.comp_id, Category.id_comp]
  mul g g' := by
    refine artinSchreierEtale_hom_ext c ?_
    rw [artinSchreierAct_fst]
    change artinSchreierFst c ≫ Spec.map (artinSchreierShift A p a (g.toAdd.down + g'.toAdd.down)) =
      ((artinSchreierAct c g').left ≫ (artinSchreierAct c g).left) ≫ artinSchreierFst c
    rw [Category.assoc, artinSchreierAct_fst, ← Category.assoc, artinSchreierAct_fst, Category.assoc, ← Spec.map_comp, ← shift_add]
  exists_local {U} x y u := by
    let ω : Spec (.of (AlgebraicClosure (U.left.residueField u))) ⟶ U.left := ExposeV.geometricPointAt U.left u
    have hxy : x.left ≫ (artinSchreierEtale p a c).hom = y.left ≫ (artinSchreierEtale p a c).hom :=
      (MorphismProperty.Over.w x).trans (MorphismProperty.Over.w y).symm
    obtain ⟨k, hk⟩ := exists_comp_shift_eq (ω ≫ x.left ≫ artinSchreierFst c) (ω ≫ y.left ≫ artinSchreierFst c) (by
      simp only [Category.assoc, artinSchreierFst_comp]
      rw [reassoc_of% hxy])
    let g : PrimeOrderGroup.{u} p := Multiplicative.ofAdd ⟨k⟩
    have hgy : ω ≫ y.left = ω ≫ (x ≫ artinSchreierAct c g).left := by
      refine pullback.hom_ext ?_ ?_
      · refine (Category.assoc _ _ _).trans (hk.symm.trans ?_)
        refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
        refine congrArg (ω ≫ ·) ((Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm))
        exact congrArg (x.left ≫ ·) (artinSchreierAct_fst c g).symm
      · rw [Category.assoc, Category.assoc]
        exact congrArg (ω ≫ ·) ((MorphismProperty.Over.w y).trans (MorphismProperty.Over.w (x ≫ artinSchreierAct c g)).symm)
    obtain ⟨V, b, hb, hbe⟩ := exists_comp_eq_of_agree y (x ≫ artinSchreierAct c g) ω hgy (IsLocalRing.closedPoint _)
    refine ⟨V, b, g, ?_, hbe⟩
    rwa [show ω (IsLocalRing.closedPoint _) = u from (Scheme.Hom.comp_apply _ _ _).trans (Scheme.fromSpecResidueField_apply u _)] at hb
  eq_one {U} u x g h := by
    let ω : Spec (.of (AlgebraicClosure (U.left.residueField u))) ⟶ U.left := ExposeV.geometricPointAt U.left u
    have h₁ : g.toAdd.down = 0 := by
      refine eq_zero_of_comp_shift (ω ≫ x.left ≫ artinSchreierFst c) ?_
      have h₂ : x.left ≫ (artinSchreierAct c g).left = x.left := congrArg (·.left) h
      rw [Category.assoc, Category.assoc, ← artinSchreierAct_fst, reassoc_of% h₂]
    exact Multiplicative.toAdd.injective (ULift.ext _ _ h₁)
  surjective := by
    have := surjective_artinSchreierProj A p a
    exact inferInstanceAs (Surjective (pullback.snd (artinSchreierProj A p a) c))

/-- The covering has a section over `W ⟶ T` if and only if the equation has a solution in the functions on `W`. -/
theorem exists_artinSchreierEtale_section_iff {W : Scheme.{u}} (m : W ⟶ T) :
    (∃ σ : W ⟶ (artinSchreierEtale p a c).left, σ ≫ (artinSchreierEtale p a c).hom = m) ↔ ∃ r : Γ(W, ⊤), r ^ p - r + functionMap (m ≫ c) a = 0 := by
  rw [← exists_root_iff]
  constructor
  · rintro ⟨σ, hσ⟩
    exact ⟨σ ≫ artinSchreierFst c, by rw [Category.assoc, artinSchreierFst_comp, reassoc_of% hσ]⟩
  · rintro ⟨σ, hσ⟩
    exact ⟨pullback.lift σ m hσ, pullback.lift_snd _ _ _⟩

end Torsor

end SGA.SGA1.ExposeXIII
