/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeIX.Rigidity
import SGA.SGA3.ExposeVIII.ClosedSubgroups
import SGA.Foundations.GroupScheme.Quotient

/-!
# SGA 3, Exposé XVII, 1.1, 2.2 and 2.4: unipotent groups

* `AdditiveCharacter G`: the homomorphisms from a group scheme `G` to the additive group `𝔾_a`, as families of additive functions on the points of `G`.
* `HasUnipotentSeries G`: 1.1. `G` has a composition series whose quotients are subgroups of `𝔾_a`: either `G` is trivial, or there is a homomorphism
  from `G` to `𝔾_a` whose kernel has such a series. (The quotient by the kernel is then a subgroup of `𝔾_a`.) This is for any base.
* `HasUnipotentSeries.baseChange`, `HasUnipotentSeries.subgroup`: 2.2 (i) and (ii), for such series.
* `AdditiveCharacter.app_eq_zero`: a homomorphism from a group of multiplicative type to `𝔾_a` is trivial, over any base (XII 4.4.1).
* `hom_eq_one_of_hasUnipotentSeries`: 2.4 (i). A homomorphism from a group of multiplicative type to a group with a unipotent series is trivial.

* `IsUnipotent`, `hom_eq_one_of_isUnipotent`: 1.3, and 2.4 (i) over a field.

2.2 (iv), extensions: `UnipotentExtensions`; 2.4 (ii): `UnipotentToMultiplicative`. Missing: 1.2,
2.1, 2.2 (iii) (quotients).
-/

set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory TensorProduct
open MonObj SGA.SGA3.ExposeVIII SGA.SGA3.ExposeIX GroupScheme

namespace SGA.SGA3.ExposeXVII

variable {S : Scheme.{u}}

/-- The homomorphisms from `G` to the additive group `𝔾_a`: an additive map from `G(T)` to `Γ(T, 𝒪_T)` for every scheme `T` over `S`, compatible with
restriction. -/
structure AdditiveCharacter (G : Grp (Over S)) where
  /-- The value at a point. -/
  app ⦃T : Over S⦄ (x : T ⟶ G.X) : Γ(T.left, ⊤)
  app_mul ⦃T : Over S⦄ (x y : T ⟶ G.X) : app (x * y) = app x + app y
  app_comp ⦃T T' : Over S⦄ (h : T' ⟶ T) (x : T ⟶ G.X) : app (h ≫ x) = h.left.appTop.hom (app x)

namespace AdditiveCharacter

variable {G H : Grp (Over S)} (α : AdditiveCharacter G)

lemma app_one (T : Over S) : α.app (1 : T ⟶ G.X) = 0 := by
  have h := α.app_mul (1 : T ⟶ G.X) 1
  rw [_root_.mul_one] at h
  exact left_eq_add.mp h

lemma app_inv {T : Over S} (x : T ⟶ G.X) : α.app x⁻¹ = -α.app x := by
  have h := α.app_mul x⁻¹ x
  rw [inv_mul_cancel, app_one] at h
  exact eq_neg_of_add_eq_zero_left h.symm

/-- The composite with a homomorphism. -/
noncomputable def comp (u : H ⟶ G) : AdditiveCharacter H where
  app _ x := α.app (x ≫ u.hom.hom)
  app_mul _ x y := by rw [MonObj.mul_comp, α.app_mul]
  app_comp _ _ h x := by rw [Category.assoc, α.app_comp]

/-- The base change. -/
noncomputable def baseChange {S' : Scheme.{u}} (f : S' ⟶ S) : AdditiveCharacter ((GroupScheme.baseChange f).obj G) where
  app T x := α.app (GroupScheme.pointsMulEquiv f G.X T x)
  app_mul T x y := (congrArg (fun z ↦ α.app z) (map_mul (GroupScheme.pointsMulEquiv f G.X T) x y)).trans (α.app_mul _ _)
  app_comp _ _ h x := (congrArg (fun z ↦ α.app z) (GroupScheme.pointsMulEquiv_comp f G.X h x)).trans (α.app_comp _ _)

/-- The kernel, as a subgroup functor. -/
noncomputable def ker : SubgroupFunctor (yonedaGrpObj G.X) where
  obj T :=
    { carrier := {x : T.unop ⟶ G.X | α.app x = 0}
      mul_mem' := fun {x y} hx hy ↦ (α.app_mul (T := T.unop) x y).trans (by
        rw [show α.app (T := T.unop) x = 0 from hx, show α.app (T := T.unop) y = 0 from hy, add_zero])
      one_mem' := α.app_one T.unop
      inv_mem' := fun {x} hx ↦ (α.app_inv (T := T.unop) x).trans (by rw [show α.app (T := T.unop) x = 0 from hx, neg_zero]) }
  map_mem f x hx := (α.app_comp f.unop x).trans ((congrArg _ hx).trans (map_zero _))

end AdditiveCharacter

/-- XVII 1.1: `G` has a composition series whose successive quotients are subgroups of `𝔾_a`. Either `G` is trivial, or there is a homomorphism from `G`
to `𝔾_a` whose kernel is a closed subgroup scheme with such a series. (SGA defines a unipotent group over an algebraically closed field in this way,
with quotient groups. The quotient by a kernel is a subgroup of `𝔾_a`. In 1.3 a group over a field is unipotent if it is so over an algebraically closed
extension.) -/
inductive HasUnipotentSeries : Grp (Over S) → Prop
  | trivial (G : Grp (Over S)) (h : ∀ T : Over S, Subsingleton (T ⟶ G.X)) : HasUnipotentSeries G
  | step (G N : Grp (Over S)) (α : AdditiveCharacter G) (n : N ⟶ G) (hn : IsClosedImmersion n.hom.hom.left)
      (h : ∀ ⦃T : Over S⦄ (x : T ⟶ G.X), α.app x = 0 ↔ ∃ y : T ⟶ N.X, y ≫ n.hom.hom = x) (hN : HasUnipotentSeries N) : HasUnipotentSeries G

/-- XVII 1.3: a group over a field is unipotent, if it has a unipotent series over an algebraically closed extension. -/
def IsUnipotent {k : Type u} [Field k] (G : Grp (Over (Spec (.of k)))) : Prop :=
  ∃ (K : Type u) (_ : Field K) (_ : IsAlgClosed K) (_ : Algebra k K),
    HasUnipotentSeries ((GroupScheme.baseChange (specBase k K)).obj G)

/-- XVII 2.2 (i): series are stable under base change. -/
theorem HasUnipotentSeries.baseChange {G : Grp (Over S)} (hG : HasUnipotentSeries G) {S' : Scheme.{u}} (f : S' ⟶ S) :
    HasUnipotentSeries ((GroupScheme.baseChange f).obj G) := by
  induction hG with
  | trivial G h => exact .trivial _ fun T ↦ (GroupScheme.pointsMulEquiv f G.X T).toEquiv.subsingleton_congr.mpr (h _)
  | step G N α n hn h _ ih =>
    refine .step _ ((GroupScheme.baseChange f).obj N) (α.baseChange f) ((GroupScheme.baseChange f).map n) ?_ (fun T x ↦ ?_) ih
    · exact MorphismProperty.of_isPullback (P := @IsClosedImmersion)
        (isPullback_pullback_map_left f n.hom.hom) hn
    · refine (h (GroupScheme.pointsMulEquiv f G.X T x)).trans ⟨?_, ?_⟩
      · rintro ⟨y, hy⟩
        refine ⟨(GroupScheme.pointsMulEquiv f N.X T).symm y, (GroupScheme.pointsMulEquiv f G.X T).injective ?_⟩
        refine (GroupScheme.pointsMulEquiv_comp_map f n _).trans ?_
        rw [MulEquiv.apply_symm_apply, hy]
      · rintro ⟨y, rfl⟩
        exact ⟨_, (GroupScheme.pointsMulEquiv_comp_map f n y).symm⟩

/-- XVII 2.2 (ii): closed subgroups of a group with a unipotent series have a unipotent series. -/
theorem HasUnipotentSeries.subgroup {G : Grp (Over S)} (hG : HasUnipotentSeries G) (H : Grp (Over S)) (i : H ⟶ G)
    (hi : IsClosedImmersion i.hom.hom.left) : HasUnipotentSeries H := by
  induction hG generalizing H with
  | trivial G h =>
    have hm : Mono i.hom.hom := (Over.forget S).mono_of_mono_map (inferInstanceAs (Mono i.hom.hom.left))
    exact .trivial _ fun T ↦ ⟨fun x y ↦ (cancel_mono i.hom.hom).mp ((h T).elim _ _)⟩
  | step G N α n hn h _ ih =>
    -- the intersection of `H` and `N`
    have hcl : IsClosedImmersion (pullback.fst i.hom.hom n.hom.hom).left :=
      MorphismProperty.of_isPullback (P := @IsClosedImmersion) ((IsPullback.of_hasPullback i.hom.hom n.hom.hom).map (Over.forget S)).flip hn
    have hcl' : IsClosedImmersion (pullback.snd i.hom.hom n.hom.hom).left :=
      MorphismProperty.of_isPullback (P := @IsClosedImmersion) ((IsPullback.of_hasPullback i.hom.hom n.hom.hom).map (Over.forget S)) hi
    have hker ⦃T : Over S⦄ (x : T ⟶ H.X) : (α.comp i).app x = 0 ↔ ∃ l : T ⟶ pullback i.hom.hom n.hom.hom, l ≫ pullback.fst i.hom.hom n.hom.hom = x := by
      refine (h (x ≫ i.hom.hom)).trans ⟨?_, ?_⟩
      · rintro ⟨y, hy⟩
        exact ⟨pullback.lift x y hy.symm, pullback.lift_fst _ _ _⟩
      · rintro ⟨l, rfl⟩
        exact ⟨l ≫ pullback.snd _ _, by rw [Category.assoc, Category.assoc, pullback.condition]⟩
    obtain ⟨grp, hmon, -⟩ := exists_closedSubgroup_of_mem_iff (α.comp i).ker (pullback.fst i.hom.hom n.hom.hom) hker
    let N' : Grp (Over S) := Grp.mk (pullback i.hom.hom n.hom.hom)
    have hm : Mono n.hom.hom := (Over.forget S).mono_of_mono_map (inferInstanceAs (Mono n.hom.hom.left))
    -- the projection to `N` is a homomorphism
    have hmul : IsMonHom (pullback.snd i.hom.hom n.hom.hom) := by
      have e (T : Over S) (a b : T ⟶ pullback i.hom.hom n.hom.hom) :
          (a * b) ≫ pullback.snd i.hom.hom n.hom.hom = (a ≫ pullback.snd i.hom.hom n.hom.hom) * (b ≫ pullback.snd i.hom.hom n.hom.hom) := by
        have c (x : T ⟶ pullback i.hom.hom n.hom.hom) : (x ≫ pullback.snd i.hom.hom n.hom.hom) ≫ n.hom.hom =
            (x ≫ pullback.fst i.hom.hom n.hom.hom) ≫ i.hom.hom := by
          rw [Category.assoc, Category.assoc, pullback.condition]
        have h1 : (a * b) ≫ pullback.fst i.hom.hom n.hom.hom = (a ≫ pullback.fst i.hom.hom n.hom.hom) * (b ≫ pullback.fst i.hom.hom n.hom.hom) :=
          MonObj.mul_comp a b (pullback.fst i.hom.hom n.hom.hom)
        refine (cancel_mono n.hom.hom).mp ((c (a * b)).trans ?_)
        rw [h1, MonObj.mul_comp, MonObj.mul_comp, c, c]
      refine ⟨?_, ?_⟩
      · have h1 := e (𝟙_ (Over S)) 1 1
        rw [_root_.mul_one] at h1
        have h2 := left_eq_mul.mp h1
        rw [MonObj.one_eq_one, MonObj.one_eq_one]
        exact h2
      · have h1 := e _ (fst (pullback i.hom.hom n.hom.hom) (pullback i.hom.hom n.hom.hom)) (snd _ _)
        rw [MonObj.mul_eq_mul, MonObj.mul_eq_mul, MonObj.comp_mul, tensorHom_fst, tensorHom_snd]
        exact h1
    exact .step H N' (α.comp i) (Grp.ofHom (pullback.fst i.hom.hom n.hom.hom)) hcl hker
      (ih N' (Grp.ofHom (pullback.snd i.hom.hom n.hom.hom)) hcl')

section Multiplicative

variable {R A : Type u} [CommRing R] [CommRing A] [HopfAlgebra R A]

/-- A primitive element of a Hopf algebra with an invariant integral is zero. -/
lemma eq_zero_of_primitive {I : A →ₗ[R] R} (hI : IsInvariantIntegral I) {a : A}
    (ha : Coalgebra.comul (R := R) a = a ⊗ₜ[R] 1 + 1 ⊗ₜ[R] a) : a = 0 := by
  have h := hI.right a
  rw [ha, map_add, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, hI.apply_one, add_eq_left] at h
  have h1 := congrArg (TensorProduct.lid R A) h
  rwa [TensorProduct.lid_tmul, one_smul, map_zero] at h1

/-- The value of an additive character at the point of `Spec A` defined by a homomorphism of algebras. -/
noncomputable def algValue (α : AdditiveCharacter (specGrp R A)) {B : Type u} [CommRing B] [Algebra R B] (φ : A →ₐ[R] B) : B :=
  (Scheme.ΓSpecIso (.of B)).hom.hom (α.app (ptHom (G := (specGrp R A).X) (specPt φ)))

lemma algValue_comp (α : AdditiveCharacter (specGrp R A)) {B C : Type u} [CommRing B] [Algebra R B] [CommRing C] [Algebra R C]
    (φ : A →ₐ[R] B) (ψ : B →ₐ[R] C) : algValue α (ψ.comp φ) = ψ (algValue α φ) := by
  have h1 : (ptHom (specPt (ψ.comp φ)) : (Spec (.of C)).asOver (Spec (.of R)) ⟶ (specGrp R A).X) = specAlgHom ψ ≫ ptHom (specPt φ) := by
    refine Over.OverMorphism.ext ?_
    change Spec.map _ = Spec.map _ ≫ Spec.map _
    rw [← Spec.map_comp]
    rfl
  rw [algValue, h1, α.app_comp]
  exact congr(($(Scheme.ΓSpecIso_naturality (CommRingCat.ofHom ψ.toRingHom))).hom (α.app (ptHom (G := (specGrp R A).X) (specPt φ))))

lemma algValue_mul (α : AdditiveCharacter (specGrp R A)) : algValue α (Bialgebra.comulAlgHom R A) =
    algValue α (Algebra.TensorProduct.includeLeft : A →ₐ[R] A ⊗[R] A) + algValue α (Algebra.TensorProduct.includeRight : A →ₐ[R] A ⊗[R] A) := by
  have h := α.app_mul (ptHom (G := (specGrp R A).X) (specPt (Algebra.TensorProduct.includeLeft : A →ₐ[R] A ⊗[R] A)))
    (ptHom (specPt Algebra.TensorProduct.includeRight))
  have e : (ptHom (specPt (Bialgebra.comulAlgHom R A)) : (Spec (.of (A ⊗[R] A))).asOver (Spec (.of R)) ⟶ (specGrp R A).X) =
      ptHom (specPt Algebra.TensorProduct.includeLeft) * ptHom (specPt Algebra.TensorProduct.includeRight) := specPt_comul
  rw [algValue, e, h]
  exact map_add (Scheme.ΓSpecIso (.of (A ⊗[R] A))).hom.hom _ _

/-- Additive characters of `Spec A` are zero, if there is an invariant integral on `A`. -/
lemma app_eq_zero_of_integral {I : A →ₗ[R] R} (hI : IsInvariantIntegral I) (α : AdditiveCharacter (specGrp R A)) {T : Over (Spec (.of R))}
    (x : T ⟶ (specGrp R A).X) : α.app x = 0 := by
  let a : A := algValue α (AlgHom.id R A)
  have ha : Coalgebra.comul (R := R) a = a ⊗ₜ[R] 1 + 1 ⊗ₜ[R] a := by
    have h1 := algValue_mul α
    have h2 := algValue_comp α (AlgHom.id R A) (Bialgebra.comulAlgHom R A)
    have h3 := algValue_comp α (AlgHom.id R A) (Algebra.TensorProduct.includeLeft : A →ₐ[R] A ⊗[R] A)
    have h4 := algValue_comp α (AlgHom.id R A) (Algebra.TensorProduct.includeRight : A →ₐ[R] A ⊗[R] A)
    rw [AlgHom.comp_id] at h2 h3 h4
    rw [h2, h3, h4] at h1
    exact h1
  have ha0 : a = 0 := eq_zero_of_primitive hI ha
  have hu : α.app (𝟙 (specGrp R A).X) = 0 := by
    have h5 : (ptHom (specPt (AlgHom.id R A)) : (specGrp R A).X ⟶ (specGrp R A).X) = 𝟙 _ := Over.OverMorphism.ext (Spec.map_id _)
    have h6 : (Scheme.ΓSpecIso (.of A)).hom.hom (α.app (𝟙 (specGrp R A).X)) = 0 := by
      rw [← h5]
      exact ha0
    exact (Scheme.ΓSpecIso (.of A)).commRingCatIsoToRingEquiv.injective (h6.trans (map_zero _).symm)
  have h7 := α.app_comp x (𝟙 _)
  rw [Category.comp_id, hu, map_zero] at h7
  exact h7

/-- Additive characters of a group of multiplicative type over an affine base are zero. -/
lemma app_eq_zero_of_affine {R : Type u} [CommRing R] {M : Grp (Over (Spec (.of R)))} (hM : IsMultiplicativeType M) (α : AdditiveCharacter M)
    {T : Over (Spec (.of R))} (y : T ⟶ M.X) : α.app y = 0 := by
  have := hM.isAffineHom
  obtain ⟨A, _, _, ⟨e⟩⟩ := exists_specGrp_iso M
  obtain ⟨I, hI⟩ := exists_isInvariantIntegral (hM.of_iso e.symm)
  have h1 := app_eq_zero_of_integral hI (α.comp e.inv) (y ≫ e.hom.hom.hom)
  have he : e.hom.hom.hom ≫ e.inv.hom.hom = 𝟙 _ := congr(($(e.hom_inv_id)).hom.hom)
  change α.app ((y ≫ e.hom.hom.hom) ≫ e.inv.hom.hom) = 0 at h1
  rwa [Category.assoc, he, Category.comp_id] at h1

/-- XII 4.4.1, XVII 2.4: a homomorphism from a group of multiplicative type to the additive group is trivial, over any base. -/
theorem AdditiveCharacter.app_eq_zero {M : Grp (Over S)} (hM : IsMultiplicativeType M) (α : AdditiveCharacter M) {T : Over S} (x : T ⟶ M.X) :
    α.app x = 0 := by
  refine T.left.affineCover.ext_elem _ _ fun i ↦ ?_
  rw [map_zero]
  let V := T.left.affineCover.X i
  let c : V ⟶ T.left := T.left.affineCover.f i
  have hV : IsAffine V := inferInstanceAs (IsAffine (T.left.affineCover.X i))
  let R : CommRingCat.{u} := Γ(V, ⊤)
  let f : Spec R ⟶ S := V.isoSpec.inv ≫ c ≫ T.hom
  have hzero {T' : Over (Spec R)} (y : T' ⟶ ((GroupScheme.baseChange f).obj M).X) : (α.baseChange f).app y = 0 :=
    app_eq_zero_of_affine (R := R) (hM.baseChange f) (α.baseChange f) y
  let h : (Over.map f).obj (Over.mk (𝟙 (Spec R))) ⟶ T := Over.homMk (V.isoSpec.inv ≫ c) (by
    change (V.isoSpec.inv ≫ c) ≫ T.hom = 𝟙 _ ≫ f
    rw [Category.assoc, Category.id_comp])
  have h2 : α.app (h ≫ x) = 0 := by
    have h3 := hzero ((GroupScheme.pointsMulEquiv f M.X (Over.mk (𝟙 (Spec R)))).symm (h ≫ x))
    change α.app (GroupScheme.pointsMulEquiv f M.X _ ((GroupScheme.pointsMulEquiv f M.X _).symm (h ≫ x))) = 0 at h3
    rwa [MulEquiv.apply_symm_apply] at h3
  have h4 : (V.isoSpec.inv ≫ c).appTop.hom (α.app x) = 0 := (α.app_comp h x).symm.trans h2
  rw [Scheme.Hom.comp_appTop, CommRingCat.hom_comp, RingHom.comp_apply] at h4
  have h5 (a : Γ(V, ⊤)) : V.isoSpec.hom.appTop.hom (V.isoSpec.inv.appTop.hom a) = a := by
    have h6 : V.isoSpec.inv.appTop ≫ V.isoSpec.hom.appTop = 𝟙 _ := by
      rw [← Scheme.Hom.comp_appTop, V.isoSpec.hom_inv_id, Scheme.Hom.id_appTop]
    exact congr(($h6).hom a)
  have h7 := congrArg V.isoSpec.hom.appTop.hom h4
  rw [map_zero] at h7
  exact (h5 _).symm.trans h7

/-- XVII 2.4 (i): let `M` be a group of multiplicative type and `U` a group with a unipotent series, over any base. Every homomorphism from `M` to `U` is
trivial. (SGA: `M` is of finite type and `U` is a unipotent group over a field. With `HasUnipotentSeries.baseChange`, the functor `Hom(M, U)` is
trivial.) -/
theorem hom_eq_one_of_hasUnipotentSeries {M U : Grp (Over S)} (hM : IsMultiplicativeType M) (hU : HasUnipotentSeries U) (v : M ⟶ U) :
    v.hom.hom = 1 := by
  induction hU with
  | trivial U h => exact (h _).elim _ _
  | step U N α n hn h _ ih =>
    have hm : Mono n.hom.hom := (Over.forget S).mono_of_mono_map (inferInstanceAs (Mono n.hom.hom.left))
    obtain ⟨y, hy⟩ := (h v.hom.hom).mp (by
      have := (α.comp v).app_eq_zero hM (𝟙 M.X)
      change α.app (𝟙 M.X ≫ v.hom.hom) = 0 at this
      rwa [Category.id_comp] at this)
    have hmon : IsMonHom y := by
      refine ⟨?_, ?_⟩
      · rw [← cancel_mono n.hom.hom, Category.assoc, hy, IsMonHom.one_hom, IsMonHom.one_hom]
      · rw [← cancel_mono n.hom.hom, Category.assoc, hy, IsMonHom.mul_hom, Category.assoc, IsMonHom.mul_hom, ← Category.assoc, tensorHom_comp_tensorHom,
          hy]
    have h1 := ih (Grp.ofHom y)
    have h2 : y = 1 := h1
    rw [← hy, h2, MonObj.one_comp]

/-- XVII 2.4 (i): let `M` be a group of multiplicative type and `U` a unipotent group over a field `k`. Every homomorphism from `M` to `U` is trivial.
(SGA: `M` is of finite type, and the functor `Hom(M, U)` is trivial.) -/
theorem hom_eq_one_of_isUnipotent {k : Type u} [Field k] {M U : Grp (Over (Spec (.of k)))} (hM : IsMultiplicativeType M) (hU : IsUnipotent U)
    (v : M ⟶ U) : v.hom.hom = 1 := by
  obtain ⟨K, _, _, _, hK⟩ := hU
  let f : Spec (.of K) ⟶ Spec (.of k) := specBase k K
  let o : M ⟶ U := trivialHom M U
  have ho : o.hom.hom = 1 := by
    have := comp_trivialHom (H := M) (G := U) (𝟙 M.X)
    rwa [Category.id_comp] at this
  have h1 : (GroupScheme.baseChange f).map v = (GroupScheme.baseChange f).map o := by
    refine Grp.hom_ext _ _ ?_
    refine (hom_eq_one_of_hasUnipotentSeries (hM.baseChange f) hK ((GroupScheme.baseChange f).map v)).trans ?_
    have h2 : (Over.pullback f).map o.hom.hom = 1 := by
      rw [ho]
      exact Functor.map_one (F := Over.pullback f)
    exact h2.symm
  have h3 : AgreeOver v o (Over.mk f) := (agreeOver_iff v o f).mpr h1
  let g : Over.mk f ⟶ 𝟙_ (Over (Spec (.of k))) := toUnit _
  have hg : g.left = f := by simpa using! Over.w g
  have hf : Flat f := Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr (inferInstance : Module.Flat k K))
  have hs : Surjective f := ⟨fun y ↦ ⟨IsLocalRing.closedPoint K, Subsingleton.elim (α := PrimeSpectrum _) _ _⟩⟩
  have hq : QuasiCompact f := inferInstanceAs (QuasiCompact (Spec.map _))
  have : Flat g.left := by rw [hg]; exact hf
  have : Surjective g.left := by rw [hg]; exact hs
  have : QuasiCompact g.left := by rw [hg]; exact hq
  have h4 : AgreeOver v o (𝟙_ _) := h3.of_fpqc g
  have h5 := h4 (toUnit M.X) (𝟙 M.X)
  rw [Category.id_comp, Category.id_comp, ho] at h5
  exact h5

end Multiplicative

end SGA.SGA3.ExposeXVII
