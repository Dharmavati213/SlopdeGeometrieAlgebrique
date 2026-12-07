/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.AlgebraicGeometry.Group.Affine
import Mathlib.AlgebraicGeometry.Limits
import Mathlib.AlgebraicGeometry.Morphisms.AffineAnd
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import SGA.Foundations.GroupScheme.Basic

/-!
# Diagonalizable group schemes

Let `M` be a commutative group. The diagonalizable group scheme `D_S(M)` over a scheme `S` is the
base change to `S` of the affine group scheme `Spec ℤ[M]` (SGA 3 I 4.4). `ℤ` is lifted to the
universe `u` of `S`, and `M : Type u` is written multiplicatively.

* `Scheme.Hom.toRingHom`: the ring homomorphism `A → Γ(T, 𝒪_T)` of a morphism `T ⟶ Spec A`.
* `toRingHom_mul_apply_of_isGroupLike`: a group-like element of a Hopf algebra `A` defines a
  character of the group scheme `Spec A`.
* `specMonoidAlgebraPoints`: for any ring `R`, the group of `T`-points of `Spec R[M]` is the group
  of homomorphisms `M → Γ(T, 𝒪_T)ˣ`.
* `diagonalizableGroup S M`: the group scheme `D_S(M)`. It is commutative, affine, flat and
  surjective over `S`.
* `diagonalizableGroupPoints`, `yonedaGrpObjDiagonalizableGroupIso`: its points are the characters
  of `M` (`characterFunctor`).
* `diagonalizableGroupFunctor`: the contravariant functor `M ↦ D_S(M)`.
* `baseChangeDiagonalizableGroupIso`: `D_S(M)` commutes with base change.
* `diagonalizableGroupSpecIso`: over `Spec R`, `D(M)` is the group scheme of the Hopf algebra
  `R[M]`.

The comparisons with `𝔾_m` and `μ_n` are in `SGA.Foundations.GroupScheme.DiagonalizableExamples`.

## References

* SGA 3, Exposé I, 4.4, and Exposé VIII, 1–2.
-/

universe u

open CategoryTheory Limits Opposite MonoidalCategory CartesianMonoidalCategory MonObj
open scoped TensorProduct

namespace AlgebraicGeometry

section SpecPoints

/-- The ring homomorphism `A → Γ(T, 𝒪_T)` given by a morphism `T ⟶ Spec A`. -/
noncomputable def Scheme.Hom.toRingHom {T : Scheme.{u}} {A : CommRingCat.{u}} (f : T ⟶ Spec A) :
    A →+* Γ(T, ⊤) :=
  ((Scheme.ΓSpecIso A).inv ≫ f.appTop).hom

variable {T T' : Scheme.{u}} {A B : CommRingCat.{u}}

lemma Scheme.Hom.toRingHom_comp (g : T' ⟶ T) (f : T ⟶ Spec A) :
    (g ≫ f).toRingHom = g.appTop.hom.comp f.toRingHom := by
  rw [Scheme.Hom.toRingHom, Scheme.Hom.toRingHom, Scheme.Hom.comp_appTop, ← Category.assoc,
    CommRingCat.hom_comp]

lemma Scheme.Hom.toRingHom_comp_specMap (f : T ⟶ Spec A) (φ : B ⟶ A) :
    (f ≫ Spec.map φ).toRingHom = f.toRingHom.comp φ.hom := by
  simp only [Scheme.Hom.toRingHom, Scheme.Hom.comp_appTop, ← Scheme.ΓSpecIso_inv_naturality_assoc,
    CommRingCat.hom_comp]

lemma Scheme.Hom.toRingHom_toSpecΓ_comp (φ : A ⟶ Γ(T, ⊤)) :
    (T.toSpecΓ ≫ Spec.map φ).toRingHom = φ.hom := by
  simp [Scheme.Hom.toRingHom]

lemma Scheme.Hom.toSpecΓ_comp_toRingHom (f : T ⟶ Spec A) :
    T.toSpecΓ ≫ Spec.map (CommRingCat.ofHom f.toRingHom) = f := by
  simp only [Scheme.Hom.toRingHom, CommRingCat.ofHom_hom, Spec.map_comp,
    ← Scheme.toSpecΓ_naturality_assoc, toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]

lemma Scheme.Hom.toRingHom_injective :
    Function.Injective (Scheme.Hom.toRingHom : (T ⟶ Spec A) → (A →+* Γ(T, ⊤))) := fun f g h ↦ by
  rw [← f.toSpecΓ_comp_toRingHom, ← g.toSpecΓ_comp_toRingHom, h]

variable {R A : Type u} [CommRing R] [CommRing A] [HopfAlgebra R A]

/-- If `χ ∈ A` is group-like, then `φ ↦ φ^*(χ)` is multiplicative on the points of the group
scheme `Spec A`. -/
lemma toRingHom_mul_apply_of_isGroupLike {χ : A} (hχ : Coalgebra.comul (R := R) χ = χ ⊗ₜ[R] χ)
    {T : Over (Spec (.of R))} (φ ψ : T ⟶ (Spec (.of A)).asOver (Spec (.of R))) :
    (φ * ψ).left.toRingHom χ = φ.left.toRingHom χ * ψ.left.toRingHom χ := by
  let l : T.left ⟶ pullback (Spec.map (CommRingCat.ofHom (algebraMap R A)))
    (Spec.map (CommRingCat.ofHom (algebraMap R A))) := (lift φ ψ).left
  have h₁ : (l ≫ (pullbackSpecIso R A A).hom) ≫ Spec.map (CommRingCat.ofHom
      Algebra.TensorProduct.includeLeftRingHom) = φ.left := by
    rw [Category.assoc, pullbackSpecIso_hom_fst]
    exact congr($(lift_fst φ ψ).left)
  have h₂ : (l ≫ (pullbackSpecIso R A A).hom) ≫ Spec.map (CommRingCat.ofHom
      (RingHomClass.toRingHom Algebra.TensorProduct.includeRight)) = ψ.left := by
    rw [Category.assoc, pullbackSpecIso_hom_snd]
    exact congr($(lift_snd φ ψ).left)
  have h : (φ * ψ).left = (l ≫ (pullbackSpecIso R A A).hom) ≫
      Spec.map (CommRingCat.ofHom (Bialgebra.comulAlgHom R A).toRingHom) :=
    (Category.assoc _ _ _).symm
  rw [h, ← h₁, ← h₂, Scheme.Hom.toRingHom_comp_specMap, Scheme.Hom.toRingHom_comp_specMap,
    Scheme.Hom.toRingHom_comp_specMap]
  simp only [CommRingCat.hom_ofHom, RingHom.comp_apply, ← map_mul]
  congr 1
  simpa using hχ

end SpecPoints

section MonoidAlgebraPoints

variable (R M : Type u) [CommRing R] [CommGroup M]

/-- The group scheme `Spec R[M]` over `Spec R`. -/
noncomputable abbrev specMonoidAlgebra : Over (Spec (.of R)) :=
  (Spec (.of (MonoidAlgebra R M))).asOver (Spec (.of R))

variable {R M} {T : Over (Spec (.of R))}

lemma toRingHom_left_comp_singleOneRingHom (φ : T ⟶ specMonoidAlgebra R M) :
    φ.left.toRingHom.comp MonoidAlgebra.singleOneRingHom = T.hom.toRingHom :=
  (Scheme.Hom.toRingHom_comp_specMap (A := .of (MonoidAlgebra R M)) φ.left
    (CommRingCat.ofHom (algebraMap R (MonoidAlgebra R M)))).symm.trans
    (congrArg Scheme.Hom.toRingHom (Over.w φ))

/-- The ring homomorphism `R[M] → Γ(T, 𝒪_T)` defined by a character `M → Γ(T, 𝒪_T)ˣ`. -/
noncomputable def ringHomOfCharacter (T : Over (Spec (.of R))) (χ : M →* Γ(T.left, ⊤)ˣ) :
    MonoidAlgebra R M →+* Γ(T.left, ⊤) :=
  MonoidAlgebra.liftNCRingHom T.hom.toRingHom ((Units.coeHom _).comp χ) fun _ _ ↦ .all _ _

@[simp]
lemma ringHomOfCharacter_single (χ : M →* Γ(T.left, ⊤)ˣ) (m : M) (r : R) :
    ringHomOfCharacter T χ (MonoidAlgebra.single m r) = T.hom.toRingHom r * χ m := by
  simp [ringHomOfCharacter, MonoidAlgebra.liftNCRingHom]

/-- The morphism `T ⟶ Spec R[M]` defined by a character `M → Γ(T, 𝒪_T)ˣ`. -/
noncomputable def specHomOfCharacter (T : Over (Spec (.of R))) (χ : M →* Γ(T.left, ⊤)ˣ) :
    T.left ⟶ Spec (.of (MonoidAlgebra R M)) :=
  T.left.toSpecΓ ≫ Spec.map (CommRingCat.ofHom (ringHomOfCharacter T χ))

lemma toRingHom_specHomOfCharacter (χ : M →* Γ(T.left, ⊤)ˣ) :
    (specHomOfCharacter T χ).toRingHom = ringHomOfCharacter T χ :=
  Scheme.Hom.toRingHom_toSpecΓ_comp _

lemma specHomOfCharacter_comp (χ : M →* Γ(T.left, ⊤)ˣ) :
    specHomOfCharacter T χ ≫ Spec.map (CommRingCat.ofHom (algebraMap R (MonoidAlgebra R M))) =
      T.hom := by
  apply Scheme.Hom.toRingHom_injective
  rw [Scheme.Hom.toRingHom_comp_specMap, toRingHom_specHomOfCharacter]
  ext r
  simp

/-- The `T`-points of the group scheme `Spec R[M]` are the characters `M → Γ(T, 𝒪_T)ˣ`: a point
`φ` corresponds to `m ↦ φ^*(m)`. -/
noncomputable def specMonoidAlgebraPoints (T : Over (Spec (.of R))) :
    (T ⟶ specMonoidAlgebra R M) ≃* (M →* Γ(T.left, ⊤)ˣ) where
  toFun φ := MonoidHom.toHomUnits
    ((φ.left.toRingHom : MonoidAlgebra R M →* Γ(T.left, ⊤)).comp (MonoidAlgebra.of R M))
  invFun χ := Over.homMk (V := specMonoidAlgebra R M) (specHomOfCharacter T χ)
    (specHomOfCharacter_comp χ)
  left_inv φ := by
    ext1
    refine Scheme.Hom.toRingHom_injective ((toRingHom_specHomOfCharacter _).trans ?_)
    apply MonoidAlgebra.ringHom_ext
    · intro r
      have := congr($(toRingHom_left_comp_singleOneRingHom φ) r)
      simp only [RingHom.comp_apply, MonoidAlgebra.singleOneRingHom_apply] at this
      simp [← this]
    · intro m
      simp
  right_inv χ := by
    ext m
    have := congr($(toRingHom_specHomOfCharacter χ) (MonoidAlgebra.single m 1))
    rw [ringHomOfCharacter_single, map_one, _root_.one_mul] at this
    exact this
  map_mul' φ ψ := by
    ext m
    exact toRingHom_mul_apply_of_isGroupLike (R := R) (by simp) φ ψ

@[simp]
lemma specMonoidAlgebraPoints_apply (φ : T ⟶ specMonoidAlgebra R M) (m : M) :
    (specMonoidAlgebraPoints T φ m : Γ(T.left, ⊤)) =
      φ.left.toRingHom (MonoidAlgebra.single m 1) := rfl

lemma specMonoidAlgebraPoints_comp {T T' : Over (Spec (.of R))} (g : T' ⟶ T)
    (φ : T ⟶ specMonoidAlgebra R M) :
    specMonoidAlgebraPoints T' (g ≫ φ) =
      (Units.map (g.left.appTop.hom : Γ(T.left, ⊤) →* Γ(T'.left, ⊤))).comp
        (specMonoidAlgebraPoints T φ) := by
  ext m
  exact congr($(Scheme.Hom.toRingHom_comp (A := .of (MonoidAlgebra R M)) g.left φ.left)
    (MonoidAlgebra.single m 1))

end MonoidAlgebraPoints

section Diagonalizable

/-- The structure morphism of a scheme over `Spec ℤ` (with `ℤ` lifted to the universe `u`). -/
noncomputable abbrev toSpecULiftInt (S : Scheme.{u}) : S ⟶ Spec (.of (ULift.{u} ℤ)) :=
  specULiftZIsTerminal.from S

variable (S : Scheme.{u}) (M N : Type u) [CommGroup M] [CommGroup N]

/-- The diagonalizable group scheme `D_S(M)` over a scheme `S` defined by a commutative group
`M`: the base change to `S` of `Spec ℤ[M]` (SGA 3 I 4.4.2). -/
noncomputable def diagonalizableGroup : Over S :=
  (Over.pullback (toSpecULiftInt S)).obj (specMonoidAlgebra (ULift.{u} ℤ) M)

noncomputable instance : GrpObj (diagonalizableGroup S M) :=
  GroupScheme.grpObjPullbackObj (toSpecULiftInt S) (specMonoidAlgebra (ULift.{u} ℤ) M)

open scoped Obj in
instance : IsCommMonObj (diagonalizableGroup S M) :=
  inferInstanceAs (IsCommMonObj
    ((Over.pullback (toSpecULiftInt S)).obj (specMonoidAlgebra (ULift.{u} ℤ) M)))

instance : IsAffineHom (diagonalizableGroup S M).hom :=
  have : IsAffineHom (Spec.map (CommRingCat.ofHom (algebraMap (ULift.{u} ℤ)
      (MonoidAlgebra (ULift.{u} ℤ) M)))) := inferInstance
  isAffineHom_isStableUnderBaseChange.of_isPullback (IsPullback.of_hasPullback
    (Spec.map (CommRingCat.ofHom (algebraMap (ULift.{u} ℤ) (MonoidAlgebra (ULift.{u} ℤ) M))))
    (toSpecULiftInt S)) this

variable {S M N}

/-- The `T`-points of `D_S(M)` are the characters `M → Γ(T, 𝒪_T)ˣ` (SGA 3 I 4.4.1). -/
noncomputable def diagonalizableGroupPoints (T : Over S) :
    (T ⟶ diagonalizableGroup S M) ≃* (M →* Γ(T.left, ⊤)ˣ) :=
  (GroupScheme.pointsMulEquiv (toSpecULiftInt S) (specMonoidAlgebra (ULift.{u} ℤ) M)
    T).trans (specMonoidAlgebraPoints ((Over.map (toSpecULiftInt S)).obj T))

lemma diagonalizableGroupPoints_comp {T T' : Over S} (g : T' ⟶ T)
    (φ : T ⟶ diagonalizableGroup S M) :
    diagonalizableGroupPoints T' (g ≫ φ) =
      (Units.map (g.left.appTop.hom : Γ(T.left, ⊤) →* Γ(T'.left, ⊤))).comp
        (diagonalizableGroupPoints T φ)   :=
  (congrArg _ (GroupScheme.pointsMulEquiv_comp (toSpecULiftInt S)
    (specMonoidAlgebra (ULift.{u} ℤ) M) g φ)).trans (specMonoidAlgebraPoints_comp _ _)

variable (S M) in
/-- The functor of characters `T ↦ Hom(M, Γ(T, 𝒪_T)ˣ)` on `S`-schemes, with values in groups
(SGA 3 I 4.4.1). -/
@[simps obj]
noncomputable def characterFunctor : (Over S)ᵒᵖ ⥤ GrpCat.{u} where
  obj T := GrpCat.of (M →* Γ(T.unop.left, ⊤)ˣ)
  map g := GrpCat.ofHom (MonoidHom.compHom
    (Units.map (g.unop.left.appTop.hom : _ →* _)))
  map_id T := by
    ext χ m
    simp
  map_comp f g := by
    ext χ m
    change (f.unop.left.app _ ≫ g.unop.left.app _).hom _ = _
    rfl

/-- `D_S(M)` represents the functor of characters of `M`. -/
noncomputable def yonedaGrpObjDiagonalizableGroupIso :
    yonedaGrpObj (diagonalizableGroup S M) ≅ characterFunctor S M :=
  NatIso.ofComponents (fun T ↦ (diagonalizableGroupPoints T.unop).toGrpIso) fun g ↦ by
    ext φ
    exact diagonalizableGroupPoints_comp g.unop φ

/-- The morphism of character functors defined by a homomorphism `M → N`. -/
noncomputable def characterFunctorMap (f : M →* N) :
    characterFunctor S N ⟶ characterFunctor S M where
  app T := GrpCat.ofHom (MonoidHom.compHom' f)

lemma characterFunctorMap_app_apply (f : M →* N) (T : (Over S)ᵒᵖ)
    (χ : N →* Γ(T.unop.left, ⊤)ˣ) :
    ((characterFunctorMap f).app T).hom χ = χ.comp f := rfl

variable (S M) in
/-- The functor of points of the bundled group scheme `D_S(M)`. -/
noncomputable abbrev yonedaGrpDiagonalizableGroupIso :
    yonedaGrp.obj (Grp.mk (diagonalizableGroup S M)) ≅ characterFunctor S M :=
  yonedaGrpObjDiagonalizableGroupIso

variable (S) in
/-- The contravariant functor `M ↦ D_S(M)` from commutative groups to group schemes over `S`
(SGA 3 I 4.4.3). -/
noncomputable def diagonalizableGroupFunctor : (CommGrpCat.{u})ᵒᵖ ⥤ Grp (Over S) where
  obj M := Grp.mk (diagonalizableGroup S M.unop)
  map {M N} f := yonedaGrpFullyFaithful.preimage
    ((yonedaGrpDiagonalizableGroupIso S M.unop).hom ≫ characterFunctorMap f.unop.hom ≫
      (yonedaGrpDiagonalizableGroupIso S N.unop).inv)
  map_id M := by
    apply yonedaGrp.map_injective
    rw [yonedaGrpFullyFaithful.map_preimage, CategoryTheory.Functor.map_id, ← Category.assoc,
      Iso.comp_inv_eq, Category.id_comp]
    rfl
  map_comp {L M N} f g := by
    apply yonedaGrp.map_injective
    rw [yonedaGrpFullyFaithful.map_preimage, Functor.map_comp,
      yonedaGrpFullyFaithful.map_preimage, yonedaGrpFullyFaithful.map_preimage]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rfl

/-- The homomorphism `D_S(N) ⟶ D_S(M)` defined by `f : M → N` is `χ ↦ χ ∘ f` on points. -/
lemma diagonalizableGroupPoints_comp_map (f : M →* N) {T : Over S}
    (φ : T ⟶ diagonalizableGroup S N) :
    diagonalizableGroupPoints T
      (φ ≫ ((diagonalizableGroupFunctor S).map (CommGrpCat.ofHom f).op).hom.hom) =
      (diagonalizableGroupPoints T φ).comp f := by
  have h := yonedaGrpFullyFaithful.map_preimage
    ((yonedaGrpDiagonalizableGroupIso S N).hom ≫ characterFunctorMap f ≫
      (yonedaGrpDiagonalizableGroupIso S M).inv)
  have h' : yonedaGrp.map ((diagonalizableGroupFunctor S).map (CommGrpCat.ofHom f).op) ≫
      (yonedaGrpDiagonalizableGroupIso S M).hom =
        (yonedaGrpDiagonalizableGroupIso S N).hom ≫ characterFunctorMap f :=
    (congrArg (· ≫ (yonedaGrpDiagonalizableGroupIso S M).hom) h).trans (by
      rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id])
  exact congr(($(h').app (op T)).hom φ)

/-- `D_S(M)` commutes with base change: `D_S(M) ×_S S' ≅ D_{S'}(M)` as group schemes. -/
noncomputable def baseChangeDiagonalizableGroupIso {S' : Scheme.{u}} (f : S' ⟶ S) :
    (GroupScheme.baseChange f).obj (Grp.mk (diagonalizableGroup S M)) ≅
      Grp.mk (diagonalizableGroup S' M) :=
  yonedaGrpFullyFaithful.preimageIso
    (GroupScheme.yonedaGrpObjPullbackIso f (diagonalizableGroup S M) ≪≫
      Functor.isoWhiskerLeft (Over.map f).op yonedaGrpObjDiagonalizableGroupIso ≪≫
      (yonedaGrpObjDiagonalizableGroupIso (S := S') (M := M)).symm)

/-- The functor of points of `Spec R[M]` is the functor of characters. -/
noncomputable def yonedaGrpObjSpecMonoidAlgebraIso (R : Type u) [CommRing R] :
    yonedaGrpObj (specMonoidAlgebra R M) ≅ characterFunctor (Spec (.of R)) M :=
  NatIso.ofComponents (fun T ↦ (specMonoidAlgebraPoints T.unop).toGrpIso) fun g ↦ by
    ext φ
    exact specMonoidAlgebraPoints_comp g.unop φ

/-- Over an affine base, `D_{Spec R}(M)` is the group scheme of the Hopf algebra `R[M]`
(SGA 3 I 4.4.2). -/
noncomputable def diagonalizableGroupSpecIso (R : Type u) [CommRing R] :
    Grp.mk (diagonalizableGroup (Spec (.of R)) M) ≅ Grp.mk (specMonoidAlgebra R M) :=
  yonedaGrpFullyFaithful.preimageIso
    (yonedaGrpObjDiagonalizableGroupIso ≪≫ (yonedaGrpObjSpecMonoidAlgebraIso R).symm)

instance : Flat (diagonalizableGroup S M).hom :=
  have : Flat (Spec.map (CommRingCat.ofHom (algebraMap (ULift.{u} ℤ)
      (MonoidAlgebra (ULift.{u} ℤ) M)))) :=
    Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr inferInstance)
  inferInstanceAs (Flat (pullback.snd
    (Spec.map (CommRingCat.ofHom (algebraMap (ULift.{u} ℤ) (MonoidAlgebra (ULift.{u} ℤ) M)))) _))

/-- The structure morphism of `D_S(M)` has the unit section, so it is surjective. -/
instance : Surjective (diagonalizableGroup S M).hom :=
  have : Surjective ((η[diagonalizableGroup S M]).left ≫ (diagonalizableGroup S M).hom) := by
    rw [Over.w]
    exact inferInstanceAs (Surjective (𝟙 S))
  Surjective.of_comp (η[diagonalizableGroup S M]).left _

end Diagonalizable

end AlgebraicGeometry
