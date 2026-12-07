/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXI.CartierDualPairing

/-!
# SGA 1, XI.6.11, last sentence: `Ext¹(A, G) ≅ Hom(D(G), B)`

Let `A` be an abelian variety over an algebraically closed field, `G` a finite commutative group scheme with Cartier dual `D(G)`, and `B` the dual abelian
variety of `A`. SGA says: `Ext¹(A, G) ≅ Hom(D(G), B)`.

The points of `B` in a scheme `T` are the classes `c` in `Pic(A × T) / Pic(T)` that are *primitive*: the pull-back of `c` by the law `A × A → A` is the sum of
its pull-backs by the two projections. This file proves the formula with this functor instead of `B` (`extEquivPrimitivePicHom`). That the functor is
represented by an abelian variety `B` is not proved here.

Steps:

1. The map `H¹(S, G) → Hom(D(G), Pic_S)` is compatible with morphisms `S' → S` (`toPicHom_sheafH1Map_app`).
2. So a class in `H¹(A, G)` is primitive if and only if its homomorphism `D(G) → Pic_A` has primitive values (`mem_primitiveClasses_iff`).
3. By Serre's theorem (XI.2), `Ext¹(A, G)` is the group of primitive classes.
-/

universe w v u

open CategoryTheory Limits Opposite MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry

namespace SGA.SGA1.ExposeXI

section General

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] {J : GrothendieckTopology C} {M : Cᵒᵖ ⥤ GrpCat.{w}} [IsCommSheaf J M]

/-- The pull-back of a point of the Picard functor along a morphism `f : S' ⟶ S`. -/
noncomputable def relPicBase {S S' : C} (f : S' ⟶ S) (T : C) : RelPic J M S T →* RelPic J M S' T :=
  QuotientGroup.map _ _ (sheafH1Map (f ▷ T)) (by
    rintro _ ⟨c, rfl⟩
    refine ⟨c, ?_⟩
    rw [sheafH1Map_map, whiskerRight_snd])

lemma relPicBase_mk {S S' : C} (f : S' ⟶ S) (T : C) (c : SheafH1 J M (S ⊗ T)) :
    relPicBase f T (QuotientGroup.mk c : RelPic J M S T) = QuotientGroup.mk (sheafH1Map (f ▷ T) c) := rfl

variable {D : C} [GrpObj D] {G : Cᵒᵖ ⥤ GrpCat.{w}} [IsCommSheaf J G] (θ : G ≅ dualGroup J M D)

/-- The map `H¹(S, G) → Hom(D, Pic_S)` is compatible with morphisms `S' ⟶ S`. -/
theorem toPicHom_sheafH1Map_app [BraidedCategory C] [IsCommMonObj D] {S S' : C} (f : S' ⟶ S) (c : SheafH1 J G S) (T : C) (d : T ⟶ D) :
    (toPicHom θ (sheafH1Map f c)).app T d = relPicBase f T ((toPicHom θ c).app T d) := by
  change (QuotientGroup.mk (pairClass θ (snd S' T ≫ d) (sheafH1Map (fst S' T) (sheafH1Map f c))) : RelPic J M S' T) =
    QuotientGroup.mk (sheafH1Map (f ▷ T) (pairClass θ (snd S T ≫ d) (sheafH1Map (fst S T) c)))
  rw [sheafH1Map_pairClass, sheafH1Map_map, sheafH1Map_map, whiskerRight_fst, ← Category.assoc, whiskerRight_snd]

/-- A homomorphism to the Picard functor of a group `S` is *primitive* if its values are: the pull-back by the law of `S` is the sum of the pull-backs by the
two projections. -/
def PicHom.IsPrimitive {S : C} [MonObj S] (φ : PicHom J M S D) : Prop :=
  ∀ (T : C) (d : T ⟶ D), relPicBase μ[S] T (φ.app T d) = relPicBase (fst S S) T (φ.app T d) * relPicBase (snd S S) T (φ.app T d)

/-- The primitive homomorphisms form a group. -/
noncomputable def primitivePicHom (J : GrothendieckTopology C) (M : Cᵒᵖ ⥤ GrpCat.{w}) [IsCommSheaf J M] (S D : C) [BraidedCategory C] [MonObj S] [GrpObj D]
    [IsCommMonObj D] : Subgroup (PicHom J M S D) where
  carrier := {φ | φ.IsPrimitive}
  mul_mem' {φ ψ} hφ hψ T d := by
    change relPicBase μ[S] T (φ.app T d * ψ.app T d) = relPicBase (fst S S) T (φ.app T d * ψ.app T d) * relPicBase (snd S S) T (φ.app T d * ψ.app T d)
    rw [map_mul, map_mul, map_mul, hφ T d, hψ T d, _root_.mul_mul_mul_comm]
  one_mem' T d := by
    change relPicBase μ[S] T 1 = relPicBase (fst S S) T 1 * relPicBase (snd S S) T 1
    rw [map_one, map_one, map_one, _root_.mul_one]
  inv_mem' {φ} hφ T d := by
    change relPicBase μ[S] T (φ.app T d)⁻¹ = relPicBase (fst S S) T (φ.app T d)⁻¹ * relPicBase (snd S S) T (φ.app T d)⁻¹
    rw [map_inv, map_inv, map_inv, hφ T d, mul_inv]

lemma mem_primitivePicHom [BraidedCategory C] [IsCommMonObj D] {S : C} [MonObj S] {φ : PicHom J M S D} :
    φ ∈ primitivePicHom J M S D ↔ φ.IsPrimitive := Iff.rfl

/-- The homomorphism of a class is primitive if and only if the class is, if `H¹(S × S, G) → Hom(D, Pic_{S × S})` is injective. -/
lemma toPicHom_isPrimitive_iff [BraidedCategory C] [IsCommMonObj D] {S : C} [MonObj S]
    (hinj : Function.Injective (toPicHom (S := S ⊗ S) θ)) (c : SheafH1 J G S) :
    (toPicHom θ c).IsPrimitive ↔ sheafH1Map μ[S] c = sheafH1Map (fst S S) c * sheafH1Map (snd S S) c := by
  constructor
  · intro h
    refine hinj (PicHom.ext (funext fun T ↦ MonoidHom.ext fun d ↦ ?_))
    rw [map_mul]
    change (toPicHom θ (sheafH1Map μ[S] c)).app T d = (toPicHom θ (sheafH1Map (fst S S) c)).app T d * (toPicHom θ (sheafH1Map (snd S S) c)).app T d
    rw [toPicHom_sheafH1Map_app, toPicHom_sheafH1Map_app, toPicHom_sheafH1Map_app]
    exact h T d
  · intro h T d
    rw [← toPicHom_sheafH1Map_app, ← toPicHom_sheafH1Map_app, ← toPicHom_sheafH1Map_app, h, map_mul]
    rfl

end General

section AbelianVariety

open scoped TensorProduct

variable {k : Type u} [Field k] [IsAlgClosed k]

/-- The global functions on a proper smooth connected scheme are the constants. -/
lemma isIso_appTop_of_smooth (V : Over (Spec (.of k))) [IsProper V.hom] [Smooth V.hom] [ConnectedSpace V.left] : IsIso V.hom.appTop := by
  have : IsReduced V.left := ExposeII.isReduced_of_smooth_of_isReduced V.hom
  exact ExposeX.isIso_app_of_isProper V.hom ⊤

variable {V : Over (Spec (.of k))} [GrpObj V] [IsProper V.hom] [Smooth V.hom] [ConnectedSpace V.left]
  {A : Type u} [CommRing A] [HopfAlgebra k A] [Coalgebra.IsCocomm k A] [Module.Finite k A]
  {G : Over (Spec (.of k))} [GrpObj G] [IsCommMonObj G] [IsAffineHom G.hom] [LocallyOfFiniteType G.hom]
  (θ : yonedaGrpObj G ≅ dualGroup (fpqc (Spec (.of k))) (Gm (Spec (.of k))) (specOver k A))

/-- A class in `H¹(V, G)` is primitive if and only if its homomorphism `D(G) → Pic_V` is primitive. Here `V` is an abelian variety. -/
theorem mem_primitiveClasses_iff (c : SheafH1 (fpqc (Spec (.of k))) (yonedaGrpObj G) V) :
    (show BundleH1 (fpqc (Spec (.of k))) G V from c) ∈ primitiveClasses V G ↔
      toPicHom θ c ∈ primitivePicHom (fpqc (Spec (.of k))) (Gm (Spec (.of k))) V (specOver k A) := by
  have hp : IsProper (V ⊗ V).hom := inferInstanceAs (IsProper (pullback.fst V.hom V.hom ≫ V.hom))
  have hs : Smooth (V ⊗ V).hom := inferInstanceAs (Smooth (pullback.fst V.hom V.hom ≫ V.hom))
  have hc : ConnectedSpace (V ⊗ V).left := connectedSpace_tensor V V
  have hbij := bijective_toPicHom (S := V ⊗ V) θ (isIso_appTop_of_smooth (V ⊗ V)) (lift η[V] η[V])
  exact (toPicHom_isPrimitive_iff θ hbij.1 c).symm

/-- **XI.6.11, last sentence.** Let `V` be an abelian variety over an algebraically closed field, `G` a finite commutative group scheme and `D = Spec A` its
Cartier dual. Then `Ext¹(V, G) ≅ Hom(D, B)`, as groups.

Difference from SGA: SGA's `B` is the dual abelian variety of `V`. Here `B` is the functor of primitive points of the Picard functor of `V`
(`primitivePicHom`). This is the functor that the dual abelian variety represents; that it is representable is not proved. -/
noncomputable def extEquivPrimitivePicHom :
    GroupExt V G ≃* primitivePicHom (fpqc (Spec (.of k))) (Gm (Spec (.of k))) V (specOver k A) :=
  groupExtMulEquiv.trans
    (MulEquiv.ofBijective
      (MonoidHom.mk' (fun c : primitiveClasses V G ↦
          (⟨toPicHom θ (show SheafH1 (fpqc (Spec (.of k))) (yonedaGrpObj G) V from c.1), (mem_primitiveClasses_iff θ c.1).mp c.2⟩ :
            primitivePicHom (fpqc (Spec (.of k))) (Gm (Spec (.of k))) V (specOver k A)))
        fun a b ↦ Subtype.ext ((toPicHom (S := V) θ).map_mul _ _))
      (by
        have hbij := bijective_toPicHom (S := V) θ (isIso_appTop_of_smooth V) η[V]
        constructor
        · intro a b hab
          exact Subtype.ext (hbij.1 (congrArg Subtype.val hab))
        · rintro ⟨φ, hφ⟩
          obtain ⟨c, rfl⟩ := hbij.2 φ
          exact ⟨⟨c, (mem_primitiveClasses_iff θ c).mpr hφ⟩, rfl⟩))

/-- XI.6.11, last sentence, for the Cartier dual `G = Spec A^*` of `D = Spec A`. -/
noncomputable def extEquivPrimitivePicHomCartier (V : Over (Spec (.of k))) [GrpObj V] [IsProper V.hom] [Smooth V.hom] [ConnectedSpace V.left]
    (A : Type u) [CommRing A] [HopfAlgebra k A] [Coalgebra.IsCocomm k A] [Module.Finite k A] :
    haveI : IsAffineHom (cartierDual k A).hom :=
      inferInstanceAs (IsAffineHom (Spec.map (CommRingCat.ofHom (algebraMap k (HopfDual k A)))))
    haveI : LocallyOfFiniteType (cartierDual k A).hom := by
      have : IsFinite (cartierDual k A).hom := by
        change IsFinite (Spec.map (CommRingCat.ofHom (algebraMap k (HopfDual k A))))
        rw [IsFinite.SpecMap_iff]
        exact RingHom.finite_algebraMap.2 inferInstance
      infer_instance
    GroupExt V (cartierDual k A) ≃* primitivePicHom (fpqc (Spec (.of k))) (Gm (Spec (.of k))) V (specOver k A) :=
  haveI : IsAffineHom (cartierDual k A).hom :=
    inferInstanceAs (IsAffineHom (Spec.map (CommRingCat.ofHom (algebraMap k (HopfDual k A)))))
  haveI : LocallyOfFiniteType (cartierDual k A).hom := by
    have : IsFinite (cartierDual k A).hom := by
      change IsFinite (Spec.map (CommRingCat.ofHom (algebraMap k (HopfDual k A))))
      rw [IsFinite.SpecMap_iff]
      exact RingHom.finite_algebraMap.2 inferInstance
    infer_instance
  extEquivPrimitivePicHom (cartierDualIso k A)

end AbelianVariety

end SGA.SGA1.ExposeXI
