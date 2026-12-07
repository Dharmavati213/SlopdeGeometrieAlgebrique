/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeVIA.AffineQuotients

/-!
# SGA 3, Exposé VI_A: normal closed subgroups of affine groups over a field

* `exists_conj_of_isNormal`: if a subgroup of an affine group is normal for points with values in algebras, it is normal for points with values in all schemes.
* `rangeFunctor_isNormal_iff`: the two notions of "normal" are the same.
* `exists_lift_of_ker_le`: a point of `Spec D`, in terms of the kernel of `C → D`.
-/

set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry AlgebraicGeometry.GroupScheme MonoidalCategory
open CartesianMonoidalCategory MonObj TensorProduct HopfNormal
open SGA.SGA3.ExposeIX (specGrp)

namespace SGA.SGA3.ExposeVIA

variable {k : Type u} [Field k] {C D : Type u} [CommRing C] [HopfAlgebra k C] [CommRing D] [HopfAlgebra k D]

/-- If a subgroup of an affine group is normal for points with values in algebras, it is normal for points with values in all schemes. -/
lemma exists_conj_of_isNormal {π : C →ₐc[k] D} (hnorm : HopfNormal.IsNormal π) {T : Over (Spec (.of k))} (g : T ⟶ (specGrp k C).X) (y : T ⟶ (specGrp k D).X) :
    ∃ y' : T ⟶ (specGrp k D).X, y' ≫ (grpHom π).hom.hom = g * (y ≫ (grpHom π).hom.hom) * g⁻¹ := by
  let A := C ⊗[k] D
  let X : Over (Spec (.of k)) := (Spec (.of A)).asOver (Spec (.of k))
  obtain ⟨n', hn'⟩ := hnorm A inl (inr C (gen k D))
  -- the universal pair of points
  let a : X ⟶ (specGrp k C).X := ptEquiv A inl
  let b : X ⟶ (specGrp k D).X := ptEquiv A (inr C (gen k D))
  have hab : ptEquiv A n' ≫ (grpHom π).hom.hom = a * (b ≫ (grpHom π).hom.hom) * a⁻¹ := by
    rw [ptEquiv_res, ptEquiv_res, ← hn', map_mul, map_mul, map_inv]
  let c₁ : CommRingCat.of k ⟶ .of C := CommRingCat.ofHom (algebraMap k C)
  let c₂ : CommRingCat.of k ⟶ .of D := CommRingCat.ofHom (algebraMap k D)
  let c₃ : CommRingCat.of C ⟶ .of A := CommRingCat.ofHom (Algebra.TensorProduct.includeLeft : C →ₐ[k] A).toRingHom
  let c₄ : CommRingCat.of D ⟶ .of A := CommRingCat.ofHom (Algebra.TensorProduct.includeRight : D →ₐ[k] A).toRingHom
  have hpo : IsPushout c₁ c₂ c₃ c₄ := CommRingCat.isPushout_tensorProduct k C D
  have hpb : IsPullback (Spec.map c₃) (Spec.map c₄) (Spec.map c₁) (Spec.map c₂) := isPullback_SpecMap_of_isPushout _ _ _ _ hpo
  let gl : T.left ⟶ Spec (.of C) := g.left
  let yl : T.left ⟶ Spec (.of D) := y.left
  have hgl : gl ≫ Spec.map c₁ = T.hom := Over.w g
  have hyl : yl ≫ Spec.map c₂ = T.hom := Over.w y
  let u : T ⟶ X := Over.homMk (hpb.lift gl yl (hgl.trans hyl.symm)) (by
    have e : (X.hom : Spec (.of A) ⟶ Spec (.of k)) = Spec.map c₃ ≫ Spec.map c₁ := by
      rw [← Spec.map_comp]
      rfl
    refine (congrArg (hpb.lift gl yl (hgl.trans hyl.symm) ≫ ·) e).trans ?_
    rw [← Category.assoc, hpb.lift_fst, hgl])
  have hua : u ≫ a = g := Over.OverMorphism.ext (hpb.lift_fst _ _ _)
  have hub : u ≫ b = y := Over.OverMorphism.ext (hpb.lift_snd _ _ _)
  refine ⟨u ≫ ptEquiv A n', ?_⟩
  rw [Category.assoc, hab, MonObj.comp_mul, MonObj.comp_mul, GrpObj.comp_inv, ← Category.assoc, hua, hub]

/-- A subgroup of an affine group is normal for points with values in algebras iff it is normal for points with values in all schemes. -/
theorem rangeFunctor_isNormal_iff {π : C →ₐc[k] D} : (ExposeVIII.rangeFunctor (grpHom π).hom.hom).IsNormal ↔ HopfNormal.IsNormal π := by
  refine ⟨isNormal_of_rangeFunctor, fun h T ↦ ⟨?_⟩⟩
  rintro _ ⟨y, rfl⟩ g
  exact exists_conj_of_isNormal h (T := T.unop) g y

/-- Normality of a closed subgroup of an affine group, in terms of isomorphic groups. -/
lemma rangeFunctor_isNormal_of_iso {S : Scheme.{u}} {G G' H H' : Grp (Over S)} (i : H ⟶ G) (i' : H' ⟶ G') (eG : G ≅ G') (eH : H ≅ H') (h : eH.inv ≫ i ≫ eG.hom = i')
    (hn : (ExposeVIII.rangeFunctor i.hom.hom).IsNormal) : (ExposeVIII.rangeFunctor i'.hom.hom).IsNormal := fun T ↦ ⟨by
  have hcG : eG.inv.hom.hom ≫ eG.hom.hom.hom = 𝟙 _ := congr(($(eG.inv_hom_id)).hom.hom)
  have hcH : eH.hom.hom.hom ≫ eH.inv.hom.hom = 𝟙 _ := congr(($(eH.hom_inv_id)).hom.hom)
  have h' : eH.inv.hom.hom ≫ i.hom.hom ≫ eG.hom.hom.hom = i'.hom.hom := congr(($h).hom.hom)
  rintro _ ⟨y, rfl⟩ (g : T.unop ⟶ G'.X)
  change T.unop ⟶ H'.X at y
  obtain ⟨z, hz⟩ := (hn T).conj_mem (y ≫ eH.inv.hom.hom ≫ i.hom.hom) ⟨y ≫ eH.inv.hom.hom, Category.assoc y eH.inv.hom.hom i.hom.hom⟩ (g ≫ eG.inv.hom.hom)
  change T.unop ⟶ H.X at z
  change z ≫ i.hom.hom = (g ≫ eG.inv.hom.hom) * (y ≫ eH.inv.hom.hom ≫ i.hom.hom) * (g ≫ eG.inv.hom.hom)⁻¹ at hz
  refine ⟨z ≫ eH.hom.hom.hom, ?_⟩
  change (z ≫ eH.hom.hom.hom) ≫ i'.hom.hom = g * (y ≫ i'.hom.hom) * g⁻¹
  rw [← h', Category.assoc, reassoc_of% hcH, ← Category.assoc, hz, MonObj.mul_comp, MonObj.mul_comp, GrpObj.inv_comp, Category.assoc, Category.assoc, hcG,
    Category.comp_id]
  simp only [Category.assoc]⟩

/-- A homomorphism from `Spec D` to `Spec C` factors through a closed subgroup `Spec W`, if the kernel of `C → W` is contained in the kernel of `C → D`. -/
lemma exists_fac_of_ker_le {W : Type u} [CommRing W] [HopfAlgebra k W] (σ : C →ₐc[k] W) (hσ : Function.Surjective σ) (π : C →ₐc[k] D) (h : ∀ c, σ c = 0 → π c = 0) :
    ∃ v : specGrp k D ⟶ specGrp k W, v ≫ grpHom σ = grpHom π := by
  let f : W →ₐ[k] D := AlgHom.liftOfSurjective (σ : C →ₐ[k] W) hσ (π : C →ₐ[k] D) fun c hc ↦ h c hc
  have hf : res σ (WithConv.toConv f) = res π (gen k D) := pt_ext fun c ↦ AlgHom.liftOfSurjective_apply (σ : C →ₐ[k] W) hσ (π : C →ₐ[k] D) (fun c hc ↦ h c hc) c
  have hcl : IsClosedImmersion (grpHom σ).hom.hom.left := IsClosedImmersion.spec_of_surjective _ hσ
  have hm : Mono (grpHom σ).hom.hom := (Over.forget _).mono_of_mono_map (inferInstanceAs (Mono (grpHom σ).hom.hom.left))
  let v : (specGrp k D).X ⟶ (specGrp k W).X := ptEquiv D (WithConv.toConv f)
  have hv : v ≫ (grpHom σ).hom.hom = (grpHom π).hom.hom := by
    refine (ptEquiv_res _ _).trans ((congrArg _ hf).trans ?_)
    ext1
    rfl
  have hvm : IsMonHom v := by
    refine ⟨?_, ?_⟩
    · rw [← cancel_mono (grpHom σ).hom.hom, Category.assoc, hv, IsMonHom.one_hom, IsMonHom.one_hom]
    · rw [← cancel_mono (grpHom σ).hom.hom, Category.assoc, hv, IsMonHom.mul_hom, Category.assoc, IsMonHom.mul_hom, ← Category.assoc, tensorHom_comp_tensorHom, hv]
  exact ⟨Grp.ofHom (A := (specGrp k D).X) (B := (specGrp k W).X) v, Grp.hom_ext _ _ hv⟩

end SGA.SGA3.ExposeVIA
