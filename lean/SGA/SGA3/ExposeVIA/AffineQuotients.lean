/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.CommAlg.HopfNormal
import SGA.SGA3.ExposeVIA.FaithfullyFlatHopf
import SGA.SGA3.ExposeVIII.ClosedSubgroups

/-!
# SGA 3, Exposés VI_A and VI_B: quotients of affine groups over a field by normal subgroups

Let `G` be an affine group scheme over a field, and `N` a closed normal subgroup scheme. No finiteness is assumed, and `G` need not be reduced.

* `exists_affine_quotient`: there is a faithfully flat homomorphism `q : G ⟶ Q` with kernel `N`, where `Q` is an affine group scheme. So `Q` is the fpqc quotient `G / N`.
  (VI_B 11.17; a case of VI_A 3.2.)
* `grpHom f`: the homomorphism of affine groups of a homomorphism of Hopf algebras.
* `isPullback_grpHom`: the kernel of a homomorphism of affine groups.

The proof is in `Foundations/CommAlg/HopfNormal`.
-/

set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry AlgebraicGeometry.GroupScheme MonoidalCategory
open CartesianMonoidalCategory MonObj Topology TensorProduct
open SGA.SGA3.ExposeIX (specGrp)

namespace SGA.SGA3.ExposeVIA

variable {k : Type u} [Field k]

section Homs

variable {B C D : Type u} [CommRing B] [HopfAlgebra k B] [CommRing C] [HopfAlgebra k C] [CommRing D] [HopfAlgebra k D]

/-- The homomorphism of affine groups of a homomorphism of Hopf algebras. -/
noncomputable def grpHom (f : B →ₐc[k] C) : specGrp k C ⟶ specGrp k B :=
  (hopfSpec (.of k)).map (CommHopfAlgCat.ofHom f).op

lemma grpHom_left (f : B →ₐc[k] C) : (grpHom f).hom.hom.left = Spec.map (CommRingCat.ofHom (f : B →+* C)) := rfl

/-- Every homomorphism of affine groups comes from a homomorphism of Hopf algebras. -/
lemma exists_grpHom_eq (v : specGrp k C ⟶ specGrp k B) : ∃ f : B →ₐc[k] C, grpHom f = v := by
  let e := (hopfSpec.fullyFaithful (R := .of k)).homEquiv (X := op (CommHopfAlgCat.of k C)) (Y := op (CommHopfAlgCat.of k B))
  obtain ⟨φ, rfl⟩ := e.surjective v
  exact ⟨φ.unop.hom, rfl⟩

/-- The points of an affine group with values in an algebra. -/
noncomputable def ptEquiv (A : Type u) [CommRing A] [Algebra k A] :
    HopfNormal.Pt k C A ≃* ((Spec (.of A)).asOver (Spec (.of k)) ⟶ (specGrp k C).X) := Spec.mapMulEquiv

lemma ptEquiv_res (f : B →ₐc[k] C) {A : Type u} [CommRing A] [Algebra k A] (x : HopfNormal.Pt k C A) :
    ptEquiv A x ≫ (grpHom f).hom.hom = ptEquiv A (HopfNormal.res f x) := by
  ext1
  exact (Spec.map_comp _ _).symm

/-- A ring homomorphism is surjective if its spectrum is a closed immersion. -/
lemma surjective_of_isClosedImmersion {A B : CommRingCat.{u}} (f : A ⟶ B) [IsClosedImmersion (Spec.map f)] : Function.Surjective f := by
  have h1 := (IsClosedImmersion.isAffine_surjective_of_isAffine (Spec.map f)).2
  have h2 : (Scheme.ΓSpecIso A).hom ≫ f = (Spec.map f).appTop ≫ (Scheme.ΓSpecIso B).hom := (Scheme.ΓSpecIso_naturality f).symm
  intro y
  obtain ⟨y, rfl⟩ := (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso B).hom).2 y
  obtain ⟨x, rfl⟩ := h1 y
  exact ⟨(Scheme.ΓSpecIso A).hom x, congr($h2 x)⟩

/-- A normal closed subgroup scheme is normal in the sense of `HopfNormal`. -/
lemma isNormal_of_rangeFunctor {π : C →ₐc[k] D} (hN : (ExposeVIII.rangeFunctor (grpHom π).hom.hom).IsNormal) : HopfNormal.IsNormal π := by
  intro A _ _ g n
  obtain ⟨y, hy⟩ := (hN (op ((Spec (.of A)).asOver (Spec (.of k))))).conj_mem (ptEquiv A (HopfNormal.res π n)) ⟨ptEquiv A n, ptEquiv_res π n⟩ (ptEquiv A g)
  obtain ⟨n', rfl⟩ := (ptEquiv A).surjective y
  refine ⟨n', (ptEquiv A).injective ?_⟩
  rw [← ptEquiv_res, map_mul, map_mul, map_inv]
  exact hy.symm

/-- The kernel of a homomorphism of affine groups. -/
lemma isPullback_grpHom {π : C →ₐc[k] D} (hπ : Function.Surjective π) {f : B →ₐc[k] C}
    (hker : RingHom.ker (π : C →+* D) = Ideal.span (f '' {b | Coalgebra.counit (R := k) b = 0})) :
    IsPullback (grpHom π).hom.hom (toUnit _) (grpHom f).hom.hom η[(specGrp k B).X] := by
  have h0 (b : B) : π (f b) = algebraMap k D (Coalgebra.counit (R := k) b) := by
    have h1 : f (b - algebraMap k B (Coalgebra.counit (R := k) b)) ∈ RingHom.ker (π : C →+* D) := by
      rw [hker]
      exact Ideal.subset_span ⟨_, (by rw [Set.mem_ofPred_eq, map_sub, Bialgebra.counit_algebraMap, sub_self]), rfl⟩
    have h2 : π (f (b - algebraMap k B (Coalgebra.counit (R := k) b))) = 0 := h1
    rw [map_sub, map_sub, sub_eq_zero] at h2
    rw [h2, AlgHomClass.commutes, AlgHomClass.commutes]
  have hpush : IsPushout (CommRingCat.ofHom (f : B →+* C)) (CommRingCat.ofHom (Bialgebra.counitAlgHom k B : B →+* k))
      (CommRingCat.ofHom (π : C →+* D)) (CommRingCat.ofHom (algebraMap k D)) := by
    have hle (s : PushoutCocone (CommRingCat.ofHom (f : B →+* C)) (CommRingCat.ofHom (Bialgebra.counitAlgHom k B : B →+* k))) :
        ∀ c ∈ RingHom.ker (π : C →+* D), s.inl.hom c = 0 := by
      have hle : RingHom.ker (π : C →+* D) ≤ RingHom.ker s.inl.hom := by
        rw [hker, Ideal.span_le]
        rintro _ ⟨b, hb, rfl⟩
        have h1 := congr($(s.condition) b)
        refine h1.trans ?_
        change s.inr (Coalgebra.counit (R := k) b) = 0
        rw [show Coalgebra.counit (R := k) b = 0 from hb, map_zero]
      exact fun c hc ↦ hle hc
    refine IsPushout.of_isColimit' ⟨?_⟩ (PushoutCocone.IsColimit.mk _ (fun s ↦ CommRingCat.ofHom
      ((Ideal.Quotient.lift (RingHom.ker (π : C →+* D)) s.inl.hom (hle s)).comp
        (RingHom.quotientKerEquivOfSurjective (f := (π : C →+* D)) hπ).symm.toRingHom)) (fun s ↦ ?_) (fun s ↦ ?_) (fun s m h₁ _ ↦ ?_))
    · ext b
      exact h0 b
    · ext c
      change Ideal.Quotient.lift _ _ (hle s) ((RingHom.quotientKerEquivOfSurjective (f := (π : C →+* D)) hπ).symm (π c)) = _
      have h1 : (RingHom.quotientKerEquivOfSurjective (f := (π : C →+* D)) hπ).symm (π c) = Ideal.Quotient.mk _ c := by
        rw [RingEquiv.symm_apply_eq]
        rfl
      rw [h1]
      rfl
    · ext x
      change Ideal.Quotient.lift _ _ (hle s) ((RingHom.quotientKerEquivOfSurjective (f := (π : C →+* D)) hπ).symm (algebraMap k D x)) = _
      have h1 : (RingHom.quotientKerEquivOfSurjective (f := (π : C →+* D)) hπ).symm (algebraMap k D x) = Ideal.Quotient.mk _ (f (algebraMap k B x)) := by
        rw [RingEquiv.symm_apply_eq]
        change _ = π (f (algebraMap k B x))
        rw [h0, Bialgebra.counit_algebraMap]
      rw [h1]
      have h2 := congr($(s.condition) (algebraMap k B x))
      refine h2.trans ?_
      change s.inr (Coalgebra.counit (R := k) (algebraMap k B x)) = _
      rw [Bialgebra.counit_algebraMap]
    · ext d
      obtain ⟨c, rfl⟩ := hπ d
      have h1 : (RingHom.quotientKerEquivOfSurjective (f := (π : C →+* D)) hπ).symm (π c) = Ideal.Quotient.mk _ c := by
        rw [RingEquiv.symm_apply_eq]
        rfl
      change m (π c) = Ideal.Quotient.lift _ _ (hle s) ((RingHom.quotientKerEquivOfSurjective (f := (π : C →+* D)) hπ).symm (π c))
      rw [h1]
      exact congr($h₁ c)
  refine IsPullback.of_map (Over.forget _) ?_ ?_
  · ext1
    change Spec.map _ ≫ Spec.map _ = Spec.map _ ≫ Spec.map _
    rw [← Spec.map_comp, ← Spec.map_comp]
    exact congrArg _ hpush.w
  · exact isPullback_SpecMap_of_isPushout _ _ _ _ hpush

end Homs

/-- VI_B 11.17: let `G` be an affine group scheme over a field and `i : N ⟶ G` a closed normal subgroup scheme. There is an affine group scheme `Q` and a faithfully flat
homomorphism `q : G ⟶ Q` with kernel `N`. So `Q` is the fpqc quotient `G / N`. (As in SGA: `G` need not be of finite type. This is also VI_A 3.2 for normal subgroups of affine
groups over a field. If `G` is of finite type, so is `Q`: see `ExposeVIB.exists_affine_quotient_finiteType`.) -/
theorem exists_affine_quotient {G N : Grp (Over (Spec (.of k)))} [IsAffineHom G.X.hom] (i : N ⟶ G) [IsClosedImmersion i.hom.hom.left]
    (hN : (ExposeVIII.rangeFunctor i.hom.hom).IsNormal) :
    ∃ (Q : Grp (Over (Spec (.of k)))) (q : G ⟶ Q), IsAffineHom Q.X.hom ∧ Flat q.hom.hom.left ∧ Surjective q.hom.hom.left ∧
      IsPullback i.hom.hom (toUnit N.X) q.hom.hom η[Q.X] ∧ IsFpqcCoequalizer (G.X ◁ i.hom.hom ≫ μ[G.X]) (fst G.X N.X) q.hom.hom := by
  have haN : IsAffineHom N.X.hom := by
    rw [← Over.w i.hom.hom]
    infer_instance
  obtain ⟨C, _, _, ⟨eG⟩⟩ := ExposeIX.exists_specGrp_iso (R := CommRingCat.of k) G
  obtain ⟨D, _, _, ⟨eN⟩⟩ := ExposeIX.exists_specGrp_iso (R := CommRingCat.of k) N
  obtain ⟨π, hπ⟩ := exists_grpHom_eq (eN.inv ≫ i ≫ eG.hom)
  have isoL {X Y : Grp (Over (Spec (.of k)))} (e : X ≅ Y) : IsIso e.hom.hom.hom := inferInstanceAs (IsIso ((Grp.forget _).mapIso e).hom)
  have isoL' {X Y : Grp (Over (Spec (.of k)))} (e : X ≅ Y) : IsIso e.hom.hom.hom.left := by
    have := isoL e
    exact inferInstanceAs (IsIso ((Over.forget _).map e.hom.hom.hom))
  have i1 := isoL' eG
  have i2 := isoL' eN.symm
  have i1' := isoL eG
  have i2' := isoL eN.symm
  have hcl : IsClosedImmersion (grpHom π).hom.hom.left := by
    rw [hπ]
    change IsClosedImmersion (eN.symm.hom.hom.hom.left ≫ i.hom.hom.left ≫ eG.hom.hom.hom.left)
    infer_instance
  have hsurj : Function.Surjective π := by
    have h1 : IsClosedImmersion (Spec.map (CommRingCat.ofHom (π : C →+* D))) := hcl
    exact surjective_of_isClosedImmersion (CommRingCat.ofHom (π : C →+* D))
  have hcompG : eG.inv.hom.hom ≫ eG.hom.hom.hom = 𝟙 _ := congr(($(eG.inv_hom_id)).hom.hom)
  have hcompG' : eG.hom.hom.hom ≫ eG.inv.hom.hom = 𝟙 _ := congr(($(eG.hom_inv_id)).hom.hom)
  have hcompN : eN.inv.hom.hom ≫ eN.hom.hom.hom = 𝟙 _ := congr(($(eN.inv_hom_id)).hom.hom)
  have hcompN' : eN.hom.hom.hom ≫ eN.inv.hom.hom = 𝟙 _ := congr(($(eN.hom_inv_id)).hom.hom)
  have hπ' : (grpHom π).hom.hom = eN.inv.hom.hom ≫ i.hom.hom ≫ eG.hom.hom.hom := congr(($hπ).hom.hom)
  have hnorm : HopfNormal.IsNormal π := by
    refine isNormal_of_rangeFunctor fun T ↦ ⟨?_⟩
    rintro _ ⟨y, rfl⟩ (g : T.unop ⟶ (specGrp k C).X)
    change T.unop ⟶ (specGrp k D).X at y
    obtain ⟨z, hz⟩ := (hN T).conj_mem (y ≫ eN.inv.hom.hom ≫ i.hom.hom) ⟨y ≫ eN.inv.hom.hom, Category.assoc y eN.inv.hom.hom i.hom.hom⟩ (g ≫ eG.inv.hom.hom)
    change T.unop ⟶ N.X at z
    change z ≫ i.hom.hom = (g ≫ eG.inv.hom.hom) * (y ≫ eN.inv.hom.hom ≫ i.hom.hom) * (g ≫ eG.inv.hom.hom)⁻¹ at hz
    refine ⟨z ≫ eN.hom.hom.hom, ?_⟩
    change (z ≫ eN.hom.hom.hom) ≫ (grpHom π).hom.hom = g * (y ≫ (grpHom π).hom.hom) * g⁻¹
    rw [hπ', Category.assoc, reassoc_of% hcompN', ← Category.assoc, hz, MonObj.mul_comp, MonObj.mul_comp, GrpObj.inv_comp, Category.assoc, Category.assoc, hcompG,
      Category.comp_id]
    simp only [Category.assoc]
  obtain ⟨B, _, _, f, hf, -, hker⟩ := HopfNormal.exists_hopfAlgebra_quotient hnorm
  have hff := faithfullyFlat_of_injective f hf
  have hflat : Flat (grpHom f).hom.hom.left := by
    have h1 : Flat (Spec.map (CommRingCat.ofHom (f : B →+* C))) := by
      rw [HasRingHomProperty.Spec_iff (P := @Flat)]
      exact hff.flat
    exact h1
  have hsurjf : Surjective (grpHom f).hom.hom.left := ⟨(RingHom.FaithfullyFlat.iff_flat_and_comap_surjective.mp hff).2⟩
  have hker' := isPullback_grpHom hsurj hker
  let q : G ⟶ specGrp k B := eG.hom ≫ grpHom f
  have hqf : Flat q.hom.hom.left := inferInstanceAs (Flat (eG.hom.hom.hom.left ≫ (grpHom f).hom.hom.left))
  have hqs : Surjective q.hom.hom.left := inferInstanceAs (Surjective (eG.hom.hom.hom.left ≫ (grpHom f).hom.hom.left))
  have hP : IsPullback i.hom.hom (toUnit N.X) q.hom.hom η[(specGrp k B).X] := by
    refine IsPullback.of_iso hker' ((Grp.forget _).mapIso eN).symm ((Grp.forget _).mapIso eG).symm (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
    · change (grpHom π).hom.hom ≫ eG.inv.hom.hom = eN.inv.hom.hom ≫ i.hom.hom
      rw [hπ', Category.assoc, Category.assoc, hcompG', Category.comp_id]
    · exact toUnit_unique _ _
    · change (grpHom f).hom.hom ≫ 𝟙 _ = eG.inv.hom.hom ≫ eG.hom.hom.hom ≫ (grpHom f).hom.hom
      rw [reassoc_of% hcompG, Category.comp_id]
    · change _ ≫ 𝟙 _ = 𝟙 _ ≫ _
      rw [Category.comp_id, Category.id_comp]
  have haQ : IsAffineHom (specGrp k B).X.hom := inferInstanceAs (IsAffineHom (Spec.map _))
  have i3 : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  have hqc : QuasiCompact q.hom.hom.left := by
    have : IsAffine (specGrp k B).X.left := inferInstanceAs (IsAffine (Spec _))
    infer_instance
  exact ⟨specGrp k B, q, haQ, hqf, hqs, hP, isFpqcCoequalizer_of_kernel hP hqf hqc hqs⟩

end SGA.SGA3.ExposeVIA
