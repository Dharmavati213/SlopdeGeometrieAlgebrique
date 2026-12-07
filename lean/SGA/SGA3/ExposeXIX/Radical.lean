/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.CommAlg.HopfSolvableRadical
import SGA.SGA3.ExposeXIX.ReductiveQuotient

/-!
# SGA 3, Exposé XIX, 1.2 and 1.8: the radical, and semisimple groups

Let `k` be an algebraically closed field.

* `ptPoints`: the rational points of a group `G ≅ Spec C` are the points of the Hopf algebra `C`.
* `exists_radical`: 1.2. A smooth connected affine group has a largest smooth connected solvable normal closed subgroup, the radical.
* `isSemisimpleGroup_iff_radical`: 1.8. A group is semisimple iff its radical is trivial.
* `isReductiveGroup_iff_radical`: 1.6.1. A group is reductive iff its radical is diagonalizable (a torus).
* `exists_semisimple_quotient`: 1.8. The quotient of `G` by its radical is semisimple.
-/

set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory TensorProduct
open MonObj SGA.SGA3.ExposeVIII SGA.SGA3.ExposeIX GroupScheme HopfNormal
open SGA.SGA3.ExposeVIA (grpHom exists_grpHom_eq ptEquiv ptEquiv_res faithfullyFlat_of_injective surjective_of_isClosedImmersion isNormal_of_rangeFunctor
  rangeFunctor_isNormal_iff rangeFunctor_isNormal_of_iso exists_fac_of_ker_le)
open SGA.SGA3.ExposeXVII (finiteType_of_iso isIso_left_of_grpIso)

namespace SGA.SGA3.ExposeXIX

variable {k : Type u} [Field k]

section Points

/-- The rational points of an affine group, as points of its Hopf algebra. -/
noncomputable def ptPoints {G : Grp (Over (Spec (.of k)))} {C : Type u} [CommRing C] [HopfAlgebra k C] (eG : G ≅ specGrp k C) :
    Pt k C k ≃* (Over.mk (𝟙 (Spec (.of k))) ⟶ G.X) :=
  MulEquiv.ofBijective ((ExposeXII.fieldPointsHom eG).comp (MonoidHom.mk' (fun p : Pt k C k ↦ ExposeXII.algPoint p.ofConv) fun p q ↦ by
    rw [ExposeXII.algPoint_mul]
    exact congrArg ExposeXII.algPoint (AlgHom.ext fun c ↦ AlgHom.convMul_apply p q c))) (by
    refine (ExposeXII.fieldPointsHom_bijective eG).comp ⟨fun p q h ↦ WithConv.ofConv_injective (ExposeXII.algPoint_injective h), fun p ↦ ?_⟩
    obtain ⟨x, hx⟩ := ExposeXII.exists_algPoint_eq p
    exact ⟨WithConv.toConv x, hx⟩)

lemma ptPoints_apply {G : Grp (Over (Spec (.of k)))} {C : Type u} [CommRing C] [HopfAlgebra k C] (eG : G ≅ specGrp k C) (p : Pt k C k) :
    ptPoints eG p = ExposeXII.fieldPointsHom eG (ExposeXII.algPoint p.ofConv) := rfl

/-- Homomorphisms and rational points. -/
lemma ptPoints_comp {G H : Grp (Over (Spec (.of k)))} {C D : Type u} [CommRing C] [HopfAlgebra k C] [CommRing D] [HopfAlgebra k D] (eG : G ≅ specGrp k C)
    (eH : H ≅ specGrp k D) {i : H ⟶ G} {π : C →ₐc[k] D} (hπ : grpHom π = eH.inv ≫ i ≫ eG.hom) (q : Pt k D k) :
    ptPoints eH q ≫ i.hom.hom = ptPoints eG (res π q) := by
  rw [ptPoints_apply, ptPoints_apply, ExposeXII.fieldPointsHom_apply, ExposeXII.fieldPointsHom_apply]
  have h1 : (grpHom π).hom.hom = eH.inv.hom.hom ≫ i.hom.hom ≫ eG.hom.hom.hom := congr(($hπ).hom.hom)
  have hc : eG.hom.hom.hom ≫ eG.inv.hom.hom = 𝟙 _ := congr(($(eG.hom_inv_id)).hom.hom)
  have h2 : eH.inv.hom.hom ≫ i.hom.hom = (grpHom π).hom.hom ≫ eG.inv.hom.hom := by
    rw [h1, Category.assoc, Category.assoc, hc, Category.comp_id]
  have h3 : ExposeXII.algPoint q.ofConv ≫ (grpHom π).hom.hom = ExposeXII.algPoint (res π q).ofConv := Over.OverMorphism.ext (Spec.map_comp _ _).symm
  rw [Category.assoc, Category.assoc, h2, reassoc_of% h3]

end Points

section Radical

variable [IsAlgClosed k] {G : Grp (Over (Spec (.of k)))}

omit [IsAlgClosed k] in
/-- A smooth connected solvable normal closed subgroup defines an ideal of the functions on the group. -/
lemma exists_isSolvableNormal [IsAlgClosed k] [IsAffineHom G.X.hom] {C : Type u} [CommRing C] [HopfAlgebra k C] (eG : G ≅ specGrp k C) {R : Grp (Over (Spec (.of k)))} {i : R ⟶ G}
    (hi : IsConnectedSolvableNormal i) : ∃ (D : Type u) (_ : CommRing D) (_ : HopfAlgebra k D) (eR : R ≅ specGrp k D) (π : C →ₐc[k] D),
      grpHom π = eR.inv ≫ i ≫ eG.hom ∧ Function.Surjective π ∧ HopfRadical.IsSolvableNormal (k := k) (RingHom.ker (π : C →+* D)) := by
  have hcl := hi.isClosedImmersion
  have hsm := hi.smooth
  have hcon := hi.connectedSpace
  have haU : IsAffineHom R.X.hom := by
    rw [← Over.w i.hom.hom]
    infer_instance
  obtain ⟨D, _, _, ⟨eR⟩⟩ := exists_specGrp_iso (R := CommRingCat.of k) R
  have hft : Algebra.FiniteType k D := finiteType_of_iso eR
  have hdom : IsDomain D := ExposeXII.isDomain_of_specGrp_iso eR
  obtain ⟨π, hπ⟩ := exists_grpHom_eq (eR.inv ≫ i ≫ eG.hom)
  have i1 := isIso_left_of_grpIso eG
  have i2 : IsIso eR.inv.hom.hom.left := isIso_left_of_grpIso eR.symm
  have hcl' : IsClosedImmersion (grpHom π).hom.hom.left := by
    rw [hπ]
    change IsClosedImmersion (eR.inv.hom.hom.left ≫ i.hom.hom.left ≫ eG.hom.hom.hom.left)
    infer_instance
  have hsurj : Function.Surjective π := by
    have h1 : IsClosedImmersion (Spec.map (CommRingCat.ofHom (π : C →+* D))) := hcl'
    exact surjective_of_isClosedImmersion (CommRingCat.ofHom (π : C →+* D))
  have hs : Group.IsSolvable (Pt k D k) := by
    have h1 := hi.isSolvable
    exact Group.isSolvable_of_isSolvable_injective (f := (ptPoints eR).toMonoidHom) (ptPoints eR).injective
  exact ⟨D, _, _, eR, π, hπ, hsurj, D, _, _, π, hsurj, rfl, hdom, hs, isNormal_of_rangeFunctor (rangeFunctor_isNormal_of_iso i (grpHom π) eG eR hπ.symm hi.isNormal)⟩

/-- An ideal which defines an integral normal subgroup with solvable group of points defines a smooth connected solvable normal closed subgroup. -/
lemma exists_isConnectedSolvableNormal [Smooth G.X.hom] {C : Type u} [CommRing C] [HopfAlgebra k C] (eG : G ≅ specGrp k C) {J : Ideal C}
    (hJ : HopfRadical.IsSolvableNormal (k := k) J) :
    ∃ (D : Type u) (_ : CommRing D) (_ : HopfAlgebra k D) (π : C →ₐc[k] D), Function.Surjective π ∧ RingHom.ker (π : C →+* D) = J ∧
      IsConnectedSolvableNormal (grpHom π ≫ eG.inv) := by
  obtain ⟨D, _, _, π, hπ, hker, hD, hDs, hDn⟩ := hJ
  have hftC : Algebra.FiniteType k C := finiteType_of_iso eG
  have hft : Algebra.FiniteType k D := Algebra.FiniteType.of_surjective (π : C →ₐ[k] D) hπ
  have i2 : IsIso eG.inv.hom.hom.left := isIso_left_of_grpIso eG.symm
  have hcl₀ : IsClosedImmersion (grpHom π).hom.hom.left := IsClosedImmersion.spec_of_surjective _ hπ
  have hlft : LocallyOfFiniteType (specGrp k D).X.hom := by
    have h6 : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap k D))) := by
      rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
      exact (RingHom.finiteType_algebraMap (A := k) (B := D)).mpr hft
    exact h6
  have hred : IsReduced (specGrp k D).X.left := inferInstanceAs (IsReduced (Spec (.of D)))
  have hirr : IrreducibleSpace (specGrp k D).X.left := inferInstanceAs (IrreducibleSpace (PrimeSpectrum D))
  refine ⟨D, _, _, π, hπ, hker, ?_, ExposeVIA.smooth_of_isReduced (specGrp k D).X, inferInstance, ?_, ?_⟩
  · exact inferInstanceAs (IsClosedImmersion ((grpHom π).hom.hom.left ≫ eG.inv.hom.hom.left))
  · exact Group.isSolvable_of_surjective (f := (ptPoints (Iso.refl (specGrp k D))).toMonoidHom) (ptPoints (Iso.refl (specGrp k D))).surjective
  · refine rangeFunctor_isNormal_of_iso (grpHom π) (grpHom π ≫ eG.inv) eG.symm (Iso.refl _) ?_ (rangeFunctor_isNormal_iff.mpr hDn)
    exact Category.id_comp _

variable [IsAffineHom G.X.hom] [Smooth G.X.hom] [ConnectedSpace G.X.left]

/-- XIX 1.2: a smooth connected affine group scheme `G` over an algebraically closed field has a largest smooth connected solvable normal closed subgroup, the radical.
(SGA also says: it is the reduced identity component of the intersection of the Borel subgroups.) -/
theorem exists_radical : ∃ (R : Grp (Over (Spec (.of k)))) (j : R ⟶ G), IsConnectedSolvableNormal j ∧
    ∀ (U : Grp (Over (Spec (.of k)))) (i : U ⟶ G), IsConnectedSolvableNormal i → ∃ v : U ⟶ R, v ≫ j = i := by
  obtain ⟨C, _, _, ⟨eG⟩⟩ := exists_specGrp_iso (R := CommRingCat.of k) G
  have hft : Algebra.FiniteType k C := finiteType_of_iso eG
  have hdom : IsDomain C := ExposeXII.isDomain_of_specGrp_iso eG
  obtain ⟨J, hJ, hmin⟩ := HopfRadical.exists_solvableRadical k C
  obtain ⟨E, _, _, ρ, hρ, hker, hR⟩ := exists_isConnectedSolvableNormal eG hJ
  refine ⟨specGrp k E, grpHom ρ ≫ eG.inv, hR, fun U i hi ↦ ?_⟩
  obtain ⟨D, _, _, eU, π, hπ, -, hD⟩ := exists_isSolvableNormal eG hi
  obtain ⟨v, hv⟩ := exists_fac_of_ker_le ρ hρ π fun c hc ↦ by
    have h1 : c ∈ J := by
      rw [← hker]
      exact hc
    exact hmin _ hD h1
  refine ⟨eU.hom ≫ v, ?_⟩
  rw [Category.assoc, reassoc_of% hv, hπ, Category.assoc, Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id]

omit [IsAlgClosed k] in
/-- XIX 1.8: a smooth connected affine group is semisimple iff its radical (a largest smooth connected solvable normal closed subgroup) is trivial. -/
theorem isSemisimpleGroup_iff_radical {R : Grp (Over (Spec (.of k)))} {j : R ⟶ G} (hj : IsConnectedSolvableNormal j)
    (hmax : ∀ (U : Grp (Over (Spec (.of k)))) (i : U ⟶ G), IsConnectedSolvableNormal i → ∃ v : U ⟶ R, v ≫ j = i) : IsSemisimpleGroup G ↔ j.hom.hom = 1 := by
  refine ⟨fun h ↦ h.eq_one R j hj, fun h ↦ ⟨inferInstance, inferInstance, inferInstance, fun U i hi ↦ ?_⟩⟩
  obtain ⟨v, hv⟩ := hmax U i hi
  have h1 : i.hom.hom = v.hom.hom ≫ j.hom.hom := congr(($hv).hom.hom).symm
  rw [h1, h, MonObj.comp_one]

omit [IsAlgClosed k] [Smooth G.X.hom] [ConnectedSpace G.X.left] in
/-- A smooth connected unipotent normal subgroup is solvable. -/
lemma IsConnectedUnipotentNormal.isConnectedSolvableNormal {U : Grp (Over (Spec (.of k)))} {i : U ⟶ G} (hi : IsConnectedUnipotentNormal i) : IsConnectedSolvableNormal i := by
  refine ⟨hi.isClosedImmersion, hi.smooth, hi.connectedSpace, ?_, hi.isNormal⟩
  have h2 := hi.isClosedImmersion
  have h3 := hi.smooth
  have haU : IsAffineHom U.X.hom := by
    rw [← Over.w i.hom.hom]
    infer_instance
  obtain ⟨D, _, _, ⟨eU⟩⟩ := exists_specGrp_iso (R := CommRingCat.of k) U
  have hft : Algebra.FiniteType k D := finiteType_of_iso eU
  exact ((ExposeXVII.isUnipotent_iff_hasUnipotentSeries eU).mp hi.isUnipotent).isSolvable _

/-- XIX 1.6.1: a smooth connected affine group is reductive iff its radical is diagonalizable (a torus). -/
theorem isReductiveGroup_iff_radical {R : Grp (Over (Spec (.of k)))} {j : R ⟶ G} (hj : IsConnectedSolvableNormal j)
    (hmax : ∀ (U : Grp (Over (Spec (.of k)))) (i : U ⟶ G), IsConnectedSolvableNormal i → ∃ v : U ⟶ R, v ≫ j = i) : IsReductiveGroup G ↔ IsDiagonalizable R := by
  refine ⟨fun h ↦ h.isDiagonalizable_of_solvable_normal hj, fun h ↦ ⟨inferInstance, inferInstance, inferInstance, fun U i hi ↦ ?_⟩⟩
  obtain ⟨v, hv⟩ := hmax U i hi.isConnectedSolvableNormal
  have h1 : i.hom.hom = v.hom.hom ≫ j.hom.hom := congr(($hv).hom.hom).symm
  have hcl := hi.isClosedImmersion
  have hclj := hj.isClosedImmersion
  have hvcl : IsClosedImmersion v.hom.hom.left := by
    have h2 : IsClosedImmersion (v.hom.hom.left ≫ j.hom.hom.left) := by
      have h3 : v.hom.hom.left ≫ j.hom.hom.left = i.hom.hom.left := congr(($h1.symm).left)
      rw [h3]
      exact hcl
    exact IsClosedImmersion.of_comp_isClosedImmersion v.hom.hom.left j.hom.hom.left
  have hR := isMultiplicativeType_of_isDiagonalizable h
  have hU : IsMultiplicativeType U := isMultiplicativeType_of_isClosedImmersion hR v
  have h2 : 𝟙 U.X = 1 := ExposeXVII.hom_eq_one_of_isUnipotent hU hi.isUnipotent (𝟙 U)
  rw [← Category.id_comp i.hom.hom, h2, MonObj.one_comp]

end Radical

section Quotient

variable {B C D E : Type u} [CommRing B] [HopfAlgebra k B] [CommRing C] [HopfAlgebra k C] [CommRing D] [HopfAlgebra k D] [CommRing E] [HopfAlgebra k E]

/-- Let `B ⊆ C` be Hopf algebras (a quotient `G → G'` of affine groups), `π : C → D` the kernel, and `ρ : B → E` a closed subgroup of `G'`. The preimage `σ : C → W` of this
subgroup. -/
theorem exists_preimage {f : B →ₐc[k] C} (hf : Function.Injective f) {π : C →ₐc[k] D} (hπ : Function.Surjective π)
    (hker : RingHom.ker (π : C →+* D) = Ideal.span (f '' {b | Coalgebra.counit (R := k) b = 0})) {ρ : B →ₐc[k] E} (hρ : Function.Surjective ρ) :
    ∃ (W : Type u) (_ : CommRing W) (_ : HopfAlgebra k W) (σ : C →ₐc[k] W) (f' : E →ₐc[k] W), Function.Surjective σ ∧ Function.Injective f' ∧ (∀ b, f' (ρ b) = σ (f b)) ∧
      (∀ c, σ c = 0 → π c = 0) ∧ (HopfNormal.IsNormal ρ → HopfNormal.IsNormal σ) ∧
      (∀ (A : Type u) [CommRing A] [Algebra k A] (g : Pt k W A), res f' g = 1 → ∃ n : Pt k D A, res σ g = res π n) ∧
      ∀ (A : Type u) [CommRing A] [Algebra k A] (g : Pt k C A) (e : Pt k E A), res f g = res ρ e → ∃ w : Pt k W A, res σ w = g := by
  have hff := faithfullyFlat_of_injective f hf
  let I : Ideal C := (RingHom.ker (ρ : B →+* E)).map (f : B →+* C)
  have hI : I.IsHopfIdeal k := isHopfIdeal_map f ρ
  let W := C ⧸ I
  let σ : C →ₐc[k] W := Bialgebra.Quotient.mkBialgHom I
  have hσ : Function.Surjective σ := Ideal.Quotient.mk_surjective
  have hσ0 (c : C) : σ c = 0 ↔ c ∈ I := Ideal.Quotient.eq_zero_iff_mem
  have hσf (b : B) (hb : ρ b = 0) : σ (f b) = 0 := (hσ0 _).mpr (Ideal.mem_map_of_mem (f : B →+* C) hb)
  have hfπ (b : B) : π (f b) = algebraMap k D (Coalgebra.counit (R := k) b) := by
    have h1 : f (b - algebraMap k B (Coalgebra.counit (R := k) b)) ∈ RingHom.ker (π : C →+* D) := by
      rw [hker]
      exact Ideal.subset_span ⟨_, (by rw [Set.mem_ofPred_eq, map_sub, Bialgebra.counit_algebraMap, sub_self]), rfl⟩
    have h2 : π (f (b - algebraMap k B (Coalgebra.counit (R := k) b))) = 0 := h1
    rw [map_sub, map_sub, sub_eq_zero] at h2
    rw [h2, AlgHomClass.commutes, AlgHomClass.commutes]
  have hIπ (c : C) (hc : σ c = 0) : π c = 0 := by
    have hle : I ≤ RingHom.ker (π : C →+* D) := Ideal.map_le_iff_le_comap.mpr fun b hb ↦ by
      change π (f b) = 0
      rw [hfπ, ← CoalgHomClass.counit_comp_apply ρ, show ρ b = 0 from hb, map_zero, map_zero]
    exact hle ((hσ0 c).mp hc)
  obtain ⟨f', hf'⟩ := HopfRadical.exists_bialgHom_factor ρ hρ (σ.comp f) hσf
  have hf'ρ (b : B) : f' (ρ b) = σ (f b) := congr($hf' b)
  have hf'inj : Function.Injective f' := by
    rw [injective_iff_map_eq_zero]
    intro e he
    obtain ⟨b, rfl⟩ := hρ e
    rw [hf'ρ, hσ0] at he
    let := (f : B →+* C).toAlgebra
    have hffm : Module.FaithfullyFlat B C := hff
    have h1 := Ideal.comap_map_eq_self_of_faithfullyFlat (B := C) (RingHom.ker (ρ : B →+* E))
    have h2 : b ∈ ((RingHom.ker (ρ : B →+* E)).map (algebraMap B C)).comap (algebraMap B C) := he
    rw [h1] at h2
    exact h2
  have hlift (A : Type u) [CommRing A] [Algebra k A] (x : Pt k C A) (e : Pt k E A) (h : res f x = res ρ e) : ∃ w : Pt k W A, res σ w = x := by
    have hx (c : C) (hc : c ∈ RingHom.ker (σ : C →+* W)) : x c = 0 := by
      have hle : I ≤ RingHom.ker (x.ofConv : C →+* A) := Ideal.map_le_iff_le_comap.mpr fun b hb ↦ by
        have h3 : (res f x) b = (res ρ e) b := by rw [h]
        rw [res_apply, res_apply, show ρ b = 0 from hb, map_zero] at h3
        exact h3
      exact hle ((hσ0 c).mp hc)
    refine ⟨WithConv.toConv (AlgHom.liftOfSurjective (σ : C →ₐ[k] W) hσ x.ofConv hx), pt_ext fun c ↦ ?_⟩
    exact AlgHom.liftOfSurjective_apply (σ : C →ₐ[k] W) hσ x.ofConv hx c
  refine ⟨W, inferInstance, inferInstance, σ, f', hσ, hf'inj, hf'ρ, hIπ, fun hρn A _ _ g n ↦ ?_, fun A _ _ g hg ↦ ?_, hlift⟩
  · obtain ⟨n'', hn''⟩ := hρn A (res f g) (res f' n)
    have h1 : res f (res σ n) = res ρ (res f' n) := pt_ext fun b ↦ by
      rw [res_apply, res_apply, res_apply, res_apply, hf'ρ]
    obtain ⟨w, hw⟩ := hlift A (g * res σ n * g⁻¹) n'' (by rw [map_mul, map_mul, map_inv, h1, hn''])
    exact ⟨w, hw.symm⟩
  · have h1 : res f (res σ g) = 1 := by
      have h2 : res f (res σ g) = res ρ (res f' g) := pt_ext fun b ↦ by
        rw [res_apply, res_apply, res_apply, res_apply, hf'ρ]
      rw [h2, hg, map_one]
    have hx (c : C) (hc : c ∈ RingHom.ker (π : C →+* D)) : (res σ g) c = 0 := by
      rw [hker] at hc
      have hle : Ideal.span (f '' {b | Coalgebra.counit (R := k) b = 0}) ≤ RingHom.ker ((res σ g).ofConv : C →+* A) := by
        refine Ideal.span_le.mpr ?_
        rintro _ ⟨b, hb, rfl⟩
        have h3 : (res f (res σ g)) b = algebraMap k A (Coalgebra.counit (R := k) b) := by rw [h1, HopfNormal.one_apply]
        have hb0 : Coalgebra.counit (R := k) b = 0 := hb
        rw [hb0, map_zero] at h3
        exact h3
      exact hle hc
    refine ⟨WithConv.toConv (AlgHom.liftOfSurjective (π : C →ₐ[k] D) hπ (res σ g).ofConv hx), pt_ext fun c ↦ ?_⟩
    exact (AlgHom.liftOfSurjective_apply (π : C →ₐ[k] D) hπ (res σ g).ofConv hx c).symm

variable [IsAlgClosed k]

/-- XIX 1.8 for the algebras of functions: let `B ⊆ C` be Hopf algebras (a quotient of an integral affine group `G`), such that the kernel of the quotient is the radical of `G`.
Then every integral normal solvable subgroup of the quotient is trivial. -/
theorem counit_eq_of_solvable_quotient [Algebra.FiniteType k C] [IsDomain C] {f : B →ₐc[k] C} (hf : Function.Injective f) {π : C →ₐc[k] D} (hπ : Function.Surjective π)
    (hker : RingHom.ker (π : C →+* D) = Ideal.span (f '' {b | Coalgebra.counit (R := k) b = 0})) (hDs : Group.IsSolvable (Pt k D k))
    (hmin : ∀ J, HopfRadical.IsSolvableNormal (k := k) J → RingHom.ker (π : C →+* D) ≤ J) {ρ : B →ₐc[k] E} (hρ : Function.Surjective ρ) [IsDomain E]
    (hEs : Group.IsSolvable (Pt k E k)) (hρn : HopfNormal.IsNormal ρ) (b : B) : ρ b = algebraMap k E (Coalgebra.counit (R := k) b) := by
  obtain ⟨W, _, _, σ, f', hσ, hf'inj, hf'ρ, hIπ, hσn, hσker, -⟩ := exists_preimage hf hπ hker hρ
  have hftW : Algebra.FiniteType k W := Algebra.FiniteType.of_surjective (σ : C →ₐ[k] W) hσ
  have hff' := faithfullyFlat_of_injective f' hf'inj
  have hfπ (b : B) : π (f b) = algebraMap k D (Coalgebra.counit (R := k) b) := by
    have h1 : f (b - algebraMap k B (Coalgebra.counit (R := k) b)) ∈ RingHom.ker (π : C →+* D) := by
      rw [hker]
      exact Ideal.subset_span ⟨_, (by rw [Set.mem_ofPred_eq, map_sub, Bialgebra.counit_algebraMap, sub_self]), rfl⟩
    have h2 : π (f (b - algebraMap k B (Coalgebra.counit (R := k) b))) = 0 := h1
    rw [map_sub, map_sub, sub_eq_zero] at h2
    rw [h2, AlgHomClass.commutes, AlgHomClass.commutes]
  -- the points of the preimage form a solvable group
  have hWs : Group.IsSolvable (Pt k W k) := by
    have h1 : Group.IsSolvable (MonoidHom.range (res π : Pt k D k →* Pt k C k)) := Group.isSolvable_of_surjective (f := (res π : Pt k D k →* Pt k C k).rangeRestrict)
      (MonoidHom.rangeRestrict_surjective _)
    let K := (res f' : Pt k W k →* Pt k E k).ker
    have h2 : Group.IsSolvable K := by
      let κ : K →* MonoidHom.range (res π : Pt k D k →* Pt k C k) := ((res σ : Pt k W k →* Pt k C k).comp K.subtype).codRestrict _ fun g ↦ by
        obtain ⟨n, hn⟩ := hσker k g.1 g.2
        exact ⟨n, hn.symm⟩
      refine Group.isSolvable_of_isSolvable_injective (f := κ) fun x y hxy ↦ ?_
      exact Subtype.ext (HopfRadical.res_injective hσ (congrArg Subtype.val hxy))
    refine Group.isSolvable_of_ker_le_range K.subtype (res f' : Pt k W k →* Pt k E k) ?_
    rw [Subgroup.range_subtype]
  -- the reduced identity component of the preimage is in the radical
  obtain ⟨P, hP, hPh⟩ := HopfRadical.exists_identityPrime k W
  let τ : W →ₐc[k] W ⧸ P := Bialgebra.Quotient.mkBialgHom P
  have hτ : Function.Surjective τ := Ideal.Quotient.mk_surjective
  have hPp : P.IsPrime := hP.1.1.1
  have hle : RingHom.ker (π : C →+* D) ≤ RingHom.ker ((τ.comp σ : C →ₐc[k] W ⧸ P) : C →+* W ⧸ P) :=
    hmin _ ⟨W ⧸ P, inferInstance, inferInstance, τ.comp σ, hτ.comp hσ, rfl, Ideal.Quotient.isDomain P,
      Group.isSolvable_of_isSolvable_injective (f := (res τ : Pt k (W ⧸ P) k →* Pt k W k)) (HopfRadical.res_injective hτ), HopfRadical.isNormal_identityPrime hσ (hσn hρn) hP⟩
  -- the functions on `E` which are zero at `1` are in a minimal prime
  have hzero (b : B) (hb : Coalgebra.counit (R := k) b = 0) : ρ b = 0 := by
    by_contra hne
    have h1 : f b ∈ RingHom.ker (π : C →+* D) := by
      change π (f b) = 0
      rw [hfπ, hb, map_zero]
    have h2 : f' (ρ b) ∈ P := by
      rw [hf'ρ]
      exact Ideal.Quotient.eq_zero_iff_mem.mp (hle h1)
    let := (f' : E →+* W).toAlgebra
    have hflm : Module.Flat E W := hff'.flat
    have h3 : IsSMulRegular W (f' (ρ b)) := IsSMulRegular.of_flat (R := E) (S := W) (IsSMulRegular.of_ne_zero hne)
    refine Set.disjoint_left.mp (Ideal.disjoint_nonZeroDivisors_of_mem_minimalPrimes hP.1) h2 ?_
    refine mem_nonZeroDivisors_iff_right.mpr fun z hz ↦ h3 ?_
    change f' (ρ b) * z = f' (ρ b) * 0
    rw [mul_zero, mul_comm, hz]
  have h1 := hzero (b - algebraMap k B (Coalgebra.counit (R := k) b)) (by rw [map_sub, Bialgebra.counit_algebraMap, sub_self])
  rw [map_sub, AlgHomClass.commutes, sub_eq_zero] at h1
  exact h1

/-- XIX 1.8: let `G` be a smooth connected affine group scheme over an algebraically closed field. There is a semisimple group `Q` and a faithfully flat homomorphism `q : G ⟶ Q` whose
kernel is the radical `R` of `G`. So `G / rad(G)` is semisimple. -/
theorem exists_semisimple_quotient {G : Grp (Over (Spec (.of k)))} [IsAffineHom G.X.hom] [Smooth G.X.hom] [ConnectedSpace G.X.left] :
    ∃ (R Q : Grp (Over (Spec (.of k)))) (j : R ⟶ G) (q : G ⟶ Q), IsConnectedSolvableNormal j ∧
      (∀ (U : Grp (Over (Spec (.of k)))) (i : U ⟶ G), IsConnectedSolvableNormal i → ∃ v : U ⟶ R, v ≫ j = i) ∧ IsSemisimpleGroup Q ∧ Flat q.hom.hom.left ∧
      Surjective q.hom.hom.left ∧ IsPullback j.hom.hom (toUnit R.X) q.hom.hom η[Q.X] := by
  obtain ⟨C, _, _, ⟨eG⟩⟩ := exists_specGrp_iso (R := CommRingCat.of k) G
  have hft : Algebra.FiniteType k C := finiteType_of_iso eG
  have hdom : IsDomain C := ExposeXII.isDomain_of_specGrp_iso eG
  obtain ⟨J, hJ, hmin⟩ := HopfRadical.exists_solvableRadical k C
  obtain ⟨D, _, _, π, hπ, rfl, hD, hDs, hDn⟩ := hJ
  obtain ⟨B, _, _, f, hf, -, hker⟩ := HopfNormal.exists_hopfAlgebra_quotient hDn
  have hff := faithfullyFlat_of_injective f hf
  have hftB : Algebra.FiniteType k B := ExposeVIB.finiteType_of_injective f hf
  have hdomB : IsDomain B := hf.isDomain (f : B →+* C)
  let q : G ⟶ specGrp k B := eG.hom ≫ grpHom f
  have hi1 := isIso_left_of_grpIso eG
  have hi2 : IsIso eG.inv.hom.hom.left := isIso_left_of_grpIso eG.symm
  have hcompG : eG.inv.hom.hom ≫ eG.hom.hom.hom = 𝟙 _ := congr(($(eG.inv_hom_id)).hom.hom)
  have hflat₀ : Flat (grpHom f).hom.hom.left := by
    have h1 : Flat (Spec.map (CommRingCat.ofHom (f : B →+* C))) := by
      rw [HasRingHomProperty.Spec_iff (P := @Flat)]
      exact hff.flat
    exact h1
  have hsurj₀ : Surjective (grpHom f).hom.hom.left := ⟨(RingHom.FaithfullyFlat.iff_flat_and_comap_surjective.mp hff).2⟩
  have hqf : Flat q.hom.hom.left := inferInstanceAs (Flat (eG.hom.hom.hom.left ≫ (grpHom f).hom.hom.left))
  have hqs : Surjective q.hom.hom.left := inferInstanceAs (Surjective (eG.hom.hom.hom.left ≫ (grpHom f).hom.hom.left))
  -- the radical as a group scheme
  obtain ⟨D', _, _, π₂, hπ₂, hker₂, hR₂⟩ := exists_isConnectedSolvableNormal eG (J := RingHom.ker (π : C →+* D))
    ⟨D, inferInstance, inferInstance, π, hπ, rfl, hD, hDs, hDn⟩
  have hker₂' : RingHom.ker (π₂ : C →+* D') = Ideal.span (f '' {b | Coalgebra.counit (R := k) b = 0}) := hker₂.trans hker
  let j₂ : specGrp k D' ⟶ G := grpHom π₂ ≫ eG.inv
  have hP₂ : IsPullback j₂.hom.hom (toUnit (specGrp k D').X) q.hom.hom η[(specGrp k B).X] := by
    refine IsPullback.of_iso (ExposeVIA.isPullback_grpHom hπ₂ hker₂') (Iso.refl _) ((Grp.forget _).mapIso eG).symm (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
    · change (grpHom π₂).hom.hom ≫ eG.inv.hom.hom = 𝟙 _ ≫ (grpHom π₂).hom.hom ≫ eG.inv.hom.hom
      rw [Category.id_comp]
    · exact toUnit_unique _ _
    · change (grpHom f).hom.hom ≫ 𝟙 _ = eG.inv.hom.hom ≫ eG.hom.hom.hom ≫ (grpHom f).hom.hom
      rw [reassoc_of% hcompG, Category.comp_id]
    · change _ ≫ 𝟙 _ = 𝟙 _ ≫ _
      rw [Category.comp_id, Category.id_comp]
  -- the quotient is smooth and connected
  have haQ : IsAffineHom (specGrp k B).X.hom := inferInstanceAs (IsAffineHom (Spec.map _))
  have hlft : LocallyOfFiniteType (specGrp k B).X.hom := by
    have h6 : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap k B))) := by
      rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
      exact (RingHom.finiteType_algebraMap (A := k) (B := B)).mpr hftB
    exact h6
  have hred : IsReduced (specGrp k B).X.left := inferInstanceAs (IsReduced (Spec (.of B)))
  have hsmQ : Smooth (specGrp k B).X.hom := ExposeVIA.smooth_of_isReduced (specGrp k B).X
  have hirr : IrreducibleSpace (specGrp k B).X.left := inferInstanceAs (IrreducibleSpace (PrimeSpectrum B))
  refine ⟨specGrp k D', specGrp k B, j₂, q, hR₂, fun U i hi ↦ ?_, ⟨haQ, hsmQ, inferInstance, fun U i hi ↦ ?_⟩, hqf, hqs, hP₂⟩
  · obtain ⟨D₁, _, _, eU, π₁, hπ₁, -, hD₁⟩ := exists_isSolvableNormal eG hi
    obtain ⟨v, hv⟩ := ExposeVIA.exists_fac_of_ker_le π₂ hπ₂ π₁ fun c hc ↦ by
      have h1 : c ∈ RingHom.ker (π : C →+* D) := by
        rw [← hker₂]
        exact hc
      exact hmin _ hD₁ h1
    refine ⟨eU.hom ≫ v, ?_⟩
    rw [Category.assoc, reassoc_of% hv, hπ₁, Category.assoc, Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id]
  · obtain ⟨E, _, _, eU, ρ, hρ, hρs, hE⟩ := exists_isSolvableNormal (Iso.refl (specGrp k B)) hi
    obtain ⟨E', _, _, ρ', hρ's, hρ'k, hE'd, hE's, hE'n⟩ := hE
    have htriv (b : B) : ρ' b = algebraMap k E' (Coalgebra.counit (R := k) b) := counit_eq_of_solvable_quotient hf hπ hker hDs hmin hρ's hE's hE'n b
    have h1 : res ρ (gen k E) = 1 := pt_ext fun b ↦ by
      have h2 : b - algebraMap k B (Coalgebra.counit (R := k) b) ∈ RingHom.ker (ρ : B →+* E) := by
        rw [← hρ'k]
        change ρ' (b - algebraMap k B (Coalgebra.counit (R := k) b)) = 0
        rw [map_sub, htriv b, AlgHomClass.commutes, sub_self]
      have h3 : ρ (b - algebraMap k B (Coalgebra.counit (R := k) b)) = 0 := h2
      rw [map_sub, sub_eq_zero] at h3
      rw [HopfNormal.one_apply]
      exact h3.trans (AlgHomClass.commutes ρ _)
    have h2 : (grpHom ρ).hom.hom = 1 := by
      have h3 := congrArg (ptEquiv (k := k) (C := B) E) h1
      rw [← ptEquiv_res, map_one] at h3
      have h4 : ptEquiv E (gen k E) = 𝟙 (specGrp k E).X := Over.OverMorphism.ext (Spec.map_id _)
      rw [h4] at h3
      exact (Category.id_comp _).symm.trans h3
    have hρ' : (grpHom ρ).hom.hom = eU.inv.hom.hom ≫ i.hom.hom ≫ 𝟙 _ := congr(($hρ).hom.hom)
    have hcU : eU.hom.hom.hom ≫ eU.inv.hom.hom = 𝟙 _ := congr(($(eU.hom_inv_id)).hom.hom)
    have h3 : i.hom.hom = eU.hom.hom.hom ≫ (grpHom ρ).hom.hom := by
      rw [hρ', Category.comp_id, reassoc_of% hcU]
    rw [h3, h2, MonObj.comp_one]

end Quotient

end SGA.SGA3.ExposeXIX
