/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.CommAlg.HopfUnipotentExtension
import SGA.SGA3.ExposeXVII.UnipotentCriterion

/-!
# SGA 3, Exposé XVII, 1.2, 2.2, 2.4, 3.2, 3.4 and 3.5 for unipotent groups over any field

`G` is an affine group scheme of finite type over a field `k`. It is unipotent (1.3, `IsUnipotent`) if it has a unipotent series over some algebraically closed extension
of `k`. (By 2.1, a unipotent group is affine; this is not proved here.)

* `isUnipotent_iff_isCounipotent`: 3.5, (i) ⇔ (vi), in the form "every nonzero subspace of the functions which is stable under translations contains `1`".
* `isUnipotent_iff_hasUnipotentSeries`: the series exists over `k`.
* `isUnipotent_iff_exists_unitriangular`: 3.5, (i) ⇔ (v).
* `isUnipotent_baseChange_iff`, `hasUnipotentSeries_baseChange_iff`: 1.2 and 2.2 (i).
* `IsUnipotent.subgroup`, `IsUnipotent.quotient`, `isUnipotent_of_extension`: 2.2 (ii), (iii), (iv).
* `IsUnipotent.exists_invariant`, `IsUnipotent.exists_flag`: 3.2, 3.4.
* `IsUnipotent.eq_one_of_isGroupLikeElem`: 2.4 (ii) for homomorphisms to the multiplicative group.
-/

set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory TensorProduct
open MonObj SGA.SGA3.ExposeVIII SGA.SGA3.ExposeIX SGA.SGA3.ExposeXI GroupScheme GroupPoints HopfUnipotent Coalgebra
open SGA.SGA3.ExposeVIA (grpHom baseChangeSpecGrp surjective_of_isClosedImmersion exists_grpHom_eq injective_of_isSchemeTheoreticallyDominant)

namespace SGA.SGA3.ExposeXVII

variable {k : Type u} [Field k]

lemma isIso_left_of_grpIso {S : Scheme.{u}} {G H : Grp (Over S)} (e : G ≅ H) : IsIso e.hom.hom.hom.left := by
  have : IsIso e.hom.hom.hom := inferInstanceAs (IsIso ((Grp.forget _).mapIso e).hom)
  exact inferInstanceAs (IsIso ((Over.forget _).map e.hom.hom.hom))

/-- Series are invariant under isomorphism. -/
lemma HasUnipotentSeries.of_iso {S : Scheme.{u}} {G H : Grp (Over S)} (hG : HasUnipotentSeries G) (e : H ≅ G) : HasUnipotentSeries H := by
  have := isIso_left_of_grpIso e
  exact hG.subgroup H e.hom inferInstance

/-- The functions on an affine group of finite type are a finitely generated algebra. -/
lemma finiteType_of_iso {G : Grp (Over (Spec (.of k)))} [LocallyOfFiniteType G.X.hom] {C : Type u} [CommRing C] [HopfAlgebra k C] (e : G ≅ specGrp k C) :
    Algebra.FiniteType k C := by
  have hiso : IsIso e.inv.hom.hom.left := isIso_left_of_grpIso e.symm
  have h1 : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap k C))) := by
    have h2 : e.inv.hom.hom.left ≫ G.X.hom = (specGrp k C).X.hom := Over.w _
    have : LocallyOfFiniteType (specGrp k C).X.hom := by
      rw [← h2]
      infer_instance
    exact this
  rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)] at h1
  exact (RingHom.finiteType_algebraMap (A := k) (B := C)).mp h1

section Functions

variable {G : Grp (Over (Spec (.of k)))} {C : Type u} [CommRing C] [HopfAlgebra k C] [Algebra.FiniteType k C] (e : G ≅ specGrp k C)

include e

/-- A group has a unipotent series over an extension `K` of `k` iff it has one over `k`. (XVII 1.2 for any extension of fields, affine groups.) -/
theorem hasUnipotentSeries_baseChange_iff (K : Type u) [Field K] [Algebra k K] :
    HasUnipotentSeries ((GroupScheme.baseChange (specBase k K)).obj G) ↔ HasUnipotentSeries G := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.baseChange _⟩
  let e' : (GroupScheme.baseChange (specBase k K)).obj G ≅ specGrp K (K ⊗[k] C) :=
    (GroupScheme.baseChange (specBase k K)).mapIso e ≪≫ (baseChangeSpecGrp k K C).symm
  exact (hasUnipotentSeries_iff_isCounipotent e).mpr (isCounipotent_of_baseChange (h.isCounipotent (K ⊗[k] C) e'))

/-- XVII 3.5, (i) ⇔ (vi): an affine group of finite type over a field is unipotent iff every nonzero subspace of the functions which is stable under translations
contains `1`. (The condition on all representations is `IsUnipotent.exists_invariant`.) -/
theorem isUnipotent_iff_isCounipotent : IsUnipotent G ↔ IsCounipotent k C := by
  constructor
  · rintro ⟨K, _, _, _, h⟩
    exact (hasUnipotentSeries_iff_isCounipotent e).mp ((hasUnipotentSeries_baseChange_iff e K).mp h)
  · intro h
    exact ⟨AlgebraicClosure k, inferInstance, inferInstance, inferInstance, ((hasUnipotentSeries_iff_isCounipotent e).mpr h).baseChange _⟩

/-- XVII 3.5, (i) ⇔ (ii'): a unipotent group has a series over `k` whose quotients are subgroups of `𝔾_a`. (In SGA's (ii) the quotients are `𝔾_a`, `α_p` or a twisted
`(ℤ/p)ʳ`.) -/
theorem isUnipotent_iff_hasUnipotentSeries : IsUnipotent G ↔ HasUnipotentSeries G :=
  (isUnipotent_iff_isCounipotent e).trans (hasUnipotentSeries_iff_isCounipotent e).symm

/-- XVII 3.5, (i) ⇔ (v): an affine group of finite type over a field is unipotent iff it is a closed subgroup of a group of unitriangular matrices: the functions are
generated by the entries of a unitriangular matrix `a` with `Δ(a_ij) = ∑ a_il ⊗ a_lj`. -/
theorem isUnipotent_iff_exists_unitriangular : IsUnipotent G ↔
    ∃ (n : ℕ) (a : Matrix (Fin n) (Fin n) C), (∀ i j, comul (R := k) (a i j) = ∑ l, a i l ⊗ₜ[k] a l j) ∧ (∀ i, a i i = 1) ∧ (∀ i j, j < i → a i j = 0) ∧
      Algebra.adjoin k (Set.range fun p : Fin n × Fin n ↦ a p.1 p.2) = ⊤ :=
  (isUnipotent_iff_isCounipotent e).trans isCounipotent_iff_exists_unitriangular

/-- XVII 2.2 (i): for an extension `K` of `k`, the group `G_K` is unipotent iff `G` is. -/
theorem isUnipotent_baseChange_iff (K : Type u) [Field K] [Algebra k K] : IsUnipotent ((GroupScheme.baseChange (specBase k K)).obj G) ↔ IsUnipotent G := by
  let e' : (GroupScheme.baseChange (specBase k K)).obj G ≅ specGrp K (K ⊗[k] C) :=
    (GroupScheme.baseChange (specBase k K)).mapIso e ≪≫ (baseChangeSpecGrp k K C).symm
  rw [isUnipotent_iff_hasUnipotentSeries e', isUnipotent_iff_hasUnipotentSeries e, hasUnipotentSeries_baseChange_iff e]

variable (hG : IsUnipotent G)

include hG

/-- XVII 3.2, 3.5 (i) ⇒ (vi): a nonzero finite dimensional representation of a unipotent group has a nonzero invariant vector. The representation is given by a comodule
`ρ : V → V ⊗ C`. (SGA: any dimension.) -/
theorem IsUnipotent.exists_invariant {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V] [Nontrivial V] (ρ : V →ₗ[k] V ⊗[k] C)
    (hρ : ∀ v, TensorProduct.assoc k V C C (ρ.rTensor C (ρ v)) = (Coalgebra.comul (R := k) (A := C)).lTensor V (ρ v))
    (hε : ∀ v, TensorProduct.rid k V ((Coalgebra.counit (R := k) (A := C)).lTensor V (ρ v)) = v) : ∃ v : V, v ≠ 0 ∧ ρ v = v ⊗ₜ[k] 1 :=
  HopfUnipotent.exists_invariant ((isUnipotent_iff_isCounipotent e).mp hG) ρ hρ hε

/-- XVII 3.4: a finite dimensional representation of a unipotent group has a basis `b` such that `ρ(b_j) - b_j ⊗ 1` is in `V_j ⊗ C`, where `V_j` is generated by the `b_i`
with `i < j`. -/
theorem IsUnipotent.exists_flag {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V] (ρ : V →ₗ[k] V ⊗[k] C)
    (hρ : ∀ v, TensorProduct.assoc k V C C (ρ.rTensor C (ρ v)) = (Coalgebra.comul (R := k) (A := C)).lTensor V (ρ v))
    (hε : ∀ v, TensorProduct.rid k V ((Coalgebra.counit (R := k) (A := C)).lTensor V (ρ v)) = v) :
    ∃ b : Module.Basis (Fin (Module.finrank k V)) k V, ∀ j, ρ (b j) - b j ⊗ₜ[k] 1 ∈ tensorSub (Submodule.span k (b '' {i | i < j})) C :=
  HopfUnipotent.exists_flag ((isUnipotent_iff_isCounipotent e).mp hG) _ ρ hρ hε rfl

/-- XVII 2.4 (ii), for homomorphisms to the multiplicative group: a unipotent group has no characters. -/
theorem IsUnipotent.eq_one_of_isGroupLikeElem {g : C} (hg : IsGroupLikeElem k g) : g = 1 :=
  ((isUnipotent_iff_isCounipotent e).mp hG).eq_one_of_isGroupLikeElem hg

end Functions

section Groups

variable {G H : Grp (Over (Spec (.of k)))} [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]

omit [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] in
/-- XVII 2.2 (ii): closed subgroups of unipotent groups are unipotent. -/
theorem IsUnipotent.subgroup (hG : IsUnipotent G) (i : H ⟶ G) [IsClosedImmersion i.hom.hom.left] : IsUnipotent H := by
  obtain ⟨K, _, _, _, h⟩ := hG
  refine ⟨K, _, inferInstance, inferInstance, h.subgroup _ ((GroupScheme.baseChange (specBase k K)).map i) ?_⟩
  exact MorphismProperty.of_isPullback (P := @IsClosedImmersion) (isPullback_pullback_map_left (specBase k K) i.hom.hom) inferInstance

/-- XVII 2.2 (iii): quotients of unipotent groups are unipotent: if `u : G ⟶ H` is schematically dominant (for example faithfully flat) and `G` is unipotent, then so is
`H`. (`G` and `H` affine of finite type.) -/
theorem IsUnipotent.quotient [IsAffineHom H.X.hom] [LocallyOfFiniteType H.X.hom] (hG : IsUnipotent G) (u : G ⟶ H) [IsSchemeTheoreticallyDominant u.hom.hom.left] :
    IsUnipotent H := by
  obtain ⟨C, _, _, ⟨eG⟩⟩ := exists_specGrp_iso (R := CommRingCat.of k) G
  obtain ⟨B, _, _, ⟨eH⟩⟩ := exists_specGrp_iso (R := CommRingCat.of k) H
  have := finiteType_of_iso eG
  have := finiteType_of_iso eH
  obtain ⟨f, hf⟩ := exists_grpHom_eq (eG.inv ≫ u ≫ eH.hom)
  have i1 : IsIso eG.inv.hom.hom.left := isIso_left_of_grpIso eG.symm
  have i2 := isIso_left_of_grpIso eH
  have hd : IsSchemeTheoreticallyDominant (grpHom f).hom.hom.left := by
    rw [hf]
    change IsSchemeTheoreticallyDominant (eG.inv.hom.hom.left ≫ u.hom.hom.left ≫ eH.hom.hom.hom.left)
    infer_instance
  have hd' : IsSchemeTheoreticallyDominant (Spec.map (CommRingCat.ofHom (f : B →+* C))) := hd
  have hinj : Function.Injective f := injective_of_isSchemeTheoreticallyDominant (CommRingCat.ofHom (f : B →+* C))
  exact (isUnipotent_iff_isCounipotent eH).mpr (((isUnipotent_iff_isCounipotent eG).mp hG).of_injective f hinj)

/-- XVII 2.2 (iv): an extension of a unipotent group by a unipotent group is unipotent. Let `q : G ⟶ Q` be a faithfully flat homomorphism with kernel `N`. If `N` and `Q` are
unipotent, then so is `G`. (All groups affine of finite type.) -/
theorem isUnipotent_of_extension {N Q : Grp (Over (Spec (.of k)))} [IsAffineHom N.X.hom] [LocallyOfFiniteType N.X.hom] [IsAffineHom Q.X.hom]
    [LocallyOfFiniteType Q.X.hom] (i : N ⟶ G) (q : G ⟶ Q) (hN : IsPullback i.hom.hom (toUnit N.X) q.hom.hom η[Q.X]) [Flat q.hom.hom.left] [Surjective q.hom.hom.left]
    (hNu : IsUnipotent N) (hQu : IsUnipotent Q) : IsUnipotent G := by
  obtain ⟨C, _, _, ⟨eG⟩⟩ := exists_specGrp_iso (R := CommRingCat.of k) G
  obtain ⟨B, _, _, ⟨eQ⟩⟩ := exists_specGrp_iso (R := CommRingCat.of k) Q
  obtain ⟨D, _, _, ⟨eN⟩⟩ := exists_specGrp_iso (R := CommRingCat.of k) N
  have := finiteType_of_iso eG
  have := finiteType_of_iso eQ
  have := finiteType_of_iso eN
  obtain ⟨f, hf⟩ := exists_grpHom_eq (eG.inv ≫ q ≫ eQ.hom)
  obtain ⟨π, hπ⟩ := exists_grpHom_eq (eN.inv ≫ i ≫ eG.hom)
  have i1 : IsIso eG.inv.hom.hom.left := isIso_left_of_grpIso eG.symm
  have i2 := isIso_left_of_grpIso eQ
  have hff : (f : B →+* C).FaithfullyFlat := by
    rw [RingHom.FaithfullyFlat.iff_flat_and_comap_surjective]
    have e : (grpHom f).hom.hom.left = eG.inv.hom.hom.left ≫ q.hom.hom.left ≫ eQ.hom.hom.hom.left := by
      rw [hf]
      rfl
    have h1 : Flat (Spec.map (CommRingCat.ofHom (f : B →+* C))) := by
      change Flat (grpHom f).hom.hom.left
      rw [e]
      infer_instance
    have h2 : Surjective (Spec.map (CommRingCat.ofHom (f : B →+* C))) := by
      change Surjective (grpHom f).hom.hom.left
      rw [e]
      infer_instance
    rw [HasRingHomProperty.Spec_iff (P := @Flat)] at h1
    exact ⟨h1, h2.surj⟩
  refine (isUnipotent_iff_isCounipotent eG).mpr (isCounipotent_of_extension f hff.injective π ((isUnipotent_iff_isCounipotent eQ).mp hQu)
    ((isUnipotent_iff_isCounipotent eN).mp hNu) fun c hc ↦ ?_)
  -- an invariant function is equal on the two maps from `G ×_Q G`
  refine HopfFlat.mem_range_of_invariant f hff c ?_
  -- the kernel of `C → D` is generated by the functions on `Q` which are zero at `1`
  have hker (z : C) (hz : π z = 0) : z ∈ Ideal.span (f '' {b | counit (R := k) b = 0}) := by
    let I : Ideal C := Ideal.span (f '' {b | counit (R := k) b = 0})
    let p : HopfNormal.Pt k C (C ⧸ I) := WithConv.toConv (Ideal.Quotient.mkₐ k I)
    let T : Over (Spec (.of k)) := (Spec (.of (C ⧸ I))).asOver (Spec (.of k))
    let y : T ⟶ (specGrp k C).X := ExposeVIA.ptEquiv (C ⧸ I) p
    have hp : HopfNormal.res f p = 1 := HopfNormal.pt_ext fun b ↦ by
      rw [HopfNormal.res_apply, HopfNormal.one_apply]
      have h1 : f (b - algebraMap k B (counit (R := k) b)) ∈ I :=
        Ideal.subset_span ⟨_, (by rw [Set.mem_ofPred_eq, map_sub, Bialgebra.counit_algebraMap, sub_self]), rfl⟩
      have h2 : p.ofConv (f (b - algebraMap k B (counit (R := k) b))) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr h1
      rw [map_sub, map_sub, sub_eq_zero, AlgHomClass.commutes, AlgHomClass.commutes] at h2
      exact h2
    have hy : y ≫ (grpHom f).hom.hom = 1 := by
      rw [ExposeVIA.ptEquiv_res, hp, map_one]
    have hf' : (grpHom f).hom.hom = eG.inv.hom.hom ≫ q.hom.hom ≫ eQ.hom.hom.hom := congr(($hf).hom.hom)
    have hπ' : (grpHom π).hom.hom = eN.inv.hom.hom ≫ i.hom.hom ≫ eG.hom.hom.hom := congr(($hπ).hom.hom)
    have hcG : eG.inv.hom.hom ≫ eG.hom.hom.hom = 𝟙 _ := congr(($(eG.inv_hom_id)).hom.hom)
    have hcN : eN.hom.hom.hom ≫ eN.inv.hom.hom = 𝟙 _ := congr(($(eN.hom_inv_id)).hom.hom)
    have hcQ : eQ.hom.hom.hom ≫ eQ.inv.hom.hom = 𝟙 _ := congr(($(eQ.hom_inv_id)).hom.hom)
    have hy' : (y ≫ eG.inv.hom.hom) ≫ q.hom.hom = toUnit T ≫ η[Q.X] := by
      have h1 : ((y ≫ eG.inv.hom.hom) ≫ q.hom.hom) ≫ eQ.hom.hom.hom = 1 := by
        rw [← hy, hf']
        simp only [Category.assoc]
      have h2 := congrArg (· ≫ eQ.inv.hom.hom) h1
      rw [← Hom.one_def]
      refine Eq.trans ?_ (h2.trans (MonObj.one_comp _))
      rw [Category.assoc _ eQ.hom.hom.hom, hcQ, Category.comp_id]
    let l : T ⟶ N.X := hN.lift (y ≫ eG.inv.hom.hom) (toUnit T) hy'
    have hl : l ≫ i.hom.hom = y ≫ eG.inv.hom.hom := hN.lift_fst _ _ _
    obtain ⟨ψ, hψ⟩ := (ExposeVIA.ptEquiv (k := k) (C := D) (C ⧸ I)).surjective (l ≫ eN.hom.hom.hom)
    have h1 : ExposeVIA.ptEquiv (C ⧸ I) (HopfNormal.res π ψ) = y := by
      rw [← ExposeVIA.ptEquiv_res, hψ, hπ', Category.assoc, reassoc_of% hcN, reassoc_of% hl, hcG, Category.comp_id]
    have h2 : HopfNormal.res π ψ = p := (ExposeVIA.ptEquiv (k := k) (C := C) (C ⧸ I)).injective h1
    have h3 : (HopfNormal.res π ψ) z = 0 := by rw [HopfNormal.res_apply, hz, map_zero]
    rw [h2] at h3
    exact Ideal.Quotient.eq_zero_iff_mem.mp h3
  have h1 : (π : C →ₐ[k] D).toLinearMap.lTensor C (comul (R := k) c - c ⊗ₜ[k] 1) = 0 := by
    rw [map_sub, hc, LinearMap.lTensor_tmul, sub_eq_zero]
    exact congrArg _ (map_one π).symm
  have hex : Function.Exact (LinearMap.ker (π : C →ₐ[k] D).toLinearMap).subtype (π : C →ₐ[k] D).toLinearMap :=
    fun y ↦ ⟨fun hy ↦ ⟨⟨y, hy⟩, rfl⟩, fun ⟨z, hz⟩ ↦ hz ▸ z.2⟩
  obtain ⟨w, hw⟩ := (Module.Flat.lTensor_exact C hex _).mp h1
  rw [← hw]
  clear hw
  induction w using TensorProduct.induction_on with
  | zero =>
    rw [map_zero]
    exact zero_mem _
  | add a b ha hb =>
    rw [map_add]
    exact add_mem ha hb
  | tmul a z =>
    rw [LinearMap.lTensor_tmul]
    have h2 : a ⊗ₜ[k] (z : C) = (a ⊗ₜ[k] (1 : C)) * ((1 : C) ⊗ₜ[k] (z : C)) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, _root_.mul_one, _root_.one_mul]
    change a ⊗ₜ[k] (z : C) ∈ _
    rw [h2]
    refine Ideal.mul_mem_left _ _ ?_
    have h3 : Ideal.span (f '' {b | counit (R := k) b = 0}) ≤ (Ideal.span (Set.range fun b : RingHom.ker (Bialgebra.counitAlgHom k B) ↦ (1 : C) ⊗ₜ[k] f b.1)).comap
        (Algebra.TensorProduct.includeRight : C →ₐ[k] C ⊗[k] C) := by
      refine Ideal.span_le.mpr ?_
      rintro _ ⟨b, hb, rfl⟩
      exact Ideal.subset_span ⟨⟨b, hb⟩, rfl⟩
    exact h3 (hker z z.2)

end Groups

end SGA.SGA3.ExposeXVII
