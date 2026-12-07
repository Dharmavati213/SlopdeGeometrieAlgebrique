/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.CommAlg.HopfCommutativeField
import SGA.SGA3.ExposeIX.Descent
import SGA.SGA3.ExposeVIB.AffineQuotients
import SGA.SGA3.ExposeXI.CompleteLifting
import SGA.SGA3.ExposeXVII.UnipotentGroups

/-!
# SGA 3, Exposé XVII, 7.2.1: commutative affine groups over a field

Let `G` be a commutative affine group scheme over a field `k`.

* `exists_multiplicative_kernel`: there is a faithfully flat homomorphism `q : G ⟶ Q` to an affine group whose functions are counipotent, and its kernel `M` is of
  multiplicative type. No finiteness is needed.
* `exists_largest_multiplicative_subgroup`: 7.2.1 a). If `G` is of finite type, `G / M = Q` is unipotent, and every homomorphism from a group of multiplicative type to `G`, over
  any base, factors through `M`.

The proof does not use Exposé XVII, Nos. 4–6. The functions on `Q` are the functions `c` on `G` such that `Δ(c) - c ⊗ 1` is in `F ⊗ C` for a smaller space `F` of such
functions (`Foundations/CommAlg/HopfCommutative`).
-/

set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory TensorProduct
open MonObj SGA.SGA3.ExposeVIII SGA.SGA3.ExposeIX SGA.SGA3.ExposeXI GroupScheme GroupPoints HopfUnipotent Coalgebra
open SGA.SGA3.ExposeVIA (grpHom baseChangeSpecGrp isPullback_grpHom faithfullyFlat_of_injective)

namespace SGA.SGA3.ExposeXVII

section General

variable {S S' : Scheme.{u}} {M G : Grp (Over S)}

/-- A monomorphism of group schemes which factors a homomorphism of schemes is a homomorphism. -/
lemma isMonHom_of_comp_mono {S : Scheme.{u}} {H M G : Grp (Over S)} (i : M ⟶ G) [Mono i.hom.hom] (u : H ⟶ G) (v : H.X ⟶ M.X) (h : v ≫ i.hom.hom = u.hom.hom) :
    IsMonHom v := by
  refine ⟨?_, ?_⟩
  · rw [← cancel_mono i.hom.hom, Category.assoc, h, IsMonHom.one_hom, IsMonHom.one_hom]
  · rw [← cancel_mono i.hom.hom, Category.assoc, h, IsMonHom.mul_hom, Category.assoc, IsMonHom.mul_hom, ← Category.assoc, tensorHom_comp_tensorHom, h]

/-- The base change of a monomorphism. -/
lemma mono_baseChange (f : S' ⟶ S) (i : M ⟶ G) [Mono i.hom.hom] : Mono ((GroupScheme.baseChange f).map i).hom.hom :=
  inferInstanceAs (Mono ((Over.pullback f).map i.hom.hom))

/-- A homomorphism to a base change of `G` factors through the base change of a subgroup `M`, if the corresponding morphism to `G` factors through `M`. -/
lemma exists_factor_baseChange (f : S' ⟶ S) (i : M ⟶ G) [Mono i.hom.hom] {H : Grp (Over S')} (u : H ⟶ (GroupScheme.baseChange f).obj G)
    (h : ∃ l : (Over.map f).obj H.X ⟶ M.X, l ≫ i.hom.hom = GroupScheme.pointsMulEquiv f G.X H.X u.hom.hom) :
    ∃ v : H ⟶ (GroupScheme.baseChange f).obj M, v ≫ (GroupScheme.baseChange f).map i = u := by
  obtain ⟨l, hl⟩ := h
  have hm := mono_baseChange f i
  let v : H.X ⟶ ((GroupScheme.baseChange f).obj M).X := (GroupScheme.pointsMulEquiv f M.X H.X).symm l
  have hv : v ≫ ((GroupScheme.baseChange f).map i).hom.hom = u.hom.hom := by
    refine (GroupScheme.pointsMulEquiv f G.X H.X).injective ?_
    refine (GroupScheme.pointsMulEquiv_comp_map f i v).trans ?_
    rw [MulEquiv.apply_symm_apply, hl]
  have hmon : IsMonHom v := isMonHom_of_comp_mono ((GroupScheme.baseChange f).map i) u v hv
  exact ⟨Grp.ofHom (A := H.X) (B := ((GroupScheme.baseChange f).obj M).X) v, Grp.hom_ext _ _ hv⟩

/-- If the composite of a homomorphism to a base change of `G` with `q : G ⟶ Q` is trivial, the homomorphism factors through the kernel of `q`. -/
lemma exists_factor_kernel (f : S' ⟶ S) {Q : Grp (Over S)} (i : M ⟶ G) (q : G ⟶ Q) [Mono i.hom.hom] (hP : IsPullback i.hom.hom (toUnit M.X) q.hom.hom η[Q.X])
    {H : Grp (Over S')} (u : H ⟶ (GroupScheme.baseChange f).obj G) (h : (u ≫ (GroupScheme.baseChange f).map q).hom.hom = 1) :
    ∃ v : H ⟶ (GroupScheme.baseChange f).obj M, v ≫ (GroupScheme.baseChange f).map i = u := by
  refine exists_factor_baseChange f i u ?_
  have h1 : GroupScheme.pointsMulEquiv f G.X H.X u.hom.hom ≫ q.hom.hom = toUnit _ ≫ η[Q.X] := by
    rw [← Hom.one_def]
    refine (GroupScheme.pointsMulEquiv_comp_map f q u.hom.hom).symm.trans ?_
    exact (congrArg (GroupScheme.pointsMulEquiv f Q.X H.X) h).trans (map_one (GroupScheme.pointsMulEquiv f Q.X H.X))
  exact ⟨hP.lift _ _ h1, hP.lift_fst _ _ _⟩

end General

variable {k : Type u} [Field k]

/-- The functions on a commutative affine group are a cocommutative Hopf algebra. -/
lemma isCocomm_of_comm {G : Grp (Over (Spec (.of k)))} (hG : ∀ ⦃T : Over (Spec (.of k))⦄ (x y : T ⟶ G.X), x * y = y * x) {C : Type u} [CommRing C] [HopfAlgebra k C]
    (e : G ≅ specGrp k C) : IsCocomm k C := by
  let x : HopfNormal.Pt k C (C ⊗[k] C) := HopfNormal.inl
  let y : HopfNormal.Pt k C (C ⊗[k] C) := HopfNormal.inr C (HopfNormal.gen k C)
  have he : e.inv.hom.hom ≫ e.hom.hom.hom = 𝟙 _ := congr(($(e.inv_hom_id)).hom.hom)
  have hxy : x * y = y * x := by
    refine (ExposeVIA.ptEquiv (k := k) (C := C) (C ⊗[k] C)).injective ?_
    rw [map_mul, map_mul]
    let a := ExposeVIA.ptEquiv (k := k) (C := C) (C ⊗[k] C) x
    let b := ExposeVIA.ptEquiv (k := k) (C := C) (C ⊗[k] C) y
    have h1 := congrArg (· ≫ e.hom.hom.hom) (hG (a ≫ e.inv.hom.hom) (b ≫ e.inv.hom.hom))
    simp only [MonObj.mul_comp, Category.assoc, he, Category.comp_id] at h1
    exact h1
  refine ⟨LinearMap.ext fun c ↦ ?_⟩
  have h1 (d : C) : (x * y) d = comul (R := k) d := by
    refine (AlgHom.convMul_apply x y d).trans ?_
    have h2 : Algebra.TensorProduct.lift x.ofConv y.ofConv (fun _ _ ↦ Commute.all _ _) = AlgHom.id k (C ⊗[k] C) := Algebra.TensorProduct.ext' fun a b ↦ by
      rw [Algebra.TensorProduct.lift_tmul]
      change (a ⊗ₜ[k] (1 : C)) * ((1 : C) ⊗ₜ[k] b) = a ⊗ₜ[k] b
      rw [Algebra.TensorProduct.tmul_mul_tmul, _root_.mul_one, _root_.one_mul]
    rw [h2]
    rfl
  have h3 (d : C) : (y * x) d = TensorProduct.comm k C C (comul (R := k) d) := by
    refine (AlgHom.convMul_apply y x d).trans ?_
    have h2 : (Algebra.TensorProduct.lift y.ofConv x.ofConv (fun _ _ ↦ Commute.all _ _)).toLinearMap = (TensorProduct.comm k C C).toLinearMap :=
      TensorProduct.ext' fun a b ↦ by
        rw [AlgHom.toLinearMap_apply, Algebra.TensorProduct.lift_tmul]
        change ((1 : C) ⊗ₜ[k] a) * (b ⊗ₜ[k] (1 : C)) = b ⊗ₜ[k] a
        rw [Algebra.TensorProduct.tmul_mul_tmul, _root_.mul_one, _root_.one_mul]
    exact LinearMap.congr_fun h2 _
  change TensorProduct.comm k C C (comul (R := k) c) = comul (R := k) c
  rw [← h3, ← hxy, h1]

section Kernel

variable (C : Type u) [CommRing C] [HopfAlgebra k C] [IsCocomm k C]

/-- XVII 7.2.1 a) for the algebras of functions, without finiteness: the functions of type `1` on a commutative affine group are a counipotent Hopf subalgebra `B`, and the group
which is defined by the ideal generated by the `b` with `ε(b) = 0` is of multiplicative type. -/
theorem exists_multiplicative_kernel : ∃ (B D : Type u) (_ : CommRing B) (_ : HopfAlgebra k B) (_ : CommRing D) (_ : HopfAlgebra k D) (f : B →ₐc[k] C) (π : C →ₐc[k] D),
    Function.Injective f ∧ IsCounipotent k B ∧ Function.Surjective π ∧ RingHom.ker (π : C →+* D) = Ideal.span (f '' {b | counit (R := k) b = 0}) ∧
      IsMultiplicativeType (specGrp k D) := by
  obtain ⟨B, _, _, f, hf, hr, hB⟩ := HopfCommutative.exists_hopfAlgebra_gr_one k C
  let I : Ideal C := Ideal.span (f '' {b | counit (R := k) b = 0})
  have hI : I.IsHopfIdeal k := HopfCommutative.isHopfIdeal_span f
  let π : C →ₐc[k] C ⧸ I := Bialgebra.Quotient.mkBialgHom I
  have hπ : Function.Surjective π := Ideal.Quotient.mk_surjective
  refine ⟨B, C ⧸ I, inferInstance, inferInstance, inferInstance, inferInstance, f, π, hf, hB, hπ, Ideal.mk_ker, ?_⟩
  have hone (c : C) (hc : c ∈ HopfCommutative.gr (k := k) (1 : C)) : π c = algebraMap k (C ⧸ I) (counit (R := k) c) := by
    have h1 : c ∈ Set.range f := by
      rw [hr]
      exact hc
    obtain ⟨b, rfl⟩ := h1
    have h2 : f (b - algebraMap k B (counit (R := k) b)) ∈ I :=
      Ideal.subset_span ⟨_, (by rw [Set.mem_ofPred_eq, map_sub, Bialgebra.counit_algebraMap, sub_self]), rfl⟩
    have h3 : π (f (b - algebraMap k B (counit (R := k) b))) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr h2
    rw [map_sub, map_sub, sub_eq_zero] at h3
    rw [h3, AlgHomClass.commutes, AlgHomClass.commutes, CoalgHomClass.counit_comp_apply]
  -- over the algebraic closure
  let K := AlgebraicClosure k
  have hspan := HopfCommutative.span_groupLike_eq_top π hπ hone K
  have hbij := HopfCommutative.bijective_liftGroupLike hspan
  let A := K ⊗[k] (C ⧸ I)
  let X := GroupLike K A
  let E : MonoidAlgebra K X ≃ₐc[K] A := BialgEquiv.ofBijective MonoidAlgebra.liftGroupLikeBialgHom hbij
  let g : specGrp K A ⟶ specGrp K (MonoidAlgebra K X) := grpHom (E : MonoidAlgebra K X →ₐc[K] A)
  have hiso : IsIso g.hom.hom.left := by
    change IsIso (Spec.map (CommRingCat.ofHom ((E : MonoidAlgebra K X →ₐc[K] A) : MonoidAlgebra K X →+* A)))
    have h1 : IsIso (CommRingCat.ofHom ((E : MonoidAlgebra K X →ₐc[K] A) : MonoidAlgebra K X →+* A)) :=
      (ConcreteCategory.isIso_iff_bijective _).mpr hbij
    infer_instance
  have hiso' : IsIso g.hom.hom := by
    have : IsIso ((Over.forget _).map g.hom.hom) := hiso
    exact isIso_of_reflects_iso _ (Over.forget _)
  have hgmon : IsMonHom g.hom.hom := inferInstance
  let eg : specGrp K A ≅ specGrp K (MonoidAlgebra K X) := Grp.mkIso (asIso g.hom.hom) hgmon.one_hom hgmon.mul_hom
  have hK : IsMultiplicativeType ((GroupScheme.baseChange (specBase k K)).obj (specGrp k (C ⧸ I))) :=
    (isMultiplicativeType_specGrp K X).of_iso ((baseChangeSpecGrp k K (C ⧸ I)).symm ≪≫ eg)
  have h1 : Flat (specBase k K) := Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr inferInstance)
  have h2 : Surjective (specBase k K) := ⟨fun x ↦ ⟨IsLocalRing.closedPoint K, Subsingleton.elim (α := PrimeSpectrum k) _ _⟩⟩
  have h3 : QuasiCompact (specBase k K) := inferInstance
  exact isMultiplicativeType_of_baseChange (specBase k K) hK

end Kernel

/-- XVII 7.2.1 a): let `G` be a commutative affine group scheme of finite type over a field `k`. There is a closed subgroup `M` of multiplicative type, such that `G / M` is
affine and has a unipotent series over `k`. Every homomorphism `u : H ⟶ G_T`, for a group `H` of multiplicative type over a scheme `T` over `k`, factors through `M_T`. (SGA:
`M` is the largest subgroup of multiplicative type; it is characteristic, and commutes with extension of the field. Both follow from the last statement.) -/
theorem exists_largest_multiplicative_subgroup {G : Grp (Over (Spec (.of k)))} [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    (hG : ∀ ⦃T : Over (Spec (.of k))⦄ (x y : T ⟶ G.X), x * y = y * x) :
    ∃ (M Q : Grp (Over (Spec (.of k)))) (i : M ⟶ G) (q : G ⟶ Q), IsClosedImmersion i.hom.hom.left ∧ IsMultiplicativeType M ∧ LocallyOfFiniteType M.X.hom ∧
      IsAffineHom Q.X.hom ∧ LocallyOfFiniteType Q.X.hom ∧ HasUnipotentSeries Q ∧ Flat q.hom.hom.left ∧ Surjective q.hom.hom.left ∧
      IsPullback i.hom.hom (toUnit M.X) q.hom.hom η[Q.X] ∧ IsFpqcCoequalizer (G.X ◁ i.hom.hom ≫ μ[G.X]) (fst G.X M.X) q.hom.hom ∧
      ∀ ⦃T : Scheme.{u}⦄ (f : T ⟶ Spec (.of k)) (H : Grp (Over T)) (u : H ⟶ (GroupScheme.baseChange f).obj G), IsMultiplicativeType H →
        ∃ v : H ⟶ (GroupScheme.baseChange f).obj M, v ≫ (GroupScheme.baseChange f).map i = u := by
  obtain ⟨C, _, _, ⟨eG⟩⟩ := exists_specGrp_iso (R := CommRingCat.of k) G
  have hft : Algebra.FiniteType k C := finiteType_of_iso eG
  have hcoc : IsCocomm k C := isCocomm_of_comm hG eG
  obtain ⟨B, D, _, _, _, _, f, π, hf, hB, hπ, hker, hD⟩ := exists_multiplicative_kernel (k := k) C
  have hftB : Algebra.FiniteType k B := ExposeVIB.finiteType_of_injective f hf
  have hftD : Algebra.FiniteType k D := Algebra.FiniteType.of_surjective (π : C →ₐ[k] D) hπ
  have lft (A : Type u) [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] : LocallyOfFiniteType (specGrp k A).X.hom := by
    have h6 : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap k A))) := by
      rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
      exact (RingHom.finiteType_algebraMap (A := k) (B := A)).mpr inferInstance
    exact h6
  have hi1 := isIso_left_of_grpIso eG
  have hi2 : IsIso eG.inv.hom.hom.left := isIso_left_of_grpIso eG.symm
  let i : specGrp k D ⟶ G := grpHom π ≫ eG.inv
  let q : G ⟶ specGrp k B := eG.hom ≫ grpHom f
  have hcl₀ : IsClosedImmersion (grpHom π).hom.hom.left := IsClosedImmersion.spec_of_surjective _ hπ
  have hcl : IsClosedImmersion i.hom.hom.left := inferInstanceAs (IsClosedImmersion ((grpHom π).hom.hom.left ≫ eG.inv.hom.hom.left))
  have hm : Mono i.hom.hom := (Over.forget _).mono_of_mono_map (inferInstanceAs (Mono i.hom.hom.left))
  have hff := faithfullyFlat_of_injective f hf
  have hflat₀ : Flat (grpHom f).hom.hom.left := by
    have h1 : Flat (Spec.map (CommRingCat.ofHom (f : B →+* C))) := by
      rw [HasRingHomProperty.Spec_iff (P := @Flat)]
      exact hff.flat
    exact h1
  have hsurj₀ : Surjective (grpHom f).hom.hom.left := ⟨(RingHom.FaithfullyFlat.iff_flat_and_comap_surjective.mp hff).2⟩
  have hqf : Flat q.hom.hom.left := inferInstanceAs (Flat (eG.hom.hom.hom.left ≫ (grpHom f).hom.hom.left))
  have hqs : Surjective q.hom.hom.left := inferInstanceAs (Surjective (eG.hom.hom.hom.left ≫ (grpHom f).hom.hom.left))
  have hcompG : eG.inv.hom.hom ≫ eG.hom.hom.hom = 𝟙 _ := congr(($(eG.inv_hom_id)).hom.hom)
  have hP : IsPullback i.hom.hom (toUnit (specGrp k D).X) q.hom.hom η[(specGrp k B).X] := by
    refine IsPullback.of_iso (isPullback_grpHom hπ hker) (Iso.refl _) ((Grp.forget _).mapIso eG).symm (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
    · change (grpHom π).hom.hom ≫ eG.inv.hom.hom = 𝟙 _ ≫ (grpHom π).hom.hom ≫ eG.inv.hom.hom
      rw [Category.id_comp]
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
  have hU : HasUnipotentSeries (specGrp k B) := hasUnipotentSeries_of_isCounipotent B hB
  refine ⟨specGrp k D, specGrp k B, i, q, hcl, hD, lft D, haQ, lft B, hU, hqf, hqs, hP, isFpqcCoequalizer_of_kernel hP hqf hqc hqs, fun T g H u hH ↦ ?_⟩
  exact exists_factor_kernel g i q hP u (hom_eq_one_of_hasUnipotentSeries hH (hU.baseChange g) _)

end SGA.SGA3.ExposeXVII
