/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeXIX.CartanSubgroups

/-!
# SGA 3, Exposé XIX, 1.7.2: the unipotent radical of a quotient

Let `k` be an algebraically closed field, and `q : G ⟶ G'` a surjective homomorphism of smooth connected affine groups over `k`.

* `IsReductiveGroup.counit_eq_of_unipotent_quotient`: a homomorphism from a reductive group to a unipotent group is trivial.
* `IsReductiveGroup.of_surjective`: if `G` is reductive, so is `G'`.
* `exists_surjective_unipotentRadical`: 1.7.2. The image of the unipotent radical of `G` is the unipotent radical of `G'`.

The proof of the first point. All tori of `G` are in the kernel `N`. By Frattini's argument, `G = N · Norm(T)` for a maximal torus `T`. The centralizer of `T` is `T`, and has finite
index in the normalizer. So `N` has finite index in `G`, and `N = G`. (SGA uses that the conjugates of Cartan subgroups are dense.)
-/

set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory TensorProduct Matrix
open MonObj SGA.SGA3.ExposeVIII SGA.SGA3.ExposeIX SGA.SGA3.ExposeXI SGA.SGA3.ExposeXII GroupScheme HopfNormal
open SGA.SGA3.ExposeVIA (grpHom exists_grpHom_eq ptEquiv ptEquiv_res exists_fac_of_ker_le surjective_of_isClosedImmersion faithfullyFlat_of_injective
  rangeFunctor_isNormal_of_iso rangeFunctor_isNormal_iff)
open SGA.SGA3.ExposeXVII (finiteType_of_iso isIso_left_of_grpIso isUnipotent_iff_isCounipotent)

namespace SGA.SGA3.ExposeXIX

variable {k : Type u} [Field k]

section Hopf

variable {B C D E : Type u} [CommRing B] [HopfAlgebra k B] [CommRing C] [HopfAlgebra k C] [CommRing D] [HopfAlgebra k D] [CommRing E] [HopfAlgebra k E]

/-- An algebra homomorphism that is the trivial point is the counit. -/
lemma eq_counit_of_res_eq_one {f : B →ₐc[k] C} (h : res f (gen k C) = 1) (b : B) : f b = algebraMap k C (Coalgebra.counit (R := k) b) := congr(($h).ofConv b)

variable [IsAlgClosed k]

/-- Every rational point of a quotient of an affine group of finite type lifts to the group. -/
lemma exists_point_lift [Algebra.FiniteType k C] {f : B →ₐc[k] C} (hf : Function.Injective f) (q : Pt k B k) : ∃ p : Pt k C k, res f p = q := by
  have hff := faithfullyFlat_of_injective f hf
  let m : Ideal B := RingHom.ker (q.ofConv : B →+* k)
  have hm : m ≠ ⊤ := RingHom.ker_ne_top _
  have hmC : m.map (f : B →+* C) ≠ ⊤ := fun htop ↦ by
    let := (f : B →+* C).toAlgebra
    have hffm : Module.FaithfullyFlat B C := hff
    have h1 := Ideal.comap_map_eq_self_of_faithfullyFlat (B := C) m
    have h2 : (m.map (algebraMap B C)).comap (algebraMap B C) = ⊤ := by
      have h3 : m.map (algebraMap B C) = ⊤ := htop
      rw [h3, Ideal.comap_top]
    exact hm (h1.symm.trans h2)
  obtain ⟨x, hx⟩ := HopfRadical.exists_point_of_ideal (k := k) hmC
  refine ⟨WithConv.toConv x, pt_ext fun b ↦ ?_⟩
  have h1 : b - algebraMap k B (q b) ∈ m := by
    change q.ofConv (b - algebraMap k B (q b)) = 0
    rw [map_sub, AlgHom.commutes, sub_eq_zero]
    rfl
  have h2 := hx _ (Ideal.mem_map_of_mem (f : B →+* C) h1)
  have h3 : x (f (b - algebraMap k B (q b))) = 0 := h2
  rw [map_sub, map_sub, AlgHomClass.commutes, AlgHom.commutes, sub_eq_zero] at h3
  exact h3

/-- The image of an integral normal unipotent subgroup is an integral normal unipotent subgroup. -/
lemma isUnipotentNormal_image [Algebra.FiniteType k C] [IsDomain C] {f : B →ₐc[k] C} (hf : Function.Injective f) {π : C →ₐc[k] D} (hπ : Function.Surjective π) [IsDomain D]
    (hDu : HopfUnipotent.IsCounipotent k D) (hDn : HopfNormal.IsNormal π) : HopfRadical.IsUnipotentNormal (k := k) (RingHom.ker ((π.comp f : B →ₐc[k] D) : B →+* D)) := by
  have hftB : Algebra.FiniteType k B := ExposeVIB.finiteType_of_injective f hf
  have hdomB : IsDomain B := hf.isDomain (f : B →+* C)
  have hftD : Algebra.FiniteType k D := Algebra.FiniteType.of_surjective (π : C →ₐ[k] D) hπ
  let S : Subgroup (Pt k B k) := (res (π.comp f) : Pt k D k →* Pt k B k).range
  obtain ⟨E, _, _, ρ, hρ, hker, hlift, hsep⟩ := HopfRadical.exists_closure S
  have hker' (b : B) : ρ b = 0 ↔ π (f b) = 0 := by
    rw [hker]
    refine ⟨fun h ↦ ?_, ?_⟩
    · by_contra hne
      obtain ⟨y, hy⟩ := HopfRadical.exists_point (k := k) hne
      exact hy (h _ ⟨WithConv.toConv y, rfl⟩)
    · rintro h _ ⟨q, rfl⟩
      change q.ofConv (π (f b)) = 0
      rw [h, map_zero]
  obtain ⟨j, hj⟩ := HopfRadical.exists_bialgHom_factor ρ hρ (π.comp f) fun b hb ↦ (hker' b).mp hb
  have hjρ (b : B) : j (ρ b) = π (f b) := congr($hj b)
  have hjinj : Function.Injective j := by
    rw [injective_iff_map_eq_zero]
    intro e he
    obtain ⟨b, rfl⟩ := hρ e
    rw [hjρ] at he
    exact (hker' b).mpr he
  refine ⟨E, inferInstance, inferInstance, ρ, hρ, Ideal.ext fun b ↦ hker' b, hjinj.isDomain (j : E →+* D), hDu.of_injective j hjinj,
    HopfRadical.isNormal_closure hρ hker hsep ?_⟩
  rintro g _ ⟨q, rfl⟩
  obtain ⟨p, rfl⟩ := exists_point_lift hf g
  obtain ⟨q', hq'⟩ := hDn k p q
  refine ⟨q', ?_⟩
  change res f (res π q') = res f p * res f (res π q) * (res f p)⁻¹
  rw [← hq', map_mul, map_mul, map_inv]

end Hopf

section Reductive

variable [IsAlgClosed k] {G : Grp (Over (Spec (.of k)))}

/-- XIX 1.6.2 (ii), for the algebras of functions: a rational point that commutes with the points of a maximal torus is in the torus. -/
lemma IsReductiveGroup.mem_of_commute (hG : IsReductiveGroup G) {K : SubgroupSections G (Over.mk (𝟙 (Spec (.of k))))} (hK : Maximal IsTorusSubgroup K) {C : Type u} [CommRing C]
    [HopfAlgebra k C] (eG : G ≅ specGrp k C) {g : Pt k C k} (hg : ∀ p : Pt k C k, ptPoints eG p ∈ K.carrier (𝟙 _) → Commute g p) : ptPoints eG g ∈ K.carrier (𝟙 _) := by
  have h1 := hG.isAffineHom
  have h2 := hG.smooth
  have h3 := hG.connectedSpace
  obtain ⟨D, _, _, π, hπ, hD, hDu, hDn, hdec⟩ := exists_unipotentNormal_mul hK eG
  obtain ⟨p, q, hp, hpq⟩ := hdec g hg
  have h4 : res π q = 1 := pt_ext fun c ↦ by
    have h5 : π (c - algebraMap k C (Coalgebra.counit (R := k) c)) = 0 := hG.sub_counit_mem eG ⟨D, inferInstance, inferInstance, π, hπ, rfl, hD, hDu, hDn⟩ c
    rw [map_sub, sub_eq_zero, AlgHomClass.commutes] at h5
    rw [res_apply, h5, HopfNormal.one_apply]
    exact q.ofConv.commutes _
  rw [hpq, h4, _root_.mul_one]
  exact hp

/-- XIX 1.7: a homomorphism from a reductive group to a unipotent group is trivial. (For the algebras of functions.) -/
theorem IsReductiveGroup.counit_eq_of_unipotent_quotient (hG : IsReductiveGroup G) {C E : Type u} [CommRing C] [HopfAlgebra k C] [CommRing E] [HopfAlgebra k E] (eG : G ≅ specGrp k C)
    [Algebra.FiniteType k E] (hE : HopfUnipotent.IsCounipotent k E) (f : E →ₐc[k] C) (e : E) : f e = algebraMap k C (Coalgebra.counit (R := k) e) := by
  have h1 := hG.isAffineHom
  have h2 := hG.smooth
  have h3 := hG.connectedSpace
  have hft : Algebra.FiniteType k C := finiteType_of_iso eG
  have hdom : IsDomain C := isDomain_of_specGrp_iso eG
  obtain ⟨L, hL, -⟩ := exists_subtorus_of_isAlgClosed (G := G) _ (𝟙 (Spec (.of k))) rfl
  obtain ⟨K, -, hK⟩ := exists_maximal_subtorus_ge hL
  obtain ⟨P⟩ := exists_pointMatrices (k := k) C
  obtain ⟨r, τ, hτ, hτρ, hmem, hmax⟩ := exists_torusHom_of_maximal hK eG P
  -- the kernel, as a group of matrices
  let S : Subgroup (Pt k C k) := (res f : Pt k C k →* Pt k E k).ker
  let N : Subgroup (GL (Fin P.N) k) := S.map P.ρ
  have hNmem (p : Pt k C k) : P.ρ p ∈ N ↔ res f p = 1 := by
    constructor
    · rintro ⟨p', hp', h⟩
      rw [← P.injective h]
      exact hp'
    · exact fun h ↦ ⟨p, h, rfl⟩
  have hNle : N ≤ P.ρ.range := by
    rintro _ ⟨p, -, rfl⟩
    exact ⟨p, rfl⟩
  have hNcl : N.IsZariskiClosed := by
    have hpoly (c : C) : ∃ F : MvPolynomial (Fin P.N × Fin P.N) k, ∀ p : Pt k C k, MvPolynomial.eval (P.ρ p : Matrix (Fin P.N) (Fin P.N) k).coords F = p c := by
      have h4 : c ∈ Algebra.adjoin k (Set.range fun p : Fin P.N × Fin P.N ↦ P.a p.1 p.2) := P.adjoin ▸ Algebra.mem_top
      rw [Algebra.adjoin_range_eq_range_aeval] at h4
      obtain ⟨F, hF⟩ := h4
      refine ⟨F, fun p ↦ ?_⟩
      have h5 : (p.ofConv.comp (MvPolynomial.aeval fun p : Fin P.N × Fin P.N ↦ P.a p.1 p.2)) = MvPolynomial.aeval (P.ρ p : Matrix (Fin P.N) (Fin P.N) k).coords := by
        refine MvPolynomial.algHom_ext fun i ↦ ?_
        rw [AlgHom.comp_apply, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
        exact (P.ρ_apply p i.1 i.2).symm
      rw [← MvPolynomial.aeval_eq_eval, ← hF]
      exact congr($h5.symm F)
    choose F hF using fun e : E ↦ hpoly (f e - algebraMap k C (Coalgebra.counit (R := k) e))
    refine P.isZariskiClosed.of_forall F fun g ↦ ?_
    constructor
    · rintro hg
      obtain ⟨p, rfl⟩ := hNle hg
      refine ⟨⟨p, rfl⟩, fun e ↦ ?_⟩
      have h4 := congr($((hNmem p).mp hg).ofConv e)
      rw [hF]
      change p.ofConv (f e - algebraMap k C (Coalgebra.counit (R := k) e)) = 0
      rw [map_sub, sub_eq_zero, AlgHom.commutes]
      exact h4
    · rintro ⟨⟨p, rfl⟩, h⟩
      refine (hNmem p).mpr (pt_ext fun e ↦ ?_)
      have h4 := h e
      rw [hF] at h4
      have h5 : p.ofConv (f e - algebraMap k C (Coalgebra.counit (R := k) e)) = 0 := h4
      rw [map_sub, sub_eq_zero, AlgHom.commutes] at h5
      exact h5
  have hNn : ∀ h ∈ P.ρ.range, ∀ g ∈ N, h * g * h⁻¹ ∈ N := by
    rintro _ ⟨h, rfl⟩ _ ⟨p, hp, rfl⟩
    refine ⟨h * p * h⁻¹, ?_, by rw [map_mul, map_mul, map_inv]⟩
    exact (MonoidHom.normal_ker (res f : Pt k C k →* Pt k E k)).conj_mem p hp h
  -- the torus is in the kernel
  obtain ⟨M, _, ρ, hρ, -, hKmem, -⟩ := exists_hopfAlgebra_of_isMultSubgroup eG hK.1.1
  have hρf (e : E) : ρ (f e) = algebraMap k _ (Coalgebra.counit (R := k) e) := by
    have h4 : IsMultiplicativeType (specGrp k (MonoidAlgebra k M)) :=
      isMultiplicativeType_of_isDiagonalizable ⟨M, inferInstance, ⟨(diagonalizableGroupSpecIso (M := M) k).symm⟩⟩
    have h5 : ExposeXVII.IsUnipotent (specGrp k E) := (isUnipotent_iff_isCounipotent (Iso.refl (specGrp k E))).mpr hE
    have h6 : (grpHom (ρ.comp f)).hom.hom = 1 := ExposeXVII.hom_eq_one_of_isUnipotent h4 h5 (grpHom (ρ.comp f))
    have h7 : res (ρ.comp f) (gen k (MonoidAlgebra k M)) = 1 := by
      refine (ptEquiv (k := k) (C := E) (MonoidAlgebra k M)).injective ?_
      rw [← ptEquiv_res, h6, map_one, MonObj.comp_one]
    exact eq_counit_of_res_eq_one h7 e
  have hKN (p : Pt k C k) (hp : ptPoints eG p ∈ K.carrier (𝟙 _)) : P.ρ p ∈ N := by
    let t : ExposeXI.specOver k k ⟶ Over.mk (𝟙 (Spec (.of k))) := fieldOverIso.hom
    have h7 : t ≫ ptPoints eG p = ptEquiv k p ≫ eG.inv.hom.hom := by
      rw [ptPoints_eq, fieldPointsHom_apply, Iso.hom_inv_id_assoc]
      rfl
    have h8 := K.comp_mem (𝟙 _) t _ hp
    rw [h7] at h8
    have h9 := (hKmem k p (t ≫ 𝟙 _)).mp h8
    refine (hNmem p).mpr (pt_ext fun e ↦ ?_)
    have h10 := h9 (f e - algebraMap k C (Coalgebra.counit (R := k) e)) (by rw [map_sub, hρf, AlgHomClass.commutes, sub_self])
    have h11 : p.ofConv (f e - algebraMap k C (Coalgebra.counit (R := k) e)) = 0 := h10
    rw [map_sub, sub_eq_zero, AlgHom.commutes] at h11
    exact h11
  have hτN (t) : τ t ∈ N := by
    obtain ⟨p, hp⟩ := hτρ t
    rw [← hp]
    exact hKN p ((hmem p).mp ⟨t, hp.symm⟩)
  have hcen : ∀ g ∈ P.ρ.range, (∀ t, Commute g (τ t)) → g ∈ N := by
    rintro _ ⟨g, rfl⟩ hg
    refine hKN g (hG.mem_of_commute hK eG fun p hp ↦ ?_)
    obtain ⟨t, ht⟩ := (hmem p).mpr hp
    have h4 := hg t
    rw [ht] at h4
    exact P.injective (by rw [map_mul, map_mul]; exact h4)
  have hle := Subgroup.le_of_torus_le P.isIrreducibleGroup_range hτ hτρ hmax hcen hNle hNcl hNn hτN
  by_contra hne
  obtain ⟨y, hy⟩ := HopfRadical.exists_point (k := k) (sub_ne_zero.mpr hne)
  have h4 := congr($((hNmem (WithConv.toConv y)).mp (hle ⟨_, rfl⟩)).ofConv e)
  refine hy ?_
  rw [map_sub, sub_eq_zero, AlgHom.commutes]
  exact h4

/-- An integral normal quotient of the Hopf algebra of a smooth affine group is a smooth connected normal closed subgroup. -/
lemma exists_normal_closedSubgroup [Smooth G.X.hom] {C D : Type u} [CommRing C] [HopfAlgebra k C] [CommRing D] [HopfAlgebra k D] (eG : G ≅ specGrp k C) {π : C →ₐc[k] D}
    (hπ : Function.Surjective π) [IsDomain D] (hn : HopfNormal.IsNormal π) : IsClosedImmersion (grpHom π ≫ eG.inv).hom.hom.left ∧ Smooth (specGrp k D).X.hom ∧
      ConnectedSpace (specGrp k D).X.left ∧ (rangeFunctor (grpHom π ≫ eG.inv).hom.hom).IsNormal := by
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
  refine ⟨inferInstanceAs (IsClosedImmersion ((grpHom π).hom.hom.left ≫ eG.inv.hom.hom.left)), ExposeVIA.smooth_of_isReduced (specGrp k D).X, inferInstance, ?_⟩
  refine rangeFunctor_isNormal_of_iso (grpHom π) (grpHom π ≫ eG.inv) eG.symm (Iso.refl _) ?_ (rangeFunctor_isNormal_iff.mpr hn)
  exact Category.id_comp _

/-- XIX 1.7.2, for the algebras of functions: let `B ⊆ C` be Hopf algebras, such that `C` is the algebra of a reductive group `G`. Every integral normal unipotent subgroup of the quotient
of `G` defined by `B` is trivial. -/
theorem IsReductiveGroup.counit_eq_of_quotient (hG : IsReductiveGroup G) {B C E : Type u} [CommRing B] [HopfAlgebra k B] [CommRing C] [HopfAlgebra k C] [CommRing E] [HopfAlgebra k E]
    (eG : G ≅ specGrp k C) {f : B →ₐc[k] C} (hf : Function.Injective f) {ρ : B →ₐc[k] E} (hρ : Function.Surjective ρ) [IsDomain E] (hEu : HopfUnipotent.IsCounipotent k E)
    (hρn : HopfNormal.IsNormal ρ) (b : B) : ρ b = algebraMap k E (Coalgebra.counit (R := k) b) := by
  have h1 := hG.isAffineHom
  have h2 := hG.smooth
  have h3 := hG.connectedSpace
  have hft : Algebra.FiniteType k C := finiteType_of_iso eG
  have hdom : IsDomain C := isDomain_of_specGrp_iso eG
  -- the kernel of the quotient
  have hI := HopfCommutative.isHopfIdeal_span f
  let π : C →ₐc[k] C ⧸ Ideal.span (f '' {b | Coalgebra.counit (R := k) b = 0}) := Bialgebra.Quotient.mkBialgHom _
  have hπ : Function.Surjective π := Ideal.Quotient.mk_surjective
  have hker : RingHom.ker (π : C →+* C ⧸ Ideal.span (f '' {b | Coalgebra.counit (R := k) b = 0})) = Ideal.span (f '' {b | Coalgebra.counit (R := k) b = 0}) := Ideal.mk_ker
  obtain ⟨W, _, _, σ, f', hσ, hf'inj, hf'ρ, -, hσn, -, -⟩ := exists_preimage hf hπ hker hρ
  have hftW : Algebra.FiniteType k W := Algebra.FiniteType.of_surjective (σ : C →ₐ[k] W) hσ
  have hff' := faithfullyFlat_of_injective f' hf'inj
  have hftB : Algebra.FiniteType k B := ExposeVIB.finiteType_of_injective f hf
  have hftE : Algebra.FiniteType k E := Algebra.FiniteType.of_surjective (ρ : B →ₐ[k] E) hρ
  -- its reduced identity component is reductive
  obtain ⟨Q, hQ, hQh⟩ := HopfRadical.exists_identityPrime k W
  let τ : W →ₐc[k] W ⧸ Q := Bialgebra.Quotient.mkBialgHom Q
  have hτ : Function.Surjective τ := Ideal.Quotient.mk_surjective
  have hQp : Q.IsPrime := hQ.1.1.1
  have hQd : IsDomain (W ⧸ Q) := Ideal.Quotient.isDomain Q
  obtain ⟨j1, j2, j3, j4⟩ := exists_normal_closedSubgroup eG (hτ.comp hσ : Function.Surjective (τ.comp σ)) (HopfRadical.isNormal_identityPrime hσ (hσn hρn) hQ)
  have hH : IsReductiveGroup (specGrp k (W ⧸ Q)) := hG.normal (grpHom (τ.comp σ) ≫ eG.inv) j4
  have h4 := hH.counit_eq_of_unipotent_quotient (Iso.refl _) hEu (τ.comp f') (ρ b)
  -- the functions on `E` that are zero at `1` are in a minimal prime
  by_contra hne
  have hne' : ρ b - algebraMap k E (Coalgebra.counit (R := k) (ρ b)) ≠ 0 := by
    rw [CoalgHomClass.counit_comp_apply]
    exact sub_ne_zero.mpr hne
  have h5 : f' (ρ b - algebraMap k E (Coalgebra.counit (R := k) (ρ b))) ∈ Q := by
    refine Ideal.Quotient.eq_zero_iff_mem.mp ?_
    change (τ.comp f') (ρ b - algebraMap k E (Coalgebra.counit (R := k) (ρ b))) = 0
    rw [map_sub, h4, AlgHomClass.commutes, sub_self]
  let := (f' : E →+* W).toAlgebra
  have hflm : Module.Flat E W := hff'.flat
  have h6 : IsSMulRegular W (f' (ρ b - algebraMap k E (Coalgebra.counit (R := k) (ρ b)))) := IsSMulRegular.of_flat (R := E) (S := W) (IsSMulRegular.of_ne_zero hne')
  refine Set.disjoint_left.mp (Ideal.disjoint_nonZeroDivisors_of_mem_minimalPrimes hQ.1) h5 ?_
  refine mem_nonZeroDivisors_iff_right.mpr fun z hz ↦ h6 ?_
  change f' _ * z = f' _ * 0
  rw [mul_zero, mul_comm, hz]

omit [IsAlgClosed k] in
/-- The homomorphism of Hopf algebras of a surjective homomorphism to an integral group is injective. -/
lemma injective_of_surjective {B C : Type u} [CommRing B] [HopfAlgebra k B] [CommRing C] [HopfAlgebra k C] [IsDomain B] {f : B →ₐc[k] C} [hfs : Surjective (grpHom f).hom.hom.left] :
    Function.Injective f := by
  rw [injective_iff_map_eq_zero]
  intro b hb
  have hs : Function.Surjective (PrimeSpectrum.comap (f : B →+* C)) := hfs.surj
  obtain ⟨p, hp⟩ := hs (⊥ : PrimeSpectrum B)
  have h1 : b ∈ (PrimeSpectrum.comap (f : B →+* C) p).asIdeal := by
    change f b ∈ p.asIdeal
    rw [hb]
    exact zero_mem _
  rw [hp] at h1
  exact h1

/-- XIX 1.7.2: the image of a reductive group (over an algebraically closed field) under a surjective homomorphism to a smooth connected affine group is reductive. -/
theorem IsReductiveGroup.of_surjective (hG : IsReductiveGroup G) {G' : Grp (Over (Spec (.of k)))} [IsAffineHom G'.X.hom] [Smooth G'.X.hom] [ConnectedSpace G'.X.left] (q : G ⟶ G')
    [Surjective q.hom.hom.left] : IsReductiveGroup G' := by
  have h1 := hG.isAffineHom
  have h2 := hG.smooth
  have h3 := hG.connectedSpace
  obtain ⟨C, _, _, ⟨eG⟩⟩ := exists_specGrp_iso (R := CommRingCat.of k) G
  obtain ⟨B, _, _, ⟨eB⟩⟩ := exists_specGrp_iso (R := CommRingCat.of k) G'
  have hdomB : IsDomain B := isDomain_of_specGrp_iso eB
  obtain ⟨f, hf⟩ := exists_grpHom_eq (eG.inv ≫ q ≫ eB.hom)
  have i1 := isIso_left_of_grpIso eB
  have i2 : IsIso eG.inv.hom.hom.left := isIso_left_of_grpIso eG.symm
  have hsurj : Surjective (grpHom f).hom.hom.left := by
    rw [hf]
    exact inferInstanceAs (Surjective (eG.inv.hom.hom.left ≫ q.hom.hom.left ≫ eB.hom.hom.hom.left))
  have hinj : Function.Injective f := injective_of_surjective
  refine ⟨inferInstance, inferInstance, inferInstance, fun U i hi ↦ ?_⟩
  obtain ⟨E, _, _, eU, ρ, hρ, hρs, hE⟩ := exists_isUnipotentNormal eB hi
  obtain ⟨E', _, _, ρ', hρ's, hρ'k, hE'd, hE'u, hE'n⟩ := hE
  have htriv (b : B) : ρ' b = algebraMap k E' (Coalgebra.counit (R := k) b) := hG.counit_eq_of_quotient eG hinj hρ's hE'u hE'n b
  have h4 : res ρ (gen k E) = 1 := pt_ext fun b ↦ by
    have h5 : b - algebraMap k B (Coalgebra.counit (R := k) b) ∈ RingHom.ker (ρ : B →+* E) := by
      rw [← hρ'k]
      change ρ' (b - algebraMap k B (Coalgebra.counit (R := k) b)) = 0
      rw [map_sub, htriv b, AlgHomClass.commutes, sub_self]
    have h6 : ρ (b - algebraMap k B (Coalgebra.counit (R := k) b)) = 0 := h5
    rw [map_sub, sub_eq_zero] at h6
    rw [HopfNormal.one_apply]
    exact h6.trans (AlgHomClass.commutes ρ _)
  have h5 : (grpHom ρ).hom.hom = 1 := by
    have h6 := congrArg (ptEquiv (k := k) (C := B) E) h4
    rw [← ptEquiv_res, map_one] at h6
    have h7 : ptEquiv E (gen k E) = 𝟙 (specGrp k E).X := Over.OverMorphism.ext (Spec.map_id _)
    rw [h7] at h6
    exact (Category.id_comp _).symm.trans h6
  have hρ' : (grpHom ρ).hom.hom = eU.inv.hom.hom ≫ i.hom.hom ≫ eB.hom.hom.hom := congr(($hρ).hom.hom)
  have hcU : eU.hom.hom.hom ≫ eU.inv.hom.hom = 𝟙 _ := congr(($(eU.hom_inv_id)).hom.hom)
  have hcB : eB.hom.hom.hom ≫ eB.inv.hom.hom = 𝟙 _ := congr(($(eB.hom_inv_id)).hom.hom)
  have h6 : i.hom.hom = eU.hom.hom.hom ≫ (grpHom ρ).hom.hom ≫ eB.inv.hom.hom := by
    rw [hρ', Category.assoc, Category.assoc, reassoc_of% hcU, hcB, Category.comp_id]
  rw [h6, h5, MonObj.one_comp, MonObj.comp_one]

end Reductive

section Radical

variable [IsAlgClosed k]

/-- XIX 1.7.2, for the algebras of functions: let `B ⊆ C` be Hopf algebras, and `C` integral of finite type (a surjective homomorphism `G → G'`). Let `π : C → D` be the unipotent radical
of `G`. Then the kernel of `B → D` is the ideal of the unipotent radical of `G'`. -/
theorem ker_comp_le_of_unipotentNormal {B C D : Type u} [CommRing B] [HopfAlgebra k B] [CommRing C] [HopfAlgebra k C] [CommRing D] [HopfAlgebra k D] [Algebra.FiniteType k C]
    [IsDomain C] {f : B →ₐc[k] C} (hf : Function.Injective f) {π : C →ₐc[k] D} (hπ : Function.Surjective π) [IsDomain D] (hDu : HopfUnipotent.IsCounipotent k D)
    (hDn : HopfNormal.IsNormal π) (hmin : ∀ J, HopfRadical.IsUnipotentNormal (k := k) J → RingHom.ker (π : C →+* D) ≤ J) {J : Ideal B}
    (hJ : HopfRadical.IsUnipotentNormal (k := k) J) : RingHom.ker ((π.comp f : B →ₐc[k] D) : B →+* D) ≤ J := by
  have hftB : Algebra.FiniteType k B := ExposeVIB.finiteType_of_injective f hf
  have hdomB : IsDomain B := hf.isDomain (f : B →+* C)
  -- the image `D₀` of the unipotent radical
  obtain ⟨D₀, _, _, ρ₀, hρ₀, hker₀, hD₀, hD₀u, hD₀n⟩ := isUnipotentNormal_image hf hπ hDu hDn
  -- the quotients by the unipotent radical and by its image
  obtain ⟨Q, _, _, g, hg, hgr, hgker⟩ := HopfNormal.exists_hopfAlgebra_quotient hDn
  obtain ⟨B', _, _, b', hb', hb'r, hb'ker⟩ := HopfNormal.exists_hopfAlgebra_quotient hD₀n
  have hftQ : Algebra.FiniteType k Q := ExposeVIB.finiteType_of_injective g hg
  have hdomQ : IsDomain Q := hg.isDomain (g : Q →+* C)
  -- the first quotient is reductive
  have hQ : IsReductiveGroup (specGrp k Q) := by
    have haQ : IsAffineHom (specGrp k Q).X.hom := inferInstanceAs (IsAffineHom (Spec.map _))
    have hlft : LocallyOfFiniteType (specGrp k Q).X.hom := by
      have h6 : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap k Q))) := by
        rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
        exact (RingHom.finiteType_algebraMap (A := k) (B := Q)).mpr hftQ
      exact h6
    have hred : IsReduced (specGrp k Q).X.left := inferInstanceAs (IsReduced (Spec (.of Q)))
    have hsmQ : Smooth (specGrp k Q).X.hom := ExposeVIA.smooth_of_isReduced (specGrp k Q).X
    have hirr : IrreducibleSpace (specGrp k Q).X.left := inferInstanceAs (IrreducibleSpace (PrimeSpectrum Q))
    refine ⟨haQ, hsmQ, inferInstance, fun U i hi ↦ ?_⟩
    obtain ⟨E, _, _, eU, ρ, hρ, hρs, hE⟩ := exists_isUnipotentNormal (Iso.refl (specGrp k Q)) hi
    obtain ⟨E', _, _, ρ', hρ's, hρ'k, hE'd, hE'u, hE'n⟩ := hE
    have htriv (b : Q) : ρ' b = algebraMap k E' (Coalgebra.counit (R := k) b) := counit_eq_of_quotient hg hgker hDu hmin hρ's hE'u hE'n b
    have h1 : res ρ (gen k E) = 1 := pt_ext fun b ↦ by
      have h2 : b - algebraMap k Q (Coalgebra.counit (R := k) b) ∈ RingHom.ker (ρ : Q →+* E) := by
        rw [← hρ'k]
        change ρ' (b - algebraMap k Q (Coalgebra.counit (R := k) b)) = 0
        rw [map_sub, htriv b, AlgHomClass.commutes, sub_self]
      have h3 : ρ (b - algebraMap k Q (Coalgebra.counit (R := k) b)) = 0 := h2
      rw [map_sub, sub_eq_zero] at h3
      rw [HopfNormal.one_apply]
      exact h3.trans (AlgHomClass.commutes ρ _)
    have h2 : (grpHom ρ).hom.hom = 1 := by
      have h3 := congrArg (ptEquiv (k := k) (C := Q) E) h1
      rw [← ptEquiv_res, map_one] at h3
      have h4 : ptEquiv E (gen k E) = 𝟙 (specGrp k E).X := Over.OverMorphism.ext (Spec.map_id _)
      rw [h4] at h3
      exact (Category.id_comp _).symm.trans h3
    have hρ' : (grpHom ρ).hom.hom = eU.inv.hom.hom ≫ i.hom.hom ≫ 𝟙 _ := congr(($hρ).hom.hom)
    have hcU : eU.hom.hom.hom ≫ eU.inv.hom.hom = 𝟙 _ := congr(($(eU.hom_inv_id)).hom.hom)
    have h3 : i.hom.hom = eU.hom.hom.hom ≫ (grpHom ρ).hom.hom := by
      rw [hρ', Category.comp_id, reassoc_of% hcU]
    rw [h3, h2, MonObj.comp_one]
  -- the second quotient is a quotient of the first one
  have hmem (x : B') : f (b' x) ∈ HopfNormal.invariants π := by
    have h1 : b' x ∈ HopfNormal.invariants ρ₀ := by
      have h2 : b' x ∈ Set.range b' := ⟨x, rfl⟩
      rw [hb'r] at h2
      exact h2
    refine mem_invariants.mpr fun A _ _ c n ↦ ?_
    obtain ⟨n₀, hn₀⟩ : ∃ n₀ : Pt k D₀ A, res ρ₀ n₀ = res f (res π n) := by
      have hle (y : B) (hy : y ∈ RingHom.ker (ρ₀ : B →+* D₀)) : (res f (res π n)).ofConv y = 0 := by
        rw [hker₀] at hy
        have h2 : π (f y) = 0 := hy
        change n (π (f y)) = 0
        rw [h2]
        exact map_zero n.ofConv
      exact ⟨WithConv.toConv (AlgHom.liftOfSurjective (ρ₀ : B →ₐ[k] D₀) hρ₀ (res f (res π n)).ofConv hle), pt_ext fun y ↦
        AlgHom.liftOfSurjective_apply (ρ₀ : B →ₐ[k] D₀) hρ₀ (res f (res π n)).ofConv hle y⟩
    have h2 := mem_invariants.mp h1 A (res f c) n₀
    rw [hn₀, ← map_mul] at h2
    exact h2
  obtain ⟨g', hg'⟩ : ∃ g' : B' →ₐc[k] Q, ∀ x, g (g' x) = f (b' x) := by
    have hrange (x : B') : ∃ y, g y = f (b' x) := by
      have h1 : f (b' x) ∈ Set.range g := by
        rw [hgr]
        exact hmem x
      exact h1
    choose φ hφ using hrange
    let φ' : B' →ₐ[k] Q :=
      { toFun := φ
        map_one' := hg (by rw [hφ, map_one, map_one, map_one])
        map_mul' := fun x y ↦ hg (by rw [hφ, map_mul, map_mul, map_mul, hφ, hφ])
        map_zero' := hg (by rw [hφ, map_zero, map_zero, map_zero])
        map_add' := fun x y ↦ hg (by rw [hφ, map_add, map_add, map_add, hφ, hφ])
        commutes' := fun c ↦ hg (by rw [hφ, AlgHomClass.commutes, AlgHomClass.commutes, AlgHomClass.commutes]) }
    have hφ' (x : B') : g (φ' x) = f (b' x) := hφ x
    refine ⟨BialgHom.ofAlgHom φ' (AlgHom.ext fun x ↦ ?_) (AlgHom.ext fun x ↦ ?_), hφ'⟩
    · change Coalgebra.counit (R := k) (φ' x) = Coalgebra.counit (R := k) x
      rw [← CoalgHomClass.counit_comp_apply g, hφ', CoalgHomClass.counit_comp_apply, CoalgHomClass.counit_comp_apply]
    · have hgg : Function.Injective (TensorProduct.map (g : Q →ₗ[k] C) (g : Q →ₗ[k] C)) := TensorProduct.map_injective_of_flat_flat _ _ hg hg
      refine hgg ?_
      change TensorProduct.map (g : Q →ₗ[k] C) (g : Q →ₗ[k] C) (TensorProduct.map φ'.toLinearMap φ'.toLinearMap (Coalgebra.comul (R := k) x)) =
        TensorProduct.map (g : Q →ₗ[k] C) (g : Q →ₗ[k] C) (Coalgebra.comul (R := k) (φ' x))
      have e1 : Coalgebra.comul (R := k) (g (φ' x)) = TensorProduct.map (g : Q →ₗ[k] C) (g : Q →ₗ[k] C) (Coalgebra.comul (R := k) (φ' x)) :=
        (CoalgHomClass.map_comp_comul_apply g (φ' x)).symm
      have e2 : Coalgebra.comul (R := k) ((f.comp b') x) = TensorProduct.map ((f.comp b' : B' →ₐc[k] C) : B' →ₗ[k] C) ((f.comp b' : B' →ₐc[k] C) : B' →ₗ[k] C)
          (Coalgebra.comul (R := k) x) := (CoalgHomClass.map_comp_comul_apply (f.comp b') x).symm
      rw [← e1, hφ']
      refine Eq.trans ?_ e2.symm
      rw [← LinearMap.comp_apply, ← TensorProduct.map_comp]
      congr 2
      · exact LinearMap.ext hφ'
      · exact LinearMap.ext hφ'
  have hg'inj : Function.Injective g' := fun x y hxy ↦ hb' (hf (by rw [← hg', hxy, hg']))
  -- the image of the unipotent subgroup of `G'` in the second quotient is trivial
  obtain ⟨E, _, _, ρ, hρ, rfl, hE, hEu, hEn⟩ := hJ
  obtain ⟨E', _, _, ρ', hρ', hker', hE', hE'u, hE'n⟩ := isUnipotentNormal_image hb' hρ hEu hEn
  have htriv := hQ.counit_eq_of_quotient (Iso.refl _) hg'inj hρ' hE'u hE'n
  rw [← hker₀, hb'ker]
  refine Ideal.span_le.mpr ?_
  rintro _ ⟨x, hx, rfl⟩
  have h1 : x ∈ RingHom.ker (ρ' : B' →+* E') := by
    change ρ' x = 0
    have hx0 : Coalgebra.counit (R := k) x = 0 := hx
    rw [htriv, hx0, map_zero]
  rw [hker'] at h1
  exact h1

/-- XIX 1.7.2: let `q : G ⟶ G'` be a surjective homomorphism of smooth connected affine groups over an algebraically closed field, and `j : R ⟶ G`, `j' : R' ⟶ G'` the unipotent
radicals. Then `q` maps `R` to `R'`, and the homomorphism `v : R ⟶ R'` is faithfully flat. So the image of the unipotent radical of `G` is the unipotent radical of `G'`. -/
theorem exists_surjective_unipotentRadical {G G' : Grp (Over (Spec (.of k)))} [IsAffineHom G.X.hom] [Smooth G.X.hom] [ConnectedSpace G.X.left] [IsAffineHom G'.X.hom]
    [Smooth G'.X.hom] [ConnectedSpace G'.X.left] (q : G ⟶ G') [Surjective q.hom.hom.left] {R R' : Grp (Over (Spec (.of k)))} {j : R ⟶ G} {j' : R' ⟶ G'}
    (hj : IsConnectedUnipotentNormal j) (hmax : ∀ (U : Grp (Over (Spec (.of k)))) (i : U ⟶ G), IsConnectedUnipotentNormal i → ∃ v : U ⟶ R, v ≫ j = i)
    (hj' : IsConnectedUnipotentNormal j') (hmax' : ∀ (U : Grp (Over (Spec (.of k)))) (i : U ⟶ G'), IsConnectedUnipotentNormal i → ∃ v : U ⟶ R', v ≫ j' = i) :
    ∃ v : R ⟶ R', v ≫ j' = j ≫ q ∧ Flat v.hom.hom.left ∧ Surjective v.hom.hom.left := by
  obtain ⟨C, _, _, ⟨eG⟩⟩ := exists_specGrp_iso (R := CommRingCat.of k) G
  obtain ⟨B, _, _, ⟨eB⟩⟩ := exists_specGrp_iso (R := CommRingCat.of k) G'
  have hft : Algebra.FiniteType k C := finiteType_of_iso eG
  have hdom : IsDomain C := isDomain_of_specGrp_iso eG
  have hdomB : IsDomain B := isDomain_of_specGrp_iso eB
  obtain ⟨f, hf⟩ := exists_grpHom_eq (eG.inv ≫ q ≫ eB.hom)
  have i1 := isIso_left_of_grpIso eB
  have i2 : IsIso eG.inv.hom.hom.left := isIso_left_of_grpIso eG.symm
  have hsurj : Surjective (grpHom f).hom.hom.left := by
    rw [hf]
    exact inferInstanceAs (Surjective (eG.inv.hom.hom.left ≫ q.hom.hom.left ≫ eB.hom.hom.hom.left))
  have hinj : Function.Injective f := injective_of_surjective
  obtain ⟨D, _, _, eR, π, hπ, hπs, D₁, _, _, π₁, hπ₁s, hπ₁k, hD₁, hD₁u, hD₁n⟩ := exists_isUnipotentNormal eG hj
  obtain ⟨E, _, _, eR', ρ, hρ, hρs, hJ'⟩ := exists_isUnipotentNormal eB hj'
  -- the ideal of `R` is the smallest one
  have hmin (J : Ideal C) (hJ : HopfRadical.IsUnipotentNormal (k := k) J) : RingHom.ker (π₁ : C →+* D₁) ≤ J := by
    obtain ⟨E₁, _, _, σ, hσ, hσk, hU⟩ := exists_isConnectedUnipotentNormal eG hJ
    obtain ⟨v, hv⟩ := hmax _ _ hU
    obtain ⟨w, hw⟩ := exists_grpHom_eq (v ≫ eR.hom)
    intro c hc
    rw [hπ₁k] at hc
    rw [← hσk]
    have h1 : grpHom σ = grpHom w ≫ grpHom π := by
      rw [hw, hπ, Category.assoc, Iso.hom_inv_id_assoc, reassoc_of% hv, Iso.inv_hom_id, Category.comp_id]
    have h2 : res σ (gen k E₁) = res π (res w (gen k E₁)) := by
      refine (ptEquiv (k := k) (C := C) E₁).injective ?_
      rw [← ptEquiv_res, ← ptEquiv_res, ← ptEquiv_res, h1, Category.assoc]
      rfl
    have h3 : σ c = w (π c) := congr(($h2).ofConv c)
    change σ c = 0
    rw [h3, show π c = 0 from hc, map_zero]
  have hle := ker_comp_le_of_unipotentNormal hinj hπ₁s hD₁u hD₁n hmin hJ'
  have hJ := isUnipotentNormal_image hinj hπ₁s hD₁u hD₁n
  -- the ideal of `R'` is the smallest one
  have hle' : RingHom.ker (ρ : B →+* E) ≤ RingHom.ker ((π₁.comp f : B →ₐc[k] D₁) : B →+* D₁) := by
    obtain ⟨E₁, _, _, σ, hσ, hσk, hU⟩ := exists_isConnectedUnipotentNormal eB hJ
    obtain ⟨v, hv⟩ := hmax' _ _ hU
    obtain ⟨w, hw⟩ := exists_grpHom_eq (v ≫ eR'.hom)
    intro c hc
    rw [← hσk]
    have h1 : grpHom σ = grpHom w ≫ grpHom ρ := by
      rw [hw, hρ, Category.assoc, Iso.hom_inv_id_assoc, reassoc_of% hv, Iso.inv_hom_id, Category.comp_id]
    have h2 : res σ (gen k E₁) = res ρ (res w (gen k E₁)) := by
      refine (ptEquiv (k := k) (C := B) E₁).injective ?_
      rw [← ptEquiv_res, ← ptEquiv_res, ← ptEquiv_res, h1, Category.assoc]
      rfl
    have h3 : σ c = w (ρ c) := congr(($h2).ofConv c)
    change σ c = 0
    rw [h3, show ρ c = 0 from hc, map_zero]
  have hiff (b : B) : ρ b = 0 ↔ π (f b) = 0 := by
    have h1 : π₁ (f b) = 0 ↔ π (f b) = 0 := by
      have h2 : f b ∈ RingHom.ker (π₁ : C →+* D₁) ↔ f b ∈ RingHom.ker (π : C →+* D) := by rw [hπ₁k]
      exact h2
    rw [← h1]
    exact ⟨fun h ↦ hle' h, fun h ↦ hle h⟩
  -- the homomorphism between the radicals
  obtain ⟨w, hw⟩ := HopfRadical.exists_bialgHom_factor ρ hρs (π.comp f) fun b hb ↦ (hiff b).mp hb
  have hwρ (b : B) : w (ρ b) = π (f b) := congr($hw b)
  have hwinj : Function.Injective w := by
    rw [injective_iff_map_eq_zero]
    intro e he
    obtain ⟨b, rfl⟩ := hρs e
    rw [hwρ] at he
    exact (hiff b).mpr he
  have hff := faithfullyFlat_of_injective w hwinj
  have hcomp : grpHom w ≫ grpHom ρ = grpHom π ≫ grpHom f := by
    refine Grp.hom_ext _ _ ?_
    change (grpHom w).hom.hom ≫ (grpHom ρ).hom.hom = (grpHom π).hom.hom ≫ (grpHom f).hom.hom
    refine Over.OverMorphism.ext ?_
    change Spec.map _ ≫ Spec.map _ = Spec.map _ ≫ Spec.map _
    rw [← Spec.map_comp, ← Spec.map_comp]
    refine congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun b ↦ ?_))
    exact hwρ b
  have i3 := isIso_left_of_grpIso eR
  have i4 : IsIso eR'.inv.hom.hom.left := isIso_left_of_grpIso eR'.symm
  have hflat₀ : Flat (grpHom w).hom.hom.left := by
    have h1 : Flat (Spec.map (CommRingCat.ofHom (w : E →+* D))) := by
      rw [HasRingHomProperty.Spec_iff (P := @Flat)]
      exact hff.flat
    exact h1
  have hsurj₀ : Surjective (grpHom w).hom.hom.left := ⟨(RingHom.FaithfullyFlat.iff_flat_and_comap_surjective.mp hff).2⟩
  refine ⟨eR.hom ≫ grpHom w ≫ eR'.inv, ?_, inferInstanceAs (Flat (eR.hom.hom.hom.left ≫ (grpHom w).hom.hom.left ≫ eR'.inv.hom.hom.left)),
    inferInstanceAs (Surjective (eR.hom.hom.hom.left ≫ (grpHom w).hom.hom.left ≫ eR'.inv.hom.hom.left))⟩
  have h1 : eR'.inv ≫ j' = grpHom ρ ≫ eB.inv := by
    rw [hρ, Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [Category.assoc, Category.assoc, h1, reassoc_of% hcomp, hπ, hf]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id]

end Radical

end SGA.SGA3.ExposeXIX
