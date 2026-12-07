/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.CommAlg.HopfUnipotentRadical
import SGA.SGA3.ExposeVIA.NormalSubgroups
import SGA.SGA3.ExposeXII.SolvableGroups
import SGA.SGA3.ExposeXVII.CommutativeGroupsProduct

/-!
# SGA 3, Exposé XIX, 1.2, 1.6, 1.7 and 2.7: the unipotent radical and reductive groups

Let `k` be an algebraically closed field.

* `IsConnectedUnipotentNormal i`: `i : U ⟶ G` is a smooth connected unipotent normal closed subgroup.
* `exists_unipotentRadical`: 1.2. A smooth connected affine group has a largest smooth connected unipotent normal closed subgroup, the unipotent radical.
* `IsReductiveGroup G`: 1.6.1. `G` is smooth, affine and connected, and the unipotent radical is trivial.
* `isReductiveGroup_of_isMultiplicativeType`: tori are reductive. `isDiagonalizable_of_isReductiveGroup`: commutative reductive groups are diagonalizable, so they are tori.
* `IsReductiveGroup.normal`: 1.7, smooth connected normal closed subgroups of reductive groups are reductive.
* `IsReductive G`: 2.7, reductive group schemes over any base, and `IsReductive.baseChange`.
-/

set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory TensorProduct
open MonObj SGA.SGA3.ExposeVIII SGA.SGA3.ExposeIX GroupScheme HopfNormal
open SGA.SGA3.ExposeVIA (grpHom exists_grpHom_eq surjective_of_isClosedImmersion isNormal_of_rangeFunctor rangeFunctor_isNormal_iff rangeFunctor_isNormal_of_iso
  exists_fac_of_ker_le)
open SGA.SGA3.ExposeXVII (IsUnipotent finiteType_of_iso isIso_left_of_grpIso isUnipotent_iff_isCounipotent)

namespace SGA.SGA3.ExposeXIX

variable {k : Type u} [Field k]

/-- A smooth connected unipotent normal closed subgroup. -/
structure IsConnectedUnipotentNormal {G U : Grp (Over (Spec (.of k)))} (i : U ⟶ G) : Prop where
  isClosedImmersion : IsClosedImmersion i.hom.hom.left
  smooth : Smooth U.X.hom
  connectedSpace : ConnectedSpace U.X.left
  isUnipotent : IsUnipotent U
  isNormal : (rangeFunctor i.hom.hom).IsNormal

/-- XIX 1.6.1: a group scheme over an algebraically closed field is reductive, if it is smooth, affine and connected, and every smooth connected unipotent normal closed subgroup is
trivial. (SGA: the unipotent radical is trivial; see `exists_unipotentRadical`. The definition makes sense over every field, but it is meant for algebraically closed fields.) -/
structure IsReductiveGroup (G : Grp (Over (Spec (.of k)))) : Prop where
  isAffineHom : IsAffineHom G.X.hom
  smooth : Smooth G.X.hom
  connectedSpace : ConnectedSpace G.X.left
  eq_one : ∀ (U : Grp (Over (Spec (.of k)))) (i : U ⟶ G), IsConnectedUnipotentNormal i → i.hom.hom = 1

section Radical

variable [IsAlgClosed k] {G : Grp (Over (Spec (.of k)))} [IsAffineHom G.X.hom] [Smooth G.X.hom] [ConnectedSpace G.X.left]

omit [IsAlgClosed k] [Smooth G.X.hom] [ConnectedSpace G.X.left] in
/-- A smooth connected unipotent normal closed subgroup defines an ideal of the functions on the group. -/
lemma exists_isUnipotentNormal {C : Type u} [CommRing C] [HopfAlgebra k C] (eG : G ≅ specGrp k C) {U : Grp (Over (Spec (.of k)))} {i : U ⟶ G}
    (hi : IsConnectedUnipotentNormal i) : ∃ (D : Type u) (_ : CommRing D) (_ : HopfAlgebra k D) (eU : U ≅ specGrp k D) (π : C →ₐc[k] D),
      grpHom π = eU.inv ≫ i ≫ eG.hom ∧ Function.Surjective π ∧ HopfRadical.IsUnipotentNormal (k := k) (RingHom.ker (π : C →+* D)) := by
  have hcl := hi.isClosedImmersion
  have hsm := hi.smooth
  have hcon := hi.connectedSpace
  have haU : IsAffineHom U.X.hom := by
    rw [← Over.w i.hom.hom]
    infer_instance
  obtain ⟨D, _, _, ⟨eU⟩⟩ := exists_specGrp_iso (R := CommRingCat.of k) U
  have hft : Algebra.FiniteType k D := finiteType_of_iso eU
  have hdom : IsDomain D := ExposeXII.isDomain_of_specGrp_iso eU
  obtain ⟨π, hπ⟩ := exists_grpHom_eq (eU.inv ≫ i ≫ eG.hom)
  have i1 := isIso_left_of_grpIso eG
  have i2 : IsIso eU.inv.hom.hom.left := isIso_left_of_grpIso eU.symm
  have hcl' : IsClosedImmersion (grpHom π).hom.hom.left := by
    rw [hπ]
    change IsClosedImmersion (eU.inv.hom.hom.left ≫ i.hom.hom.left ≫ eG.hom.hom.hom.left)
    infer_instance
  have hsurj : Function.Surjective π := by
    have h1 : IsClosedImmersion (Spec.map (CommRingCat.ofHom (π : C →+* D))) := hcl'
    exact surjective_of_isClosedImmersion (CommRingCat.ofHom (π : C →+* D))
  exact ⟨D, _, _, eU, π, hπ, hsurj, D, _, _, π, hsurj, rfl, hdom, (isUnipotent_iff_isCounipotent eU).mp hi.isUnipotent,
    isNormal_of_rangeFunctor (rangeFunctor_isNormal_of_iso i (grpHom π) eG eU hπ.symm hi.isNormal)⟩

omit [IsAffineHom G.X.hom] [ConnectedSpace G.X.left] in
/-- An ideal which defines an integral normal unipotent subgroup defines a smooth connected unipotent normal closed subgroup. -/
lemma exists_isConnectedUnipotentNormal {C : Type u} [CommRing C] [HopfAlgebra k C] (eG : G ≅ specGrp k C) {J : Ideal C} (hJ : HopfRadical.IsUnipotentNormal (k := k) J) :
    ∃ (D : Type u) (_ : CommRing D) (_ : HopfAlgebra k D) (π : C →ₐc[k] D), Function.Surjective π ∧ RingHom.ker (π : C →+* D) = J ∧
      IsConnectedUnipotentNormal (grpHom π ≫ eG.inv) := by
  obtain ⟨D, _, _, π, hπ, hker, hD, hDu, hDn⟩ := hJ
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
  · exact (isUnipotent_iff_isCounipotent (Iso.refl (specGrp k D))).mpr hDu
  · refine rangeFunctor_isNormal_of_iso (grpHom π) (grpHom π ≫ eG.inv) eG.symm (Iso.refl _) ?_ (rangeFunctor_isNormal_iff.mpr hDn)
    exact Category.id_comp _

/-- XIX 1.2: a smooth connected affine group scheme `G` over an algebraically closed field has a largest smooth connected unipotent normal closed subgroup, the unipotent
radical. -/
theorem exists_unipotentRadical : ∃ (R : Grp (Over (Spec (.of k)))) (j : R ⟶ G), IsConnectedUnipotentNormal j ∧
    ∀ (U : Grp (Over (Spec (.of k)))) (i : U ⟶ G), IsConnectedUnipotentNormal i → ∃ v : U ⟶ R, v ≫ j = i := by
  obtain ⟨C, _, _, ⟨eG⟩⟩ := exists_specGrp_iso (R := CommRingCat.of k) G
  have hft : Algebra.FiniteType k C := finiteType_of_iso eG
  have hdom : IsDomain C := ExposeXII.isDomain_of_specGrp_iso eG
  obtain ⟨J, hJ, hmin⟩ := HopfRadical.exists_unipotentRadical k C
  obtain ⟨E, _, _, ρ, hρ, hker, hR⟩ := exists_isConnectedUnipotentNormal eG hJ
  refine ⟨specGrp k E, grpHom ρ ≫ eG.inv, hR, fun U i hi ↦ ?_⟩
  obtain ⟨D, _, _, eU, π, hπ, -, hD⟩ := exists_isUnipotentNormal eG hi
  obtain ⟨v, hv⟩ := exists_fac_of_ker_le ρ hρ π fun c hc ↦ by
    have h1 : c ∈ J := by
      rw [← hker]
      exact hc
    exact hmin _ hD h1
  refine ⟨eU.hom ≫ v, ?_⟩
  rw [Category.assoc, reassoc_of% hv, hπ, Category.assoc, Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id]

omit [IsAlgClosed k] in
/-- XIX 1.6.1: a smooth connected affine group is reductive iff its unipotent radical (a largest smooth connected unipotent normal closed subgroup) is trivial. -/
theorem isReductiveGroup_iff {R : Grp (Over (Spec (.of k)))} {j : R ⟶ G} (hj : IsConnectedUnipotentNormal j)
    (hmax : ∀ (U : Grp (Over (Spec (.of k)))) (i : U ⟶ G), IsConnectedUnipotentNormal i → ∃ v : U ⟶ R, v ≫ j = i) : IsReductiveGroup G ↔ j.hom.hom = 1 := by
  refine ⟨fun h ↦ h.eq_one R j hj, fun h ↦ ⟨inferInstance, inferInstance, inferInstance, fun U i hi ↦ ?_⟩⟩
  obtain ⟨v, hv⟩ := hmax U i hi
  have h1 : i.hom.hom = v.hom.hom ≫ j.hom.hom := congr(($hv).hom.hom).symm
  rw [h1, h, MonObj.comp_one]

omit [IsAlgClosed k] in
/-- XIX 1.6: a smooth connected group of multiplicative type (a torus) is reductive. -/
theorem isReductiveGroup_of_isMultiplicativeType (hG : IsMultiplicativeType G) : IsReductiveGroup G :=
  ⟨inferInstance, inferInstance, inferInstance, fun U i hi ↦ by
    have := hi.isClosedImmersion
    have hU : IsMultiplicativeType U := isMultiplicativeType_of_isClosedImmersion hG i
    have h1 : 𝟙 U.X = 1 := ExposeXVII.hom_eq_one_of_isUnipotent hU hi.isUnipotent (𝟙 U)
    rw [← Category.id_comp i.hom.hom, h1, MonObj.one_comp]⟩

omit [IsAffineHom G.X.hom] [Smooth G.X.hom] [ConnectedSpace G.X.left] in
/-- XIX 1.6: a commutative reductive group is diagonalizable. (So it is a torus, since it is smooth and connected.) -/
theorem isDiagonalizable_of_isReductiveGroup (hG : IsReductiveGroup G) (hcomm : ∀ ⦃T : Over (Spec (.of k))⦄ (x y : T ⟶ G.X), x * y = y * x) : IsDiagonalizable G := by
  have h1 := hG.isAffineHom
  have h2 := hG.smooth
  have h3 := hG.connectedSpace
  obtain ⟨M, U, i, j, r, w, hicl, hjcl, hM, hU, hir, hjw, hjr, hiw, hprod⟩ := ExposeXVII.exists_product_decomposition hcomm
  have hjw' : j.hom.hom ≫ w.hom.hom = 𝟙 _ := congr(($hjw).hom.hom)
  have hjwl : j.hom.hom.left ≫ w.hom.hom.left = 𝟙 _ := congr(($hjw').left)
  -- `U` is smooth and connected
  have hwsurj : Surjective w.hom.hom.left := ⟨fun x ↦ ⟨j.hom.hom.left x, by
    rw [← Scheme.Hom.comp_apply, hjwl]
    rfl⟩⟩
  have hUconn : ConnectedSpace U.X.left := hwsurj.surj.connectedSpace (Scheme.Hom.continuous _)
  have haU : IsAffineHom U.X.hom := by
    rw [← Over.w j.hom.hom]
    infer_instance
  have hlU : LocallyOfFiniteType U.X.hom := by
    rw [← Over.w j.hom.hom]
    infer_instance
  have hredG : IsReduced G.X.left := isReduced_of_smooth G.X.hom
  have hredU : IsReduced U.X.left := by
    have h4 : IsAffine U.X.left := isAffine_of_isAffineHom U.X.hom
    have hinj : Function.Injective w.hom.hom.left.appTop := fun a b hab ↦ by
      have h5 : w.hom.hom.left.appTop ≫ j.hom.hom.left.appTop = 𝟙 _ := by
        rw [← Scheme.Hom.comp_appTop, hjwl, Scheme.Hom.id_appTop]
      have h6 (c) : j.hom.hom.left.appTop (w.hom.hom.left.appTop c) = c := congr($h5 c)
      rw [← h6 a, hab, h6]
    have h7 : _root_.IsReduced Γ(U.X.left, ⊤) := isReduced_of_injective w.hom.hom.left.appTop.hom hinj
    have h8 : IsReduced (Spec Γ(U.X.left, ⊤)) := inferInstance
    exact isReduced_of_isOpenImmersion U.X.left.isoSpec.hom
  have hUsm : Smooth U.X.hom := ExposeVIA.smooth_of_isReduced U.X
  -- so `U` is trivial
  have hUu : IsUnipotent U := by
    obtain ⟨D, _, _, ⟨eU⟩⟩ := exists_specGrp_iso (R := CommRingCat.of k) U
    have hft : Algebra.FiniteType k D := finiteType_of_iso eU
    exact (ExposeXVII.isUnipotent_iff_hasUnipotentSeries eU).mpr hU
  have hnorm : (rangeFunctor j.hom.hom).IsNormal := fun T ↦ ⟨fun x hx g ↦ by
    have h5 : g * x * g⁻¹ = x := by
      rw [show g * x = x * g from hcomm (T := T.unop) g x, mul_inv_cancel_right]
    rwa [h5]⟩
  have hj1 : j.hom.hom = 1 := hG.eq_one U j ⟨hjcl, hUsm, hUconn, hUu, hnorm⟩
  have him : Mono i.hom.hom := (Over.forget _).mono_of_mono_map (inferInstanceAs (Mono i.hom.hom.left))
  have hri : r.hom.hom ≫ i.hom.hom = 𝟙 _ := by
    have h5 := hprod (𝟙 G.X)
    rw [hj1, MonObj.comp_one, _root_.mul_one, Category.id_comp] at h5
    exact h5.symm
  have hir' : i.hom.hom ≫ r.hom.hom = 𝟙 _ := congr(($hir).hom.hom)
  have hiso : IsIso i.hom.hom := ⟨r.hom.hom, hir', hri⟩
  have himon : IsMonHom i.hom.hom := inferInstance
  obtain ⟨X, _, hX⟩ := hM
  exact ⟨X, inferInstance, IsSplitBy.of_iso hX (Grp.mkIso (asIso i.hom.hom) himon.one_hom himon.mul_hom).symm⟩

end Radical

section Normal

variable {C D E : Type u} [CommRing C] [HopfAlgebra k C] [CommRing D] [HopfAlgebra k D] [CommRing E] [HopfAlgebra k E]

/-- A point of an affine group with values in a Hopf algebra, which is compatible with the group laws, is a homomorphism. -/
lemma exists_bialgHom_of_point (x : Pt k D E) (h : push (Bialgebra.comulAlgHom k E) x = push Algebra.TensorProduct.includeLeft x * push Algebra.TensorProduct.includeRight x)
    (h1 : push (Bialgebra.counitAlgHom k E) x = 1) : ∃ f : D →ₐc[k] E, res f (gen k E) = x := by
  refine ⟨BialgHom.ofAlgHom x.ofConv ?_ ?_, rfl⟩
  · exact AlgHom.ext fun d ↦ congr(($h1).ofConv d)
  · refine AlgHom.ext fun d ↦ ?_
    have h2 := congr(($h).ofConv d)
    refine Eq.trans ?_ h2.symm
    refine Eq.trans ?_ (AlgHom.convMul_apply _ _ d).symm
    have h3 : Algebra.TensorProduct.map x.ofConv x.ofConv = Algebra.TensorProduct.lift (push (Algebra.TensorProduct.includeLeft : E →ₐ[k] E ⊗[k] E) x).ofConv
        (push (Algebra.TensorProduct.includeRight : E →ₐ[k] E ⊗[k] E) x).ofConv (fun _ _ ↦ Commute.all _ _) := Algebra.TensorProduct.ext' fun a b ↦ by
      rw [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.lift_tmul]
      change _ = (x a ⊗ₜ[k] (1 : E)) * ((1 : E) ⊗ₜ[k] x b)
      rw [Algebra.TensorProduct.tmul_mul_tmul, _root_.mul_one, _root_.one_mul]
    exact congr($h3 (Coalgebra.comul (R := k) d))

/-- The generic point is compatible with the group law. -/
lemma push_comul_gen : push (Bialgebra.comulAlgHom k E) (gen k E) = push Algebra.TensorProduct.includeLeft (gen k E) * push Algebra.TensorProduct.includeRight (gen k E) := by
  refine pt_ext fun e ↦ ?_
  refine Eq.trans ?_ (AlgHom.convMul_apply _ _ e).symm
  have h3 : AlgHom.id k (E ⊗[k] E) = Algebra.TensorProduct.lift (push (Algebra.TensorProduct.includeLeft : E →ₐ[k] E ⊗[k] E) (gen k E)).ofConv
      (push (Algebra.TensorProduct.includeRight : E →ₐ[k] E ⊗[k] E) (gen k E)).ofConv (fun _ _ ↦ Commute.all _ _) := Algebra.TensorProduct.ext' fun a b ↦ by
    rw [Algebra.TensorProduct.lift_tmul]
    change a ⊗ₜ[k] b = (a ⊗ₜ[k] (1 : E)) * ((1 : E) ⊗ₜ[k] b)
    rw [Algebra.TensorProduct.tmul_mul_tmul, _root_.mul_one, _root_.one_mul]
  exact congr($h3 (Coalgebra.comul (R := k) e))

variable [IsAlgClosed k] [Algebra.FiniteType k C] [IsDomain C]

/-- XIX 1.7: let `H` be a normal closed subgroup of `G`. The largest integral normal unipotent subgroup `R` of `H` is normal in `G`: conjugation by a point of `G` is an automorphism
of `H`. -/
lemma isNormal_of_least {σ : C →ₐc[k] D} (hσ : Function.Surjective σ) (hσn : HopfNormal.IsNormal σ) {ρ : D →ₐc[k] E} (hρ : Function.Surjective ρ) [IsDomain E]
    (hEu : HopfUnipotent.IsCounipotent k E) (hρn : HopfNormal.IsNormal ρ)
    (hmin : ∀ J, HopfRadical.IsUnipotentNormal (k := k) J → RingHom.ker (ρ : D →+* E) ≤ J) : HopfNormal.IsNormal (ρ.comp σ) := by
  have hπ : Function.Surjective (ρ.comp σ) := hρ.comp hσ
  refine HopfRadical.isNormal_of_points hπ fun p c hc ↦ ?_
  let a (A : Type u) [CommRing A] [Algebra k A] : Pt k C A := push (Algebra.ofId k A) p
  have ha {A B : Type u} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B] (φ : A →ₐ[k] B) : push φ (a A) = a B := pt_ext fun c ↦ φ.commutes (p c)
  obtain ⟨x, hx⟩ := hσn E (a E) (res ρ (gen k E))
  have hinj (A : Type u) [CommRing A] [Algebra k A] : Function.Injective (res σ : Pt k D A →* Pt k C A) := HopfRadical.res_injective hσ
  have hpush {A : Type u} [CommRing A] [Algebra k A] (φ : E →ₐ[k] A) : res σ (push φ x) = a A * res σ (res ρ (push φ (gen k E))) * (a A)⁻¹ := by
    rw [← push_res, ← hx, map_mul, map_mul, map_inv, ha, push_res, push_res]
  -- the conjugate subgroup
  obtain ⟨f, hf⟩ := exists_bialgHom_of_point x (hinj _ (by
    rw [hpush, push_comul_gen, map_mul, map_mul, map_mul, hpush, hpush]
    group)) (hinj _ (by
    rw [hpush]
    have h1 : push (Bialgebra.counitAlgHom k E) (gen k E) = 1 := rfl
    rw [h1, map_one, map_one, _root_.mul_one, mul_inv_cancel]))
  have hfx (d : D) : f d = x d := congr(($hf).ofConv d)
  have hfs : Function.Surjective f := by
    let S : Subalgebra k E := AlgHom.range (f : D →ₐ[k] E)
    let x' : Pt k D S := WithConv.toConv ((f : D →ₐ[k] E).rangeRestrict)
    have hx' : push S.val x' = x := pt_ext fun d ↦ hfx d
    let y : Pt k C S := (a S)⁻¹ * res σ x' * a S
    have hy : push S.val y = res σ (res ρ (gen k E)) := by
      rw [map_mul, map_mul, map_inv, ha, push_res, hx', ← hx]
      group
    intro e
    obtain ⟨c, rfl⟩ := hπ e
    have h1 : S.val (y c) = ρ (σ c) := congr(($hy).ofConv c)
    obtain ⟨d, hd⟩ := (y c).2
    exact ⟨d, hd.trans h1⟩
  have hfres {A : Type u} [CommRing A] [Algebra k A] (n : Pt k E A) : res σ (res f n) = a A * res σ (res ρ n) * (a A)⁻¹ := by
    have h1 : res f n = push n.ofConv x := by rw [← hf]; rfl
    rw [h1, hpush]
    rfl
  have hfn : HopfNormal.IsNormal f := fun A _ _ g n ↦ by
    obtain ⟨g', hg'⟩ := hσn.conj (a A) g
    obtain ⟨n', hn'⟩ := hρn A g' n
    refine ⟨n', hinj A ?_⟩
    rw [map_mul, map_mul, map_inv, hfres, hfres, ← hn', map_mul, map_mul, map_inv, ← hg']
    group
  have hle := hmin _ ⟨E, inferInstance, inferInstance, f, hfs, rfl, inferInstance, hEu, hfn⟩
  have h1 : f (σ c) = 0 := hle (show σ c ∈ RingHom.ker (ρ : D →+* E) from hc)
  have h2 : (a E * res (ρ.comp σ) (gen k E) * (a E)⁻¹) c = x (σ c) := congr(($hx).ofConv c)
  change (a E * res (ρ.comp σ) (gen k E) * (a E)⁻¹) c = 0
  rw [h2, ← hfx, h1]

end Normal

/-- XIX 1.7: a smooth connected normal closed subgroup of a reductive group over an algebraically closed field is reductive. -/
theorem IsReductiveGroup.normal [IsAlgClosed k] {G H : Grp (Over (Spec (.of k)))} (hG : IsReductiveGroup G) (i : H ⟶ G) [IsClosedImmersion i.hom.hom.left] [Smooth H.X.hom]
    [ConnectedSpace H.X.left] (hi : (rangeFunctor i.hom.hom).IsNormal) : IsReductiveGroup H := by
  have h1 := hG.isAffineHom
  have h2 := hG.smooth
  have h3 := hG.connectedSpace
  have haH : IsAffineHom H.X.hom := by
    rw [← Over.w i.hom.hom]
    infer_instance
  obtain ⟨C, _, _, ⟨eG⟩⟩ := exists_specGrp_iso (R := CommRingCat.of k) G
  obtain ⟨D, _, _, ⟨eH⟩⟩ := exists_specGrp_iso (R := CommRingCat.of k) H
  have hftC : Algebra.FiniteType k C := finiteType_of_iso eG
  have hdomC : IsDomain C := ExposeXII.isDomain_of_specGrp_iso eG
  have hftD : Algebra.FiniteType k D := finiteType_of_iso eH
  have hdomD : IsDomain D := ExposeXII.isDomain_of_specGrp_iso eH
  obtain ⟨σ, hσ⟩ := exists_grpHom_eq (eH.inv ≫ i ≫ eG.hom)
  have i1 := isIso_left_of_grpIso eG
  have i2 : IsIso eH.inv.hom.hom.left := isIso_left_of_grpIso eH.symm
  have hcl' : IsClosedImmersion (grpHom σ).hom.hom.left := by
    rw [hσ]
    change IsClosedImmersion (eH.inv.hom.hom.left ≫ i.hom.hom.left ≫ eG.hom.hom.hom.left)
    infer_instance
  have hσs : Function.Surjective σ := by
    have h4 : IsClosedImmersion (Spec.map (CommRingCat.ofHom (σ : C →+* D))) := hcl'
    exact surjective_of_isClosedImmersion (CommRingCat.ofHom (σ : C →+* D))
  have hσn : HopfNormal.IsNormal σ := isNormal_of_rangeFunctor (rangeFunctor_isNormal_of_iso i (grpHom σ) eG eH hσ.symm hi)
  -- the unipotent radical of `H`
  obtain ⟨J, hJ, hmin⟩ := HopfRadical.exists_unipotentRadical k D
  obtain ⟨E, _, _, ρ, hρs, rfl, hE, hEu, hρn⟩ := hJ
  have hn : HopfNormal.IsNormal (ρ.comp σ) := isNormal_of_least hσs hσn hρs hEu hρn hmin
  -- it is trivial
  have htriv : ∀ d : D, ρ d = algebraMap k E (Coalgebra.counit (R := k) d) := by
    obtain ⟨E', _, _, π, hπ, hker, hR⟩ := exists_isConnectedUnipotentNormal eG (J := RingHom.ker ((ρ.comp σ : C →ₐc[k] E) : C →+* E))
      ⟨E, inferInstance, inferInstance, ρ.comp σ, hρs.comp hσs, rfl, hE, hEu, hn⟩
    have h4 : (grpHom π ≫ eG.inv).hom.hom = 1 := hG.eq_one _ _ hR
    have hcG : eG.inv.hom.hom ≫ eG.hom.hom.hom = 𝟙 _ := congr(($(eG.inv_hom_id)).hom.hom)
    have h5 : (grpHom π).hom.hom = 1 := by
      have h6 : (grpHom π).hom.hom ≫ eG.inv.hom.hom = 1 := h4
      rw [← Category.comp_id (grpHom π).hom.hom, ← hcG, ← Category.assoc, h6, MonObj.one_comp]
    have h7 : res π (gen k E') = 1 := by
      refine (ExposeVIA.ptEquiv (k := k) (C := C) E').injective ?_
      rw [← ExposeVIA.ptEquiv_res, h5, map_one, MonObj.comp_one]
    intro d
    obtain ⟨c, rfl⟩ := hσs d
    have h8 : π c = algebraMap k E' (Coalgebra.counit (R := k) c) := congr(($h7).ofConv c)
    have h9 : c - algebraMap k C (Coalgebra.counit (R := k) c) ∈ RingHom.ker (π : C →+* E') := by
      change π (c - algebraMap k C (Coalgebra.counit (R := k) c)) = 0
      rw [map_sub, h8, AlgHomClass.commutes, sub_self]
    rw [hker] at h9
    have h10 : ρ (σ (c - algebraMap k C (Coalgebra.counit (R := k) c))) = 0 := h9
    rw [map_sub, map_sub, sub_eq_zero] at h10
    rw [h10, AlgHomClass.commutes, AlgHomClass.commutes, CoalgHomClass.counit_comp_apply]
  refine ⟨haH, inferInstance, inferInstance, fun U j hj ↦ ?_⟩
  obtain ⟨B, _, _, eU, τ, hτ, -, hB⟩ := exists_isUnipotentNormal eH hj
  have hle := hmin _ hB
  -- functions on `U` are constant
  have h4 : res τ (gen k B) = 1 := pt_ext fun d ↦ by
    have h5 : d - algebraMap k D (Coalgebra.counit (R := k) d) ∈ RingHom.ker (ρ : D →+* E) := by
      change ρ (d - algebraMap k D (Coalgebra.counit (R := k) d)) = 0
      rw [map_sub, htriv d, AlgHomClass.commutes, sub_self]
    have h6 : τ (d - algebraMap k D (Coalgebra.counit (R := k) d)) = 0 := hle h5
    rw [map_sub, sub_eq_zero] at h6
    rw [one_apply]
    exact h6.trans (AlgHomClass.commutes τ _)
  have h5 : (grpHom τ).hom.hom = 1 := by
    have h6 := congrArg (ExposeVIA.ptEquiv (k := k) (C := D) B) h4
    rw [← ExposeVIA.ptEquiv_res, map_one] at h6
    have h7 : ExposeVIA.ptEquiv B (gen k B) = 𝟙 (specGrp k B).X := Over.OverMorphism.ext (Spec.map_id _)
    rw [h7] at h6
    exact (Category.id_comp _).symm.trans h6
  have hτ' : (grpHom τ).hom.hom = eU.inv.hom.hom ≫ j.hom.hom ≫ eH.hom.hom.hom := congr(($hτ).hom.hom)
  have hcU : eU.hom.hom.hom ≫ eU.inv.hom.hom = 𝟙 _ := congr(($(eU.hom_inv_id)).hom.hom)
  have hcH : eH.hom.hom.hom ≫ eH.inv.hom.hom = 𝟙 _ := congr(($(eH.hom_inv_id)).hom.hom)
  have h6 : j.hom.hom = eU.hom.hom.hom ≫ (grpHom τ).hom.hom ≫ eH.inv.hom.hom := by
    rw [hτ', Category.assoc, Category.assoc, reassoc_of% hcU, hcH, Category.comp_id]
  rw [h6, h5, MonObj.one_comp, MonObj.comp_one]

section AnyBase

/-- XIX 2.7: a group scheme over any base is reductive, if it is affine and smooth and its geometric fibres are reductive. (SGA: the geometric fibres over the algebraic closures of
the residue fields. Here: over all algebraically closed fields; the two agree by 1.9, which is not proved here.) -/
structure IsReductive {S : Scheme.{u}} (G : Grp (Over S)) : Prop where
  isAffineHom : IsAffineHom G.X.hom
  smooth : Smooth G.X.hom
  geometricFibre : ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (q : Spec (.of Ω) ⟶ S), IsReductiveGroup ((GroupScheme.baseChange q).obj G)

/-- Reductive groups are invariant under isomorphism. -/
lemma IsReductiveGroup.of_iso {G G' : Grp (Over (Spec (.of k)))} (h : IsReductiveGroup G) (e : G' ≅ G) : IsReductiveGroup G' := by
  have h1 := h.isAffineHom
  have h2 := h.smooth
  have h3 := h.connectedSpace
  have i1 := isIso_left_of_grpIso e
  have i2 : IsIso e.inv.hom.hom.left := isIso_left_of_grpIso e.symm
  have hw : e.hom.hom.hom.left ≫ G.X.hom = G'.X.hom := Over.w e.hom.hom.hom
  refine ⟨?_, ?_, ?_, fun U i hi ↦ ?_⟩
  · rw [← hw]
    infer_instance
  · rw [← hw]
    infer_instance
  · exact (asIso e.inv.hom.hom.left).hom.homeomorph.surjective.connectedSpace (Scheme.Hom.continuous _)
  · have hcl := hi.isClosedImmersion
    have h4 : IsConnectedUnipotentNormal (i ≫ e.hom) :=
      ⟨inferInstanceAs (IsClosedImmersion (i.hom.hom.left ≫ e.hom.hom.hom.left)), hi.smooth, hi.connectedSpace, hi.isUnipotent,
        rangeFunctor_isNormal_of_iso i (i ≫ e.hom) e (Iso.refl U) (Category.id_comp _) hi.isNormal⟩
    have h5 : i.hom.hom ≫ e.hom.hom.hom = 1 := h.eq_one U (i ≫ e.hom) h4
    have he : e.hom.hom.hom ≫ e.inv.hom.hom = 𝟙 _ := congr(($(e.hom_inv_id)).hom.hom)
    rw [← Category.comp_id i.hom.hom, ← he, ← Category.assoc, h5, MonObj.one_comp]

/-- XIX 2.7: reductive group schemes are stable under base change. -/
theorem IsReductive.baseChange {S S' : Scheme.{u}} {G : Grp (Over S)} (hG : IsReductive G) (f : S' ⟶ S) : IsReductive ((GroupScheme.baseChange f).obj G) := by
  have h1 := hG.isAffineHom
  have h2 := hG.smooth
  refine ⟨MorphismProperty.pullback_snd (P := @IsAffineHom) G.X.hom f h1, MorphismProperty.pullback_snd (P := @Smooth) G.X.hom f h2, fun Ω _ _ q ↦ ?_⟩
  exact (hG.geometricFibre Ω (q ≫ f)).of_iso (GroupScheme.baseChangeComp f q G).symm

/-- A reductive group scheme over an algebraically closed field is a reductive group in the sense of 1.6.1. -/
theorem IsReductive.isReductiveGroup [IsAlgClosed k] {G : Grp (Over (Spec (.of k)))} (hG : IsReductive G) : IsReductiveGroup G :=
  (hG.geometricFibre k (𝟙 _)).of_iso (GroupScheme.baseChangeId G).symm

end AnyBase

end SGA.SGA3.ExposeXIX
