/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.RingTheory.Jacobson.Artinian
import SGA.SGA3.ExposeXIX.QuotientsReductive

/-!
# SGA 3, Exposé XIX, 1.6.2 (iv), 1.7 and 1.8: the centre of a reductive group

Let `k` be an algebraically closed field.

* `IsReductiveGroup.isDiagonalizable_radical`, `exists_fac_radical_of_central`: 1.6.2 (iv). The radical of a reductive group is a central torus, and it contains every smooth connected
  central closed subgroup. So it is the largest torus of the centre.
* `IsSemisimpleGroup.isFinite_of_central`, `isSemisimpleGroup_iff_centre`: 1.8. A group is semisimple iff it is reductive and its centre is finite.
* `isSemisimpleGroup_quotient_iff`: 1.8. Let `Q` be a central torus of `G`. Then `G / Q` is semisimple iff `G` is reductive and `Q` is the radical of `G`.
-/

set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory TensorProduct
open MonObj SGA.SGA3.ExposeVIII SGA.SGA3.ExposeIX GroupScheme HopfNormal
open SGA.SGA3.ExposeVIA (grpHom exists_grpHom_eq ptEquiv ptEquiv_res exists_fac_of_ker_le surjective_of_isClosedImmersion faithfullyFlat_of_injective)
open SGA.SGA3.ExposeXVII (finiteType_of_iso isIso_left_of_grpIso)
open SGA.SGA3.ExposeXII (isDomain_of_specGrp_iso)

namespace SGA.SGA3.ExposeXIX

variable {k : Type u} [Field k]

/-- A central homomorphism has a normal image. -/
lemma isNormal_of_isCentralHom {G Z : Grp (Over (Spec (.of k)))} {i : Z ⟶ G} (hi : IsCentralHom i) : (rangeFunctor i.hom.hom).IsNormal := fun T ↦ ⟨by
  rintro _ ⟨x, rfl⟩ (g : unop T ⟶ G.X)
  let x' : unop T ⟶ Z.X := x
  have h1 : g * (x' ≫ i.hom.hom) = (x' ≫ i.hom.hom) * g := (hi x' g).eq
  have h2 : g * (x' ≫ i.hom.hom) * g⁻¹ = x' ≫ i.hom.hom := by rw [h1, mul_inv_cancel_right]
  exact ⟨x', h2.symm⟩⟩

/-- A smooth connected central closed subgroup is a solvable normal subgroup. -/
lemma isConnectedSolvableNormal_of_central {G Z : Grp (Over (Spec (.of k)))} {i : Z ⟶ G} [IsClosedImmersion i.hom.hom.left] [Smooth Z.X.hom] [ConnectedSpace Z.X.left]
    (hi : IsCentralHom i) : IsConnectedSolvableNormal i := by
  have hm : Mono i.hom.hom := (Over.forget _).mono_of_mono_map (inferInstanceAs (Mono i.hom.hom.left))
  refine ⟨inferInstance, inferInstance, inferInstance, Group.isSolvable_of_comm fun a b ↦ ?_, isNormal_of_isCentralHom hi⟩
  rw [← cancel_mono i.hom.hom, MonObj.mul_comp, MonObj.mul_comp]
  exact (hi b (a ≫ i.hom.hom)).eq

section Centre

variable [IsAlgClosed k]

/-- An integral Hopf algebra that is finite over an algebraically closed field is the field. -/
lemma eq_algebraMap_counit_of_finite {D : Type u} [CommRing D] [HopfAlgebra k D] [IsDomain D] [Module.Finite k D] (d : D) : d = algebraMap k D (Coalgebra.counit (R := k) d) := by
  obtain ⟨c, rfl⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := k) (K := D)).2 d
  rw [Bialgebra.counit_algebraMap]

/-- If the kernel of the counit is a minimal prime ideal, the Hopf algebra (of finite type) is finite over the field: all points are translates of the unit point. -/
lemma finite_of_counit_minimal {E : Type u} [CommRing E] [HopfAlgebra k E] [Algebra.FiniteType k E]
    (h : RingHom.ker (Bialgebra.counitAlgHom k E) ∈ minimalPrimes E) : Module.Finite k E := by
  have hnt : Nontrivial E := (Bialgebra.counitAlgHom k E).toRingHom.domain_nontrivial
  rw [Module.finite_iff_krullDimLE_zero, Ring.krullDimLE_zero_iff]
  intro I hI
  obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal I hI.ne_top
  obtain ⟨x, hx⟩ := HopfRadical.exists_point_of_ideal (k := k) hm.ne_top
  have hmx : RingHom.ker x = m := (hm.eq_of_le (RingHom.ker_ne_top x) fun a ha ↦ hx a ha).symm
  -- translation by the point `x`
  let p : Pt k E k := WithConv.toConv x
  let a : Pt k E E := push (Algebra.ofId k E) p
  have ha (φ : E →ₐ[k] E) : push φ a = a := pt_ext fun c ↦ φ.commutes (p c)
  let α : Pt k E E := a * gen k E
  let β : Pt k E E := a⁻¹ * gen k E
  have hαβ : push α.ofConv β = gen k E := by
    rw [map_mul, map_inv, ha, push_gen]
    exact inv_mul_cancel_left a (gen k E)
  have hβα : push β.ofConv α = gen k E := by
    rw [map_mul, ha, push_gen]
    exact mul_inv_cancel_left a (gen k E)
  have hεα : push (Bialgebra.counitAlgHom k E) α = p := by
    have h1 : push (Bialgebra.counitAlgHom k E) (gen k E) = 1 := rfl
    have h2 : push (Bialgebra.counitAlgHom k E) a = p := pt_ext fun c ↦ (Bialgebra.counitAlgHom k E).commutes (p c)
    rw [map_mul, h1, h2, _root_.mul_one]
  have hcomap : (RingHom.ker (Bialgebra.counitAlgHom k E)).comap α.ofConv = RingHom.ker x := Ideal.ext fun c ↦ by
    have h1 : Coalgebra.counit (R := k) (α c) = x c := congr(($hεα).ofConv c)
    change Coalgebra.counit (R := k) (α c) = 0 ↔ x c = 0
    rw [h1]
  have hxmin : RingHom.ker x ∈ minimalPrimes E := by
    refine ⟨⟨RingHom.ker_isPrime x, bot_le⟩, fun J ⟨hJ, _⟩ hJx ↦ ?_⟩
    have hJ' : (J.comap β.ofConv).IsPrime := Ideal.comap_isPrime β.ofConv J
    have h1 : J.comap β.ofConv ≤ RingHom.ker (Bialgebra.counitAlgHom k E) := fun c hc ↦ by
      have h2 : β.ofConv c ∈ RingHom.ker x := hJx hc
      rw [← hcomap] at h2
      have h3 : α.ofConv (β.ofConv c) = c := congr(($hαβ).ofConv c)
      have h4 : α.ofConv (β.ofConv c) ∈ RingHom.ker (Bialgebra.counitAlgHom k E) := h2
      rwa [h3] at h4
    have h2 := h.2 ⟨hJ', bot_le⟩ h1
    intro c hc
    rw [← hcomap] at hc
    have h3 : β.ofConv (α.ofConv c) = c := congr(($hβα).ofConv c)
    have h4 : β.ofConv (α.ofConv c) ∈ J := h2 hc
    rwa [h3] at h4
  have h1 : RingHom.ker x ≤ I := hxmin.2 ⟨hI, bot_le⟩ (by rw [hmx]; exact hle)
  have h2 : I = m := le_antisymm hle (by rw [← hmx]; exact h1)
  rw [h2]
  exact hm

variable {G : Grp (Over (Spec (.of k)))}

omit [IsAlgClosed k] in
/-- XIX 1.6.2 (iv): the radical of a reductive group (a largest smooth connected solvable normal closed subgroup) contains every smooth connected central closed subgroup. -/
theorem exists_fac_radical_of_central {R : Grp (Over (Spec (.of k)))} {j : R ⟶ G}
    (hmax : ∀ (U : Grp (Over (Spec (.of k)))) (i : U ⟶ G), IsConnectedSolvableNormal i → ∃ v : U ⟶ R, v ≫ j = i) {Z : Grp (Over (Spec (.of k)))} (i : Z ⟶ G)
    [IsClosedImmersion i.hom.hom.left] [Smooth Z.X.hom] [ConnectedSpace Z.X.left] (hi : IsCentralHom i) : ∃ v : Z ⟶ R, v ≫ j = i :=
  hmax Z i (isConnectedSolvableNormal_of_central hi)

/-- XIX 1.6.2 (iv): the radical of a reductive group is a torus (diagonalizable, smooth and connected) and it is central. -/
theorem IsReductiveGroup.isDiagonalizable_radical (hG : IsReductiveGroup G) {R : Grp (Over (Spec (.of k)))} {j : R ⟶ G} (hj : IsConnectedSolvableNormal j) :
    IsDiagonalizable R ∧ IsCentralHom j := ⟨hG.isDiagonalizable_of_solvable_normal hj, hG.isCentralHom_of_solvable_normal hj⟩

/-- XIX 1.8: every central closed subgroup of a semisimple group is finite. -/
theorem IsSemisimpleGroup.isFinite_of_central (hG : IsSemisimpleGroup G) {Z : Grp (Over (Spec (.of k)))} (i : Z ⟶ G) [IsClosedImmersion i.hom.hom.left] (hi : IsCentralHom i) :
    IsFinite Z.X.hom := by
  have h1 := hG.isAffineHom
  have h2 := hG.smooth
  have h3 := hG.connectedSpace
  have haZ : IsAffineHom Z.X.hom := by
    rw [← Over.w i.hom.hom]
    infer_instance
  have hlZ : LocallyOfFiniteType Z.X.hom := by
    rw [← Over.w i.hom.hom]
    infer_instance
  obtain ⟨E, _, _, ⟨eZ⟩⟩ := exists_specGrp_iso (R := CommRingCat.of k) Z
  have hft : Algebra.FiniteType k E := finiteType_of_iso eZ
  have i1 := isIso_left_of_grpIso eZ
  have i2 : IsIso eZ.inv.hom.hom.left := isIso_left_of_grpIso eZ.symm
  -- the reduced identity component
  obtain ⟨P, hP, hPh⟩ := HopfRadical.exists_identityPrime k E
  let τ : E →ₐc[k] E ⧸ P := Bialgebra.Quotient.mkBialgHom P
  have hτ : Function.Surjective τ := Ideal.Quotient.mk_surjective
  have hPp : P.IsPrime := hP.1.1.1
  have hPd : IsDomain (E ⧸ P) := Ideal.Quotient.isDomain P
  have hft' : Algebra.FiniteType k (E ⧸ P) := Algebra.FiniteType.of_surjective (τ : E →ₐ[k] E ⧸ P) hτ
  let i' : specGrp k (E ⧸ P) ⟶ G := grpHom τ ≫ eZ.inv ≫ i
  have hcl₀ : IsClosedImmersion (grpHom τ).hom.hom.left := IsClosedImmersion.spec_of_surjective _ hτ
  have hcl : IsClosedImmersion i'.hom.hom.left := inferInstanceAs (IsClosedImmersion ((grpHom τ).hom.hom.left ≫ eZ.inv.hom.hom.left ≫ i.hom.hom.left))
  have hlft : LocallyOfFiniteType (specGrp k (E ⧸ P)).X.hom := by
    have h6 : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap k (E ⧸ P)))) := by
      rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
      exact (RingHom.finiteType_algebraMap (A := k) (B := E ⧸ P)).mpr hft'
    exact h6
  have hred : IsReduced (specGrp k (E ⧸ P)).X.left := inferInstanceAs (IsReduced (Spec (.of (E ⧸ P))))
  have hirr : IrreducibleSpace (specGrp k (E ⧸ P)).X.left := inferInstanceAs (IrreducibleSpace (PrimeSpectrum (E ⧸ P)))
  have hsm : Smooth (specGrp k (E ⧸ P)).X.hom := ExposeVIA.smooth_of_isReduced (specGrp k (E ⧸ P)).X
  have hcon : ConnectedSpace (specGrp k (E ⧸ P)).X.left := inferInstance
  have hi' : IsCentralHom i' := fun T h g ↦ by
    have h4 : h ≫ i'.hom.hom = (h ≫ (grpHom τ).hom.hom ≫ eZ.inv.hom.hom) ≫ i.hom.hom := by
      change h ≫ (grpHom τ).hom.hom ≫ eZ.inv.hom.hom ≫ i.hom.hom = _
      simp only [Category.assoc]
    rw [h4]
    exact hi _ g
  have htriv : i'.hom.hom = 1 := hG.eq_one _ i' (isConnectedSolvableNormal_of_central hi')
  -- so it is trivial
  have hm : Mono i'.hom.hom := (Over.forget _).mono_of_mono_map (inferInstanceAs (Mono i'.hom.hom.left))
  have h4 : 𝟙 (specGrp k (E ⧸ P)).X = 1 := by
    rw [← cancel_mono i'.hom.hom, htriv, MonObj.comp_one, MonObj.comp_one]
  have h5 : gen k (E ⧸ P) = 1 := by
    refine (ptEquiv (k := k) (C := E ⧸ P) (E ⧸ P)).injective ?_
    have h6 : ptEquiv (E ⧸ P) (gen k (E ⧸ P)) = 𝟙 (specGrp k (E ⧸ P)).X := Over.OverMorphism.ext (Spec.map_id _)
    rw [h6, map_one]
    exact h4
  have hPker : P = RingHom.ker (Bialgebra.counitAlgHom k E) := by
    refine le_antisymm hP.2 fun e he ↦ ?_
    have he0 : Coalgebra.counit (R := k) e = 0 := he
    have h6 : τ e = algebraMap k (E ⧸ P) (Coalgebra.counit (R := k) (τ e)) := congr(($h5).ofConv (τ e))
    rw [CoalgHomClass.counit_comp_apply, he0, map_zero] at h6
    exact Ideal.Quotient.eq_zero_iff_mem.mp h6
  have hfin : Module.Finite k E := finite_of_counit_minimal (by
    rw [← hPker]
    exact hP.1)
  have h6 : IsFinite (specGrp k E).X.hom := by
    have h7 : IsFinite (Spec.map (CommRingCat.ofHom (algebraMap k E))) := by
      rw [IsFinite.SpecMap_iff]
      exact (RingHom.finite_algebraMap (A := k) (B := E)).mpr hfin
    exact h7
  have h7 : eZ.hom.hom.hom.left ≫ (specGrp k E).X.hom = Z.X.hom := Over.w eZ.hom.hom.hom
  rw [← h7]
  infer_instance

/-- XIX 1.8: let `i : Z ⟶ G` be the centre of `G`: a central closed subgroup that contains all central closed subgroups. Then `G` is semisimple iff it is reductive and `Z` is finite. -/
theorem isSemisimpleGroup_iff_centre {Z : Grp (Over (Spec (.of k)))} (i : Z ⟶ G) [IsClosedImmersion i.hom.hom.left] (hi : IsCentralHom i)
    (hmax : ∀ (U : Grp (Over (Spec (.of k)))) (c : U ⟶ G), IsClosedImmersion c.hom.hom.left → IsCentralHom c → ∃ v : U ⟶ Z, v ≫ i = c) :
    IsSemisimpleGroup G ↔ IsReductiveGroup G ∧ IsFinite Z.X.hom := by
  refine ⟨fun h ↦ ⟨h.isReductiveGroup, h.isFinite_of_central i hi⟩, fun ⟨h, hfin⟩ ↦ ⟨h.isAffineHom, h.smooth, h.connectedSpace, fun R j hj ↦ ?_⟩⟩
  have h1 := h.isAffineHom
  have hcl := hj.isClosedImmersion
  have hsm := hj.smooth
  have hcon := hj.connectedSpace
  obtain ⟨v, hv⟩ := hmax R j hcl (h.isCentralHom_of_solvable_normal hj)
  have hvcl : IsClosedImmersion v.hom.hom.left := by
    have h2 : IsClosedImmersion (v.hom.hom.left ≫ i.hom.hom.left) := by
      have h3 : v.hom.hom.left ≫ i.hom.hom.left = j.hom.hom.left := congr(($hv).hom.hom.left)
      rw [h3]
      exact hcl
    exact IsClosedImmersion.of_comp_isClosedImmersion v.hom.hom.left i.hom.hom.left
  have hRfin : IsFinite R.X.hom := by
    rw [← Over.w v.hom.hom]
    infer_instance
  have haR : IsAffineHom R.X.hom := inferInstance
  obtain ⟨D, _, _, ⟨eR⟩⟩ := exists_specGrp_iso (R := CommRingCat.of k) R
  have hdom : IsDomain D := isDomain_of_specGrp_iso eR
  have i2 : IsIso eR.inv.hom.hom.left := isIso_left_of_grpIso eR.symm
  have hfinD : Module.Finite k D := by
    have h4 : IsFinite (specGrp k D).X.hom := by
      rw [← Over.w eR.inv.hom.hom]
      infer_instance
    have h5 : IsFinite (Spec.map (CommRingCat.ofHom (algebraMap k D))) := h4
    rw [IsFinite.SpecMap_iff] at h5
    exact (RingHom.finite_algebraMap (A := k) (B := D)).mp h5
  have h5 : gen k D = 1 := pt_ext fun d ↦ by
    rw [HopfNormal.one_apply]
    exact eq_algebraMap_counit_of_finite (k := k) d
  have h6 : ptEquiv D (gen k D) = 𝟙 (specGrp k D).X := Over.OverMorphism.ext (Spec.map_id _)
  rw [h5, map_one] at h6
  have hcR : eR.hom.hom.hom ≫ eR.inv.hom.hom = 𝟙 _ := congr(($(eR.hom_inv_id)).hom.hom)
  have h7 : 𝟙 R.X = 1 := by
    rw [← hcR, ← Category.id_comp eR.inv.hom.hom, ← h6]
    change eR.hom.hom.hom ≫ (1 : (specGrp k D).X ⟶ (specGrp k D).X) ≫ eR.inv.hom.hom = 1
    rw [MonObj.one_comp, MonObj.comp_one]
  rw [← Category.id_comp j.hom.hom, h7, MonObj.one_comp]

end Centre

section Quotient

variable [IsAlgClosed k]

/-- The image of an integral normal subgroup with solvable group of points is of the same kind. -/
lemma isSolvableNormal_image {B C D : Type u} [CommRing B] [HopfAlgebra k B] [CommRing C] [HopfAlgebra k C] [CommRing D] [HopfAlgebra k D] [Algebra.FiniteType k C] [IsDomain C]
    {f : B →ₐc[k] C} (hf : Function.Injective f) {π : C →ₐc[k] D} (hπ : Function.Surjective π) [IsDomain D] (hDs : Group.IsSolvable (Pt k D k)) (hDn : HopfNormal.IsNormal π) :
    HopfRadical.IsSolvableNormal (k := k) (RingHom.ker ((π.comp f : B →ₐc[k] D) : B →+* D)) := by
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
  refine ⟨E, inferInstance, inferInstance, ρ, hρ, Ideal.ext fun b ↦ hker' b, hjinj.isDomain (j : E →+* D),
    Group.isSolvable_of_surjective (f := (res j : Pt k D k →* Pt k E k)) (exists_point_lift hjinj), HopfRadical.isNormal_closure hρ hker hsep ?_⟩
  rintro g _ ⟨q, rfl⟩
  obtain ⟨p, rfl⟩ := exists_point_lift hf g
  obtain ⟨q', hq'⟩ := hDn k p q
  refine ⟨q', ?_⟩
  change res f (res π q') = res f p * res f (res π q) * (res f p)⁻¹
  rw [← hq', map_mul, map_mul, map_inv]

omit [IsAlgClosed k] in
/-- A homomorphism to an affine group that is trivial on functions is trivial. -/
lemma hom_eq_one_of_counit {G U : Grp (Over (Spec (.of k)))} {C E : Type u} [CommRing C] [HopfAlgebra k C] [CommRing E] [HopfAlgebra k E] {eG : G ≅ specGrp k C} {eU : U ≅ specGrp k E}
    {i : U ⟶ G} {ρ : C →ₐc[k] E} (hρ : grpHom ρ = eU.inv ≫ i ≫ eG.hom) (h : ∀ c, ρ c = algebraMap k E (Coalgebra.counit (R := k) c)) : i.hom.hom = 1 := by
  have h4 : res ρ (gen k E) = 1 := pt_ext fun c ↦ by
    rw [HopfNormal.one_apply]
    exact h c
  have h5 : (grpHom ρ).hom.hom = 1 := by
    have h6 := congrArg (ptEquiv (k := k) (C := C) E) h4
    rw [← ptEquiv_res, map_one] at h6
    have h7 : ptEquiv E (gen k E) = 𝟙 (specGrp k E).X := Over.OverMorphism.ext (Spec.map_id _)
    rw [h7] at h6
    exact (Category.id_comp _).symm.trans h6
  have hρ' : (grpHom ρ).hom.hom = eU.inv.hom.hom ≫ i.hom.hom ≫ eG.hom.hom.hom := congr(($hρ).hom.hom)
  have hcU : eU.hom.hom.hom ≫ eU.inv.hom.hom = 𝟙 _ := congr(($(eU.hom_inv_id)).hom.hom)
  have hcG : eG.hom.hom.hom ≫ eG.inv.hom.hom = 𝟙 _ := congr(($(eG.hom_inv_id)).hom.hom)
  have h6 : i.hom.hom = eU.hom.hom.hom ≫ (grpHom ρ).hom.hom ≫ eG.inv.hom.hom := by
    rw [hρ', Category.assoc, Category.assoc, reassoc_of% hcU, hcG, Category.comp_id]
  rw [h6, h5, MonObj.one_comp, MonObj.comp_one]

variable {G G' Q : Grp (Over (Spec (.of k)))} [IsAffineHom G.X.hom] [Smooth G.X.hom] [ConnectedSpace G.X.left] [IsAffineHom G'.X.hom] [Smooth G'.X.hom] [ConnectedSpace G'.X.left]

/-- XIX 1.8: let `i : Q ⟶ G` be a smooth connected central closed subgroup of multiplicative type (a central torus) of a smooth connected affine group, and `q : G ⟶ G'` a faithfully flat
homomorphism with kernel `Q`. Then `G' = G / Q` is semisimple iff `G` is reductive and `Q` is the radical of `G` (every smooth connected solvable normal subgroup factors through `Q`). -/
theorem isSemisimpleGroup_quotient_iff (i : Q ⟶ G) [IsClosedImmersion i.hom.hom.left] [Smooth Q.X.hom] [ConnectedSpace Q.X.left] (hi : IsCentralHom i) (hQ : IsMultiplicativeType Q)
    (q : G ⟶ G') [Surjective q.hom.hom.left] (hP : IsPullback i.hom.hom (toUnit Q.X) q.hom.hom η[G'.X]) : IsSemisimpleGroup G' ↔ IsReductiveGroup G ∧
      ∀ (U : Grp (Over (Spec (.of k)))) (c : U ⟶ G), IsConnectedSolvableNormal c → ∃ v : U ⟶ Q, v ≫ i = c := by
  have hQs : IsConnectedSolvableNormal i := isConnectedSolvableNormal_of_central hi
  have hm : Mono i.hom.hom := (Over.forget _).mono_of_mono_map (inferInstanceAs (Mono i.hom.hom.left))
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
  have hcG : eG.hom.hom.hom ≫ eG.inv.hom.hom = 𝟙 _ := congr(($(eG.hom_inv_id)).hom.hom)
  have hcB : eB.hom.hom.hom ≫ eB.inv.hom.hom = 𝟙 _ := congr(($(eB.hom_inv_id)).hom.hom)
  have hf' : (grpHom f).hom.hom = eG.inv.hom.hom ≫ q.hom.hom ≫ eB.hom.hom.hom := congr(($hf).hom.hom)
  constructor
  · intro h
    -- solvable normal subgroups of `G` have a trivial image
    have hfac (U : Grp (Over (Spec (.of k)))) (c : U ⟶ G) (hc : IsConnectedSolvableNormal c) : ∃ v : U ⟶ Q, v ≫ i = c := by
      have hccl := hc.isClosedImmersion
      have haU : IsAffineHom U.X.hom := by
        rw [← Over.w c.hom.hom]
        infer_instance
      obtain ⟨D, _, _, eU, π, hπ, hπs, D₁, _, _, π₁, hπ₁s, hπ₁k, hD₁, hD₁s, hD₁n⟩ := exists_isSolvableNormal eG hc
      obtain ⟨E, _, _, ρ, hρ, hρk, hE⟩ := exists_isConnectedSolvableNormal eB (isSolvableNormal_image hinj hπ₁s hD₁s hD₁n)
      have htriv : (grpHom ρ ≫ eB.inv).hom.hom = 1 := h.eq_one _ _ hE
      have h3 : (grpHom ρ).hom.hom = 1 := by
        have hcB' : eB.inv.hom.hom ≫ eB.hom.hom.hom = 𝟙 _ := congr(($(eB.inv_hom_id)).hom.hom)
        have h4 : (grpHom ρ).hom.hom ≫ eB.inv.hom.hom = 1 := htriv
        rw [← Category.comp_id (grpHom ρ).hom.hom, ← hcB', ← Category.assoc, h4, MonObj.one_comp]
      have h4 (b : B) (hb : Coalgebra.counit (R := k) b = 0) : π (f b) = 0 := by
        have h5 : res ρ (gen k E) = 1 := by
          refine (ptEquiv (k := k) (C := B) E).injective ?_
          rw [← ptEquiv_res, h3, map_one, MonObj.comp_one]
        have h6 : ρ b = algebraMap k E (Coalgebra.counit (R := k) b) := congr(($h5).ofConv b)
        have h7 : b ∈ RingHom.ker (ρ : B →+* E) := by
          change ρ b = 0
          rw [h6, hb, map_zero]
        rw [hρk] at h7
        have h8 : f b ∈ RingHom.ker (π₁ : C →+* D₁) := h7
        rw [hπ₁k] at h8
        exact h8
      have h5 (b : B) : π (f b) = algebraMap k D (Coalgebra.counit (R := k) b) := by
        have h6 := h4 (b - algebraMap k B (Coalgebra.counit (R := k) b)) (by rw [map_sub, Bialgebra.counit_algebraMap, sub_self])
        rw [map_sub, map_sub, sub_eq_zero, AlgHomClass.commutes, AlgHomClass.commutes] at h6
        exact h6
      have h6 : (c ≫ q).hom.hom = 1 := by
        refine hom_eq_one_of_counit (eG := eB) (eU := eU) (ρ := π.comp f) (i := c ≫ q) ?_ h5
        have h7 : grpHom (π.comp f) = grpHom π ≫ grpHom f := by
          refine Grp.hom_ext _ _ (Over.OverMorphism.ext ?_)
          change Spec.map _ = Spec.map _ ≫ Spec.map _
          rw [← Spec.map_comp]
          rfl
        rw [h7, hπ, hf]
        simp only [Category.assoc, Iso.hom_inv_id_assoc]
      have h7 : c.hom.hom ≫ q.hom.hom = toUnit U.X ≫ η[G'.X] := by
        rw [← Hom.one_def]
        exact h6
      let v : U.X ⟶ Q.X := hP.lift c.hom.hom (toUnit U.X) h7
      have hv : v ≫ i.hom.hom = c.hom.hom := hP.lift_fst _ _ _
      have hvm : IsMonHom v := ExposeXVII.isMonHom_of_comp_mono i c v hv
      exact ⟨Grp.ofHom (A := U.X) (B := Q.X) v, Grp.hom_ext _ _ hv⟩
    refine ⟨?_, hfac⟩
    obtain ⟨R, j, hj, hmax⟩ := exists_radical (G := G)
    rw [isReductiveGroup_iff_radical hj hmax]
    obtain ⟨v, hv⟩ := hfac R j hj
    have hjcl := hj.isClosedImmersion
    have hjsm := hj.smooth
    have hjcon := hj.connectedSpace
    have hvcl : IsClosedImmersion v.hom.hom.left := by
      have h2 : IsClosedImmersion (v.hom.hom.left ≫ i.hom.hom.left) := by
        have h3 : v.hom.hom.left ≫ i.hom.hom.left = j.hom.hom.left := congr(($hv).hom.hom.left)
        rw [h3]
        exact hjcl
      exact IsClosedImmersion.of_comp_isClosedImmersion v.hom.hom.left i.hom.hom.left
    have haR : IsAffineHom R.X.hom := by
      rw [← Over.w j.hom.hom]
      infer_instance
    have hRm : IsMultiplicativeType R := isMultiplicativeType_of_isClosedImmersion hQ v
    have hcomm : IsCommMonObj R.X := hRm.isCommMonObj
    exact isDiagonalizable_of_isReductiveGroup (isReductiveGroup_of_isMultiplicativeType hRm) fun T x y ↦ mul_comm x y
  · rintro ⟨h, hmax⟩
    refine ⟨inferInstance, inferInstance, inferInstance, fun U c hc ↦ ?_⟩
    obtain ⟨D, _, _, eQ, π, hπ, hπs, D₁, _, _, π₁, hπ₁s, hπ₁k, hD₁, hD₁s, hD₁n⟩ := exists_isSolvableNormal eG hQs
    -- the kernel of `C → D₁` is generated by the functions on `G'`
    have hπ' : (grpHom π).hom.hom = eQ.inv.hom.hom ≫ i.hom.hom ≫ eG.hom.hom.hom := congr(($hπ).hom.hom)
    have hiq : i.hom.hom ≫ q.hom.hom = 1 := by
      rw [hP.w, ← Hom.one_def]
    have hπf (b : B) (hb : Coalgebra.counit (R := k) b = 0) : π (f b) = 0 := by
      have h3 : (grpHom π).hom.hom ≫ (grpHom f).hom.hom = 1 := by
        rw [hπ', hf']
        simp only [Category.assoc, reassoc_of% hcG]
        rw [← Category.assoc i.hom.hom, hiq, MonObj.one_comp, MonObj.comp_one]
      have h4 : res (π.comp f) (gen k D) = 1 := by
        refine (ptEquiv (k := k) (C := B) D).injective ?_
        have h5 : ptEquiv D (res (π.comp f) (gen k D)) = ptEquiv D (res f (res π (gen k D))) := rfl
        rw [h5, ← ptEquiv_res, ← ptEquiv_res, Category.assoc, h3, map_one, MonObj.comp_one]
      have h5 : π (f b) = algebraMap k D (Coalgebra.counit (R := k) b) := congr(($h4).ofConv b)
      rw [h5, hb, map_zero]
    have hker : RingHom.ker (π₁ : C →+* D₁) = Ideal.span (f '' {b | Coalgebra.counit (R := k) b = 0}) := by
      refine le_antisymm (fun x hx ↦ ?_) (Ideal.span_le.mpr ?_)
      · rw [hπ₁k] at hx
        let I : Ideal C := Ideal.span (f '' {b | Coalgebra.counit (R := k) b = 0})
        let p : Pt k C (C ⧸ I) := WithConv.toConv (Ideal.Quotient.mkₐ k I)
        have hp : res f p = 1 := pt_ext fun b ↦ by
          have h3 : f (b - algebraMap k B (Coalgebra.counit (R := k) b)) ∈ I :=
            Ideal.subset_span ⟨_, (by rw [Set.mem_ofPred_eq, map_sub, Bialgebra.counit_algebraMap, sub_self]), rfl⟩
          have h4 : p (f (b - algebraMap k B (Coalgebra.counit (R := k) b))) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr h3
          rw [HopfNormal.one_apply, res_apply]
          have h5 : p.ofConv (f (b - algebraMap k B (Coalgebra.counit (R := k) b))) = 0 := h4
          rw [map_sub, map_sub, sub_eq_zero, AlgHomClass.commutes, AlgHom.commutes] at h5
          exact h5
        have h3 : (ptEquiv (C ⧸ I) p ≫ eG.inv.hom.hom) ≫ q.hom.hom = toUnit _ ≫ η[G'.X] := by
          have h4 : ptEquiv (C ⧸ I) p ≫ (grpHom f).hom.hom = 1 := by rw [ptEquiv_res, hp, map_one]
          rw [hf'] at h4
          have h5 := congrArg (· ≫ eB.inv.hom.hom) h4
          simp only [Category.assoc, hcB, Category.comp_id, MonObj.one_comp] at h5
          rw [← Hom.one_def, Category.assoc]
          exact h5
        let z := hP.lift (ptEquiv (C ⧸ I) p ≫ eG.inv.hom.hom) (toUnit _) h3
        have hz : z ≫ i.hom.hom = ptEquiv (C ⧸ I) p ≫ eG.inv.hom.hom := hP.lift_fst _ _ _
        obtain ⟨y, hy⟩ := (ptEquiv (k := k) (C := D) (C ⧸ I)).surjective (z ≫ eQ.hom.hom.hom)
        have hcG' : eG.inv.hom.hom ≫ eG.hom.hom.hom = 𝟙 _ := congr(($(eG.inv_hom_id)).hom.hom)
        have hcQ : eQ.hom.hom.hom ≫ eQ.inv.hom.hom = 𝟙 _ := congr(($(eQ.hom_inv_id)).hom.hom)
        have h4 : res π y = p := by
          refine (ptEquiv (k := k) (C := C) (C ⧸ I)).injective ?_
          rw [← ptEquiv_res, hy, hπ', Category.assoc, reassoc_of% hcQ, reassoc_of% hz, hcG', Category.comp_id]
        have h5 : p x = 0 := by
          rw [← h4, res_apply, show π x = 0 from hx]
          exact map_zero y.ofConv
        exact Ideal.Quotient.eq_zero_iff_mem.mp h5
      · rintro _ ⟨b, hb, rfl⟩
        have h3 : f b ∈ RingHom.ker (π : C →+* D) := hπf b hb
        rw [← hπ₁k] at h3
        exact h3
    have hmin (J : Ideal C) (hJ : HopfRadical.IsSolvableNormal (k := k) J) : RingHom.ker (π₁ : C →+* D₁) ≤ J := by
      obtain ⟨E₁, _, _, σ, hσ, hσk, hU⟩ := exists_isConnectedSolvableNormal eG hJ
      obtain ⟨v, hv⟩ := hmax _ _ hU
      obtain ⟨w, hw⟩ := exists_grpHom_eq (v ≫ eQ.hom)
      intro x hx
      rw [hπ₁k] at hx
      rw [← hσk]
      have h1 : grpHom σ = grpHom w ≫ grpHom π := by
        rw [hw, hπ, Category.assoc, Iso.hom_inv_id_assoc, reassoc_of% hv, Iso.inv_hom_id, Category.comp_id]
      have h2 : res σ (gen k E₁) = res π (res w (gen k E₁)) := by
        refine (ptEquiv (k := k) (C := C) E₁).injective ?_
        rw [← ptEquiv_res, ← ptEquiv_res, ← ptEquiv_res, h1, Category.assoc]
        rfl
      have h3 : σ x = w (π x) := congr(($h2).ofConv x)
      change σ x = 0
      rw [h3, show π x = 0 from hx, map_zero]
    obtain ⟨E, _, _, eU, ρ, hρ, hρs, hE⟩ := exists_isSolvableNormal eB hc
    obtain ⟨E', _, _, ρ', hρ's, hρ'k, hE'd, hE's, hE'n⟩ := hE
    have htriv (b : B) : ρ' b = algebraMap k E' (Coalgebra.counit (R := k) b) := counit_eq_of_solvable_quotient hinj hπ₁s hker hD₁s hmin hρ's hE's hE'n b
    refine hom_eq_one_of_counit hρ fun b ↦ ?_
    have h5 : b - algebraMap k B (Coalgebra.counit (R := k) b) ∈ RingHom.ker (ρ : B →+* E) := by
      rw [← hρ'k]
      change ρ' (b - algebraMap k B (Coalgebra.counit (R := k) b)) = 0
      rw [map_sub, htriv b, AlgHomClass.commutes, sub_self]
    have h6 : ρ (b - algebraMap k B (Coalgebra.counit (R := k) b)) = 0 := h5
    rw [map_sub, sub_eq_zero, AlgHomClass.commutes] at h6
    exact h6

end Quotient

end SGA.SGA3.ExposeXIX
