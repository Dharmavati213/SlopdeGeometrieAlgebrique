/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeXVII.CommutativeGroups

/-!
# SGA 3, Exposé XVII, 7.1.1 and 7.2.1 b) over a field

* `isMultiplicativeType_of_extension`: 7.1.1 a) over a field. A commutative affine group which is an extension of a group of multiplicative type by a group of multiplicative
  type is of multiplicative type.
* `exists_product_decomposition`: 7.2.1 b) over an algebraically closed field. A commutative affine group of finite type is the product of a group of multiplicative type and a
  unipotent group.
-/

set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory TensorProduct
open MonObj SGA.SGA3.ExposeVIII SGA.SGA3.ExposeIX SGA.SGA3.ExposeXI GroupScheme GroupPoints HopfUnipotent Coalgebra
open SGA.SGA3.ExposeVIA (grpHom baseChangeSpecGrp isPullback_grpHom faithfullyFlat_of_injective)

namespace SGA.SGA3.ExposeXVII

/-- A morphism of group schemes which is multiplicative on points is a homomorphism. -/
lemma isMonHom_of_points {S : Scheme.{u}} {H G : Grp (Over S)} (v : H.X ⟶ G.X) (h : ∀ ⦃T : Over S⦄ (x y : T ⟶ H.X), (x * y) ≫ v = (x ≫ v) * (y ≫ v)) : IsMonHom v := by
  refine ⟨?_, ?_⟩
  · have h1 := h (1 : 𝟙_ (Over S) ⟶ H.X) 1
    rw [_root_.mul_one] at h1
    have h2 : (1 : 𝟙_ (Over S) ⟶ H.X) ≫ v = 1 := left_eq_mul.mp h1
    rw [Hom.one_def, Hom.one_def, toUnit_unique (toUnit (𝟙_ (Over S))) (𝟙 _), Category.id_comp, Category.id_comp] at h2
    exact h2
  · have h1 := h (fst H.X H.X) (snd H.X H.X)
    have h2 : fst H.X H.X * snd H.X H.X = μ[H.X] := by rw [Hom.mul_def, lift_fst_snd, Category.id_comp]
    rw [h2] at h1
    rw [h1, Hom.mul_def]
    congr 1

variable {k : Type u} [Field k]

/-- A schematically dominant (for example faithfully flat) homomorphism which is trivial has a trivial target. -/
lemma eq_one_of_trivial {G Q : Grp (Over (Spec (.of k)))} (q : G ⟶ Q) [Flat q.hom.hom.left] [Surjective q.hom.hom.left] [QuasiCompact q.hom.hom.left]
    (h : q.hom.hom = 1) : 𝟙 Q.X = 1 := by
  have hepi : Epi q.hom.hom := ExposeIX.epi_of_fpqc _
  rw [← cancel_epi q.hom.hom, Category.comp_id, MonObj.comp_one, h]

/-- XVII 7.1.1 a) over a field: let `G` be a commutative affine group scheme of finite type over a field, `H` a group of multiplicative type with a homomorphism `j : H ⟶ G`, and
`p : G ⟶ K` the quotient by `H`, where `K` is of multiplicative type. Then `G` is of multiplicative type. (SGA: any base.) -/
theorem isMultiplicativeType_of_extension {G H K : Grp (Over (Spec (.of k)))} [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    (hG : ∀ ⦃T : Over (Spec (.of k))⦄ (x y : T ⟶ G.X), x * y = y * x) (hH : IsMultiplicativeType H) (hK : IsMultiplicativeType K) (j : H ⟶ G) (p : G ⟶ K)
    (hp : IsFpqcCoequalizer (G.X ◁ j.hom.hom ≫ μ[G.X]) (fst G.X H.X) p.hom.hom) : IsMultiplicativeType G := by
  obtain ⟨M, Q, i, q, hicl, hM, hMft, hQa, hQft, hU, hqf, hqs, hP, hq, -⟩ := exists_largest_multiplicative_subgroup hG
  have hqc : QuasiCompact q.hom.hom.left := hq.quasiCompact
  -- `q` is trivial on `H`
  have hjq : j.hom.hom ≫ q.hom.hom = 1 := hom_eq_one_of_hasUnipotentSeries hH hU (j ≫ q)
  have hw : (G.X ◁ j.hom.hom ≫ μ[G.X]) ≫ q.hom.hom = fst G.X H.X ≫ q.hom.hom := by
    have h1 : G.X ◁ j.hom.hom ≫ μ[G.X] = fst G.X H.X * (snd G.X H.X ≫ j.hom.hom) := by
      rw [Hom.mul_def]
      congr 1
    rw [h1, MonObj.mul_comp, Category.assoc, hjq, MonObj.comp_one, _root_.mul_one]
  let r : K.X ⟶ Q.X := hp.desc q.hom.hom hw
  have hr : p.hom.hom ≫ r = q.hom.hom := hp.fac _ _
  have hpq : QuasiCompact p.hom.hom.left := hp.quasiCompact
  have hpf : Flat p.hom.hom.left := hp.flat
  have hps : Surjective p.hom.hom.left := hp.surjective
  have hrm : IsMonHom r := by
    have hepi : Epi p.hom.hom := ExposeIX.epi_of_fpqc _
    have hepi₂ : Epi (p.hom.hom ⊗ₘ p.hom.hom) := by
      rw [MonoidalCategory.tensorHom_def]
      have e1 : Epi (p.hom.hom ▷ G.X) := by
        have f1 : Flat (p.hom.hom ▷ G.X).left := MorphismProperty.of_isPullback (P := @Flat) (GroupScheme.isPullback_fst_left p.hom.hom G.X) hpf
        have f2 : Surjective (p.hom.hom ▷ G.X).left := MorphismProperty.of_isPullback (P := @Surjective) (GroupScheme.isPullback_fst_left p.hom.hom G.X) hps
        have f3 : QuasiCompact (p.hom.hom ▷ G.X).left := MorphismProperty.of_isPullback (P := @QuasiCompact) (GroupScheme.isPullback_fst_left p.hom.hom G.X) hpq
        exact ExposeIX.epi_of_fpqc _
      have e2 : Epi (K.X ◁ p.hom.hom) := by
        have f1 : Flat (K.X ◁ p.hom.hom).left := MorphismProperty.of_isPullback (P := @Flat) (ExposeVIB.isPullback_whiskerLeft_snd_left K.X p.hom.hom).flip hpf
        have f2 : Surjective (K.X ◁ p.hom.hom).left :=
          MorphismProperty.of_isPullback (P := @Surjective) (ExposeVIB.isPullback_whiskerLeft_snd_left K.X p.hom.hom).flip hps
        have f3 : QuasiCompact (K.X ◁ p.hom.hom).left :=
          MorphismProperty.of_isPullback (P := @QuasiCompact) (ExposeVIB.isPullback_whiskerLeft_snd_left K.X p.hom.hom).flip hpq
        exact ExposeIX.epi_of_fpqc _
      infer_instance
    refine ⟨?_, ?_⟩
    · rw [← IsMonHom.one_hom p.hom.hom, Category.assoc, hr, IsMonHom.one_hom]
    · rw [← cancel_epi (p.hom.hom ⊗ₘ p.hom.hom), ← Category.assoc, ← IsMonHom.mul_hom, Category.assoc, hr, ← Category.assoc, tensorHom_comp_tensorHom, hr, IsMonHom.mul_hom]
  -- so `q` is trivial
  have hr1 : r = 1 := hom_eq_one_of_hasUnipotentSeries hK hU (Grp.ofHom r)
  have hq1 : q.hom.hom = 1 := by rw [← hr, hr1, MonObj.comp_one]
  have hi : IsIso i.hom.hom := by
    have hm : Mono i.hom.hom := (Over.forget _).mono_of_mono_map (inferInstanceAs (Mono i.hom.hom.left))
    let s : G.X ⟶ M.X := hP.lift (𝟙 _) (toUnit _) (by rw [Category.id_comp, hq1, Hom.one_def])
    have hs : s ≫ i.hom.hom = 𝟙 _ := hP.lift_fst _ _ _
    exact ⟨s, by rw [← cancel_mono i.hom.hom, Category.assoc, hs, Category.comp_id, Category.id_comp], hs⟩
  have him : IsMonHom i.hom.hom := inferInstance
  exact hM.of_iso (Grp.mkIso (asIso i.hom.hom) him.one_hom him.mul_hom).symm

/-- XVII 7.2.1 b) over an algebraically closed field: a commutative affine group scheme `G` of finite type is the direct product of a closed subgroup `M` of multiplicative type
(it is diagonalizable) and a closed unipotent subgroup `U`: there are homomorphisms `r : G ⟶ M` and `w : G ⟶ U` which are the identity on `M` and on `U`, and every point `x` is
the product of `r(x)` and `w(x)`. (SGA: `k` perfect.) -/
theorem exists_product_decomposition [IsAlgClosed k] {G : Grp (Over (Spec (.of k)))} [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    (hG : ∀ ⦃T : Over (Spec (.of k))⦄ (x y : T ⟶ G.X), x * y = y * x) :
    ∃ (M U : Grp (Over (Spec (.of k)))) (i : M ⟶ G) (j : U ⟶ G) (r : G ⟶ M) (w : G ⟶ U), IsClosedImmersion i.hom.hom.left ∧ IsClosedImmersion j.hom.hom.left ∧
      IsDiagonalizable M ∧ HasUnipotentSeries U ∧ i ≫ r = 𝟙 M ∧ j ≫ w = 𝟙 U ∧ (j ≫ r).hom.hom = 1 ∧ (i ≫ w).hom.hom = 1 ∧
      ∀ ⦃T : Over (Spec (.of k))⦄ (x : T ⟶ G.X), x = ((x ≫ r.hom.hom) ≫ i.hom.hom) * ((x ≫ w.hom.hom) ≫ j.hom.hom) := by
  obtain ⟨C, _, _, ⟨eG⟩⟩ := exists_specGrp_iso (R := CommRingCat.of k) G
  have hft : Algebra.FiniteType k C := finiteType_of_iso eG
  have hcoc : IsCocomm k C := isCocomm_of_comm hG eG
  let X := GroupLike k C
  let emb : MonoidAlgebra k X →ₐc[k] C := MonoidAlgebra.liftGroupLikeBialgHom
  let R : C →ₐc[k] MonoidAlgebra k X := HopfCommutative.retraction k C
  have hembs (χ : X) : emb (MonoidAlgebra.single χ 1) = (χ : C) := by
    rw [MonoidAlgebra.liftGroupLikeBialgHom_apply, MonoidAlgebra.lift_single, one_smul]
    rfl
  have hRemb : R.comp emb = BialgHom.id k _ := by
    refine BialgHom.ext fun x ↦ ?_
    change R (emb x) = x
    induction x using MonoidAlgebra.induction_linear with
    | zero => rw [map_zero, map_zero]
    | add x y hx hy => rw [map_add, map_add, hx, hy]
    | single χ c =>
      have h1 : (MonoidAlgebra.single χ c : MonoidAlgebra k X) = c • MonoidAlgebra.single χ 1 := by rw [MonoidAlgebra.smul_single, smul_eq_mul, _root_.mul_one]
      rw [h1, map_smul, map_smul, hembs, HopfCommutative.retraction_groupLike]
  have hRs : Function.Surjective R := HopfCommutative.retraction_surjective
  -- the kernel of `G ⟶ M`
  let I : Ideal C := Ideal.span (emb '' {b | counit (R := k) b = 0})
  have hI : I.IsHopfIdeal k := HopfCommutative.isHopfIdeal_span emb
  let π : C →ₐc[k] C ⧸ I := Bialgebra.Quotient.mkBialgHom I
  have hπ : Function.Surjective π := Ideal.Quotient.mk_surjective
  have hker : RingHom.ker (π : C →+* C ⧸ I) = I := Ideal.mk_ker
  have hftD : Algebra.FiniteType k (C ⧸ I) := Algebra.FiniteType.of_surjective (π : C →ₐ[k] C ⧸ I) hπ
  have hD : IsCounipotent k (C ⧸ I) := HopfCommutative.isCounipotent_of_characters_trivial π hπ fun χ ↦ by
    have h1 : emb (MonoidAlgebra.single χ 1 - 1) ∈ I := Ideal.subset_span ⟨_, (by
      rw [Set.mem_ofPred_eq, map_sub, Bialgebra.counit_one]
      simp), rfl⟩
    have h2 : π (emb (MonoidAlgebra.single χ 1 - 1)) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr h1
    rw [map_sub, map_sub, map_one, map_one, hembs, sub_eq_zero] at h2
    exact h2
  have hi2 : IsIso eG.inv.hom.hom.left := isIso_left_of_grpIso eG.symm
  let M : Grp (Over (Spec (.of k))) := specGrp k (MonoidAlgebra k X)
  let U : Grp (Over (Spec (.of k))) := specGrp k (C ⧸ I)
  let i : M ⟶ G := grpHom R ≫ eG.inv
  let j : U ⟶ G := grpHom π ≫ eG.inv
  let r : G ⟶ M := eG.hom ≫ grpHom emb
  have hicl₀ : IsClosedImmersion (grpHom R).hom.hom.left := IsClosedImmersion.spec_of_surjective _ hRs
  have hjcl₀ : IsClosedImmersion (grpHom π).hom.hom.left := IsClosedImmersion.spec_of_surjective _ hπ
  have hicl : IsClosedImmersion i.hom.hom.left := inferInstanceAs (IsClosedImmersion ((grpHom R).hom.hom.left ≫ eG.inv.hom.hom.left))
  have hjcl : IsClosedImmersion j.hom.hom.left := inferInstanceAs (IsClosedImmersion ((grpHom π).hom.hom.left ≫ eG.inv.hom.hom.left))
  have hjm : Mono j.hom.hom := (Over.forget _).mono_of_mono_map (inferInstanceAs (Mono j.hom.hom.left))
  have hcompG : eG.inv.hom.hom ≫ eG.hom.hom.hom = 𝟙 _ := congr(($(eG.inv_hom_id)).hom.hom)
  have hir : i ≫ r = 𝟙 M := by
    have h1 : i ≫ r = grpHom R ≫ grpHom emb := by
      change (grpHom R ≫ eG.inv) ≫ eG.hom ≫ grpHom emb = _
      rw [Category.assoc, Iso.inv_hom_id_assoc]
    rw [h1]
    refine Grp.hom_ext _ _ (Over.OverMorphism.ext ?_)
    change Spec.map (CommRingCat.ofHom (R : C →+* MonoidAlgebra k X)) ≫ Spec.map (CommRingCat.ofHom (emb : MonoidAlgebra k X →+* C)) = 𝟙 _
    rw [← Spec.map_comp, ← Spec.map_id]
    refine congrArg _ (CommRingCat.hom_ext (RingHom.ext fun x ↦ ?_))
    exact congr($hRemb x)
  have hP : IsPullback j.hom.hom (toUnit U.X) r.hom.hom η[M.X] := by
    refine IsPullback.of_iso (isPullback_grpHom hπ hker) (Iso.refl _) ((Grp.forget _).mapIso eG).symm (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
    · change (grpHom π).hom.hom ≫ eG.inv.hom.hom = 𝟙 _ ≫ (grpHom π).hom.hom ≫ eG.inv.hom.hom
      rw [Category.id_comp]
    · exact toUnit_unique _ _
    · change (grpHom emb).hom.hom ≫ 𝟙 _ = eG.inv.hom.hom ≫ eG.hom.hom.hom ≫ (grpHom emb).hom.hom
      rw [reassoc_of% hcompG, Category.comp_id]
    · change _ ≫ 𝟙 _ = 𝟙 _ ≫ _
      rw [Category.comp_id, Category.id_comp]
  have hir' : i.hom.hom ≫ r.hom.hom = 𝟙 _ := congr(($hir).hom.hom)
  -- the projection to `U`
  let w₀ : G.X ⟶ G.X := ((r.hom.hom ≫ i.hom.hom)⁻¹ : G.X ⟶ G.X) * 𝟙 G.X
  have hw₀x {T : Over (Spec (.of k))} (x : T ⟶ G.X) : x ≫ w₀ = (x ≫ r.hom.hom ≫ i.hom.hom)⁻¹ * x := by
    rw [MonObj.comp_mul, GrpObj.comp_inv, Category.comp_id]
  have hw₀m : IsMonHom w₀ := isMonHom_of_points (H := G) (G := G) w₀ fun T x y ↦ by
    rw [hw₀x, hw₀x, hw₀x, MonObj.mul_comp, mul_inv_rev, hG (y ≫ r.hom.hom ≫ i.hom.hom)⁻¹, _root_.mul_assoc, _root_.mul_assoc]
    congr 1
    rw [← _root_.mul_assoc, hG _ x, _root_.mul_assoc]
  have hw₀r : w₀ ≫ r.hom.hom = toUnit _ ≫ η[M.X] := by
    rw [← Hom.one_def, MonObj.mul_comp, GrpObj.inv_comp, Category.assoc, hir', Category.comp_id, Category.id_comp, inv_mul_cancel]
  let w₁ : G.X ⟶ U.X := hP.lift w₀ (toUnit _) hw₀r
  have hw₁ : w₁ ≫ j.hom.hom = w₀ := hP.lift_fst _ _ _
  have hw₁m : IsMonHom w₁ := isMonHom_of_comp_mono j (Grp.ofHom (A := G.X) (B := G.X) w₀) w₁ hw₁
  let w : G ⟶ U := Grp.ofHom (A := G.X) (B := U.X) w₁
  have hjr : (j ≫ r).hom.hom = 1 := hP.w.trans Hom.one_def.symm
  have hjr' : j.hom.hom ≫ r.hom.hom = 1 := hjr
  refine ⟨M, U, i, j, r, w, hicl, hjcl, ⟨X, inferInstance, ⟨(diagonalizableGroupSpecIso (M := X) k).symm⟩⟩, hasUnipotentSeries_of_isCounipotent (C ⧸ I) hD, hir, ?_, hjr, ?_,
    fun T x ↦ ?_⟩
  · refine Grp.hom_ext _ _ ?_
    change j.hom.hom ≫ w₁ = 𝟙 _
    rw [← cancel_mono j.hom.hom, Category.assoc, hw₁, hw₀x, reassoc_of% hjr', MonObj.one_comp, inv_one, _root_.one_mul, Category.id_comp]
  · change i.hom.hom ≫ w₁ = 1
    rw [← cancel_mono j.hom.hom, Category.assoc, hw₁, hw₀x, reassoc_of% hir', inv_mul_cancel, MonObj.one_comp]
  · change x = _ * ((x ≫ w₁) ≫ j.hom.hom)
    rw [Category.assoc x w₁, hw₁, hw₀x, Category.assoc, mul_inv_cancel_left]

end SGA.SGA3.ExposeXVII
