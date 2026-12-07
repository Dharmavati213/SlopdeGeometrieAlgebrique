/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA2.ExposeXIV.DepthStrata
import SGA.SGA2.ExposeXIV.EtaleDepthBijective
import SGA.SGA2.ExposeXIV.EtaleDepthColimits
import SGA.SGA2.ExposeXIV.EtaleDepthPointwise
import SGA.SGA2.ExposeXIV.SemiPurity
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.EnoughGeometricPoints
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ModelBridges.ClosedSupportColimit

/-!
# SGA 2, XIV.1.14 and 1.13: depth along a closed set, and depth of the fibres

Let `f : X ⟶ S` be smooth, `S` noetherian, and `U` a retrocompact open subset of `X` with complement `Y`. Let `L` be a set of
prime numbers that are invertible on `S`. Suppose that all geometric fibres of `f` have étale depth `≥ q` for `L` along
their part of `Y`.

* `hasEtaleDepthComplex_sheafInverseImage_of_killed` (XIV.1.14): if `F` is a sheaf on `S` killed by an integer `N` whose prime
  divisors are in `L`, then `f^* F` has étale `Y`-depth `≥ q`.

Proof. We show depth `≥ k` for all these sheaves, by induction on `k ≤ q`. Let `t` be a geometric point of `S`, with inclusion `i`. The
fibre condition gives depth `≥ q` for the direct image `Ri_*(i^* F)`. Let `t` be over a maximal point of the support of `F`. The
kernel of `F → i_* i^* F` has a smaller support, so one can use noetherian induction.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry Stacks.EtaleCohomology Pretriangulated Triangulated

attribute [local instance] HasDerivedCategory.standard

namespace SGA.SGA2.ExposeXIV

/-! ### Direct images -/

section DirectImage

variable {X Y : Scheme.{u}}

/-- `Rι_* M` has depth `≥ n` along the complement of `U`, for every `n`. -/
theorem hasEtaleDepthComplex_directImage_ι {U : X.Opens} (M : EtaleDerived U.toScheme) (n : ℤ) :
    HasEtaleDepthComplex U ((etaleAbelianDerivedDirectImage.{u, 0} U.ι).obj M) n := by
  let adj := etaleAbelianDerivedAdjunction.{u, 0} U.ι
  have h₁ : IsIso ((etaleAbelianDerivedInverseImage.{u, 0} (𝟙 U.toScheme)).map (adj.counit.app M)) :=
    isIso_map_etaleAbelianDerivedAdjunction_counit_of_isPullback_of_isIso.{u, 0} U.ι U.ι (𝟙 _) (𝟙 _)
      (IsPullback.of_isLimit (PullbackCone.isLimitMkIdId U.ι)) M
  have h₂ : IsCoconnected DerivedCategory.TStructure.t (adj.counit.app M) (n - 1) := by
    obtain ⟨C, v, w, hT⟩ := distinguished_cocone_triangle (adj.counit.app M)
    refine isCoconnected_of_distTriang hT ?_
    have hT' := (etaleAbelianDerivedInverseImage.{u, 0} (𝟙 U.toScheme)).map_distinguished _ hT
    have h₃ : IsZero ((etaleAbelianDerivedInverseImage.{u, 0} (𝟙 U.toScheme)).obj C) :=
      (Triangle.isZero₃_iff_isIso₁ _ hT').2 h₁
    exact isGE_of_isGE_inverseImage (f := 𝟙 U.toScheme) (DerivedCategory.TStructure.t.isGE_of_isZero h₃ (n - 1))
  have h₄ : IsCoconnected DerivedCategory.TStructure.t (adj.unit.app ((etaleAbelianDerivedDirectImage.{u, 0} U.ι).obj M) ≫
      (etaleAbelianDerivedDirectImage.{u, 0} U.ι).map (adj.counit.app M)) (n - 1) := by
    rw [adj.right_triangle_components M]
    have h₅ : IsIso (𝟙 ((etaleAbelianDerivedDirectImage.{u, 0} U.ι).obj M)) := IsIso.id _
    exact @isCoconnected_of_isIso _ _ _ _ _ _ _ _ _ _ _ h₅ _
  exact h₄.of_comp (isCoconnected_derivedDirectImage U.ι h₂)

/-- The direct image of a complex of depth `≥ n` along `h⁻¹(Z)` has depth `≥ n` along `Z`. -/
theorem HasEtaleDepthComplex.directImage (h : Y ⟶ X) {W : X.Opens} {N : EtaleDerived Y} {n : ℤ}
    (hN : HasEtaleDepthComplex (h ⁻¹ᵁ W) N n) :
    HasEtaleDepthComplex W ((etaleAbelianDerivedDirectImage.{u, 0} h).obj N) n := by
  let R := etaleAbelianDerivedDirectImage.{u, 0} h
  obtain ⟨C, v, w, hT⟩ := distinguished_cocone_triangle (openUnit (h ⁻¹ᵁ W) N)
  have hC : DerivedCategory.IsGE C (n - 1) := hN v w hT
  have hRC : DerivedCategory.TStructure.t.IsGE (R.obj C) (n - 1) :=
    isGE_etaleAbelianDerivedDirectImage_obj.{u, 0} h C (n - 1) hC
  have hT' := inv_rot_of_distTriang _ (R.map_distinguished _ hT)
  have h₁ : HasEtaleDepthComplex W ((R.obj C)⟦(-1 : ℤ)⟧) n :=
    hasEtaleDepthComplex_of_isGE (DerivedCategory.TStructure.t.isGE_shift (R.obj C) (n - 1) (-1) n (by lia))
  have h₂ : HasEtaleDepthComplex W (R.obj ((openDerived (h ⁻¹ᵁ W)).obj N)) n := by
    have w : (h ⁻¹ᵁ W).ι ≫ h = (h ∣_ W) ≫ W.ι := (isPullback_morphismRestrict h W).w.symm
    let M := (etaleAbelianDerivedInverseImage.{u, 0} (h ⁻¹ᵁ W).ι).obj N
    let e : (etaleAbelianDerivedDirectImage.{u, 0} W.ι).obj ((etaleAbelianDerivedDirectImage.{u, 0} (h ∣_ W)).obj M) ≅
        R.obj ((openDerived (h ⁻¹ᵁ W)).obj N) :=
      (etaleAbelianDerivedDirectImageCompIso'.{u, 0} (h ∣_ W) W.ι ((h ⁻¹ᵁ W).ι ≫ h) w).symm.app M ≪≫
        (etaleAbelianDerivedDirectImageCompIso'.{u, 0} (h ⁻¹ᵁ W).ι h ((h ⁻¹ᵁ W).ι ≫ h) rfl).app M
    exact HasEtaleDepthComplex.of_iso e (hasEtaleDepthComplex_directImage_ι _ n)
  exact HasEtaleDepthComplex.of_distTriang hT' h₁ h₂

end DirectImage

/-! ### Objects killed by an integer -/

section Killed

variable {𝒜 : Type*} [Category* 𝒜] [Preadditive 𝒜] {N : ℤ}

theorem zsmul_id_eq_zero_of_mono {A B : 𝒜} (i : A ⟶ B) [Mono i] (h : N • 𝟙 B = 0) : N • 𝟙 A = 0 := by
  rw [← cancel_mono i, zero_comp, Preadditive.zsmul_comp, Category.id_comp, ← Category.comp_id i,
    ← Preadditive.comp_zsmul, h, comp_zero]

theorem zsmul_id_eq_zero_of_epi {A B : 𝒜} (p : A ⟶ B) [Epi p] (h : N • 𝟙 A = 0) : N • 𝟙 B = 0 := by
  rw [← cancel_epi p, comp_zero, Preadditive.comp_zsmul, Category.comp_id, ← Category.id_comp p,
    ← Preadditive.zsmul_comp, h, zero_comp]

/-- A sheaf killed by an invertible integer is torsion, of orders which are invertible. -/
theorem hasTorsionOrdersInvertibleOn_of_zsmul_id {S X : Scheme.{u}} {n : ℕ} (hn : 0 < n) (hu : IsUnit (n : Γ(S, ⊤)))
    {F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}} (hF : (n : ℤ) • 𝟙 F = 0) :
    HasTorsionOrdersInvertibleOn S F := by
  intro V x
  refine ⟨⊤, X.smallEtaleTopology.top_mem V, fun Z g _ ↦ ⟨n, ⟨hn, hu⟩, ?_⟩⟩
  have h := (Stacks.Cohomology.ZModSheaf.zsmul_id_eq_zero_iff F (n : ℤ)).1 hF (op Z) (F.obj.map g.op x)
  rwa [natCast_zsmul] at h

end Killed

/-! ### Geometric points -/

section GeometricPoints

variable {S : Scheme.{u}}

/-- A geometric point over `z` factors through the chosen geometric point over `z`. -/
theorem exists_fac_ofPoint (s : GeometricPoint S) : ∃ a : s.source ⟶ (GeometricPoint.ofPoint S (geomPoint s)).source,
    a ≫ (GeometricPoint.ofPoint S (geomPoint s)).hom = s.hom := by
  let p := Scheme.SpecToEquivOfField s.residueField S s.hom
  let _ : Algebra (S.residueField p.1) s.residueField := p.2.hom.toAlgebra
  let φ : AlgebraicClosure (S.residueField p.1) →ₐ[S.residueField p.1] s.residueField := IsAlgClosed.lift
  refine ⟨Spec.map (CommRingCat.ofHom φ.toRingHom), ?_⟩
  have h₁ : CommRingCat.ofHom (algebraMap (S.residueField p.1) (AlgebraicClosure (S.residueField p.1))) ≫
      CommRingCat.ofHom φ.toRingHom = p.2 := by
    ext x
    exact φ.commutes x
  change Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ Spec.map (CommRingCat.ofHom (algebraMap (S.residueField p.1)
    (AlgebraicClosure (S.residueField p.1)))) ≫ S.fromSpecResidueField p.1 = s.hom
  rw [← Category.assoc, ← Spec.map_comp, h₁]
  exact (Scheme.SpecToEquivOfField s.residueField S).symm_apply_apply s.hom

theorem geomPoint_ofPoint (z : S) : geomPoint (GeometricPoint.ofPoint S z) = z :=
  (congrArg (GeometricPoint.ofPoint S z).hom (Subsingleton.elim _ _)).trans (GeometricPoint.ofPoint_liesOver S z)

/-- If the inverse image of `K` at the chosen geometric point over `z` is zero, all stalks of `K` over `z` are zero. -/
theorem isZero_stalk_of_isZero_inverseImage_ofPoint {K : Sheaf S.smallEtaleTopology AddCommGrpCat.{u + 1}} (s : GeometricPoint S)
    (h : IsZero ((etaleAbelianInverseImage.{u, 0} (GeometricPoint.ofPoint S (geomPoint s)).hom).obj K)) :
    IsZero ((smallEtaleStalkAb s.hom).obj K) := by
  obtain ⟨a, ha⟩ := exists_fac_ofPoint s
  let η : GeometricPoint (GeometricPoint.ofPoint S (geomPoint s)).source :=
    { residueField := s.residueField, hom := a }
  have h₁ : IsZero ((Scheme.etaleStalkAb (mapGeometricPoint η (GeometricPoint.ofPoint S (geomPoint s)).hom)).obj K) :=
    (isZero_stalk_inverseImage_iff _ η K).1 ((Scheme.etaleStalkAb η).map_isZero h)
  have h₂ : IsZero ((smallEtaleStalkAb (a ≫ (GeometricPoint.ofPoint S (geomPoint s)).hom)).obj K) := h₁
  rwa [ha] at h₂

end GeometricPoints

/-! ### The theorem for sheaves killed by an integer -/

section Smooth

variable {S X : Scheme.{u}} (f : X ⟶ S) (U : X.Opens) (L : Set ℕ)

/-- The geometric fibres of `f` have étale depth `≥ q` for `L` along their part of the complement of `U`. -/
def HasGeometricFibreDepth (q : ℤ) : Prop :=
  ∀ (s : GeometricPoint S) ⦃Y : Scheme.{u}⦄ ⦃v : Y ⟶ X⦄ ⦃g : Y ⟶ s.source⦄, IsPullback v g f s.hom →
    HasSchemeEtaleDepth (v ⁻¹ᵁ U) L q

variable {f U L}

/-- The inverse image of a direct image from a geometric point. -/
theorem HasGeometricFibreDepth.directImage [Smooth f] [QuasiCompact U.ι] {q : ℤ} (hfib : HasGeometricFibreDepth f U L q)
    (s : GeometricPoint S) [QuasiCompact s.hom] [QuasiSeparated s.hom] {n : ℕ} (hn : 0 < n)
    (hu : IsUnit (n : Γ(S, ⊤))) (hL : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ n → ℓ ∈ L)
    (M : Sheaf s.source.smallEtaleTopology AddCommGrpCat.{u + 1}) (hM : (n : ℤ) • 𝟙 M = 0) :
    HasEtaleDepthComplex U ((etaleAbelianDerivedInverseImage.{u, 0} f).obj
      ((etaleAbelianDerivedDirectImage.{u, 0} s.hom).obj ((DerivedCategory.singleFunctor _ 0).obj M))) q := by
  let S₀ := DerivedCategory.singleFunctor (Sheaf s.source.smallEtaleTopology AddCommGrpCat.{u + 1}) 0
  let g := pullback.snd f s.hom
  let i := pullback.fst f s.hom
  have sq : IsPullback i g f s.hom := IsPullback.of_hasPullback f s.hom
  -- `M` is constant
  let T := op (SepClosedField.terminal s.residueField)
  let A := ((sheafSections (Scheme.smallEtaleTopology s.source) AddCommGrpCat.{u + 1}).obj T).obj M
  let eM : (constantSheaf (Scheme.smallEtaleTopology s.source) AddCommGrpCat.{u + 1}).obj A ≅ M :=
    asIso ((constantSheafAdj (Scheme.smallEtaleTopology s.source) AddCommGrpCat.{u + 1}
      (SepClosedField.terminalIsTerminal s.residueField)).counit.app M)
  have hA : IsLTorsionGroup L A := fun a ↦ ⟨n, hn, by
    have h := (Stacks.Cohomology.ZModSheaf.zsmul_id_eq_zero_iff M (n : ℤ)).1 hM T a
    rwa [natCast_zsmul] at h, hL⟩
  -- base change
  have ht : HasInvertibleTorsion S (S₀.obj M) := fun r ↦
    hasTorsionOrdersInvertibleOn_of_zsmul_id hn hu
      (zsmul_id_map_eq_zero (S₀ ⋙ DerivedCategory.homologyFunctor _ r) hM)
  have hβ : IsIso ((etaleAbelianDerivedBaseChange.{u, 0} s.hom f g i sq.w.symm).app (S₀.obj M)) :=
    isIso_etaleAbelianDerivedBaseChange_of_smooth sq sq.w.symm (S₀.obj M) (a := 0)
      (inferInstanceAs (DerivedCategory.IsGE ((DerivedCategory.singleFunctor _ 0).obj M) 0)) ht
  have e := asIso ((etaleAbelianDerivedBaseChange.{u, 0} s.hom f g i sq.w.symm).app (S₀.obj M))
  refine HasEtaleDepthComplex.of_iso e.symm (HasEtaleDepthComplex.directImage i ?_)
  -- the depth of the constant sheaf on the fibre
  have hqc : QuasiCompact (i ⁻¹ᵁ U).ι :=
    MorphismProperty.of_isPullback (isPullback_morphismRestrict i U) ‹QuasiCompact U.ι›
  have h₁ : HasEtaleDepthComplex (i ⁻¹ᵁ U) (constComplex (pullback f s.hom) (AddCommGrpCat.of A)) q :=
    (hfib s sq).constComplex_of_isLTorsionGroup hA
  exact h₁.of_iso ((constComplexInverseImageIso g (AddCommGrpCat.of A)).symm ≪≫
    (etaleAbelianDerivedInverseImage.{u, 0} g).mapIso (S₀.mapIso eM))

/-- The inverse image of sheaves. -/
def sheafInverseImageIso (F : Sheaf S.smallEtaleTopology AddCommGrpCat.{u + 1}) :
    sheafInverseImage f F ≅ (DerivedCategory.singleFunctor _ 0).obj ((etaleAbelianInverseImage.{u, 0} f).obj F) :=
  ((etaleAbelianInverseImage.{u, 0} f).mapDerivedCategorySingleFunctor 0).app F

theorem hasEtaleDepthComplex_of_isZero {K : EtaleDerived X} (hK : IsZero K) (n : ℤ) : HasEtaleDepthComplex U K n := by
  have : IsIso (openUnit U K) := ⟨0, hK.eq_of_src _ _, ((openDerived U).map_isZero hK).eq_of_src _ _⟩
  exact isCoconnected_of_isIso _ _

/-- The depth of inverse images, in short exact sequences. -/
theorem depth_sheafInverseImage_of_shortExact {T : ShortComplex (Sheaf S.smallEtaleTopology AddCommGrpCat.{u + 1})}
    (hT : T.ShortExact) {n : ℤ} (h₁ : HasEtaleDepthComplex U (sheafInverseImage f T.X₁) n)
    (h₃ : HasEtaleDepthComplex U (sheafInverseImage f T.X₃) n) : HasEtaleDepthComplex U (sheafInverseImage f T.X₂) n :=
  HasEtaleDepthComplex.of_distTriang
    ((etaleAbelianDerivedInverseImage.{u, 0} f).map_distinguished _ hT.singleTriangle_distinguished) h₁ h₃

/-- The depth of the kernel. -/
theorem depth_sheafInverseImage_kernel {T : ShortComplex (Sheaf S.smallEtaleTopology AddCommGrpCat.{u + 1})}
    (hT : T.ShortExact) {n : ℤ} (h₂ : HasEtaleDepthComplex U (sheafInverseImage f T.X₂) (n + 1))
    (h₃ : HasEtaleDepthComplex U (sheafInverseImage f T.X₃) n) :
    HasEtaleDepthComplex U (sheafInverseImage f T.X₁) (n + 1) := by
  have hT' := inv_rot_of_distTriang _
    ((etaleAbelianDerivedInverseImage.{u, 0} f).map_distinguished _ hT.singleTriangle_distinguished)
  have h₄ := h₃.shift (-1)
  rw [show n - -1 = n + 1 by lia] at h₄
  exact HasEtaleDepthComplex.of_distTriang hT' h₄ h₂

/-- The inverse image of a filtered limit of sheaves. -/
theorem depth_sheafInverseImage_of_isColimit [QuasiCompact U.ι] {I : Type (u + 1)} [SmallCategory I] [IsFiltered I]
    {D : I ⥤ Sheaf S.smallEtaleTopology AddCommGrpCat.{u + 1}} {c : Cocone D} (hc : IsColimit c) {n : ℤ}
    (h : ∀ i, HasEtaleDepthComplex U (sheafInverseImage f (D.obj i)) n) :
    HasEtaleDepthComplex U (sheafInverseImage f c.pt) n := by
  have := preservesColimitsOfShape_etaleAbelianInverseImage (I := I) f
  exact (hasEtaleDepthComplex_of_isColimit (isColimitOfPreserves (etaleAbelianInverseImage.{u, 0} f) hc)
    fun i ↦ (h i).of_iso (sheafInverseImageIso (D.obj i))).of_iso (sheafInverseImageIso c.pt).symm

variable (n : ℕ)

/-- For every geometric point `s` and every sheaf `F` killed by `n`: a map from `F` to a sheaf `E`, injective at `s`, such that `E` is
killed by `n` and `f^* E` has depth `≥ k + 1`. Here the sheaves killed by `n` are supposed to have depth `≥ k`. -/
theorem HasGeometricFibreDepth.exists_map [Smooth f] [QuasiCompact U.ι] {q : ℤ} (hfib : HasGeometricFibreDepth f U L q)
    (hn : 0 < n) (hu : IsUnit (n : Γ(S, ⊤))) (hL : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ n → ℓ ∈ L) {k : ℤ} (hkq : k + 1 ≤ q)
    (hk : ∀ F : Sheaf S.smallEtaleTopology AddCommGrpCat.{u + 1}, (n : ℤ) • 𝟙 F = 0 →
      HasEtaleDepthComplex U (sheafInverseImage f F) k)
    (s : GeometricPoint S) [QuasiCompact s.hom] [QuasiSeparated s.hom]
    (F : Sheaf S.smallEtaleTopology AddCommGrpCat.{u + 1}) (hF : (n : ℤ) • 𝟙 F = 0) :
    ∃ (E : Sheaf S.smallEtaleTopology AddCommGrpCat.{u + 1}) (φ : F ⟶ E), (n : ℤ) • 𝟙 E = 0 ∧
      HasEtaleDepthComplex U (sheafInverseImage f E) (k + 1) ∧ Mono ((etaleAbelianInverseImage.{u, 0} s.hom).map φ) := by
  let S₀ := DerivedCategory.singleFunctor (Sheaf S.smallEtaleTopology AddCommGrpCat.{u + 1}) 0
  let S₁ := DerivedCategory.singleFunctor (Sheaf s.source.smallEtaleTopology AddCommGrpCat.{u + 1}) 0
  let Ls := etaleAbelianInverseImage.{u, 0} s.hom
  let L' := etaleAbelianDerivedInverseImage.{u, 0} s.hom
  let R' := etaleAbelianDerivedDirectImage.{u, 0} s.hom
  let adj := etaleAbelianDerivedAdjunction.{u, 0} s.hom
  have hadd : Ls.Additive := inferInstance
  let M := Ls.obj F
  have hM : (n : ℤ) • 𝟙 M = 0 := zsmul_id_map_eq_zero Ls hF
  -- the direct image
  let i : L'.obj (S₀.obj F) ≅ S₁.obj M := (Ls.mapDerivedCategorySingleFunctor 0).app F
  let η : S₀.obj F ⟶ R'.obj (S₁.obj M) := adj.homEquiv _ _ i.hom
  have hRge : DerivedCategory.IsGE (R'.obj (S₁.obj M)) 0 :=
    isGE_etaleAbelianDerivedDirectImage_obj.{u, 0} s.hom _ 0
      (inferInstanceAs (DerivedCategory.IsGE ((DerivedCategory.singleFunctor _ 0).obj M) 0))
  have hRd := hfib.directImage s hn hu hL M hM
  have hadd₁ : S₁.Additive := inferInstance
  have hadd₂ : R'.Additive := inferInstance
  have hRk : (n : ℤ) • 𝟙 (R'.obj (S₁.obj M)) = 0 := zsmul_id_map_eq_zero (S₁ ⋙ R') hM
  obtain ⟨E, j, Y, p, r, hT, hY⟩ := exists_single_of_isGE (R'.obj (S₁.obj M)) 0
  have hY' : Y.IsGE 1 := hY
  -- `E` is the cohomology in degree `0`
  have hhom (a : ℤ) : (n : ℤ) • 𝟙 ((DerivedCategory.homologyFunctor _ a).obj (R'.obj (S₁.obj M))) = 0 :=
    zsmul_id_map_eq_zero (DerivedCategory.homologyFunctor _ a) hRk
  obtain ⟨⟨e₀⟩, eY⟩ := exists_iso_homology_of_triangle hT 0
    (inferInstanceAs (DerivedCategory.IsLE ((DerivedCategory.singleFunctor _ 0).obj E) 0)) hY
  let eE : E ≅ (DerivedCategory.homologyFunctor _ 0).obj (R'.obj (S₁.obj M)) :=
    ((DerivedCategory.singleFunctorCompHomologyFunctorIso _ 0).app E).symm ≪≫ e₀
  have hE : (n : ℤ) • 𝟙 E = 0 := zsmul_id_eq_zero_of_mono eE.hom (hhom 0)
  -- the depth of `E`
  have hYd : HasEtaleDepthComplex U ((etaleAbelianDerivedInverseImage.{u, 0} f).obj Y) (1 + k) := by
    refine hasEtaleDepthComplex_inverseImage_of_homology hY' fun a ↦ hk _ ?_
    rcases lt_or_ge a 1 with ha | ha
    · exact (DerivedCategory.isZero_of_isGE Y 1 a ha).eq_of_src _ _
    · obtain ⟨e⟩ := eY a ha
      exact zsmul_id_eq_zero_of_epi e.hom (hhom a)
  have hEd : HasEtaleDepthComplex U (sheafInverseImage f E) (k + 1) := by
    have hT' := inv_rot_of_distTriang _ ((etaleAbelianDerivedInverseImage.{u, 0} f).map_distinguished _ hT)
    have h₁ := hYd.shift (-1)
    exact HasEtaleDepthComplex.of_distTriang hT' (h₁.of_ge (by lia)) (hRd.of_ge hkq)
  -- the map from `F`
  have hFle : DerivedCategory.IsLE (S₀.obj F) 0 :=
    inferInstanceAs (DerivedCategory.IsLE ((DerivedCategory.singleFunctor _ 0).obj F) 0)
  have hηp : η ≫ p = 0 := DerivedCategory.TStructure.t.zero_of_isLE_of_isGE _ 0 1 (by lia) hFle hY'
  obtain ⟨c, hc⟩ := Triangle.coyoneda_exact₂ _ hT η hηp
  obtain ⟨φ, rfl⟩ := S₀.map_surjective c
  refine ⟨E, φ, hE, hEd, ⟨fun {Z} a b hab ↦ ?_⟩⟩
  -- the inverse image of `φ` at `s` is injective
  have h₁ : L'.map η ≫ adj.counit.app (S₁.obj M) = i.hom :=
    (adj.homEquiv_counit (g := η)).symm.trans ((adj.homEquiv _ _).symm_apply_apply i.hom)
  have h₂ : L'.map (S₀.map φ) ≫ L'.map j = L'.map η := by
    rw [← Functor.map_comp]
    exact congrArg L'.map hc.symm
  have h₃ : S₁.map (Ls.map φ) ≫ (Ls.mapDerivedCategorySingleFunctor 0).inv.app E =
      (Ls.mapDerivedCategorySingleFunctor 0).inv.app F ≫ L'.map (S₀.map φ) :=
    (Ls.mapDerivedCategorySingleFunctor 0).inv.naturality φ
  have h₄ : S₁.map (Ls.map φ) ≫ (Ls.mapDerivedCategorySingleFunctor 0).inv.app E ≫ L'.map j ≫
      adj.counit.app (S₁.obj M) = 𝟙 _ := by
    rw [← Category.assoc, h₃, Category.assoc, ← Category.assoc (L'.map (S₀.map φ)), h₂, h₁]
    exact i.inv_hom_id
  refine S₁.map_injective ?_
  have h₅ : S₁.map a ≫ S₁.map (Ls.map φ) = S₁.map b ≫ S₁.map (Ls.map φ) := by
    rw [← Functor.map_comp, ← Functor.map_comp, hab]
  have h₆ := congrArg (· ≫ (Ls.mapDerivedCategorySingleFunctor 0).inv.app E ≫ L'.map j ≫ adj.counit.app (S₁.obj M)) h₅
  simp only [Category.assoc] at h₆
  rw [h₄, Category.comp_id, Category.comp_id] at h₆
  exact h₆

variable {n}

/-- The induction step: from depth `≥ k` to depth `≥ k + 1`, for all sheaves killed by `n`. -/
theorem HasGeometricFibreDepth.succ [IsNoetherian S] [Smooth f] [QuasiCompact U.ι] {q : ℤ}
    (hfib : HasGeometricFibreDepth f U L q) (hn : 0 < n) (hu : IsUnit (n : Γ(S, ⊤)))
    (hL : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ n → ℓ ∈ L) {k : ℤ} (hkq : k + 1 ≤ q)
    (hk : ∀ F : Sheaf S.smallEtaleTopology AddCommGrpCat.{u + 1}, (n : ℤ) • 𝟙 F = 0 →
      HasEtaleDepthComplex U (sheafInverseImage f F) k)
    (F : Sheaf S.smallEtaleTopology AddCommGrpCat.{u + 1}) (hF : (n : ℤ) • 𝟙 F = 0) :
    HasEtaleDepthComplex U (sheafInverseImage f F) (k + 1) := by
  have key : ∀ (Z : TopologicalSpace.Closeds S) (F : Sheaf S.smallEtaleTopology AddCommGrpCat.{u + 1}),
      (n : ℤ) • 𝟙 F = 0 → (∀ s : GeometricPoint S, geomPoint s ∉ Z → IsZero ((smallEtaleStalkAb s.hom).obj F)) →
        HasEtaleDepthComplex U (sheafInverseImage f F) (k + 1) := by
    intro Z
    induction Z using (wellFounded_lt (α := TopologicalSpace.Closeds S)).induction with
    | _ Z ih =>
      intro F hF hZ
      by_cases hne : (Z : Set S).Nonempty
      swap
      · have hF₀ : IsZero F := isZero_of_forall_isZero_smallEtaleStalkAb F fun s ↦
          hZ s fun hs ↦ hne ⟨_, hs⟩
        exact hasEtaleDepthComplex_of_isZero (Functor.map_isZero _ (Functor.map_isZero _ hF₀)) _
      obtain ⟨t, htZ, hmax⟩ := exists_maximal_point Z.isClosed hne
      let τ := GeometricPoint.ofPoint S t
      have hqs : QuasiSeparated τ.hom :=
        @QuasiSeparated.of_quasiSeparatedSpace _ _ τ.hom (quasiSeparatedSpace_of_isAffine _)
      have hqcs : CompactSpace τ.source := inferInstanceAs (CompactSpace (PrimeSpectrum τ.residueField))
      have hqc : QuasiCompact τ.hom := @quasiCompact_of_compactSpace _ _ τ.hom hqcs
        (@IsLocallyNoetherian.quasiSeparatedSpace S ‹IsNoetherian S›.toIsLocallyNoetherian)
      obtain ⟨E, φ, hE, hEd, hmono⟩ := hfib.exists_map n hn hu hL hkq hk τ F hF
      -- the kernel, the image and the cokernel
      let K := kernel φ
      let Q := Abelian.coimage φ
      let j : Q ⟶ E := Abelian.factorThruCoimage φ
      let T₁ : ShortComplex (Sheaf S.smallEtaleTopology AddCommGrpCat.{u + 1}) :=
        ShortComplex.mk (kernel.ι φ) (Abelian.coimage.π φ) (cokernel.condition _)
      have hT₁ : T₁.ShortExact :=
        { exact := ShortComplex.exact_cokernel (kernel.ι φ)
          mono_f := inferInstanceAs (Mono (kernel.ι φ))
          epi_g := inferInstanceAs (Epi (cokernel.π (kernel.ι φ))) }
      let T₂ : ShortComplex (Sheaf S.smallEtaleTopology AddCommGrpCat.{u + 1}) :=
        ShortComplex.mk j (cokernel.π j) (cokernel.condition j)
      have hT₂ : T₂.ShortExact :=
        { exact := ShortComplex.exact_cokernel j
          mono_f := inferInstanceAs (Mono (Abelian.factorThruCoimage φ))
          epi_g := inferInstanceAs (Epi (cokernel.π j)) }
      have hQd : HasEtaleDepthComplex U (sheafInverseImage f Q) (k + 1) :=
        depth_sheafInverseImage_kernel hT₂ hEd (hk _ (zsmul_id_eq_zero_of_epi (cokernel.π j) hE))
      -- the support of the kernel
      have hK : (n : ℤ) • 𝟙 K = 0 := zsmul_id_eq_zero_of_mono (kernel.ι φ) hF
      let E' : Set S := (Z : Set S) \ {t}
      have hE' : StableUnderSpecialization E' := by
        rintro x y hxy ⟨hxZ, hxt⟩
        refine ⟨hxy.mem_closed Z.isClosed hxZ, fun hy ↦ hxt ?_⟩
        rw [Set.mem_singleton_iff] at hy
        exact hmax x hxZ (hy ▸ hxy)
      have hKs : ∀ s : GeometricPoint S, s.hom (IsLocalRing.closedPoint s.residueField) ∉ E' →
          IsZero ((smallEtaleStalkAb s.hom).obj K) := by
        intro s hs
        by_cases hsZ : geomPoint s ∈ Z
        · have hst : geomPoint s = t := by
            by_contra hne'
            exact hs ⟨hsZ, hne'⟩
          refine isZero_stalk_of_isZero_inverseImage_ofPoint s ?_
          rw [hst]
          let Ls := etaleAbelianInverseImage.{u, 0} τ.hom
          have h₁ : Ls.map (kernel.ι φ) ≫ Ls.map φ = 0 := by
            rw [← Functor.map_comp, kernel.condition, Functor.map_zero]
          have h₂ : Ls.map (kernel.ι φ) = 0 := by
            rw [← cancel_mono (Ls.map φ), h₁, zero_comp]
          have h₃ : Mono (Ls.map (kernel.ι φ)) := inferInstance
          change IsZero (Ls.obj K)
          rw [IsZero.iff_id_eq_zero, ← cancel_mono (Ls.map (kernel.ι φ)), h₂, comp_zero, zero_comp]
        · have h₁ : Mono ((smallEtaleStalkAb s.hom).map (kernel.ι φ)) := inferInstance
          exact (hZ s hsZ).of_mono ((smallEtaleStalkAb s.hom).map (kernel.ι φ))
      have hKd : HasEtaleDepthComplex U (sheafInverseImage f K) (k + 1) := by
        obtain ⟨I, _, _, D, ι, ⟨hc⟩, hι, hD⟩ := exists_isFilteredColimit_isClosed_support_smallEtale E' hE' K hKs
        refine depth_sheafInverseImage_of_isColimit hc fun i ↦ ?_
        obtain ⟨W, hW, hWE, hDW⟩ := hD i
        have := hι i
        refine ih ⟨W, hW⟩ ?_ (D.obj i) (zsmul_id_eq_zero_of_mono (ι.app i) hK) fun s hs ↦ hDW s hs
        refine lt_of_le_of_ne (fun x hx ↦ (hWE hx).1) fun heq ↦ ?_
        have ht : t ∈ W := by
          have h₁ : t ∈ (⟨W, hW⟩ : TopologicalSpace.Closeds S) := heq ▸ htZ
          exact h₁
        exact (hWE ht).2 rfl
      exact depth_sheafInverseImage_of_shortExact hT₁ hKd hQd
  exact key ⊤ F hF fun s hs ↦ (hs trivial).elim

/-- **XIV.1.14**, for `f` smooth and `S` noetherian: let `U` be a retrocompact open subset of `X`, with complement `Y`. Suppose that the
geometric fibres of `f` have étale depth `≥ q` for `L` along their part of `Y`. If the sheaf `F` on `S` is killed by an integer `n` which
is invertible on `S` and whose prime divisors are in `L`, then `f^* F` has étale `Y`-depth `≥ q`. -/
theorem HasGeometricFibreDepth.sheafInverseImage_of_isNoetherian [IsNoetherian S] [Smooth f] [QuasiCompact U.ι] {q : ℤ}
    (hfib : HasGeometricFibreDepth f U L q) (hn : 0 < n) (hu : IsUnit (n : Γ(S, ⊤)))
    (hL : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ n → ℓ ∈ L)
    (F : Sheaf S.smallEtaleTopology AddCommGrpCat.{u + 1}) (hF : (n : ℤ) • 𝟙 F = 0) :
    HasEtaleDepthComplex U (sheafInverseImage f F) q := by
  have hzero (F : Sheaf S.smallEtaleTopology AddCommGrpCat.{u + 1}) : HasEtaleDepthComplex U (sheafInverseImage f F) 0 :=
    hasEtaleDepthComplex_of_isGE (isGE_derivedInverseImage f _ 0
      (inferInstanceAs (DerivedCategory.IsGE ((DerivedCategory.singleFunctor _ 0).obj F) 0)))
  have key (k : ℕ) : (k : ℤ) ≤ q → ∀ F : Sheaf S.smallEtaleTopology AddCommGrpCat.{u + 1}, (n : ℤ) • 𝟙 F = 0 →
      HasEtaleDepthComplex U (sheafInverseImage f F) k := by
    induction k with
    | zero => exact fun _ F _ ↦ hzero F
    | succ k ih =>
      intro hkq F hF
      push_cast at hkq ⊢
      exact hfib.succ hn hu hL hkq (ih (by lia)) F hF
  rcases le_total 0 q with hq | hq
  · have h₁ := key q.toNat (by lia) F hF
    rwa [Int.toNat_of_nonneg hq] at h₁
  · exact (hzero F).of_ge hq

/-- The fibre condition over an open subset `O` of `S`. Here `X'` is the inverse image of `O` in `X`. -/
theorem HasGeometricFibreDepth.restrict {q : ℤ} (hfib : HasGeometricFibreDepth f U L q) {O X' : Scheme.{u}} {j : O ⟶ S}
    {i : X' ⟶ X} {f' : X' ⟶ O} (sq : IsPullback i f' f j) : HasGeometricFibreDepth f' (i ⁻¹ᵁ U) L q := by
  intro s Y v g sq'
  have h₁ : IsPullback (v ≫ i) g f (mapGeometricPoint s j).hom := sq'.paste_horiz sq
  have h₂ : HasSchemeEtaleDepth ((v ≫ i) ⁻¹ᵁ U) L q := hfib (mapGeometricPoint s j) h₁
  have h₃ : (v ≫ i) ⁻¹ᵁ U = v ⁻¹ᵁ (i ⁻¹ᵁ U) := rfl
  rw [h₃] at h₂
  exact h₂

/-- The inverse image of a sheaf, in a commutative square. -/
def sheafInverseImageSquareIso {O X' : Scheme.{u}} {j : O ⟶ S} {i : X' ⟶ X} {f' : X' ⟶ O} (w : i ≫ f = f' ≫ j)
    (F : Sheaf S.smallEtaleTopology AddCommGrpCat.{u + 1}) :
    sheafInverseImage f' ((etaleAbelianInverseImage.{u, 0} j).obj F) ≅
      (etaleAbelianDerivedInverseImage.{u, 0} i).obj (sheafInverseImage f F) :=
  (etaleAbelianDerivedInverseImage.{u, 0} f').mapIso (sheafInverseImageIso (f := j) F).symm ≪≫
    (etaleAbelianDerivedInverseImageCompIso'.{u, 0} f' j (f' ≫ j) rfl).symm.app _ ≪≫
    (etaleAbelianDerivedInverseImageCompIso'.{u, 0} i f (f' ≫ j) w.symm).app _

/-- **XIV.1.14**, for `f` smooth and `S` locally noetherian, and a sheaf killed by an integer. -/
theorem HasGeometricFibreDepth.sheafInverseImage [IsLocallyNoetherian S] [Smooth f] [QuasiCompact U.ι] {q : ℤ}
    (hfib : HasGeometricFibreDepth f U L q) (hn : 0 < n) (hu : IsUnit (n : Γ(S, ⊤)))
    (hL : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ n → ℓ ∈ L)
    (F : Sheaf S.smallEtaleTopology AddCommGrpCat.{u + 1}) (hF : (n : ℤ) • 𝟙 F = 0) :
    HasEtaleDepthComplex U (ExposeXIV.sheafInverseImage f F) q := by
  have hcov : ∀ x : X, ∃ O : S.Opens, IsAffine O.toScheme ∧ f x ∈ O := fun x ↦ by
    obtain ⟨O, hO, hx, -⟩ := exists_isAffineOpen_mem_and_subset (X := S) (x := f x) (U := ⊤) trivial
    exact ⟨O, hO, hx⟩
  choose O hO hx using hcov
  refine hasEtaleDepthComplex_of_etale_cover (fun x : X ↦ (f ⁻¹ᵁ O x).toScheme) (fun x ↦ (f ⁻¹ᵁ O x).ι)
    (fun x ↦ ⟨x, by rw [Scheme.Opens.range_ι]; exact hx x⟩) fun x ↦ ?_
  have hsq : IsPullback (f ⁻¹ᵁ O x).ι (f ∣_ O x) f (O x).ι := (isPullback_morphismRestrict f (O x)).flip
  have h₀ : IsAffine (O x).toScheme := hO x
  have h₁ : IsNoetherian (O x).toScheme := {}
  have h₂ : Smooth (f ∣_ O x) := MorphismProperty.of_isPullback hsq ‹Smooth f›
  have h₃ : QuasiCompact ((f ⁻¹ᵁ O x).ι ⁻¹ᵁ U).ι :=
    MorphismProperty.of_isPullback (isPullback_morphismRestrict (f ⁻¹ᵁ O x).ι U) ‹QuasiCompact U.ι›
  have hu' : IsUnit (n : Γ((O x).toScheme, ⊤)) := by
    have h₁ := hu.map (O x).ι.appTop.hom
    rwa [map_natCast] at h₁
  have h₄ := (hfib.restrict hsq).sheafInverseImage_of_isNoetherian hn hu' hL
    ((etaleAbelianInverseImage.{u, 0} (O x).ι).obj F)
    (zsmul_id_map_eq_zero (etaleAbelianInverseImage.{u, 0} (O x).ι) hF)
  exact h₄.of_iso (sheafInverseImageSquareIso hsq.w F)

end Smooth

end SGA.SGA2.ExposeXIV
