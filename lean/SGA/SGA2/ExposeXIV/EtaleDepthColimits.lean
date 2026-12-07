/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA2.ExposeXIV.EtaleDepthAtStrictLocalization
import SGA.SGA2.ExposeXIV.EtaleDepthExtension
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Colimits.CohomologyPullbackMap
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.HigherDirectImageDirectSums
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ModelBridges.HigherDirectImageForget

/-!
# SGA 2, XIV.1.6 c): étale depth of locally constant torsion sheaves

Let `U ⊆ X` be open, with complement `Y`.

* `hasEtaleDepthComplex_of_etale_cover`: étale depth can be checked on an étale covering.
* `hasEtaleDepthComplex_of_isColimit`: let `U` be retrocompact. If the sheaves of a filtered system have étale
  depth `≥ n`, so has their limit.
* `HasSchemeEtaleDepth.of_isLocallyConstantTorsion` (XIV.1.6 c)): let `U` be retrocompact, and suppose that `X` has étale
  `Y`-depth `≥ n` for `L`. Then every locally constant sheaf of `L`-torsion has étale `Y`-depth `≥ n`.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry Stacks.EtaleCohomology Pretriangulated Triangulated

attribute [local instance] HasDerivedCategory.standard

namespace SGA.SGA2.ExposeXIV

/-! ### Cones and cohomology -/

section Abstract

variable {𝒜 : Type*} [Category* 𝒜] [Abelian 𝒜] [HasDerivedCategory 𝒜]

/-- The cone of `f` is in degrees `≥ m` if and only if `f` is bijective on cohomology in degrees `< m` and injective in
degree `m`. -/
theorem isCoconnected_iff_homology {A B : DerivedCategory 𝒜} (f : A ⟶ B) (m : ℤ) :
    IsCoconnected DerivedCategory.TStructure.t f m ↔
      (∀ p < m, IsIso ((DerivedCategory.homologyFunctor 𝒜 p).map f)) ∧
        Mono ((DerivedCategory.homologyFunctor 𝒜 m).map f) := by
  obtain ⟨C, g, h, hT⟩ := distinguished_cocone_triangle f
  have hepi (p : ℤ) := DerivedCategory.HomologySequence.epi_homologyMap_mor₁_iff _ hT p
  have hmono (p : ℤ) := DerivedCategory.HomologySequence.mono_homologyMap_mor₁_iff _ hT (p - 1) p (by lia)
  constructor
  · intro hf
    have hC : C.IsGE m := hf g h hT
    have hz (p : ℤ) (hp : p < m) : IsZero ((DerivedCategory.homologyFunctor 𝒜 p).obj C) :=
      DerivedCategory.isZero_of_isGE C m p hp
    have hm (p : ℤ) (hp : p ≤ m) : Mono ((DerivedCategory.homologyFunctor 𝒜 p).map f) :=
      (hmono p).2 ((hz (p - 1) (by lia)).eq_of_src _ _)
    refine ⟨fun p hp ↦ ?_, hm m le_rfl⟩
    have h₁ : Epi ((DerivedCategory.homologyFunctor 𝒜 p).map f) := (hepi p).2 ((hz p hp).eq_of_tgt _ _)
    have h₂ := hm p hp.le
    exact isIso_of_mono_of_epi _
  · rintro ⟨h₁, h₂⟩
    refine isCoconnected_of_distTriang hT ?_
    change C.IsGE m
    rw [DerivedCategory.isGE_iff]
    intro p hp
    have h₃ : Epi ((DerivedCategory.homologyFunctor 𝒜 p).map f) := by
      have := h₁ p hp
      infer_instance
    have h₄ : Mono ((DerivedCategory.homologyFunctor 𝒜 (p + 1)).map f) := by
      rcases lt_or_eq_of_le (Int.add_one_le_of_lt hp) with h₅ | h₅
      · have := h₁ (p + 1) h₅
        infer_instance
      · rw [h₅]
        exact h₂
    have h₅ : (DerivedCategory.homologyFunctor 𝒜 p).map g = 0 := (hepi p).1 h₃
    have h₆ : DerivedCategory.HomologySequence.δ (Triangle.mk f g h) p (p + 1) rfl = 0 :=
      (DerivedCategory.HomologySequence.mono_homologyMap_mor₁_iff _ hT p (p + 1) rfl).1 h₄
    have h₇ : Mono (DerivedCategory.HomologySequence.δ (Triangle.mk f g h) p (p + 1) rfl) :=
      (DerivedCategory.HomologySequence.exact₃ _ hT p (p + 1) rfl).mono_g h₅
    rw [IsZero.iff_id_eq_zero, ← cancel_mono (DerivedCategory.HomologySequence.δ (Triangle.mk f g h) p (p + 1) rfl), h₆,
      comp_zero, comp_zero]

end Abstract

/-! ### Depth is local for the étale topology -/

section Local

variable {X : Scheme.{u}} {U : X.Opens} {K : EtaleDerived X}

/-- Étale depth can be checked on an étale covering. -/
theorem hasEtaleDepthComplex_of_etale_cover {ι : Type*} (W : ι → Scheme.{u}) (g : ∀ i, W i ⟶ X) [∀ i, Etale (g i)]
    (hcov : ∀ x : X, ∃ i, x ∈ Set.range (g i)) {n : ℤ}
    (h : ∀ i, HasEtaleDepthComplex (g i ⁻¹ᵁ U) ((etaleAbelianDerivedInverseImage.{u, 0} (g i)).obj K) n) :
    HasEtaleDepthComplex U K n := by
  obtain ⟨C, v, w, hT⟩ := distinguished_cocone_triangle (openUnit U K)
  refine isCoconnected_of_distTriang hT ?_
  change C.IsGE (n - 1)
  rw [DerivedCategory.isGE_iff]
  intro p hp
  refine isZero_of_forall_isZero_smallEtaleStalkAb _ fun ξ ↦ ?_
  obtain ⟨i, y, hy⟩ := hcov (geomPoint ξ)
  obtain ⟨l, hl, -⟩ := Scheme.exists_fac_of_etale_of_isSepClosed (g i) ξ.hom y
    (hy.trans (congrArg ξ.hom (Subsingleton.elim _ _)))
  obtain ⟨v', w', hT'⟩ := exists_distTriang_etale hT (g i)
  have hC : DerivedCategory.IsGE ((etaleAbelianDerivedInverseImage.{u, 0} (g i)).obj C) (n - 1) := h i v' w' hT'
  let η : GeometricPoint (W i) := { residueField := ξ.residueField, hom := l }
  have h₁ : IsZero ((Scheme.etaleStalkAb η).obj ((DerivedCategory.homologyFunctor _ p).obj
      ((etaleAbelianDerivedInverseImage.{u, 0} (g i)).obj C))) :=
    (Scheme.etaleStalkAb η).map_isZero (DerivedCategory.isZero_of_isGE _ (n - 1) p hp)
  have h₂ : IsZero ((smallEtaleStalkAb (l ≫ g i)).obj ((DerivedCategory.homologyFunctor _ p).obj C)) :=
    (isZero_stalk_homology_inverseImage_iff (g i) η C p).1 h₁
  rw [hl] at h₂
  exact h₂

end Local

/-! ### Filtered limits of sheaves -/

section Colimits

variable {X : Scheme.{u}} (U : X.Opens)

/-- The functor `F ↦ H^p(Rι_* ι^* F)` on abelian sheaves. -/
abbrev openHomology (p : ℤ) : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1} ⥤
    Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1} :=
  DerivedCategory.singleFunctor _ 0 ⋙ openDerived U ⋙ DerivedCategory.homologyFunctor _ p

/-- The map from `H^p(F)` to `H^p(Rι_* ι^* F)`, for an abelian sheaf `F` in degree `0`. -/
def openHomologyUnit (p : ℤ) : DerivedCategory.singleFunctor _ 0 ⋙ DerivedCategory.homologyFunctor _ p ⟶
    openHomology U p where
  app F := (DerivedCategory.homologyFunctor _ p).map (openUnit U ((DerivedCategory.singleFunctor _ 0).obj F))
  naturality F G φ := by
    have h := (etaleAbelianDerivedAdjunction.{u, 0} U.ι).unit.naturality ((DerivedCategory.singleFunctor _ 0).map φ)
    exact ((DerivedCategory.homologyFunctor _ p).map_comp _ _).symm.trans
      ((congrArg (fun a ↦ (DerivedCategory.homologyFunctor _ p).map a) h).trans
        ((DerivedCategory.homologyFunctor _ p).map_comp _ _))

/-- `H^p(Rι_* ι^* F) = R^p ι_*(ι^* F)`. -/
def openHomologyIso (p : ℕ) : openHomology U (p : ℤ) ≅
    etaleAbelianInverseImage.{u, 0} U.ι ⋙ (etaleAbelianDirectImage.{u, 0} U.ι).rightDerived p :=
  Functor.isoWhiskerRight ((etaleAbelianInverseImage.{u, 0} U.ι).mapDerivedCategorySingleFunctor 0)
      (etaleAbelianDerivedDirectImage.{u, 0} U.ι ⋙ DerivedCategory.homologyFunctor _ (p : ℤ)) ≪≫
    Functor.isoWhiskerLeft (etaleAbelianInverseImage.{u, 0} U.ι)
      (Stacks.EtaleCohomology.etaleAbelianDerivedDirectImageSingleHomologyIso.{u, 0} U.ι p)

variable {U}
variable {I : Type (u + 1)} [SmallCategory I] [IsFiltered I]

instance preservesColimitsOfShape_etaleAbelianInverseImage {Y Z : Scheme.{u}} (f : Y ⟶ Z) :
    PreservesColimitsOfShape I (etaleAbelianInverseImage.{u, 0} f) :=
  (etaleAbelianInverseImageDirectImageAdj.{u, 0} f).leftAdjoint_preservesColimits.1

/-- The functors `F ↦ H^p(Rι_* ι^* F)` commute with filtered limits, if `U` is retrocompact. -/
theorem preservesColimitsOfShape_openHomology [QuasiCompact U.ι] (p : ℕ) :
    PreservesColimitsOfShape I (openHomology U (p : ℤ)) := by
  have : QuasiSeparated U.ι := quasiSeparated_of_isOpenImmersion U.ι
  have h₁ : PreservesColimitsOfShape I ((etaleAbelianDirectImage.{u, 0} U.ι).rightDerived p) :=
    preservesColimitsOfShape_rightDerived_etaleAbelianDirectImage.{0} U.ι p I
  have h₂ := preservesColimitsOfShape_etaleAbelianInverseImage (I := I) U.ι
  have h₃ : PreservesColimitsOfShape I (etaleAbelianInverseImage.{u, 0} U.ι ⋙
    (etaleAbelianDirectImage.{u, 0} U.ι).rightDerived p) := inferInstance
  exact preservesColimitsOfShape_of_natIso (openHomologyIso U p).symm

/-- The limit of zero objects is zero. -/
theorem isZero_pt_of_isColimit {𝒜 : Type*} [Category* 𝒜] [HasZeroMorphisms 𝒜] {J : Type*} [Category* J] {D : J ⥤ 𝒜}
    {c : Cocone D} (hc : IsColimit c) (h : ∀ j, IsZero (D.obj j)) : IsZero c.pt := by
  rw [IsZero.iff_id_eq_zero]
  exact hc.hom_ext fun j ↦ (h j).eq_of_src _ _

theorem isZero_homology_single {𝒜 : Type*} [Category* 𝒜] [Abelian 𝒜] [HasDerivedCategory 𝒜] (A : 𝒜) {p : ℤ}
    (hp : p ≠ 0) :
    IsZero ((DerivedCategory.homologyFunctor 𝒜 p).obj ((DerivedCategory.singleFunctor 𝒜 0).obj A)) := by
  rcases lt_or_gt_of_ne hp with h | h
  · exact DerivedCategory.isZero_of_isGE _ 0 p h
  · exact DerivedCategory.isZero_of_isLE _ 0 p h

/-- Let `U` be retrocompact, and let `c.pt` be the limit of a filtered system `D` of abelian sheaves. If the sheaves of the system have
étale depth `≥ n` along the complement of `U`, so has the limit. -/
theorem hasEtaleDepthComplex_of_isColimit [QuasiCompact U.ι] {D : I ⥤ Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}}
    {c : Cocone D} (hc : IsColimit c) {n : ℤ}
    (h : ∀ i, HasEtaleDepthComplex U ((DerivedCategory.singleFunctor _ 0).obj (D.obj i)) n) :
    HasEtaleDepthComplex U ((DerivedCategory.singleFunctor _ 0).obj c.pt) n := by
  let S := DerivedCategory.singleFunctor (Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}) 0
  let P (p : ℤ) := S ⋙ DerivedCategory.homologyFunctor _ p
  have hP : PreservesColimitsOfShape I (P 0) :=
    preservesColimitsOfShape_of_natIso (DerivedCategory.singleFunctorCompHomologyFunctorIso _ 0).symm
  have hQ (p : ℕ) : PreservesColimitsOfShape I (openHomology U (p : ℤ)) := preservesColimitsOfShape_openHomology p
  -- the map in degree `0`
  have hzero (W : MorphismProperty (Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}))
      [W.IsStableUnderColimitsOfShape I] (hW : ∀ i, W ((openHomologyUnit U 0).app (D.obj i))) :
      W ((openHomologyUnit U 0).app c.pt) := by
    have : PreservesColimitsOfShape I (openHomology U 0) := hQ 0
    exact MorphismProperty.IsStableUnderColimitsOfShape.condition (W := W) (D ⋙ P 0) (D ⋙ openHomology U 0)
      ((P 0).mapCocone c) ((openHomology U 0).mapCocone c) (isColimitOfPreserves _ hc) (isColimitOfPreserves _ hc)
      (Functor.whiskerLeft D (openHomologyUnit U 0)) hW _ fun i ↦ (openHomologyUnit U 0).naturality (c.ι.app i)
  -- the higher direct images
  have hhigher (p : ℤ) (hp : 0 < p)
      (hz : ∀ i, IsZero ((DerivedCategory.homologyFunctor _ p).obj ((openDerived U).obj (S.obj (D.obj i))))) :
      IsZero ((DerivedCategory.homologyFunctor _ p).obj ((openDerived U).obj (S.obj c.pt))) := by
    obtain ⟨q, rfl⟩ := Int.eq_ofNat_of_zero_le hp.le
    have : PreservesColimitsOfShape I (openHomology U (q : ℤ)) := hQ q
    exact isZero_pt_of_isColimit (isColimitOfPreserves (openHomology U (q : ℤ)) hc) hz
  have hneg (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}) (p : ℤ) (hp : p < 0) :
      IsZero ((DerivedCategory.homologyFunctor _ p).obj ((openDerived U).obj (S.obj F))) := by
    have h₁ : DerivedCategory.IsGE ((etaleAbelianDerivedInverseImage.{u, 0} U.ι).obj (S.obj F)) 0 :=
      isGE_derivedInverseImage U.ι _ 0 (inferInstanceAs (DerivedCategory.IsGE ((DerivedCategory.singleFunctor _ 0).obj F) 0))
    have h₂ : ((openDerived U).obj (S.obj F)).IsGE 0 := isGE_etaleAbelianDerivedDirectImage_obj.{u, 0} U.ι _ 0 h₁
    exact DerivedCategory.isZero_of_isGE _ 0 p hp
  have h' (i : I) := (isCoconnected_iff_homology _ _).1 (h i)
  refine (isCoconnected_iff_homology _ _).2 ⟨fun p hp ↦ ?_, ?_⟩
  · rcases lt_trichotomy p 0 with h₀ | rfl | h₀
    · exact ⟨0, (isZero_homology_single _ h₀.ne).eq_of_src _ _, (hneg c.pt p h₀).eq_of_src _ _⟩
    · exact hzero (MorphismProperty.isomorphisms _) fun i ↦ (h' i).1 0 hp
    · refine ⟨0, (isZero_homology_single _ h₀.ne').eq_of_src _ _, (hhigher p h₀ fun i ↦ ?_).eq_of_src _ _⟩
      have h₁ := (h' i).1 p hp
      exact (isZero_homology_single (D.obj i) h₀.ne').of_iso
        (asIso ((DerivedCategory.homologyFunctor _ p).map (openUnit U (S.obj (D.obj i))))).symm
  · by_cases h₀ : n - 1 = 0
    · rw [h₀]
      refine hzero (MorphismProperty.monomorphisms _) fun i ↦ ?_
      have h₁ := (h' i).2
      rw [h₀] at h₁
      exact h₁
    · exact ⟨fun _ _ _ ↦ (isZero_homology_single _ h₀).eq_of_tgt _ _⟩

end Colimits

/-! ### Torsion groups -/

section Torsion

/-- The group `A` is of `L`-torsion: every element is killed by a positive integer, all of whose prime divisors are in `L`. -/
def IsLTorsionGroup (L : Set ℕ) (A : Type*) [AddCommGroup A] : Prop :=
  ∀ a : A, ∃ N : ℕ, 0 < N ∧ N • a = 0 ∧ ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ N → ℓ ∈ L

variable (A : Type (u + 1)) [AddCommGroup A]

/-- The finite subgroups of `A`. -/
abbrev FiniteSubgroups : Type (u + 1) := {B : AddSubgroup A // Finite B}

instance : Nonempty (FiniteSubgroups A) := ⟨⟨⊥, inferInstance⟩⟩

instance : IsDirectedOrder (FiniteSubgroups A) where
  directed B C := by
    have h₁ : Finite B.1 := B.2
    have h₂ : Finite C.1 := C.2
    have h₃ : Finite (B.1 ⊔ C.1 : AddSubgroup A) := by
      have h₄ : Function.Surjective fun x : B.1 × C.1 ↦
          (⟨x.1.1 + x.2.1, AddSubgroup.add_mem_sup x.1.2 x.2.2⟩ : (B.1 ⊔ C.1 : AddSubgroup A)) := by
        rintro ⟨y, hy⟩
        obtain ⟨b, hb, c, hc, rfl⟩ := AddSubgroup.mem_sup.1 hy
        exact ⟨(⟨b, hb⟩, ⟨c, hc⟩), rfl⟩
      exact Finite.of_surjective _ h₄
    exact ⟨⟨B.1 ⊔ C.1, h₃⟩, le_sup_left (a := B.1), le_sup_right (a := B.1)⟩

/-- The system of the finite subgroups of `A`. -/
def finiteSubgroupsDiagram : FiniteSubgroups A ⥤ AddCommGrpCat.{u + 1} where
  obj B := AddCommGrpCat.of B.1
  map f := AddCommGrpCat.ofHom (AddSubgroup.inclusion (leOfHom f))

/-- The group `A` as a target of its finite subgroups. -/
def finiteSubgroupsCocone : Cocone (finiteSubgroupsDiagram A) where
  pt := AddCommGrpCat.of A
  ι := { app := fun B ↦ AddCommGrpCat.ofHom B.1.subtype }

/-- A torsion group is the limit of its finite subgroups. -/
theorem nonempty_isColimit_finiteSubgroupsCocone (h : ∀ a : A, ∃ N : ℕ, 0 < N ∧ N • a = 0) :
    Nonempty (IsColimit (finiteSubgroupsCocone A)) := by
  have hfin (a : A) : Finite (AddSubgroup.zmultiples a) := by
    obtain ⟨N, hN, ha⟩ := h a
    exact Nat.finite_of_card_ne_zero (by
      rw [Nat.card_zmultiples]
      exact (addOrderOf_pos_iff.2 (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨N, hN, ha⟩)).ne')
  let Z (a : A) : FiniteSubgroups A := ⟨AddSubgroup.zmultiples a, hfin a⟩
  -- the value of a map on an element, on any finite subgroup that contains it
  have hval (s : Cocone (finiteSubgroupsDiagram A)) (B C : FiniteSubgroups A) (a : A) (hB : a ∈ B.1) (hC : a ∈ C.1) :
      s.ι.app B ⟨a, hB⟩ = s.ι.app C ⟨a, hC⟩ := by
    obtain ⟨E, hBE, hCE⟩ := exists_ge_ge B C
    have h₁ := congrArg (fun f : AddCommGrpCat.of B.1 ⟶ s.pt ↦ f ⟨a, hB⟩) (s.w (homOfLE hBE))
    have h₂ := congrArg (fun f : AddCommGrpCat.of C.1 ⟶ s.pt ↦ f ⟨a, hC⟩) (s.w (homOfLE hCE))
    exact h₁.symm.trans h₂
  let d (s : Cocone (finiteSubgroupsDiagram A)) : A →+ s.pt := AddMonoidHom.mk'
    (fun a ↦ s.ι.app (Z a) ⟨a, AddSubgroup.mem_zmultiples a⟩) fun a b ↦ by
      obtain ⟨E, haE, hbE⟩ := exists_ge_ge (Z a) (Z b)
      have ha : a ∈ E.1 := haE (AddSubgroup.mem_zmultiples a)
      have hb : b ∈ E.1 := hbE (AddSubgroup.mem_zmultiples b)
      rw [hval s (Z (a + b)) E (a + b) _ (add_mem ha hb), hval s (Z a) E a _ ha, hval s (Z b) E b _ hb]
      exact map_add (s.ι.app E).hom ⟨a, ha⟩ ⟨b, hb⟩
  exact ⟨{
    desc := fun s ↦ AddCommGrpCat.ofHom (d s)
    fac := fun s B ↦ by
      ext a
      exact hval s (Z a.1) B a.1 _ a.2
    uniq := fun s m hm ↦ by
      ext a
      exact congrArg (fun f : AddCommGrpCat.of (Z a).1 ⟶ s.pt ↦ f ⟨a, AddSubgroup.mem_zmultiples a⟩) (hm (Z a)) }⟩

variable {A}
variable {X : Scheme.{u}} {U : X.Opens}

/-- **XIV.1.6 c)**, constant sheaves: let `U` be retrocompact, and suppose that `X` has étale `Y`-depth `≥ n` for `L`. If `A` is a
group of `L`-torsion, the constant sheaf `A` has étale `Y`-depth `≥ n`. -/
theorem HasSchemeEtaleDepth.constComplex_of_isLTorsionGroup [QuasiCompact U.ι] {L : Set ℕ} {n : ℤ}
    (h : HasSchemeEtaleDepth U L n) (hA : IsLTorsionGroup L A) :
    HasEtaleDepthComplex U (constComplex X (AddCommGrpCat.of A)) n := by
  obtain ⟨hc⟩ := nonempty_isColimit_finiteSubgroupsCocone A fun a ↦ by
    obtain ⟨N, hN, ha, -⟩ := hA a
    exact ⟨N, hN, ha⟩
  let Φ : AddCommGrpCat.{u + 1} ⥤ Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1} :=
    constantSheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}
  have hΦ : PreservesColimitsOfShape (FiniteSubgroups A) Φ :=
    inferInstanceAs (PreservesColimitsOfShape (FiniteSubgroups A)
      (Functor.const _ ⋙ presheafToSheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}))
  refine hasEtaleDepthComplex_of_isColimit (isColimitOfPreserves Φ hc) fun B ↦ ?_
  have hB : Finite B.1 := B.2
  refine h.constComplex_of_finite B.1 fun ℓ hℓ hdvd ↦ ?_
  have : Fact ℓ.Prime := ⟨hℓ⟩
  obtain ⟨b, hb⟩ := exists_prime_addOrderOf_dvd_card' (G := B.1) ℓ hdvd
  obtain ⟨N, -, hN, hL⟩ := hA b.1
  refine hL ℓ hℓ ?_
  rw [← hb, addOrderOf_dvd_iff_nsmul_eq_zero]
  exact Subtype.ext hN

/-! ### Locally constant sheaves -/

/-- The abelian sheaf `F` is locally constant of `L`-torsion: on an étale covering, it is a constant sheaf of `L`-torsion. -/
def IsLocallyConstantTorsion (L : Set ℕ) (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}) : Prop :=
  ∀ x : X, ∃ (W : Scheme.{u}) (g : W ⟶ X) (_ : Etale g) (A : Type (u + 1)) (_ : AddCommGroup A),
    x ∈ Set.range g ∧ IsLTorsionGroup L A ∧ Nonempty ((etaleAbelianInverseImage.{u, 0} g).obj F ≅
      (constantSheaf W.smallEtaleTopology AddCommGrpCat.{u + 1}).obj (AddCommGrpCat.of A))

/-- The inverse image of a constant sheaf. -/
def inverseImageConstComplexIso {W : Scheme.{u}} (g : W ⟶ X) (M : AddCommGrpCat.{u + 1}) :
    (etaleAbelianDerivedInverseImage.{u, 0} g).obj (constComplex X M) ≅ constComplex W M :=
  ((etaleAbelianInverseImage.{u, 0} g).mapDerivedCategorySingleFunctor 0).app _ ≪≫
    (DerivedCategory.singleFunctor _ 0).mapIso
      ((smallEtalePullbackAbIsoInverseImage g).symm.app _ ≪≫ (smallEtalePullbackAbConstantIso g).app M)

/-- The étale depth of a scheme étale over `X`. -/
theorem HasSchemeEtaleDepth.etale {L : Set ℕ} {n : ℤ} (h : HasSchemeEtaleDepth U L n) {W : Scheme.{u}} (g : W ⟶ X)
    [Etale g] : HasSchemeEtaleDepth (g ⁻¹ᵁ U) L n := fun ℓ hℓ hp ↦
  ((h ℓ hℓ hp).etaleInverseImage g).of_iso (inverseImageConstComplexIso g _)

/-- **XIV.1.6 c)**: let `U` be retrocompact, and suppose that `X` has étale `Y`-depth `≥ n` for `L`. Then every locally constant abelian
sheaf of `L`-torsion has étale `Y`-depth `≥ n`. (SGA prints `prof_Y(X) ≥ n` for the conclusion; read `prof_Y(F) ≥ n`.) -/
theorem HasSchemeEtaleDepth.of_isLocallyConstantTorsion [QuasiCompact U.ι] {L : Set ℕ} {n : ℤ}
    (h : HasSchemeEtaleDepth U L n) {F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}}
    (hF : IsLocallyConstantTorsion L F) : HasEtaleDepthComplex U ((DerivedCategory.singleFunctor _ 0).obj F) n := by
  choose W g hg A hAg hx hA e using hF
  refine hasEtaleDepthComplex_of_etale_cover W g (fun x ↦ ⟨x, hx x⟩) fun x ↦ ?_
  have hqc : QuasiCompact (g x ⁻¹ᵁ U).ι :=
    MorphismProperty.of_isPullback (isPullback_morphismRestrict (g x) U) ‹QuasiCompact U.ι›
  have h₁ : HasEtaleDepthComplex (g x ⁻¹ᵁ U) (constComplex (W x) (AddCommGrpCat.of (A x))) n :=
    (h.etale (g x)).constComplex_of_isLTorsionGroup (hA x)
  obtain ⟨i⟩ := e x
  exact h₁.of_iso (((etaleAbelianInverseImage.{u, 0} (g x)).mapDerivedCategorySingleFunctor 0).app F ≪≫
    (DerivedCategory.singleFunctor _ 0).mapIso i).symm

end Torsion

end SGA.SGA2.ExposeXIV
