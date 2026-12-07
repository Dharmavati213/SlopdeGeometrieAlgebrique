/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA2.ExposeXIV.DepthStrata

/-!
# SGA 2, XIV.1: abelian sheaves of étale depth `≥ 2`

Let `U` be an open subset of `X`, with inclusion `ι`, and `F` an abelian étale sheaf on `X`.

* `hasEtaleDepthComplex_two_iff`: `F` has étale depth `≥ 2` along the complement of `U` if and only if restriction to `U`
  is a bijection `Hom(G, F) → Hom(ι^* G, ι^* F)` for every abelian sheaf `G`.
* `hasEtaleDepthComplex_two_iff_isIso_unit`: this says that `F → ι_* ι^* F` is an isomorphism.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry Stacks.EtaleCohomology Pretriangulated Triangulated

attribute [local instance] HasDerivedCategory.standard

namespace SGA.SGA2.ExposeXIV

section Abstract

variable {A : Type*} [Category* A] [Abelian A] [HasDerivedCategory A]

/-- The truncation of `M` in degrees `≤ r`, if `M` is in degrees `≥ r`: a map `N → M` from an object in degree `r`, which
is an isomorphism on cohomology in degree `r`. -/
theorem exists_lowest (M : DerivedCategory A) (r : ℤ) (hM : M.IsGE r) :
    ∃ (N : DerivedCategory A) (a : N ⟶ M), N.IsLE r ∧ N.IsGE r ∧
      IsIso ((DerivedCategory.homologyFunctor A r).map a) := by
  obtain ⟨N, B, hN, hB, a, b, c, hT⟩ := DerivedCategory.TStructure.t.exists_triangle M r (r + 1) rfl
  have hN' : N.IsLE r := ⟨hN⟩
  have hB' : B.IsGE (r + 1) := ⟨hB⟩
  have hNg : DerivedCategory.TStructure.t.IsGE N r := by
    have hT' := inv_rot_of_distTriang _ hT
    have h₁ : DerivedCategory.TStructure.t.IsGE (B⟦(-1 : ℤ)⟧) (r + 2) :=
      DerivedCategory.TStructure.t.isGE_shift B (r + 1) (-1) (r + 2) (by lia)
    have h₂ : DerivedCategory.TStructure.t.IsGE (B⟦(-1 : ℤ)⟧) r :=
      DerivedCategory.TStructure.t.isGE_of_ge _ r (r + 2) (by lia)
    exact DerivedCategory.TStructure.t.isGE₂ _ hT' r h₂ hM
  have h₁ : Mono ((DerivedCategory.homologyFunctor _ r).map a) :=
    (DerivedCategory.HomologySequence.mono_homologyMap_mor₁_iff _ hT (r - 1) r (by lia)).2
      ((DerivedCategory.isZero_of_isGE B (r + 1) (r - 1) (by lia)).eq_of_src _ _)
  have h₂ : Epi ((DerivedCategory.homologyFunctor _ r).map a) :=
    (DerivedCategory.HomologySequence.epi_homologyMap_mor₁_iff _ hT r).2
      ((DerivedCategory.isZero_of_isGE B (r + 1) r (by lia)).eq_of_tgt _ _)
  exact ⟨N, a, hN', hNg, isIso_of_mono_of_epi _⟩

/-- A complex in degrees `≥ r` is in degrees `≥ r + 1` if its cohomology in degree `r` is zero. -/
theorem isGE_succ {M : DerivedCategory A} {r : ℤ} (hM : M.IsGE r)
    (h : IsZero ((DerivedCategory.homologyFunctor A r).obj M)) : M.IsGE (r + 1) := by
  rw [DerivedCategory.isGE_iff] at hM ⊢
  intro i hi
  rcases lt_or_eq_of_le (Int.lt_add_one_iff.1 hi) with h₁ | rfl
  · exact hM i h₁
  · exact h

/-- Let `F` be an object of `A` and `η` a map from `F`, as a complex in degree `0`, to a complex `R` in degrees `≥ 0`. If
`x ↦ x ≫ η` is bijective on the maps from every object of `A`, the cone of `η` is in degrees `≥ 1`. -/
theorem isCoconnected_one_of_bijective {F : A} {R : DerivedCategory A} (hR : R.IsGE 0)
    (η : (DerivedCategory.singleFunctor A 0).obj F ⟶ R)
    (h : ∀ G : A, Function.Bijective fun x : (DerivedCategory.singleFunctor A 0).obj G ⟶
      (DerivedCategory.singleFunctor A 0).obj F ↦ x ≫ η) :
    IsCoconnected DerivedCategory.TStructure.t η 1 := by
  let t : TStructure (DerivedCategory A) := DerivedCategory.TStructure.t
  let S := DerivedCategory.singleFunctor A 0
  -- objects in degree `0` are the objects of `A`
  have key {N : DerivedCategory A} (h₁ : N.IsLE 0) (h₂ : N.IsGE 0) : Function.Bijective fun x : N ⟶ S.obj F ↦ x ≫ η := by
    obtain ⟨G, ⟨e⟩⟩ := DerivedCategory.exists_iso_singleFunctor_obj_of_isGE_of_isLE N 0
    have h₃ : (fun x : N ⟶ S.obj F ↦ x ≫ η) =
        e.symm.homFromEquiv ∘ (fun x : S.obj G ⟶ S.obj F ↦ x ≫ η) ∘ e.homFromEquiv := by
      funext x
      simp
    rw [h₃]
    exact (Equiv.bijective _).comp ((h G).comp (Equiv.bijective _))
  obtain ⟨C, v, w, hT⟩ := distinguished_cocone_triangle η
  refine isCoconnected_of_distTriang hT ?_
  have hηw : w ≫ η⟦(1 : ℤ)⟧' = 0 := comp_distTriang_mor_zero₃₁ _ hT
  have hηv : η ≫ v = 0 := comp_distTriang_mor_zero₁₂ _ hT
  have hF : t.IsGE (S.obj F) 0 := inferInstanceAs (DerivedCategory.IsGE ((DerivedCategory.singleFunctor A 0).obj F) 0)
  have hC₁ : t.IsGE C (-1) := by
    have hT' := rot_of_distTriang _ hT
    have h₁ : t.IsGE ((S.obj F)⟦(1 : ℤ)⟧) (-1) := t.isGE_shift _ 0 1 (-1) (by lia)
    have h₂ : t.IsGE R (-1) := t.isGE_of_ge _ (-1) 0 (by lia)
    exact t.isGE₂ _ hT' (-1) h₂ h₁
  -- degree `-1`
  have hC₀ : C.IsGE 0 := by
    obtain ⟨N, a, hN₁, hN₂, ha⟩ := exists_lowest C (-1) hC₁
    have ha₀ : a = 0 := by
      have haw : a ≫ w = 0 := by
        let N' : DerivedCategory A := N⟦(-1 : ℤ)⟧
        have h₁ : t.IsLE N' 0 := t.isLE_shift N (-1) (-1) 0 (by lia)
        have h₂ : t.IsGE N' 0 := t.isGE_shift N (-1) (-1) 0 (by lia)
        let e : N'⟦(1 : ℤ)⟧ ≅ N := (shiftEquiv (DerivedCategory A) (1 : ℤ)).counitIso.app N
        obtain ⟨x, hx⟩ := (shiftFunctor (DerivedCategory A) (1 : ℤ)).map_surjective (e.hom ≫ a ≫ w)
        have hx₀ : x = 0 := by
          refine (key h₁ h₂).1 ?_
          change x ≫ η = 0 ≫ η
          rw [zero_comp]
          refine (shiftFunctor (DerivedCategory A) (1 : ℤ)).map_injective ?_
          rw [Functor.map_comp, hx, Functor.map_zero, Category.assoc, Category.assoc, hηw, comp_zero, comp_zero]
        rw [hx₀, Functor.map_zero] at hx
        rw [← cancel_epi e.hom, ← hx, comp_zero]
      obtain ⟨y, hy⟩ : ∃ y : N ⟶ R, a = y ≫ v := Triangle.coyoneda_exact₃ _ hT a haw
      have hy₀ : y = 0 := t.zero_of_isLE_of_isGE y (-1) 0 (by lia) hN₁ hR
      rw [hy, hy₀, zero_comp]
    rw [ha₀, Functor.map_zero] at ha
    have hz : IsZero ((DerivedCategory.homologyFunctor A (-1)).obj C) := by
      rw [IsZero.iff_id_eq_zero, ← IsIso.inv_hom_id (f := (0 : (DerivedCategory.homologyFunctor A (-1)).obj N ⟶
        (DerivedCategory.homologyFunctor A (-1)).obj C)), comp_zero]
    have h₁ := isGE_succ hC₁ hz
    rwa [show (-1 : ℤ) + 1 = 0 by lia] at h₁
  -- degree `0`
  obtain ⟨N, a, hN₁, hN₂, ha⟩ := exists_lowest R 0 hR
  obtain ⟨x, hx⟩ := (key hN₁ hN₂).2 a
  have hav : a ≫ v = 0 := by
    rw [← hx]
    exact (Category.assoc _ _ _).trans ((congrArg (x ≫ ·) hηv).trans comp_zero)
  have hv : (DerivedCategory.homologyFunctor A 0).map v = 0 := by
    rw [← cancel_epi ((DerivedCategory.homologyFunctor A 0).map a), ← Functor.map_comp, hav, Functor.map_zero,
      comp_zero]
  have hve : Epi ((DerivedCategory.homologyFunctor A 0).map v) :=
    (DerivedCategory.HomologySequence.epi_homologyMap_mor₂_iff _ hT 0 1 rfl).2
      ((DerivedCategory.isZero_of_isLE (S.obj F) 0 1 (by lia)).eq_of_tgt _ _)
  have hz : IsZero ((DerivedCategory.homologyFunctor A 0).obj C) := by
    rw [IsZero.iff_id_eq_zero, ← cancel_epi ((DerivedCategory.homologyFunctor A 0).map v), hv, zero_comp, zero_comp]
  exact isGE_succ hC₀ hz

end Abstract

section Adjunction

/-- The unit of an adjunction is an isomorphism at `F` if and only if the left adjoint is bijective on the maps to `F`. -/
theorem isIso_unit_iff_bijective {C D : Type*} [Category* C] [Category* D] {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R)
    (F : C) : IsIso (adj.unit.app F) ↔ ∀ G : C, Function.Bijective fun x : G ⟶ F ↦ L.map x := by
  have h (G : C) : (fun x : G ⟶ F ↦ x ≫ adj.unit.app F) = adj.homEquiv G (L.obj F) ∘ fun x : G ⟶ F ↦ L.map x := by
    funext x
    rw [Function.comp_apply, Adjunction.homEquiv_unit]
    exact adj.unit.naturality x
  have h' (G : C) : (Function.Bijective fun x : G ⟶ F ↦ L.map x) ↔
      Function.Bijective fun x : G ⟶ F ↦ x ≫ adj.unit.app F := by
    rw [h]
    exact (Function.Bijective.of_comp_iff' (Equiv.bijective _) _).symm
  rw [isIso_iff_yoneda_map_bijective]
  exact forall_congr' fun G ↦ (h' G).symm

/-- Bijectivity on maps is not changed by an isomorphism of functors. -/
theorem bijective_map_iff_of_iso {C D : Type*} [Category* C] [Category* D] {L L' : C ⥤ D} (e : L ≅ L') (G F : C) :
    (Function.Bijective fun x : G ⟶ F ↦ L.map x) ↔ Function.Bijective fun x : G ⟶ F ↦ L'.map x := by
  have h : (fun x : G ⟶ F ↦ L'.map x) = (e.app G).homCongr (e.app F) ∘ fun x : G ⟶ F ↦ L.map x := by
    funext x
    simp
  rw [h, Function.Bijective.of_comp_iff' (Equiv.bijective _)]

end Adjunction

section Etale

/-- Inverse images of abelian sheaves are exact. -/
theorem exact_smallEtalePullbackAb {X Y : Scheme.{u}} (f : X ⟶ Y)
    {T : ShortComplex (Sheaf Y.smallEtaleTopology AddCommGrpCat.{u + 1})} (hT : T.Exact) [Mono T.f] :
    ∃ w, (ShortComplex.mk ((smallEtalePullbackAb f).map T.f) ((smallEtalePullbackAb f).map T.g) w).Exact ∧
      Mono ((smallEtalePullbackAb f).map T.f) :=
  ⟨(T.map (smallEtalePullbackAb f)).zero, hT.map (smallEtalePullbackAb f), inferInstance⟩

/-- Inverse images of abelian sheaves preserve monomorphisms. -/
theorem mono_smallEtalePullbackAb {X Y : Scheme.{u}} (f : X ⟶ Y)
    {F G : Sheaf Y.smallEtaleTopology AddCommGrpCat.{u + 1}} (i : F ⟶ G) [Mono i] :
    Mono ((smallEtalePullbackAb f).map i) := inferInstance

variable {X : Scheme.{u}} {U : X.Opens} {F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}}

/-- The maps from a sheaf `G` to `F → Rι_* ι^* F`, and the restriction of maps to `U`. -/
theorem bijective_comp_openUnit_iff (G : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}) :
    (Function.Bijective fun x : (DerivedCategory.singleFunctor _ 0).obj G ⟶ (DerivedCategory.singleFunctor _ 0).obj F ↦
      x ≫ openUnit U ((DerivedCategory.singleFunctor _ 0).obj F)) ↔
      Function.Bijective fun x : G ⟶ F ↦ (etaleAbelianInverseImage.{u, 0} U.ι).map x := by
  let S := DerivedCategory.singleFunctor (Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}) 0
  let S' := DerivedCategory.singleFunctor (Sheaf U.toScheme.smallEtaleTopology AddCommGrpCat.{u + 1}) 0
  let L := etaleAbelianDerivedInverseImage.{u, 0} U.ι
  let adj := etaleAbelianDerivedAdjunction.{u, 0} U.ι
  have h₁ : (fun x : S.obj G ⟶ S.obj F ↦ x ≫ openUnit U (S.obj F)) =
      adj.homEquiv _ _ ∘ fun x : S.obj G ⟶ S.obj F ↦ L.map x := by
    funext x
    rw [Function.comp_apply, Adjunction.homEquiv_unit]
    exact adj.unit.naturality x
  have h₂ : (fun x : G ⟶ F ↦ (S ⋙ L).map x) =
      (fun x : S.obj G ⟶ S.obj F ↦ L.map x) ∘ (Functor.FullyFaithful.ofFullyFaithful S).homEquiv := rfl
  let e : S ⋙ L ≅ etaleAbelianInverseImage.{u, 0} U.ι ⋙ S' :=
    (etaleAbelianInverseImage.{u, 0} U.ι).mapDerivedCategorySingleFunctor 0
  have h₃ : (fun x : G ⟶ F ↦ (etaleAbelianInverseImage.{u, 0} U.ι ⋙ S').map x) =
      (Functor.FullyFaithful.ofFullyFaithful S').homEquiv ∘
        fun x : G ⟶ F ↦ (etaleAbelianInverseImage.{u, 0} U.ι).map x := rfl
  change Function.Bijective (fun x : S.obj G ⟶ S.obj F ↦ x ≫ openUnit U (S.obj F)) ↔ _
  rw [h₁, Function.Bijective.of_comp_iff' (Equiv.bijective _)]
  have h₄ := bijective_map_iff_of_iso e G F
  rw [h₂, Function.Bijective.of_comp_iff _ (Equiv.bijective _), h₃,
    Function.Bijective.of_comp_iff' (Equiv.bijective _)] at h₄
  exact h₄

/-- An abelian sheaf `F` has étale depth `≥ 2` along the complement of `U` if and only if restriction to `U` is a
bijection `Hom(G, F) → Hom(ι^* G, ι^* F)` for every abelian sheaf `G`. -/
theorem hasEtaleDepthComplex_two_iff : HasEtaleDepthComplex U ((DerivedCategory.singleFunctor _ 0).obj F) 2 ↔
    ∀ G : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1},
      Function.Bijective fun x : G ⟶ F ↦ (etaleAbelianInverseImage.{u, 0} U.ι).map x := by
  let S := DerivedCategory.singleFunctor (Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}) 0
  constructor
  · intro h G
    refine (bijective_comp_openUnit_iff G).1 ?_
    have h' : IsCoconnected DerivedCategory.TStructure.t (openUnit U (S.obj F)) 1 := h
    have hG : DerivedCategory.TStructure.t.IsLE (S.obj G) 0 :=
      inferInstanceAs (DerivedCategory.IsLE ((DerivedCategory.singleFunctor _ 0).obj G) 0)
    have hG₁ : DerivedCategory.TStructure.t.IsLE (S.obj G) 1 :=
      DerivedCategory.TStructure.t.isLE_of_le _ 0 1 (by lia)
    refine ⟨fun x y hxy ↦ ?_, fun y ↦ ?_⟩
    · have hxy' : x ≫ openUnit U (S.obj F) = y ≫ openUnit U (S.obj F) := hxy
      refine sub_eq_zero.1 (h'.eq_zero_of_comp (x - y) ?_)
      rw [Preadditive.sub_comp, hxy', sub_self]
    · have hG' : DerivedCategory.TStructure.t.IsLE (S.obj G) (1 - 1) := hG
      obtain ⟨x, hx⟩ := h'.exists_lift y
      exact ⟨x, hx.symm⟩
  · intro h
    have hF : (S.obj F).IsGE 0 := inferInstanceAs (DerivedCategory.IsGE ((DerivedCategory.singleFunctor _ 0).obj F) 0)
    have hR : ((openDerived U).obj (S.obj F)).IsGE 0 :=
      isGE_etaleAbelianDerivedDirectImage_obj.{u, 0} U.ι _ 0 (isGE_derivedInverseImage U.ι _ 0 hF)
    exact isCoconnected_one_of_bijective hR (openUnit U (S.obj F)) fun G ↦ (bijective_comp_openUnit_iff G).2 (h G)

/-- An abelian sheaf `F` has étale depth `≥ 2` along the complement of `U` if and only if `F → ι_* ι^* F` is an
isomorphism. -/
theorem hasEtaleDepthComplex_two_iff_isIso_unit :
    HasEtaleDepthComplex U ((DerivedCategory.singleFunctor _ 0).obj F) 2 ↔
      IsIso ((smallEtaleAdjunctionAb U.ι).unit.app F) := by
  rw [hasEtaleDepthComplex_two_iff]
  refine Iff.trans ?_ (isIso_unit_iff_bijective (smallEtaleAdjunctionAb U.ι) F).symm
  exact forall_congr' fun G ↦ bijective_map_iff_of_iso (smallEtalePullbackAbIsoInverseImage U.ι).symm G F

end Etale

end SGA.SGA2.ExposeXIV
