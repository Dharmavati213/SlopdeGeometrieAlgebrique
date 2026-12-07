/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import StacksFrontier.Algebra.Homology.DerivedFunctorLongExactIdentity
import SGA.SGA4.ExposeV.SupportSheaves

/-!
# SGA 4 V 4.11.1, 6.5.1, 6.5.2: the exact sequence of a closed part

`(C, J)` is a small site, and `U` is an open of its topos, with closed complement `Z`. Let `j` be
the
inclusion of `U`. The functor `j_* j^*` on abelian sheaves is `openRestriction U`.

* `supportComplex_shortExact`: if `F` is flasque, then `0 → ℋ⁰_Z(F) → F → j_* j^* F → 0` is exact
  (4.11.1; for any `F` it is exact up to the last `0`).
* `localCohomologyZeroIso`, `localCohomologyOneIso`: 6.5.1, `ℋ⁰_Z(F)` and `ℋ¹_Z(F)` are the kernel
  and the cokernel of `F → j_* j^* F`.
* `localCohomologySuccIso`: 6.5.2, `ℋ^{q+1}_Z(F) = R^q (j_* j^*) (F)` for `q ≥ 1`.
-/

universe w w₂

open CategoryTheory Limits Opposite Abelian Stacks.Cohomology

namespace SGA.SGA4.ExposeV

variable {C : Type w} [SmallCategory C] {J : GrothendieckTopology C} (U : Sheaf J (Type w))

/-- The direct image `j_*` from the slice `E/U`, for abelian sheaves. -/
noncomputable abbrev openPush : Sheaf (SheafOfSets.localizedTopology J U) AddCommGrpCat.{w} ⥤
    Sheaf J AddCommGrpCat.{w} :=
  (CostructuredArrow.proj (yoneda (C := C)) U.obj).sheafPushforwardCocontinuous AddCommGrpCat.{w}
    (SheafOfSets.localizedTopology J U) J

/-- `j^*` is left adjoint to `j_*`. -/
noncomputable def openAdj : SheafOfSets.inverseImage J U ⊣ openPush U :=
  (CostructuredArrow.proj (yoneda (C := C)) U.obj).sheafAdjunctionCocontinuous AddCommGrpCat.{w}
    (SheafOfSets.localizedTopology J U) J

/-- The functor `j_* j^*`. -/
noncomputable abbrev openRestriction : Sheaf J AddCommGrpCat.{w} ⥤ Sheaf J AddCommGrpCat.{w} :=
  SheafOfSets.inverseImage J U ⋙ openPush U

instance : PreservesFiniteLimits (openPush U) :=
  have : PreservesLimitsOfSize.{0, 0} (openPush U) := (openAdj U).rightAdjoint_preservesLimits
  PreservesLimitsOfSize.preservesFiniteLimits _

instance : PreservesFiniteLimits (SheafOfSets.inverseImage J U) :=
  have : PreservesLimitsOfSize.{0, 0} (SheafOfSets.inverseImage J U) :=
    (SheafOfSets.extensionByZeroAdjunction J U).rightAdjoint_preservesLimits
  PreservesLimitsOfSize.preservesFiniteLimits _

instance : PreservesFiniteLimits (openRestriction U) :=
  comp_preservesFiniteLimits _ _

instance : (openRestriction U).Additive :=
  have : PreservesBinaryBiproducts (openRestriction U) :=
    preservesBinaryBiproducts_of_preservesBinaryProducts _
  Functor.additive_of_preservesBinaryBiproducts _

/-- The map `F → j_* j^* F`. -/
noncomputable def openUnit : 𝟭 (Sheaf J AddCommGrpCat.{w}) ⟶ openRestriction U :=
  (openAdj U).unit

/-- The inclusion `ℋ⁰_Z(F) → F`, as a map of functors. -/
noncomputable def supportInclusionNat : supportFunctor U ⟶ 𝟭 (Sheaf J AddCommGrpCat.{w}) where
  app F := supportInclusion U F
  naturality _ _ f := supportInclusion_naturality U _ f

variable {U}

/-- The object `(W, x)` of the site of elements of `U`. -/
abbrev elementOf {W : C} (x : U.obj.obj (op W)) : CostructuredArrow (yoneda (C := C)) U.obj :=
  CostructuredArrow.mk (yonedaEquiv.symm x)

variable {N F : Sheaf J AddCommGrpCat.{w}}

/-- A map `s : N → F` becomes zero in `j_* j^* F` if and only if its values have support in the
closed
part. -/
theorem comp_openUnit_eq_zero_iff (s : N ⟶ F) : s ≫ (openUnit U).app F = 0 ↔
    ∃ t : N ⟶ (supportFunctor U).obj F, t ≫ supportInclusion U F = s := by
  have h₁ : s ≫ (openUnit U).app F =
      (openAdj U).homEquiv N _ ((SheafOfSets.inverseImage J U).map s) := by
    rw [Adjunction.homEquiv_unit]
    exact (openAdj U).unit_naturality s |>.symm
  have h₀ : (openAdj U).homEquiv N ((SheafOfSets.inverseImage J U).obj F) 0 = 0 := by
    have : (openPush U).Additive := (openAdj U).right_adjoint_additive
    rw [Adjunction.homEquiv_unit, Functor.map_zero, comp_zero]
  rw [h₁, ← h₀, Equiv.apply_eq_iff_eq]
  constructor
  · intro h
    refine ⟨supportLift U s fun V x W g hW ↦ ?_, rfl⟩
    have e : s.hom.app (op W) (N.obj.map g.op x) = (0 : F.obj.obj (op W)) :=
      ConcreteCategory.congr_hom (NatTrans.congr_app
        (congrArg (sheafToPresheaf _ AddCommGrpCat.{w}).map h) (op (elementOf hW.some)))
        (N.obj.map g.op x)
    exact (ConcreteCategory.congr_hom (s.hom.naturality g.op) x).symm.trans e
  · rintro ⟨t, rfl⟩
    ext W x
    let W' : C := W.unop.left
    have hU : Nonempty (U.obj.obj (op W')) := ⟨yonedaEquiv W.unop.hom⟩
    have e := (t.hom.app (op W') x : supportedSections U F (op W')).2 (𝟙 W') hU
    rw [op_id, F.obj.map_id] at e
    exact e

theorem supportInclusionNat_comp_openUnit : supportInclusionNat U ≫ openUnit U = 0 := by
  ext F : 2
  exact (comp_openUnit_eq_zero_iff _).2 ⟨𝟙 _, Category.id_comp _⟩

variable {X : Sheaf J (Type w)}

/-- The section `[x]` of `ℤ[X]`. -/
noncomputable def basisSection {W : Cᵒᵖ} (x : X.obj.obj W) : ((freeSheaf J).obj X).obj.obj W :=
  (toSheafify J (X.obj ⋙ AddCommGrpCat.free.{w})).app W (FreeAbelianGroup.of x)

theorem map_basisSection {W W' : Cᵒᵖ} (f : W ⟶ W') (x : X.obj.obj W) :
    ((freeSheaf J).obj X).obj.map f (basisSection x) = basisSection (X.obj.map f x) := by
  have h := ConcreteCategory.congr_hom
    ((toSheafify J (X.obj ⋙ AddCommGrpCat.free.{w})).naturality f) (FreeAbelianGroup.of x)
  refine h.symm.trans ?_
  refine congrArg ((toSheafify J (X.obj ⋙ AddCommGrpCat.free.{w})).app W') ?_
  exact FreeAbelianGroup.map_of_apply x

/-- The map of sets `X → F` of a map `ℤ[X] → F`. -/
theorem homEquiv_freeSheafAdj_app (s : (freeSheaf J).obj X ⟶ F) {W : Cᵒᵖ} (x : X.obj.obj W) :
    @Eq (F.obj.obj W) (((freeSheafAdj J).homEquiv X F s).hom.app W x)
      (s.hom.app W (basisSection x)) := by
  rw [Adjunction.homEquiv_unit]
  rfl

/-- Two maps `j^* ℤ[X] → j^* F` are equal if they agree on the sections `[x]`. -/
theorem inverseImage_hom_ext
    (a b : (SheafOfSets.inverseImage J U).obj ((freeSheaf J).obj X) ⟶
      (SheafOfSets.inverseImage J U).obj F)
    (h : ∀ (W : CostructuredArrow (yoneda (C := C)) U.obj) (x : X.obj.obj (op W.left)),
      @Eq (F.obj.obj (op W.left)) (a.hom.app (op W) (basisSection x))
        (b.hom.app (op W) (basisSection x))) : a = b := by
  let φ := toSheafify J (X.obj ⋙ AddCommGrpCat.free.{w})
  -- they agree on the sums of the sections `[x]`
  have hfree (W : CostructuredArrow (yoneda (C := C)) U.obj)
      (y : FreeAbelianGroup (X.obj.obj (op W.left))) :
      @Eq (F.obj.obj (op W.left)) (a.hom.app (op W) (φ.app (op W.left) y))
        (b.hom.app (op W) (φ.app (op W.left) y)) := by
    have e : (a.hom.app (op W)).hom.comp (φ.app (op W.left)).hom =
        (b.hom.app (op W)).hom.comp (φ.app (op W.left)).hom :=
      FreeAbelianGroup.lift_ext _ _ fun x ↦ h W x
    exact DFunLike.congr_fun e y
  ext W y
  obtain ⟨W⟩ := W
  -- every section is locally such a sum
  let y' : ((freeSheaf J).obj X).obj.obj (op W.left) := y
  have hR := Presheaf.imageSieve_mem J φ y'
  have hF := (Presheaf.isSheaf_iff_isSheaf_forget _ _ (forget AddCommGrpCat.{w})).1 F.property
  rw [isSheaf_iff_isSheaf_of_type] at hF
  refine (hF.isSeparated _ hR).ext fun W' f hf ↦ ?_
  obtain ⟨z, hz⟩ := hf
  -- the arrow `f` as an arrow of the site of elements
  let V : CostructuredArrow (yoneda (C := C)) U.obj := CostructuredArrow.mk (yoneda.map f ≫ W.hom)
  let g : V ⟶ W := CostructuredArrow.homMk f
  have ha : F.obj.map f.op (a.hom.app (op W) y') =
      a.hom.app (op V) (((freeSheaf J).obj X).obj.map f.op y') :=
    (ConcreteCategory.congr_hom (a.hom.naturality g.op) y').symm
  have hb : F.obj.map f.op (b.hom.app (op W) y') =
      b.hom.app (op V) (((freeSheaf J).obj X).obj.map f.op y') :=
    (ConcreteCategory.congr_hom (b.hom.naturality g.op) y').symm
  have hz' : ((freeSheaf J).obj X).obj.map f.op y' = φ.app (op W') z := hz.symm
  refine ha.trans (Eq.trans ?_ hb.symm)
  rw [hz']
  exact hfree V z

/-- The values of a map `j^* ℤ[X] → j^* F` on the sections `[x]` are compatible with restriction. -/
theorem inverseImage_hom_naturality
    (a : (SheafOfSets.inverseImage J U).obj ((freeSheaf J).obj X) ⟶
      (SheafOfSets.inverseImage J U).obj F)
    (V W : CostructuredArrow (yoneda (C := C)) U.obj) (f : V.left ⟶ W.left)
    (hf : yoneda.map f ≫ W.hom = V.hom) (x : X.obj.obj (op W.left)) (x' : X.obj.obj (op V.left))
    (hx : X.obj.map f.op x = x') :
    @Eq (F.obj.obj (op V.left)) (a.hom.app (op V) (basisSection x'))
      (F.obj.map f.op (a.hom.app (op W) (basisSection x))) := by
  subst hx
  let g : V ⟶ W := CostructuredArrow.homMk f hf
  rw [← map_basisSection]
  exact ConcreteCategory.congr_hom (a.hom.naturality g.op) (basisSection x)

variable [Mono (terminal.from U)] [HasExt.{w₂} (Sheaf J AddCommGrpCat.{w})]

/-- If `F` is flasque, every map `ℤ[X] → j_* j^* F` comes from a map `ℤ[X] → F`. -/
theorem exists_comp_openUnit (hF : IsTotallyAcyclic.{w₂} J F)
    (t : (freeSheaf J).obj X ⟶ (openRestriction U).obj F) :
    ∃ s : (freeSheaf J).obj X ⟶ F, s ≫ (openUnit U).app F = t := by
  let t' : (SheafOfSets.inverseImage J U).obj ((freeSheaf J).obj X) ⟶
      (SheafOfSets.inverseImage J U).obj F := ((openAdj U).homEquiv _ _).symm t
  let p₁ {W : C} (z : (X ⨯ U).obj.obj (op W)) : X.obj.obj (op W) :=
    (prod.fst : X ⨯ U ⟶ X).hom.app (op W) z
  let p₂ {W : C} (z : (X ⨯ U).obj.obj (op W)) : U.obj.obj (op W) :=
    (prod.snd : X ⨯ U ⟶ U).hom.app (op W) z
  -- the section over `X × U` with value `t'([x])` at `(x, u)`
  let val {W : C} (z : (X ⨯ U).obj.obj (op W)) : F.obj.obj (op W) :=
    t'.hom.app (op (elementOf (p₂ z))) (basisSection (p₁ z))
  have hval {W W' : C} (f : W' ⟶ W) (z : (X ⨯ U).obj.obj (op W)) :
      val ((X ⨯ U).obj.map f.op z) = F.obj.map f.op (val z) := by
    have e₂ : U.obj.map f.op (p₂ z) = p₂ ((X ⨯ U).obj.map f.op z) :=
      (ConcreteCategory.congr_hom ((prod.snd : X ⨯ U ⟶ U).hom.naturality f.op) z).symm
    refine inverseImage_hom_naturality t' (elementOf (p₂ ((X ⨯ U).obj.map f.op z)))
      (elementOf (p₂ z)) f ?_ _ _
        (ConcreteCategory.congr_hom ((prod.fst : X ⨯ U ⟶ X).hom.naturality f.op) z).symm
    change yoneda.map f ≫ yonedaEquiv.symm (p₂ z) =
      yonedaEquiv.symm (p₂ ((X ⨯ U).obj.map f.op z))
    rw [← e₂, yonedaEquiv_symm_map]
    rfl
  let s₀ : X ⨯ U ⟶ (underlyingSets J).obj F :=
    ⟨{ app W := ↾fun z ↦ val z
       naturality W W' f := by
         ext z
         exact hval f.unop z }⟩
  obtain ⟨s, hs⟩ := exists_extension_of_isTotallyAcyclic J hF (closedPart X U)
    (((freeSheafAdj J).homEquiv _ _).symm s₀)
  refine ⟨s, ?_⟩
  have h₁ : s ≫ (openUnit U).app F =
      (openAdj U).homEquiv _ _ ((SheafOfSets.inverseImage J U).map s) := by
    rw [Adjunction.homEquiv_unit]
    exact (openAdj U).unit_naturality s |>.symm
  rw [h₁]
  refine (Equiv.eq_symm_apply _).1 ?_
  refine inverseImage_hom_ext _ _ fun W x ↦ ?_
  obtain ⟨z, hz₁, hz₂⟩ := Sheaf.exists_section_of_prod X U (op W.left) x (yonedaEquiv W.hom)
  -- the value of `s` at `x` is the value of `s₀` at `z = (x, u)`
  have e₁ : closedPart X U ≫ (freeSheafAdj J).homEquiv X F s = s₀ := by
    rw [← Adjunction.homEquiv_naturality_left, hs, Equiv.apply_symm_apply]
  have e₂ : ((freeSheafAdj J).homEquiv X F s).hom.app (op W.left) (p₁ z) = val z :=
    congrArg (fun k : X ⨯ U ⟶ (underlyingSets J).obj F ↦ k.hom.app (op W.left) z) e₁
  have e₃ : @Eq (F.obj.obj (op W.left)) (s.hom.app (op W.left) (basisSection x)) (val z) := by
    rw [← e₂, homEquiv_freeSheafAdj_app]
    exact congrArg (fun k ↦ s.hom.app (op W.left) (basisSection k)) hz₁.symm
  refine e₃.trans ?_
  refine (inverseImage_hom_naturality t' (elementOf (p₂ z)) W (𝟙 _) ?_ x (p₁ z) ?_).trans ?_
  · rw [CategoryTheory.Functor.map_id, Category.id_comp]
    change W.hom = yonedaEquiv.symm (p₂ z)
    rw [show p₂ z = yonedaEquiv W.hom from hz₂, Equiv.symm_apply_apply]
  · have e : X.obj.map (𝟙 (op W.left)) x = x :=
      ConcreteCategory.congr_hom (X.obj.map_id (op W.left)) x
    exact e.trans hz₁.symm
  · exact ConcreteCategory.congr_hom (F.obj.map_id (op W.left)) _

omit [Mono (terminal.from U)] [HasExt.{w₂} (Sheaf J AddCommGrpCat.{w})] in
variable (U F) in
/-- V.4.11.1, exact up to the last `0`, for any `F`. -/
theorem supportComplex_exact : (NatTrans.appShortComplex (supportInclusionNat U) (openUnit U)
    supportInclusionNat_comp_openUnit F).Exact := by
  refine ShortComplex.exact_of_f_is_kernel _ (KernelFork.IsLimit.ofι _ _
    (fun {_} g hg ↦ ((comp_openUnit_eq_zero_iff g).1 hg).choose)
    (fun {_} g hg ↦ ((comp_openUnit_eq_zero_iff g).1 hg).choose_spec) fun {_} g hg m hm ↦ ?_)
  refine (cancel_mono (supportInclusion U F)).1 (hm.trans ?_)
  exact ((comp_openUnit_eq_zero_iff g).1 hg).choose_spec.symm

/-- V.4.11.1: if `F` is flasque, the sequence `0 → ℋ⁰_Z(F) → F → j_* j^* F → 0` is exact. -/
theorem supportComplex_shortExact (hF : IsTotallyAcyclic.{w₂} J F) :
    (NatTrans.appShortComplex (supportInclusionNat U) (openUnit U)
      supportInclusionNat_comp_openUnit F).ShortExact where
  exact := supportComplex_exact U F
  mono_f := inferInstanceAs (Mono (supportInclusion U F))
  epi_g := by
    refine Preadditive.epi_of_cancel_zero _ fun {Z} g hg ↦
      freeSheaves_isSeparating _ _ fun G hG a ↦ ?_
    obtain ⟨X, -, ⟨e⟩⟩ := hG
    obtain ⟨s, hs⟩ := exists_comp_openUnit hF (e.hom ≫ a)
    rw [comp_zero, ← cancel_epi e.hom, comp_zero, ← Category.assoc]
    exact (congrArg (fun k ↦ k ≫ g) hs).symm.trans
      ((Category.assoc _ _ _).trans ((congrArg (s ≫ ·) hg).trans comp_zero))

/-! ### The sheaves `ℋ^q_Z` -/

section Derived

variable (U F)

/-- An injective sheaf is flasque, so the sequence is exact for it. -/
theorem supportComplex_shortExact_of_injective (I : Sheaf J AddCommGrpCat.{w}) (hI : Injective I) :
    (NatTrans.appShortComplex (supportInclusionNat U) (openUnit U)
      supportInclusionNat_comp_openUnit I).ShortExact :=
  supportComplex_shortExact (isTotallyAcyclic_of_injective J I)

/-- V.6.5.1: `ℋ⁰_Z(F)` is the kernel of `F → j_* j^* F`. Abelian sheaves on a small site. -/
noncomputable def localCohomologyZeroIso :
    ((supportFunctor U).rightDerived 0).obj F ≅ kernel ((openUnit U).app F) :=
  rightDerivedZeroIsoKernelOfShortExactOnInjectives (supportInclusionNat U) (openUnit U)
    supportInclusionNat_comp_openUnit (fun I hI ↦ supportComplex_shortExact_of_injective U I hI) F

/-- V.6.5.1: `ℋ¹_Z(F)` is the cokernel of `F → j_* j^* F`. Abelian sheaves on a small site. -/
noncomputable def localCohomologyOneIso :
    ((supportFunctor U).rightDerived 1).obj F ≅ cokernel ((openUnit U).app F) :=
  rightDerivedOneIsoCokernelOfShortExactOnInjectives (supportInclusionNat U) (openUnit U)
    supportInclusionNat_comp_openUnit (fun I hI ↦ supportComplex_shortExact_of_injective U I hI) F

/-- V.6.5.2: `ℋ^{q+1}_Z(F) = R^q (j_* j^*) (F)` for `q ≥ 1`. SGA writes `R^q j_* (j^* F)`; this
is the same, because `j^*` is exact and keeps injective sheaves. Abelian sheaves on a small site. -/
noncomputable def localCohomologySuccIso (q : ℕ) (hq : 0 < q) :
    ((openRestriction U).rightDerived q).obj F ≅ ((supportFunctor U).rightDerived (q + 1)).obj F :=
  rightDerivedSuccIsoOfShortExactOnInjectives (supportInclusionNat U) (openUnit U)
    supportInclusionNat_comp_openUnit (fun I hI ↦ supportComplex_shortExact_of_injective U I hI) F q
        hq

end Derived

end SGA.SGA4.ExposeV
