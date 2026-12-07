/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA2.ExposeXIV.EtaleDepthConverse

/-!
# SGA 2, XIV.1.1 3° (ii bis): for a sheaf, bijective maps are enough

Let `F` be an abelian étale sheaf on `X`, let `U` be open in `X` with complement `Y`, and let `n ≥ 2`. SGA says: `F` has depth `≥ n`
along `Y` if for all `W` étale over `X` the restriction `H^p(W, F) → H^p(W_U, F)` is bijective for `p < n - 1`. So the condition
on `H^{n-1}` is not needed. This is `hasEtaleDepthComplex_iff_bijective_of_sheaf`. It is proved for all bounded below complexes with no
cohomology in degrees `> n - 2` (`hasEtaleDepthComplex_of_bijective`).

Proof. A section of a cohomology sheaf `H^m(L)` comes locally from a class in `H^m(W, L)`. So a map `v : L → C` is zero on `H^m` if
it kills all these classes, and `C` is in degrees `≥ m` (`homology_map_eq_zero`). Take `L = Rι_* ι^* K` and the cone `C` of
`K → L`.
-/

noncomputable section

universe u v w

open CategoryTheory Limits AlgebraicGeometry Opposite Stacks.EtaleCohomology Pretriangulated Triangulated

attribute [local instance] HasDerivedCategory.standard

namespace SGA.SGA2.ExposeXIV

section Abelian

variable {𝒜 : Type u} [Category.{v} 𝒜] [Abelian 𝒜]

/-- The cycles of a complex `I` map to `I`, and this map is surjective on the cohomology. -/
theorem epi_homologyMap_mkHomFromSingle (I : CochainComplex 𝒜 ℤ) (m : ℤ)
    (h : ∀ k, (ComplexShape.up ℤ).Rel m k → I.iCycles m ≫ I.d m k = 0) :
    Epi (HomologicalComplex.homologyMap (HomologicalComplex.mkHomFromSingle (I.iCycles m) h) m) := by
  let c := HomologicalComplex.mkHomFromSingle (I.iCycles m) h
  let S := (HomologicalComplex.single 𝒜 (ComplexShape.up ℤ) m).obj (I.cycles m)
  let t : I.cycles m ⟶ S.cycles m :=
    S.liftCycles (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) m (I.cycles m)).inv (m + 1)
      (by simp) ((HomologicalComplex.isZero_single_obj_X _ _ _ _ (by simp)).eq_of_tgt _ _)
  have ht : t ≫ HomologicalComplex.cyclesMap c m = 𝟙 _ := by
    rw [← cancel_mono (I.iCycles m)]
    simp [t, c]
  refine epi_of_epi_fac (f := t ≫ S.homologyπ m) (h := I.homologyπ m) ?_
  rw [Category.assoc, HomologicalComplex.homologyπ_naturality, reassoc_of% ht]

/-- For an object `L` of the derived category, some map `Z[-m] → L` is surjective on `H^m`. -/
theorem exists_single_epi_homology (L : DerivedCategory 𝒜) (m : ℤ) :
    ∃ (Z : 𝒜) (b : (DerivedCategory.singleFunctor 𝒜 m).obj Z ⟶ L),
      Epi ((DerivedCategory.homologyFunctor 𝒜 m).map b) := by
  let I := DerivedCategory.Q.objPreimage L
  let e : DerivedCategory.Q.obj I ≅ L := DerivedCategory.Q.objObjPreimageIso L
  let c := HomologicalComplex.mkHomFromSingle (I.iCycles m) (fun k _ => I.iCycles_d m k)
  have hc : Epi (HomologicalComplex.homologyMap c m) := epi_homologyMap_mkHomFromSingle I m _
  have hQ : Epi ((DerivedCategory.homologyFunctor 𝒜 m).map (DerivedCategory.Q.map c)) := by
    have hn := (DerivedCategory.homologyFunctorFactors 𝒜 m).hom.naturality c
    have hc' : Epi ((HomologicalComplex.homologyFunctor 𝒜 (ComplexShape.up ℤ) m).map c) := hc
    have h2 : Epi ((DerivedCategory.Q ⋙ DerivedCategory.homologyFunctor 𝒜 m).map c ≫
        (DerivedCategory.homologyFunctorFactors 𝒜 m).hom.app I) := by
      rw [hn]
      exact epi_comp _ _
    have h3 : (DerivedCategory.Q ⋙ DerivedCategory.homologyFunctor 𝒜 m).map c =
        ((DerivedCategory.Q ⋙ DerivedCategory.homologyFunctor 𝒜 m).map c ≫
          (DerivedCategory.homologyFunctorFactors 𝒜 m).hom.app I) ≫
            (DerivedCategory.homologyFunctorFactors 𝒜 m).inv.app I :=
      ((Category.assoc _ _ _).trans ((congrArg _
        ((DerivedCategory.homologyFunctorFactors 𝒜 m).hom_inv_id_app I)).trans
          (Category.comp_id _))).symm
    change Epi ((DerivedCategory.Q ⋙ DerivedCategory.homologyFunctor 𝒜 m).map c)
    rw [h3]
    exact epi_comp _ _
  refine ⟨I.cycles m, DerivedCategory.Q.map c ≫ e.hom, ?_⟩
  rw [Functor.map_comp]
  infer_instance

/-- A complex in degrees `≥ m` contains its lowest cohomology: there is a map `E[-m] → C` with a cone in degrees `≥ m + 1`. -/
theorem exists_single_of_isGE (C : DerivedCategory 𝒜) (m : ℤ) [hC : C.IsGE m] :
    ∃ (E : 𝒜) (j : (DerivedCategory.singleFunctor 𝒜 m).obj E ⟶ C) (Y : DerivedCategory 𝒜)
      (g : C ⟶ Y) (h : Y ⟶ ((DerivedCategory.singleFunctor 𝒜 m).obj E)⟦(1 : ℤ)⟧),
      Triangle.mk j g h ∈ distTriang (DerivedCategory 𝒜) ∧ Y.IsGE (m + 1) := by
  let t := DerivedCategory.TStructure.t (C := 𝒜)
  obtain ⟨X, Y, hX, hY, f, g, h, hT⟩ := t.exists_triangle C m (m + 1) rfl
  have hX' : X.IsLE m := ⟨hX⟩
  have hY' : Y.IsGE (m + 1) := ⟨hY⟩
  have hXge : X.IsGE m := by
    have h1 : t.IsGE (Y⟦(-1 : ℤ)⟧) (m + 2) := t.isGE_shift Y (m + 1) (-1) (m + 2) (by lia)
    have h2 : t.IsGE (Triangle.mk f g h).invRotate.obj₁ m := t.isGE_of_ge (Y⟦(-1 : ℤ)⟧) m (m + 2) (by lia)
    exact t.isGE₂ _ (inv_rot_of_distTriang _ hT) m h2 hC
  obtain ⟨E, ⟨e⟩⟩ := DerivedCategory.exists_iso_singleFunctor_obj_of_isGE_of_isLE X m
  refine ⟨E, e.inv ≫ f, Y, g, h ≫ e.hom⟦(1 : ℤ)⟧', ?_, hY'⟩
  refine isomorphic_distinguished _ hT _ (Triangle.isoMk _ _ e.symm (Iso.refl _) (Iso.refl _) ?_ ?_ ?_)
  · simp
  · simp
  · simp [← Functor.map_comp]

/-- Let `G₀` be an exact functor, and let `j : E[-m] → C` have a cone in degrees `≥ m + 1`. If the map `A[-m] → G₀(C)` given by
`s : A → G₀(Z)`, `γ : Z → E` and `j` is zero, then `s` followed by `γ` is zero. -/
theorem comp_map_eq_zero_of_single {ℬ : Type*} [Category* ℬ] [Abelian ℬ] (G₀ : 𝒜 ⥤ ℬ) [G₀.Additive]
    [PreservesFiniteLimits G₀] [PreservesFiniteColimits G₀] {C Y : DerivedCategory 𝒜} {m : ℤ} {Z E : 𝒜}
    {j : (DerivedCategory.singleFunctor 𝒜 m).obj E ⟶ C} {p : C ⟶ Y}
    {q : Y ⟶ ((DerivedCategory.singleFunctor 𝒜 m).obj E)⟦(1 : ℤ)⟧}
    (hT : Triangle.mk j p q ∈ distTriang (DerivedCategory 𝒜)) (hY : Y.IsGE (m + 1)) (γ : Z ⟶ E) {A : ℬ}
    (s : A ⟶ G₀.obj Z)
    (h : (DerivedCategory.singleFunctor ℬ m).map s ≫ (G₀.mapDerivedCategorySingleFunctor m).inv.app Z ≫
      G₀.mapDerivedCategory.map ((DerivedCategory.singleFunctor 𝒜 m).map γ ≫ j) = 0) :
    s ≫ G₀.map γ = 0 := by
  let G := G₀.mapDerivedCategory
  let i := G₀.mapDerivedCategorySingleFunctor m
  have hn : i.inv.app Z ≫ G.map ((DerivedCategory.singleFunctor 𝒜 m).map γ) =
      (DerivedCategory.singleFunctor ℬ m).map (G₀.map γ) ≫ i.inv.app E := (i.inv.naturality γ).symm
  let x : (DerivedCategory.singleFunctor ℬ m).obj A ⟶ G.obj ((DerivedCategory.singleFunctor 𝒜 m).obj E) :=
    (DerivedCategory.singleFunctor ℬ m).map (s ≫ G₀.map γ) ≫ i.inv.app E
  have hx : x ≫ G.map j = 0 := by
    rw [← h]
    simp only [x, Functor.map_comp, Category.assoc]
    rw [← reassoc_of% hn]
  have hGT := G.map_distinguished _ hT
  have hGY : (G.obj Y).IsGE (m + 1) := by
    rw [DerivedCategory.isGE_iff] at hY ⊢
    intro k hk
    exact (G₀.map_isZero (hY k hk)).of_iso ((Functor.mapDerivedCategoryHomologyFunctorIso G₀ k).app Y)
  have hx0 : x = 0 := by
    obtain ⟨z, hz⟩ := Triangle.coyoneda_exact₂ _ (inv_rot_of_distTriang _ hGT) x hx
    have h1 : DerivedCategory.TStructure.t.IsGE ((G.obj Y)⟦(-1 : ℤ)⟧) (m + 2) :=
      DerivedCategory.TStructure.t.isGE_shift (G.obj Y) (m + 1) (-1) (m + 2) (by lia)
    have hs : DerivedCategory.IsLE ((DerivedCategory.singleFunctor ℬ m).obj A) m := inferInstance
    have hz0 : z = 0 := DerivedCategory.TStructure.t.zero_of_isLE_of_isGE _ m (m + 2) (by lia) hs h1
    exact hz.trans ((congrArg (· ≫ _) hz0).trans zero_comp)
  apply (DerivedCategory.singleFunctor ℬ m).map_injective
  rw [← cancel_mono (i.inv.app E), Functor.map_zero, zero_comp]
  exact hx0

end Abelian

variable {X : Scheme.{u}}

/-- The sections over `W` étale over `X` are the global sections of the restriction to `W`, naturally in the sheaf. -/
theorem exists_iso_sections (W : X.Etale) :
    ∃ φ : ∀ F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1},
      ((etaleAbelianInverseImage.{u, 0} W.hom).obj F).obj.obj (op (Scheme.Etale.mk (𝟙 W.left))) ≅
        F.obj.obj (op W),
      ∀ ⦃F G : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}⦄ (γ : F ⟶ G),
        ((etaleAbelianInverseImage.{u, 0} W.hom).map γ).hom.app (op (Scheme.Etale.mk (𝟙 W.left))) ≫
          (φ G).hom = (φ F).hom ≫ γ.hom.app (op W) := by
  let T := op (Scheme.Etale.mk (𝟙 W.left))
  refine ⟨fun F => (((sheafToPresheaf _ _).mapIso
    ((smallEtalePullbackAbIsoInverseImage W.hom).app F)).app T).symm ≪≫
      smallEtalePullbackAbSectionsIso W F, fun F G γ => ?_⟩
  have h1 := congrArg (fun a => ((sheafToPresheaf _ _).map a).app T)
    ((smallEtalePullbackAbIsoInverseImage W.hom).inv.naturality γ)
  have h2 := congrArg (fun a => ((sheafToPresheaf _ _).map a).app T)
    ((smallEtalePullbackAbIsoEtaleRestrictionAt W.hom).hom.naturality γ)
  have h3 := γ.hom.naturality (smallEtaleComposeTerminalIso W).op.inv
  simp only [Functor.map_comp, NatTrans.comp_app] at h1 h2
  change ((sheafToPresheaf _ _).map ((etaleAbelianInverseImage.{u, 0} W.hom).map γ)).app T ≫
      (((sheafToPresheaf _ _).map ((smallEtalePullbackAbIsoInverseImage W.hom).inv.app G)).app T ≫
        (((sheafToPresheaf _ _).map ((smallEtalePullbackAbIsoEtaleRestrictionAt W.hom).hom.app G)).app T ≫
          G.obj.map (smallEtaleComposeTerminalIso W).op.inv)) =
    (((sheafToPresheaf _ _).map ((smallEtalePullbackAbIsoInverseImage W.hom).inv.app F)).app T ≫
      (((sheafToPresheaf _ _).map ((smallEtalePullbackAbIsoEtaleRestrictionAt W.hom).hom.app F)).app T ≫
        F.obj.map (smallEtaleComposeTerminalIso W).op.inv)) ≫ γ.hom.app (op W)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h1).trans ?_)
  refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
  refine congrArg _ ?_
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h2).trans ?_)
  refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
  exact congrArg _ h3.symm

/-- A map of sheaves on `X` is zero if it kills, for every `g : W ⟶ X` étale, the maps `ℤ_W → g^* F`. -/
theorem eq_zero_of_forall_integerSheaf {F G : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}} (γ : F ⟶ G)
    (h : ∀ (W : Scheme.{u}) (g : W ⟶ X) [Etale g]
      (s : integerSheaf W ⟶ (etaleAbelianInverseImage.{u, 0} g).obj F),
      s ≫ (etaleAbelianInverseImage.{u, 0} g).map γ = 0) : γ = 0 := by
  ext W x
  let W' : X.Etale := W.unop
  have : Etale W'.hom := W'.prop
  obtain ⟨φ, hφ⟩ := exists_iso_sections W'
  let T := Scheme.Etale.mk (𝟙 W'.left)
  let a := (φ F).inv x
  let ψ : AddCommGrpCat.of (ULift.{u + 1} ℤ) ⟶ _ :=
    AddCommGrpCat.ofHom ((zmultiplesHom _ a).comp AddEquiv.ulift.toAddMonoidHom)
  let adj := constantSheafAdj W'.left.smallEtaleTopology AddCommGrpCat.{u + 1}
    (isTerminalEtaleMkId W'.left)
  have h0 := h W'.left W'.hom ((adj.homEquiv _ _).symm ψ)
  have h1 : ψ ≫ ((etaleAbelianInverseImage.{u, 0} W'.hom).map γ).hom.app (op T) = 0 := by
    have h2 := congrArg (adj.homEquiv _ _) h0
    rw [Adjunction.homEquiv_naturality_right, Equiv.apply_symm_apply] at h2
    refine h2.trans ?_
    rw [Adjunction.homEquiv_unit, Functor.map_zero, comp_zero]
  have h3 : ((etaleAbelianInverseImage.{u, 0} W'.hom).map γ).hom.app (op T) a = 0 := by
    have h4 := congrArg (fun ψ => ψ (ULift.up 1)) h1
    have h5 : ψ (ULift.up 1) = a := one_zsmul a
    exact (congrArg _ h5).symm.trans h4
  have h6 : (φ G).hom (((etaleAbelianInverseImage.{u, 0} W'.hom).map γ).hom.app (op T) a) =
      γ.hom.app W ((φ F).hom a) := congrArg (fun ψ => ψ a) (hφ γ)
  have h7 : (φ F).hom a = x := by
    change ((φ F).inv ≫ (φ F).hom) x = x
    rw [Iso.inv_hom_id]
    rfl
  exact (congrArg (γ.hom.app W) h7).symm.trans
    (h6.symm.trans ((congrArg (φ G).hom h3).trans (map_zero _)))

/-- The constant sheaf `ℤ` in degree `m`. -/
theorem nonempty_etaleConstantIntegersIsoSingle (W : Scheme.{u}) (m : ℤ) :
    Nonempty (etaleConstantIntegers.{u, 0} W m ≅
      (DerivedCategory.singleFunctor _ m).obj (integerSheaf W)) :=
  ⟨etaleConstantIntegersIsoShift.{u, 0} W m ≪≫
    ((DerivedCategory.singleFunctors _).shiftIso (-m) m 0 (by lia)).app _⟩

/-- Let `C` be in degrees `≥ m`. A map `v : L → C` is zero on `H^m` if, for every `g : W ⟶ X` étale, it kills the classes in
`H^m(W, L)`, that is, the maps `ℤ_W[-m] → g^* L`. -/
theorem homology_map_eq_zero {L C : EtaleDerived X} (v : L ⟶ C) (m : ℤ) [hC : C.IsGE m]
    (h : ∀ (W : Scheme.{u}) (g : W ⟶ X) [Etale g]
      (y : etaleConstantIntegers.{u, 0} W m ⟶ (etaleAbelianDerivedInverseImage.{u, 0} g).obj L),
      y ≫ (etaleAbelianDerivedInverseImage.{u, 0} g).map v = 0) :
    (DerivedCategory.homologyFunctor _ m).map v = 0 := by
  obtain ⟨Z, b, hb⟩ := exists_single_epi_homology L m
  obtain ⟨E, j, Y, p, q, hT, hY⟩ := exists_single_of_isGE C m
  -- `b ≫ v` comes from a map of sheaves `γ : Z → E`
  have hZ : DerivedCategory.IsLE ((DerivedCategory.singleFunctor _ m).obj Z) m := inferInstance
  have hzero : (b ≫ v) ≫ p = 0 :=
    DerivedCategory.TStructure.t.zero_of_isLE_of_isGE _ m (m + 1) (by lia) hZ hY
  obtain ⟨c, hc⟩ := Triangle.coyoneda_exact₂ _ hT (b ≫ v) hzero
  obtain ⟨γ, rfl⟩ := (DerivedCategory.singleFunctor _ m).map_surjective c
  have hγ : γ = 0 := by
    refine eq_zero_of_forall_integerSheaf γ fun W g _ s => ?_
    let G := etaleAbelianDerivedInverseImage.{u, 0} g
    let G₀ := etaleAbelianInverseImage.{u, 0} g
    let i := G₀.mapDerivedCategorySingleFunctor m
    obtain ⟨e⟩ := nonempty_etaleConstantIntegersIsoSingle W m
    let y : etaleConstantIntegers.{u, 0} W m ⟶ G.obj L :=
      e.hom ≫ (DerivedCategory.singleFunctor _ m).map s ≫ i.inv.app Z ≫ G.map b
    have hy : y ≫ G.map v = 0 := h W g y
    refine comp_map_eq_zero_of_single G₀ hT hY γ s ?_
    have hbv : (DerivedCategory.singleFunctor _ m).map γ ≫ j = b ≫ v := hc.symm
    rw [hbv, ← cancel_epi e.hom, comp_zero, ← hy]
    simp only [y, Category.assoc]
    congr 3
    exact G.map_comp b v
  have hbv : b ≫ v = 0 := by
    rw [hc, hγ, Functor.map_zero, zero_comp]
  rw [← cancel_epi ((DerivedCategory.homologyFunctor _ m).map b), ← Functor.map_comp, hbv,
    Functor.map_zero, comp_zero]

/-- **XIV.1.1 3°, (ii bis) ⇒ (i)**: let `K` be a bounded below complex with no cohomology in degrees `> n - 2`. If for every
`g : W ⟶ X` étale the restriction `H^p(W, K) → H^p(W_U, K)` is bijective for `p < n - 1`, then `K` has étale `Y`-depth `≥ n`.

SGA takes an abelian sheaf and `n ≥ 2`. -/
theorem hasEtaleDepthComplex_of_bijective {U : X.Opens} {K : EtaleDerived X} {a : ℤ} (hK : K.IsGE a) {n : ℤ}
    (hK' : K.IsLE (n - 2)) (h : ∀ (W : Scheme.{u}) (g : W ⟶ X) [Etale g] (p : ℤ), p < n - 1 →
      Function.Bijective (etaleDerivedCohomologyRestriction.{u, 0} (g ⁻¹ᵁ U).ι p
        ((etaleAbelianDerivedInverseImage.{u, 0} g).obj K))) :
    HasEtaleDepthComplex U K n := by
  have h1 : HasEtaleDepthComplex U K (n - 1) := hasEtaleDepthComplex_of_restriction hK
    fun W g _ p => ⟨fun hp => h W g p (by lia), fun hp => (h W g p (by lia)).1⟩
  obtain ⟨C, v, w, hT⟩ := distinguished_cocone_triangle (openUnit U K)
  have hC : C.IsGE (n - 2) := by
    have := h1 v w hT
    rwa [show n - 1 - 1 = n - 2 by lia] at this
  have hv : (DerivedCategory.homologyFunctor _ (n - 2)).map v = 0 := by
    refine homology_map_eq_zero v (n - 2) fun W g _ y => ?_
    let G := etaleAbelianDerivedInverseImage.{u, 0} g
    obtain ⟨e, he⟩ := exists_iso_openUnit_etale U K g
    let ι := (g ⁻¹ᵁ U).ι
    let adj := etaleAbelianDerivedAdjunction.{u, 0} ι
    obtain ⟨t, ht⟩ := (h W g (n - 2) (by lia)).2 ((etaleConstantIntegersIso.{u, 0} ι (n - 2)).hom ≫
      (adj.homEquiv _ _).symm (y ≫ e.hom))
    have ht' : t ≫ openUnit (g ⁻¹ᵁ U) (G.obj K) = y ≫ e.hom := by
      rw [← restriction_eq (U := g ⁻¹ᵁ U) (n - 2) t, ht, Iso.inv_hom_id_assoc, Equiv.apply_symm_apply]
    have h2 : y ≫ e.hom = (t ≫ G.map (openUnit U K)) ≫ e.hom :=
      ht'.symm.trans ((congrArg (t ≫ ·) he.symm).trans (Category.assoc _ _ _).symm)
    have hy : y = t ≫ G.map (openUnit U K) := (Iso.cancel_iso_hom_right _ _ e).mp h2
    have h0 : openUnit U K ≫ v = 0 := comp_distTriang_mor_zero₁₂ _ hT
    have hG0 : G.map (openUnit U K) ≫ G.map v = G.map 0 :=
      (G.map_comp _ _).symm.trans (congrArg (fun a => G.map a) h0)
    have hG1 : G.map (openUnit U K) ≫ G.map v = 0 := hG0.trans (G.map_zero _ _)
    exact (congrArg (· ≫ G.map v) hy).trans ((Category.assoc _ _ _).trans
      ((congrArg (t ≫ ·) hG1).trans comp_zero))
  -- `H^{n-2}(v)` is surjective, because `H^{n-1}(K) = 0`
  have hKz : IsZero ((DerivedCategory.homologyFunctor _ (n - 1)).obj K) := by
    rw [DerivedCategory.isLE_iff] at hK'
    exact hK' (n - 1) (by lia)
  have hepi : Epi ((DerivedCategory.homologyFunctor _ (n - 2)).map v) :=
    (DerivedCategory.HomologySequence.exact₃ _ hT (n - 2) (n - 1) (by lia)).epi_f
      (hKz.eq_of_tgt _ _)
  have hCz : IsZero ((DerivedCategory.homologyFunctor _ (n - 2)).obj C) := by
    rw [IsZero.iff_id_eq_zero, ← cancel_epi ((DerivedCategory.homologyFunctor _ (n - 2)).map v), hv,
      zero_comp, zero_comp]
  refine isCoconnected_of_distTriang hT ?_
  change DerivedCategory.IsGE C (n - 1)
  rw [DerivedCategory.isGE_iff] at hC ⊢
  intro i hi
  rcases lt_or_eq_of_le (show i ≤ n - 2 by lia) with h2 | rfl
  · exact hC i h2
  · exact hCz

/-- **XIV.1.1 3°, (i) ⇔ (ii bis)**: for an abelian étale sheaf `F` and `n ≥ 2`, the sheaf `F` has étale `Y`-depth `≥ n` if and only if
for every `g : W ⟶ X` étale the restriction `H^p(W, F) → H^p(W_U, F)` is bijective for `p < n - 1`. -/
theorem hasEtaleDepthComplex_iff_bijective_of_sheaf (U : X.Opens)
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}) {n : ℤ} (hn : 2 ≤ n) :
    HasEtaleDepthComplex U ((DerivedCategory.singleFunctor _ 0).obj F) n ↔
      ∀ (W : Scheme.{u}) (g : W ⟶ X) [Etale g] (p : ℤ), p < n - 1 →
        Function.Bijective (etaleDerivedCohomologyRestriction.{u, 0} (g ⁻¹ᵁ U).ι p
          ((etaleAbelianDerivedInverseImage.{u, 0} g).obj ((DerivedCategory.singleFunctor _ 0).obj F))) := by
  refine ⟨fun h W g _ p hp => (h.restriction g p).1 hp, fun h =>
    hasEtaleDepthComplex_of_bijective (a := 0) inferInstance ?_ h⟩
  exact DerivedCategory.TStructure.t.isLE_of_le _ 0 (n - 2) (by lia)

end SGA.SGA2.ExposeXIV
