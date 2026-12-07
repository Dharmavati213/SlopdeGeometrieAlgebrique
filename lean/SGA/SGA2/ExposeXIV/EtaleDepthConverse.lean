/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA2.ExposeXIV.EtaleDepthComplexes
import StacksFrontier.Algebra.Homology.DerivedCategory.ExtSingleIsGE
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.SmallEtaleDerivedSectionsRestriction
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.SmoothBaseChange.AffineEtaleDetection

/-!
# SGA 2, XIV.1.1 3°, (ii) ⇒ (i): étale depth of complexes from cohomology groups

Let `K` be a complex of abelian étale sheaves on `X`, with degrees bounded below, `U ⊆ X` open with
complement `Y`. Suppose that for every `W` étale over `X` the restriction `H^p(W, K) → H^p(W_U, K)` is
bijective for `p < n - 1` and injective for `p = n - 1`. Then `K` has étale `Y`-depth `≥ n`
(`hasEtaleDepthComplex_of_restriction`).

Proof. Let `C` be the cone of `K → Rι_* ι^* K`, in degrees `≥ m` with `m < n - 1`. A section of `H^m(C)`
over `W` is a map `ℤ_W[-m] → C` over `W`. By the hypothesis every such map is zero, so `H^m(C) = 0`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite Stacks.EtaleCohomology Pretriangulated Triangulated

attribute [local instance] HasDerivedCategory.standard

namespace SGA.SGA2.ExposeXIV

variable {X : Scheme.{u}}

/-- The constant sheaf `ℤ`. -/
noncomputable abbrev integerSheaf (X : Scheme.{u}) : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1} :=
  (constantSheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}).obj (AddCommGrpCat.of (ULift ℤ))

/-- A sheaf on `X` is zero if, for every `g : W ⟶ X` étale, every map `ℤ_W → g^* F` is zero. -/
theorem isZero_of_forall_integerSheaf_hom_eq_zero (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1})
    (h : ∀ (W : Scheme.{u}) (g : W ⟶ X) [Etale g]
      (s : integerSheaf W ⟶ (etaleAbelianInverseImage.{u, 0} g).obj F), s = 0) : IsZero F := by
  have hs (W : X.Etale) : IsZero (F.obj.obj (op W)) := by
    have : Etale W.hom := W.prop
    let G := (etaleAbelianInverseImage.{u, 0} W.hom).obj F
    let T := Scheme.Etale.mk (𝟙 W.left)
    have hG : IsZero (G.obj.obj (op T)) := by
      rw [AddCommGrpCat.isZero_iff_subsingleton]
      refine ⟨fun a b ↦ ?_⟩
      have hz (a : G.obj.obj (op T)) : a = 0 := by
        let φ : AddCommGrpCat.of (ULift.{u + 1} ℤ) ⟶ G.obj.obj (op T) :=
          AddCommGrpCat.ofHom ((zmultiplesHom _ a).comp AddEquiv.ulift.toAddMonoidHom)
        have hφ : φ = 0 := by
          refine ((constantSheafAdj W.left.smallEtaleTopology AddCommGrpCat.{u + 1}
            (isTerminalEtaleMkId W.left)).homEquiv _ G).symm.injective ?_
          rw [h W.left W.hom (((constantSheafAdj W.left.smallEtaleTopology AddCommGrpCat.{u + 1}
            (isTerminalEtaleMkId W.left)).homEquiv _ G).symm φ), h W.left W.hom
            (((constantSheafAdj W.left.smallEtaleTopology AddCommGrpCat.{u + 1}
            (isTerminalEtaleMkId W.left)).homEquiv _ G).symm 0)]
        have h1 : (1 : ℤ) • a = 0 :=
          congrArg (fun ψ : AddCommGrpCat.of (ULift.{u + 1} ℤ) ⟶ G.obj.obj (op T) ↦ ψ ⟨1⟩) hφ
        rwa [one_smul] at h1
      rw [hz a, hz b]
    refine hG.of_iso ?_
    exact (smallEtalePullbackAbSectionsIso W F).symm ≪≫
      ((sheafToPresheaf _ _).mapIso ((smallEtalePullbackAbIsoInverseImage W.hom).app F)).app (op T)
  rw [IsZero.iff_id_eq_zero]
  ext W x
  have e : 𝟙 (F.obj.obj W) = 0 := (hs W.unop).eq_of_src _ _
  exact congrArg (fun ψ : F.obj.obj W ⟶ F.obj.obj W ↦ ψ x) e

/-- If the restriction to `U` is surjective on `H^m(X, K)` and injective on `H^{m+1}(X, K)`, every map
from `ℤ_X[-m]` to the cone of `K → Rι_* ι^* K` is zero. -/
theorem eq_zero_of_restriction {U : X.Opens} {K C : EtaleDerived X} {v : (openDerived U).obj K ⟶ C}
    {w : C ⟶ K⟦(1 : ℤ)⟧} (hT : Triangle.mk (openUnit U K) v w ∈ distTriang (EtaleDerived X)) (m : ℤ)
    (hs : Function.Surjective (etaleDerivedCohomologyRestriction.{u, 0} U.ι m K))
    (hi : Function.Injective (etaleDerivedCohomologyRestriction.{u, 0} U.ι (m + 1) K))
    (x : etaleConstantIntegers.{u, 0} X m ⟶ C) : x = 0 := by
  -- the map to `K[1]` is zero
  have hxw : x ≫ w = 0 := by
    let i : (etaleConstantIntegers.{u, 0} X (m + 1))⟦(1 : ℤ)⟧ ≅ etaleConstantIntegers.{u, 0} X m :=
      (shiftFunctor (EtaleDerived X) (1 : ℤ)).mapIso (etaleConstantIntegersShiftIso.{u, 0} X m) ≪≫
        (shiftFunctorCompIsoId (EtaleDerived X) (-1 : ℤ) 1 (by lia)).app _
    obtain ⟨y, hy⟩ := (shiftFunctor (EtaleDerived X) (1 : ℤ)).map_surjective (i.hom ≫ x ≫ w)
    have hy0 : y ≫ openUnit U K = 0 := by
      refine (shiftFunctor (EtaleDerived X) (1 : ℤ)).map_injective ?_
      have hw : w ≫ (openUnit U K)⟦(1 : ℤ)⟧' = 0 := comp_distTriang_mor_zero₃₁ _ hT
      rw [Functor.map_comp, hy, Category.assoc, Category.assoc, hw, Functor.map_zero, comp_zero,
        comp_zero]
    have hy1 : y = 0 := by
      refine hi ?_
      rw [map_zero]
      have h1 := restriction_eq (U := U) (m + 1) y
      rw [hy0] at h1
      have h2 : (etaleConstantIntegersIso.{u, 0} U.ι (m + 1)).inv ≫
          etaleDerivedCohomologyRestriction.{u, 0} U.ι (m + 1) K y = 0 := by
        refine ((etaleAbelianDerivedAdjunction.{u, 0} U.ι).homEquiv _ _).injective ?_
        rw [h1, Adjunction.homEquiv_unit, Functor.map_zero, comp_zero]
      rw [← cancel_epi (etaleConstantIntegersIso.{u, 0} U.ι (m + 1)).inv]
      exact h2.trans comp_zero.symm
    rw [hy1, Functor.map_zero] at hy
    rw [← cancel_epi i.hom, ← hy, comp_zero]
  obtain ⟨y, hy⟩ := Triangle.coyoneda_exact₃ _ hT x hxw
  obtain ⟨z, hz⟩ : ∃ z, (etaleConstantIntegersIso.{u, 0} U.ι m).inv ≫ z =
      ((etaleAbelianDerivedAdjunction.{u, 0} U.ι).homEquiv _ _).symm y :=
    ⟨(etaleConstantIntegersIso.{u, 0} U.ι m).hom ≫
      ((etaleAbelianDerivedAdjunction.{u, 0} U.ι).homEquiv _ _).symm y, Iso.inv_hom_id_assoc _ _⟩
  obtain ⟨t, rfl⟩ := hs z
  have hty : t ≫ openUnit U K = y := by
    rw [← restriction_eq (U := U) m t, hz, Equiv.apply_symm_apply]
  have hv : openUnit U K ≫ v = 0 := comp_distTriang_mor_zero₁₂ _ hT
  rw [hy, ← hty]
  exact (Category.assoc _ _ _).trans (by rw [show openUnit U K ≫ (Triangle.mk (openUnit U K) v w).mor₂ = 0
    from hv, comp_zero])

/-- The restriction to `W`, étale over `X`, of the triangle `K → Rι_* ι^* K → C →`. -/
theorem exists_distTriang_etale {U : X.Opens} {K C : EtaleDerived X} {v : (openDerived U).obj K ⟶ C}
    {w : C ⟶ K⟦(1 : ℤ)⟧} (hT : Triangle.mk (openUnit U K) v w ∈ distTriang (EtaleDerived X))
    {W : Scheme.{u}} (g : W ⟶ X) [Etale g] :
    ∃ (v' : (openDerived (g ⁻¹ᵁ U)).obj ((etaleAbelianDerivedInverseImage.{u, 0} g).obj K) ⟶
        (etaleAbelianDerivedInverseImage.{u, 0} g).obj C)
      (w' : (etaleAbelianDerivedInverseImage.{u, 0} g).obj C ⟶
        ((etaleAbelianDerivedInverseImage.{u, 0} g).obj K)⟦(1 : ℤ)⟧),
      Triangle.mk (openUnit (g ⁻¹ᵁ U) ((etaleAbelianDerivedInverseImage.{u, 0} g).obj K)) v' w' ∈
        distTriang (EtaleDerived W) := by
  let G := etaleAbelianDerivedInverseImage.{u, 0} g
  obtain ⟨e, he⟩ := exists_iso_openUnit_etale U K g
  have hG := G.map_distinguished _ hT
  refine ⟨e.inv ≫ G.map v, G.map w ≫ (G.commShiftIso (1 : ℤ)).hom.app K, ?_⟩
  refine isomorphic_distinguished _ hG _ (Triangle.isoMk _ _ (Iso.refl _) e.symm (Iso.refl _) ?_ ?_ ?_)
  · change openUnit (g ⁻¹ᵁ U) (G.obj K) ≫ e.inv = 𝟙 (G.obj K) ≫ G.map (openUnit U K)
    rw [← he]
    exact (Category.assoc _ _ _).trans ((congrArg (G.map (openUnit U K) ≫ ·) e.hom_inv_id).trans
      ((Category.comp_id _).trans (Category.id_comp _).symm))
  · exact Category.comp_id _
  · change (G.map w ≫ (G.commShiftIso (1 : ℤ)).hom.app K) ≫ (𝟙 (G.obj K))⟦(1 : ℤ)⟧' =
      𝟙 (G.obj C) ≫ G.map w ≫ (G.commShiftIso (1 : ℤ)).hom.app K
    rw [CategoryTheory.Functor.map_id]
    exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- **XIV.1.1 3°, (ii) ⇒ (i)**: let `K` be a complex of abelian étale sheaves on `X` with degrees bounded
below, and `U ⊆ X` open with complement `Y`. Suppose that for every `g : W ⟶ X` étale the restriction
`H^p(W, K) → H^p(W_U, K)` is bijective for `p < n - 1` and injective for `p = n - 1`, where `W_U` is the part
of `W` over `U`. Then `K` has étale `Y`-depth `≥ n`.

The other direction is `HasEtaleDepthComplex.restriction`. -/
theorem hasEtaleDepthComplex_of_restriction {U : X.Opens} {K : EtaleDerived X} {a : ℤ} (hK : K.IsGE a)
    {n : ℤ} (h : ∀ (W : Scheme.{u}) (g : W ⟶ X) [Etale g] (p : ℤ),
      (p < n - 1 → Function.Bijective (etaleDerivedCohomologyRestriction.{u, 0} (g ⁻¹ᵁ U).ι p
        ((etaleAbelianDerivedInverseImage.{u, 0} g).obj K))) ∧
      (p = n - 1 → Function.Injective (etaleDerivedCohomologyRestriction.{u, 0} (g ⁻¹ᵁ U).ι p
        ((etaleAbelianDerivedInverseImage.{u, 0} g).obj K)))) :
    HasEtaleDepthComplex U K n := by
  obtain ⟨C, v, w, hT⟩ := distinguished_cocone_triangle (openUnit U K)
  have h0 : C.IsGE (a - 1) := hasEtaleDepthComplex_of_isGE hK v w hT
  have key (k : ℕ) (hk : a - 1 + k ≤ n - 1) : C.IsGE (a - 1 + k) := by
    induction k with
    | zero => simpa using h0
    | succ k ih =>
      set m : ℤ := a - 1 + k with hm
      have hmn : m < n - 1 := by push_cast at hk; lia
      have hC : C.IsGE m := ih (by lia)
      have hz : IsZero ((DerivedCategory.homologyFunctor _ m).obj C) := by
        refine isZero_of_forall_integerSheaf_hom_eq_zero _ fun W g _ s ↦ ?_
        let G := etaleAbelianDerivedInverseImage.{u, 0} g
        have hGC : (G.obj C).IsGE m := isGE_derivedInverseImage g C m hC
        let j := (Functor.mapDerivedCategoryHomologyFunctorIso (etaleAbelianInverseImage.{u, 0} g) m).app C
        obtain ⟨α, hα⟩ := (DerivedCategory.extSingleLinearEquivOfIsGE ℤ (integerSheaf W) (G.obj C) m).surjective
          (s ≫ j.inv)
        obtain ⟨v', w', hT'⟩ := exists_distTriang_etale hT g
        let i := etaleConstantIntegersIsoShift.{u, 0} W m
        let c : ((G.obj C : EtaleDerived W)⟦m⟧)⟦-m⟧ ≅ G.obj C :=
          (shiftFunctorCompIsoId (EtaleDerived W) m (-m) (by lia)).app (G.obj C)
        let β : ((DerivedCategory.singleFunctor _ 0).obj (integerSheaf W) : EtaleDerived W)⟦-m⟧ ⟶
            ((G.obj C : EtaleDerived W)⟦m⟧)⟦-m⟧ := (shiftFunctor (EtaleDerived W) (-m)).map α
        have hx : i.hom ≫ β ≫ c.hom = 0 := by
          refine eq_zero_of_restriction hT' m ((h W g m).1 hmn).2 ?_ _
          rcases lt_or_eq_of_le (show m + 1 ≤ n - 1 by lia) with h1 | h1
          · exact ((h W g (m + 1)).1 h1).1
          · exact (h W g (m + 1)).2 h1
        have h1 : β ≫ c.hom = 0 := by
          have h2 := congrArg (i.inv ≫ ·) hx
          simpa using h2
        have hβ : β = 0 := by
          have h2 := congrArg (· ≫ c.inv) h1
          simpa using h2
        have hα0 : α = 0 := (shiftFunctor (EtaleDerived W) (-m)).map_injective
          (hβ.trans (Functor.map_zero _ _ _).symm)
        rw [hα0, map_zero] at hα
        rw [← cancel_mono j.inv, ← hα, zero_comp]
      rw [DerivedCategory.isGE_iff] at hC ⊢
      intro i hi
      rcases lt_or_eq_of_le (show i ≤ m by push_cast at hi; lia) with h1 | rfl
      · exact hC i h1
      · exact hz
  refine isCoconnected_of_distTriang hT ?_
  by_cases hle : a - 1 ≤ n - 1
  · have h1 := key (n - a).toNat (by lia)
    rwa [show a - 1 + ((n - a).toNat : ℤ) = n - 1 by lia] at h1
  · exact DerivedCategory.TStructure.t.isGE_of_ge C (n - 1) (a - 1) (by lia)

/-- **XIV.1.1 3°, (i) ⇔ (ii)**, for complexes with degrees bounded below. -/
theorem hasEtaleDepthComplex_iff_restriction {U : X.Opens} {K : EtaleDerived X} {a : ℤ} (hK : K.IsGE a)
    {n : ℤ} : HasEtaleDepthComplex U K n ↔ ∀ (W : Scheme.{u}) (g : W ⟶ X) [Etale g] (p : ℤ),
      (p < n - 1 → Function.Bijective (etaleDerivedCohomologyRestriction.{u, 0} (g ⁻¹ᵁ U).ι p
        ((etaleAbelianDerivedInverseImage.{u, 0} g).obj K))) ∧
      (p = n - 1 → Function.Injective (etaleDerivedCohomologyRestriction.{u, 0} (g ⁻¹ᵁ U).ι p
        ((etaleAbelianDerivedInverseImage.{u, 0} g).obj K))) :=
  ⟨fun h _ g _ p ↦ ⟨(h.restriction g p).1, fun hp ↦ (h.restriction g p).2 hp.le⟩,
    hasEtaleDepthComplex_of_restriction hK⟩

end SGA.SGA2.ExposeXIV
