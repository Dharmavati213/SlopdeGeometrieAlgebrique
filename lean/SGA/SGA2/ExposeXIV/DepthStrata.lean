/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA2.ExposeXIV.DepthBaseChange
import SGA.SGA2.ExposeXIV.EtaleDepthConverse
import SGA.SGA2.ExposeXIV.EtaleDepthExtension

/-!
# SGA 2, XIV.1: computing the étale depth step by step

Let `U` be an open subset of `X`, with complement `Y`, and `K` a complex of abelian étale sheaves on `X`.

* `hasEtaleDepthComplex_of_openCover`: the depth can be checked near each point of `Y`.
* `HasEtaleDepthComplex.of_strata`: let `Y'` be a closed part of `Y`. If the depth is `≥ n` along `Y'`, and `≥ n` along
  `Y - Y'` on `X - Y'`, then it is `≥ n` along `Y`.
* `hasEtaleDepthComplex_inverseImage_of_homology`: let `f : X ⟶ S`, and let `M` be a complex on `S` in degrees `≥ p`. If
  the inverse images of all its cohomology sheaves have depth `≥ q`, then the inverse image of `M` has depth `≥ p + q`.
* `hasEtaleDepthComplex_inverseImage_of_cone` (the main step of XIV.1.13): the depth of `f^* K` along a closed set `Y`
  which lies over a closed set `Z` of `S`, in terms of the depth of the inverse image of the cone of `K → Rι_* ι^* K`.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry Stacks.EtaleCohomology Pretriangulated Triangulated

attribute [local instance] HasDerivedCategory.standard

namespace SGA.SGA2.ExposeXIV

section Local

variable {X : Scheme.{u}} {U : X.Opens} {K : EtaleDerived X}

/-- A complex is in degrees `≥ m` if this is so near each point. -/
theorem isGE_of_forall_opens {C : EtaleDerived X} {m : ℤ}
    (h : ∀ x : X, ∃ V : X.Opens, x ∈ V ∧ ((etaleAbelianDerivedInverseImage.{u, 0} V.ι).obj C).IsGE m) : C.IsGE m := by
  rw [DerivedCategory.isGE_iff]
  intro i hi
  refine isZero_of_forall_isZero_smallEtaleStalkAb _ fun ξ ↦ ?_
  obtain ⟨V, hV, hC⟩ := h (geomPoint ξ)
  obtain ⟨s', hs'⟩ := exists_lift_opens_of_closedPoint_mem V ξ.hom hV
  let G := (DerivedCategory.homologyFunctor _ i).obj C
  have h₂ : IsZero ((etaleAbelianInverseImage.{u, 0} V.ι).obj G) :=
    (DerivedCategory.isZero_of_isGE _ m i hi).of_iso
      ((Functor.mapDerivedCategoryHomologyFunctorIso (etaleAbelianInverseImage.{u, 0} V.ι) i).symm.app C)
  have h₃ : IsZero ((smallEtalePullbackAb V.ι).obj G) :=
    h₂.of_iso ((Scheme.etalePullbackAbIsoSmallEtalePullbackAb V.ι).symm.app G)
  have h₄ : IsZero ((smallEtaleStalkAb (s' ≫ V.ι)).obj G) :=
    ((smallEtaleStalkAb s').map_isZero h₃).of_iso ((smallEtaleStalkPullbackAbIso V.ι s').symm.app G)
  rw [hs'] at h₄
  exact h₄

/-- On `U` the cone of `K → Rι_* ι^* K` is zero. -/
theorem isZero_inverseImage_cone {C : EtaleDerived X} {g : (openDerived U).obj K ⟶ C} {k : C ⟶ K⟦(1 : ℤ)⟧}
    (hT : Triangle.mk (openUnit U K) g k ∈ distTriang _) : IsZero ((etaleAbelianDerivedInverseImage.{u, 0} U.ι).obj C) := by
  have hT₁ := (etaleAbelianDerivedInverseImage.{u, 0} U.ι).map_distinguished _ hT
  have h₂ : IsIso ((etaleAbelianDerivedInverseImage.{u, 0} U.ι).map (openUnit U K)) := isIso_map_openUnit K
  exact (Triangle.isZero₃_iff_isIso₁ _ hT₁).2 h₂

/-- The depth can be checked near each point of the closed set. -/
theorem hasEtaleDepthComplex_of_openCover {n : ℤ}
    (h : ∀ x : X, x ∉ U → ∃ V : X.Opens, x ∈ V ∧
      HasEtaleDepthComplex (V.ι ⁻¹ᵁ U) ((etaleAbelianDerivedInverseImage.{u, 0} V.ι).obj K) n) :
    HasEtaleDepthComplex U K n := by
  obtain ⟨C, g, k, hT⟩ := distinguished_cocone_triangle (openUnit U K)
  refine isCoconnected_of_distTriang hT (isGE_of_forall_opens fun x ↦ ?_)
  by_cases hx : x ∈ U
  · exact ⟨U, hx, DerivedCategory.TStructure.t.isGE_of_isZero (isZero_inverseImage_cone hT) (n - 1)⟩
  · obtain ⟨V, hV, hK⟩ := h x hx
    obtain ⟨v', w', hT'⟩ := exists_distTriang_etale hT V.ι
    exact ⟨V, hV, hK _ _ hT'⟩

/-- Let `Y'` be a closed part of `Y`, with complement `V`. If the depth is `≥ n` along `Y'`, and `≥ n` along `Y - Y'` on
`V`, then it is `≥ n` along `Y`. -/
theorem HasEtaleDepthComplex.of_strata {V : X.Opens} (hUV : U ≤ V) {n : ℤ} (h₁ : HasEtaleDepthComplex V K n)
    (h₂ : HasEtaleDepthComplex (V.ι ⁻¹ᵁ U) ((etaleAbelianDerivedInverseImage.{u, 0} V.ι).obj K) n) :
    HasEtaleDepthComplex U K n := by
  obtain ⟨C, g, k, hT⟩ := distinguished_cocone_triangle (openUnit U K)
  obtain ⟨κ, g', h', hκ, hT'⟩ := exists_openUnit_fac_cone hUV K hT
  obtain ⟨v', w', hT''⟩ := exists_distTriang_etale hT V.ι
  have hC : ((etaleAbelianDerivedInverseImage.{u, 0} V.ι).obj C).IsGE (n - 1) := h₂ _ _ hT''
  have h₃ : IsCoconnected DerivedCategory.TStructure.t κ (n - 1) := isCoconnected_of_distTriang hT'
    (isGE_etaleAbelianDerivedDirectImage_obj.{u, 0} V.ι _ (n - 1) hC)
  have h₄ := h₁.comp h₃
  rw [hκ] at h₄
  exact h₄

/-- A direct image from an open subset `V` has infinite depth along the closed subsets that do not meet `V`. -/
theorem isIso_openUnit_openDerived_of_le {V : X.Opens} (hVU : V ≤ U) (M : EtaleDerived X) :
    IsIso (openUnit U ((openDerived V).obj M)) :=
  forall_hasEtaleDepthComplex_iff.1 fun n ↦
    (forall_hasEtaleDepthComplex_iff.2 (isIso_openUnit_openDerived (U := V) M) n).of_le hVU

end Local

/-! ### Cohomology sheaves -/

section Homology

variable {S X : Scheme.{u}} (f : X ⟶ S) (W : X.Opens)

/-- In a triangle `A → M → B` with `A` in degrees `≤ r` and `B` in degrees `≥ r + 1`, and `M` in degrees `≥ r`, the
cohomology of `A` in degree `r` and the cohomology of `B` are those of `M`. -/
theorem exists_iso_homology_of_triangle {D : Type*} [Category* D] [Abelian D] [HasDerivedCategory D]
    {A M B : DerivedCategory D} {a : A ⟶ M} {b : M ⟶ B} {c : B ⟶ A⟦(1 : ℤ)⟧} (hT : Triangle.mk a b c ∈ distTriang _)
    (r : ℤ) (hA : A.IsLE r) (hB : B.IsGE (r + 1)) :
    Nonempty ((DerivedCategory.homologyFunctor _ r).obj A ≅ (DerivedCategory.homologyFunctor _ r).obj M) ∧
      ∀ i, r + 1 ≤ i →
        Nonempty ((DerivedCategory.homologyFunctor _ i).obj M ≅ (DerivedCategory.homologyFunctor _ i).obj B) := by
  constructor
  · have h₁ : Mono ((DerivedCategory.homologyFunctor _ r).map a) :=
      (DerivedCategory.HomologySequence.mono_homologyMap_mor₁_iff _ hT (r - 1) r (by lia)).2
        ((DerivedCategory.isZero_of_isGE B (r + 1) (r - 1) (by lia)).eq_of_src _ _)
    have h₂ : Epi ((DerivedCategory.homologyFunctor _ r).map a) :=
      (DerivedCategory.HomologySequence.epi_homologyMap_mor₁_iff _ hT r).2
        ((DerivedCategory.isZero_of_isGE B (r + 1) r (by lia)).eq_of_tgt _ _)
    have h₃ := isIso_of_mono_of_epi ((DerivedCategory.homologyFunctor _ r).map a)
    exact ⟨asIso ((DerivedCategory.homologyFunctor _ r).map a)⟩
  · intro i hi
    have h₁ : Mono ((DerivedCategory.homologyFunctor _ i).map b) :=
      (DerivedCategory.HomologySequence.mono_homologyMap_mor₂_iff _ hT i).2
        ((DerivedCategory.isZero_of_isLE A r i (by lia)).eq_of_src _ _)
    have h₂ : Epi ((DerivedCategory.homologyFunctor _ i).map b) :=
      (DerivedCategory.HomologySequence.epi_homologyMap_mor₂_iff _ hT i (i + 1) rfl).2
        ((DerivedCategory.isZero_of_isLE A r (i + 1) (by lia)).eq_of_tgt _ _)
    have h₃ := isIso_of_mono_of_epi ((DerivedCategory.homologyFunctor _ i).map b)
    exact ⟨asIso ((DerivedCategory.homologyFunctor _ i).map b)⟩

/-- The inverse image of a sheaf, as a complex in degree `0`. -/
abbrev sheafInverseImage (F : Sheaf S.smallEtaleTopology AddCommGrpCat.{u + 1}) : EtaleDerived X :=
  (etaleAbelianDerivedInverseImage.{u, 0} f).obj ((DerivedCategory.singleFunctor _ 0).obj F)

variable {f W}

/-- The case of a complex with one cohomology sheaf. -/
theorem hasEtaleDepthComplex_inverseImage_of_isGE_of_isLE {M : EtaleDerived S} {p q : ℤ} (h₁ : M.IsGE p)
    (h₂ : M.IsLE p) (h : HasEtaleDepthComplex W (sheafInverseImage f ((DerivedCategory.homologyFunctor _ p).obj M)) q) :
    HasEtaleDepthComplex W ((etaleAbelianDerivedInverseImage.{u, 0} f).obj M) (p + q) := by
  obtain ⟨F, ⟨e⟩⟩ := DerivedCategory.exists_iso_singleFunctor_obj_of_isGE_of_isLE M p
  let eF : (DerivedCategory.homologyFunctor _ p).obj M ≅ F :=
    (DerivedCategory.homologyFunctor _ p).mapIso e ≪≫
      (DerivedCategory.singleFunctorCompHomologyFunctorIso _ p).app F
  let S₀ := DerivedCategory.singleFunctor (Sheaf S.smallEtaleTopology AddCommGrpCat.{u + 1}) 0
  let e₀ : (S₀.obj F)⟦-p⟧ ≅ M :=
    ((DerivedCategory.singleFunctors (Sheaf S.smallEtaleTopology AddCommGrpCat.{u + 1})).shiftIso (-p) p 0
      (by lia)).app F ≪≫ e.symm
  have h₃ := (h.of_iso ((etaleAbelianDerivedInverseImage.{u, 0} f).mapIso (S₀.mapIso eF))).shift (-p)
  rw [show q - -p = p + q by lia] at h₃
  exact h₃.of_iso (((etaleAbelianDerivedInverseImage.{u, 0} f).commShiftIso (-p)).symm.app (S₀.obj F) ≪≫
    (etaleAbelianDerivedInverseImage.{u, 0} f).mapIso e₀)

/-- Let `M` be a complex on `S` in degrees `≥ p`. If the inverse images of its cohomology sheaves have depth `≥ q`, then the
inverse image of `M` has depth `≥ p + q`. -/
theorem hasEtaleDepthComplex_inverseImage_of_homology {M : EtaleDerived S} {p q : ℤ} (hM : M.IsGE p)
    (h : ∀ i, HasEtaleDepthComplex W (sheafInverseImage f ((DerivedCategory.homologyFunctor _ i).obj M)) q) :
    HasEtaleDepthComplex W ((etaleAbelianDerivedInverseImage.{u, 0} f).obj M) (p + q) := by
  -- go down from degree `p + q`
  have key : ∀ (k : ℕ) (r : ℤ) (_ : r + k = p + q) (_ : p ≤ r) (M : EtaleDerived S) (_ : M.IsGE r)
      (_ : ∀ i, HasEtaleDepthComplex W (sheafInverseImage f ((DerivedCategory.homologyFunctor _ i).obj M)) q),
      HasEtaleDepthComplex W ((etaleAbelianDerivedInverseImage.{u, 0} f).obj M) (p + q) := by
    intro k
    induction k with
    | zero =>
      intro r hr _ M hM _
      have hr' : r = p + q := by simpa using hr
      exact hr' ▸ hasEtaleDepthComplex_of_isGE (isGE_derivedInverseImage f M r hM)
    | succ k ih =>
      intro r hr hp M hM hh
      obtain ⟨A, B, hA, hB, a, b, c, hT⟩ := DerivedCategory.TStructure.t.exists_triangle M r (r + 1) rfl
      have hA' : A.IsLE r := ⟨hA⟩
      have hB' : B.IsGE (r + 1) := ⟨hB⟩
      have hAg : DerivedCategory.TStructure.t.IsGE A r := by
        have hT' := inv_rot_of_distTriang _ hT
        have h₁ : DerivedCategory.TStructure.t.IsGE (B⟦(-1 : ℤ)⟧) (r + 2) :=
          DerivedCategory.TStructure.t.isGE_shift B (r + 1) (-1) (r + 2) (by lia)
        have h₂ : DerivedCategory.TStructure.t.IsGE (B⟦(-1 : ℤ)⟧) r :=
          DerivedCategory.TStructure.t.isGE_of_ge _ r (r + 2) (by lia)
        exact DerivedCategory.TStructure.t.isGE₂ _ hT' r h₂ hM
      obtain ⟨⟨eA⟩, eB⟩ := exists_iso_homology_of_triangle hT r hA' hB'
      let Φ (G : Sheaf S.smallEtaleTopology AddCommGrpCat.{u + 1}) := sheafInverseImage f G
      let Φi {G G' : Sheaf S.smallEtaleTopology AddCommGrpCat.{u + 1}} (e : G ≅ G') : Φ G ≅ Φ G' :=
        (etaleAbelianDerivedInverseImage.{u, 0} f).mapIso ((DerivedCategory.singleFunctor _ 0).mapIso e)
      have dA : HasEtaleDepthComplex W ((etaleAbelianDerivedInverseImage.{u, 0} f).obj A) (p + q) :=
        (hasEtaleDepthComplex_inverseImage_of_isGE_of_isLE (p := r) (q := q) hAg hA'
          ((hh r).of_iso (Φi eA.symm))).of_ge (by lia)
      have dB : HasEtaleDepthComplex W ((etaleAbelianDerivedInverseImage.{u, 0} f).obj B) (p + q) := by
        refine ih (r + 1) (by push_cast at hr; lia) (by lia) B hB' fun i ↦ ?_
        rcases lt_or_ge i (r + 1) with hi | hi
        · have hz : IsZero (Φ ((DerivedCategory.homologyFunctor _ i).obj B)) :=
            Functor.map_isZero _ (Functor.map_isZero _ (DerivedCategory.isZero_of_isGE B (r + 1) i hi))
          have : IsIso (openUnit W (Φ ((DerivedCategory.homologyFunctor _ i).obj B))) :=
            ⟨0, hz.eq_of_src _ _, ((openDerived W).map_isZero hz).eq_of_src _ _⟩
          exact isCoconnected_of_isIso _ _
        · obtain ⟨e⟩ := eB i hi
          exact (hh i).of_iso (Φi e)
      exact HasEtaleDepthComplex.of_distTriang ((etaleAbelianDerivedInverseImage.{u, 0} f).map_distinguished _ hT) dA dB
  by_cases hq : 0 ≤ q
  · exact key q.toNat p (by lia) le_rfl M hM h
  · exact (hasEtaleDepthComplex_of_isGE (isGE_derivedInverseImage f M p hM)).of_ge (by lia)

end Homology

/-! ### The main step of XIV.1.13 -/

section Cone

variable {S X : Scheme.{u}} {f : X ⟶ S} {U : S.Opens} {W : X.Opens} {K : EtaleDerived S}

/-- Let `W` be an open subset of `X` which contains `f⁻¹(U)`, and let `C` be the cone of `K → Rι_* ι^* K`. Suppose that
direct images from `U` commute with the change of base `f`. If `f^* C` has depth `≥ n - 1` along the complement of `W`,
then `f^* K` has depth `≥ n` along it. -/
theorem hasEtaleDepthComplex_inverseImage_of_cone (hc : CommutesWithOpenDirectImage U K f) (hW : f ⁻¹ᵁ U ≤ W)
    {C : EtaleDerived S} {g : (openDerived U).obj K ⟶ C} {k : C ⟶ K⟦(1 : ℤ)⟧}
    (hT : Triangle.mk (openUnit U K) g k ∈ distTriang _) {n : ℤ}
    (hC : HasEtaleDepthComplex W ((etaleAbelianDerivedInverseImage.{u, 0} f).obj C) (n - 1)) :
    HasEtaleDepthComplex W ((etaleAbelianDerivedInverseImage.{u, 0} f).obj K) n := by
  obtain ⟨e, -⟩ := exists_iso_openUnit_of_isIso hc
  have hT₁ := inv_rot_of_distTriang _ ((etaleAbelianDerivedInverseImage.{u, 0} f).map_distinguished _ hT)
  have h₁ := hC.shift (-1)
  rw [show n - 1 - -1 = n by lia] at h₁
  have h₂ : HasEtaleDepthComplex W ((etaleAbelianDerivedInverseImage.{u, 0} f).obj ((openDerived U).obj K)) n := by
    refine HasEtaleDepthComplex.of_iso e.symm ?_
    have : IsIso (openUnit W ((openDerived (f ⁻¹ᵁ U)).obj ((etaleAbelianDerivedInverseImage.{u, 0} f).obj K))) :=
      isIso_openUnit_openDerived_of_le hW _
    exact isCoconnected_of_isIso _ _
  exact HasEtaleDepthComplex.of_distTriang hT₁ h₁ h₂

/-- **XIV.1.13**, the general step: let `Z` be the complement of `U` in `S`, let `Y` be a closed subset of `X` with
`f(Y) ⊆ Z`, and let `K` have étale `Z`-depth `≥ p`. Suppose that direct images from `U` commute with the change of base
`f`, and that the inverse images of the sheaves `ℋ^i_Z(K)` have étale `Y`-depth `≥ q`. Then `f^* K` has étale `Y`-depth
`≥ p + q`. Here `ℋ^{i+1}_Z(K)` is the cohomology sheaf of the cone `C` in degree `i`. -/
theorem hasEtaleDepthComplex_inverseImage_add (hc : CommutesWithOpenDirectImage U K f) (hW : f ⁻¹ᵁ U ≤ W) {p q : ℤ}
    (hK : HasEtaleDepthComplex U K p) {C : EtaleDerived S} {g : (openDerived U).obj K ⟶ C} {k : C ⟶ K⟦(1 : ℤ)⟧}
    (hT : Triangle.mk (openUnit U K) g k ∈ distTriang _)
    (hq : ∀ i, HasEtaleDepthComplex W (sheafInverseImage f ((DerivedCategory.homologyFunctor _ i).obj C)) q) :
    HasEtaleDepthComplex W ((etaleAbelianDerivedInverseImage.{u, 0} f).obj K) (p + q) := by
  refine hasEtaleDepthComplex_inverseImage_of_cone hc hW hT ?_
  have h := hasEtaleDepthComplex_inverseImage_of_homology (f := f) (W := W) (p := p - 1) (q := q) (hK _ _ hT) hq
  rwa [show p - 1 + q = p + q - 1 by lia] at h

end Cone

end SGA.SGA2.ExposeXIV
