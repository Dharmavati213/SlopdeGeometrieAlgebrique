/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA4.ExposeXVII.ExtraordinaryCechFamily
import SGA.SGA4.ExposeXVIII.TopDegree
import SGA.SGA4.ExposeXVIII.UpperShriek
import StacksFrontier.Algebra.Homology.DerivedCategory.TopTruncationExt
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedUpperShriek.AdjointExistenceUnbounded

/-!
# SGA 4, Exposé XVIII, 2.2: top cohomology and étale coverings

Let `f : X → S` be separated of finite type, with fibres of dimension at most `d`. The functor `R^{2d} f_!` on sheaves
has a right adjoint, `G ↦ H^{-2d}(Rf^! G)` (`isLeftAdjoint_topLowerShriek`). So it commutes with all colimits. Apply
it to the exact sequence of `ExtraordinaryCechFamily`: this gives 2.2 (`exact_topLowerShriek_of_etale_family`).
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite Stacks.EtaleCohomology

namespace SGA.SGA4.ExposeXVIII

section Abstract

variable {A B : Type*} [Category* A] [Abelian A] [Category* B] [Abelian B] [HasDerivedCategory A]
  [HasDerivedCategory B] {Φ : DerivedCategory A ⥤ DerivedCategory B} {R : DerivedCategory B ⥤ DerivedCategory A}
  (adj : Φ ⊣ R) (b : ℤ) (hΦ : ∀ F : A, (Φ.obj ((DerivedCategory.singleFunctor A 0).obj F)).IsLE b)
  (hR : ∀ G : B, (R.obj (((DerivedCategory.singleFunctor B 0).obj G)⟦-b⟧)).IsGE 0)

/-- The top cohomology `F ↦ H^b(Φ F)` of a functor `Φ` that sends objects of `A` into degrees `≤ b`. -/
noncomputable abbrev topHomology (Φ : DerivedCategory A ⥤ DerivedCategory B) (b : ℤ) : A ⥤ B :=
  DerivedCategory.singleFunctor A 0 ⋙ Φ ⋙ DerivedCategory.homologyFunctor B b

/-- The lowest cohomology `G ↦ H^{-b}(R G)`. -/
noncomputable abbrev bottomHomology (R : DerivedCategory B ⥤ DerivedCategory A) (b : ℤ) : B ⥤ A :=
  (DerivedCategory.singleFunctor B 0 ⋙ shiftFunctor (DerivedCategory B) (-b)) ⋙ R ⋙
    DerivedCategory.homologyFunctor A 0

/-- Maps from a complex in degrees `≤ n` to a complex in degrees `≥ n` are maps between the cohomology objects of
degree `n`. -/
noncomputable def homologyHomEquiv {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]
    (K L : DerivedCategory C) (n : ℤ) (hK : K.IsLE n) (hL : L.IsGE n) :
    (K ⟶ L) ≃ ((DerivedCategory.homologyFunctor C n).obj K ⟶ (DerivedCategory.homologyFunctor C n).obj L) :=
  Equiv.ofBijective _ (DerivedCategory.bijective_homologyFunctor_map_of_isLE_of_isGE K L n)

/-- The bijection `Hom(H^b(Φ F), G) = Hom(F, H^{-b}(R G))`. -/
noncomputable def topHomologyHomEquiv (F : A) (G : B) :
    ((topHomology Φ b).obj F ⟶ G) ≃ (F ⟶ (bottomHomology R b).obj G) :=
  ((((Stacks.TopTruncationExt.singleShiftHomologyIso (B := B) b).app G).symm.homToEquiv.trans
    (homologyHomEquiv _ _ b (hΦ F) (Stacks.TopTruncationExt.isGE_shift_single G b)).symm).trans
      (adj.homEquiv _ _)).trans
    ((homologyHomEquiv ((DerivedCategory.singleFunctor A 0).obj F) _ 0 inferInstance (hR G)).trans
      ((DerivedCategory.singleFunctorCompHomologyFunctorIso A 0).app F).homFromEquiv)

/-- The bijection `homologyHomEquiv` sends a map to its effect on cohomology. -/
theorem homologyHomEquiv_apply {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]
    {K L : DerivedCategory C} {n : ℤ} {hK : K.IsLE n} {hL : L.IsGE n} (f : K ⟶ L) :
    homologyHomEquiv K L n hK hL f = (DerivedCategory.homologyFunctor C n).map f := rfl

/-- The functor `F ↦ H^b(Φ F)` is left adjoint to `G ↦ H^{-b}(R G)`. -/
noncomputable def topHomologyAdjunction : topHomology Φ b ⊣ bottomHomology R b :=
  Adjunction.mkOfHomEquiv
    { homEquiv := topHomologyHomEquiv adj b hΦ hR
      homEquiv_naturality_left_symm := fun {F' F G} f g => by
        let σ := DerivedCategory.singleFunctorCompHomologyFunctorIso A 0
        let τ := Stacks.TopTruncationExt.singleShiftHomologyIso (B := B) b
        let e := fun F' : A => homologyHomEquiv ((DerivedCategory.singleFunctor A 0).obj F') _ 0 inferInstance (hR G)
        have h1 : (e F').symm (σ.hom.app F' ≫ f ≫ g) =
            (DerivedCategory.singleFunctor A 0).map f ≫ (e F).symm (σ.hom.app F ≫ g) := by
          rw [Equiv.symm_apply_eq]
          show _ = (DerivedCategory.homologyFunctor A 0).map _
          rw [Functor.map_comp]
          have h2 : (DerivedCategory.homologyFunctor A 0).map ((e F).symm (σ.hom.app F ≫ g)) = σ.hom.app F ≫ g :=
            (e F).apply_symm_apply _
          rw [h2]
          exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ g) (σ.hom.naturality f).symm).trans
            (Category.assoc _ _ _))
        show (DerivedCategory.homologyFunctor B b).map ((adj.homEquiv _ _).symm ((e F').symm (σ.hom.app F' ≫ f ≫ g))) ≫
            τ.hom.app G = (DerivedCategory.homologyFunctor B b).map (Φ.map ((DerivedCategory.singleFunctor A 0).map f)) ≫
              (DerivedCategory.homologyFunctor B b).map ((adj.homEquiv _ _).symm ((e F).symm (σ.hom.app F ≫ g))) ≫
                τ.hom.app G
        rw [h1, Adjunction.homEquiv_naturality_left_symm, Functor.map_comp, Category.assoc]
      homEquiv_naturality_right := fun {F G G'} f g => by
        let σ := DerivedCategory.singleFunctorCompHomologyFunctorIso A 0
        let τ := Stacks.TopTruncationExt.singleShiftHomologyIso (B := B) b
        let e := fun G : B => homologyHomEquiv _ _ b (hΦ F) (Stacks.TopTruncationExt.isGE_shift_single G b)
        let Yo := DerivedCategory.singleFunctor B 0 ⋙ shiftFunctor (DerivedCategory B) (-b)
        have h1 : (e G').symm ((f ≫ g) ≫ τ.inv.app G') = (e G).symm (f ≫ τ.inv.app G) ≫ Yo.map g := by
          rw [Equiv.symm_apply_eq]
          show _ = (DerivedCategory.homologyFunctor B b).map _
          rw [Functor.map_comp]
          have h2 : (DerivedCategory.homologyFunctor B b).map ((e G).symm (f ≫ τ.inv.app G)) = f ≫ τ.inv.app G :=
            (e G).apply_symm_apply _
          rw [h2]
          exact (Category.assoc _ _ _).trans ((congrArg (f ≫ ·) (τ.inv.naturality g)).trans
            (Category.assoc _ _ _).symm)
        show σ.inv.app F ≫ (DerivedCategory.homologyFunctor A 0).map (adj.homEquiv _ _
            ((e G').symm ((f ≫ g) ≫ τ.inv.app G'))) =
          (σ.inv.app F ≫ (DerivedCategory.homologyFunctor A 0).map (adj.homEquiv _ _
            ((e G).symm (f ≫ τ.inv.app G)))) ≫ (DerivedCategory.homologyFunctor A 0).map (R.map (Yo.map g))
        rw [h1, Adjunction.homEquiv_naturality_right, Functor.map_comp, Category.assoc] }

end Abstract

section Schemes

attribute [local instance] HasDerivedCategory.standard

variable (Λ : Type) [CommRing Λ] (m : ℕ) (hm : 0 < m) (hΛ : (m : Λ) = 0) {X S : Scheme.{u}} (f : X ⟶ S)
  [CompactSpace S] [QuasiSeparatedSpace S] [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f]
  (j : CompactificationOf (Over.mk f)) (d : ℕ) (hd : ∀ s : S, topologicalKrullDim (f.fiber s) ≤ d)

/-- The functor `R^{2d} f_!` on sheaves of `Λ`-modules. -/
noncomputable abbrev topLowerShriek : EtaleModules.{u, 0} Λ X ⥤ EtaleModules.{u, 0} Λ S :=
  topHomology (derivedLowerShriekUnbounded.{u, 0} f j Λ) ((2 * d : ℕ) : ℤ)

include hm hΛ hd in
/-- If the fibres of `f` have dimension at most `d`, the functor `R^{2d} f_!` has a right adjoint (it is
`G ↦ H^{-2d}(Rf^! G)`). So it commutes with all colimits. -/
theorem isLeftAdjoint_topLowerShriek : (topLowerShriek Λ f j d).IsLeftAdjoint := by
  let adj := @Adjunction.ofIsLeftAdjoint _ _ _ _ (derivedLowerShriekUnbounded.{u, 0} f j Λ)
    ((SGA.SGA4.ExposeXVIII.isLeftAdjoint_derivedLowerShriekUnbounded f Λ ⟨m, hm, hΛ⟩).2 j)
  refine (topHomologyAdjunction adj ((2 * d : ℕ) : ℤ) (fun F => ?_) (fun G => ?_)).isLeftAdjoint
  · have h := ExposeXVII.isLE_lowerShriek Λ m hm hΛ f j d hd ((DerivedCategory.singleFunctor _ 0).obj F) 0
      inferInstance
    rwa [zero_add] at h
  · have h := isGE_upperShriek Λ m hm hΛ f j d hd adj
      (((DerivedCategory.singleFunctor _ 0).obj G)⟦-((2 * d : ℕ) : ℤ)⟧) ((2 * d : ℕ) : ℤ)
      (Stacks.TopTruncationExt.isGE_shift_single G _)
    rwa [sub_self] at h

/-- The functor `R^{2d} f_!` is additive. -/
instance additive_topLowerShriek : (topLowerShriek Λ f j d).Additive := by
  let := derivedLowerShriekUnboundedCommShift.{u, 0} Λ j
  have := derivedLowerShriekUnbounded_isTriangulated.{u, 0} Λ j
  infer_instance

include hm hΛ hd in
/-- XVIII.2.2: let `f : X → S` be separated of finite type, with fibres of dimension at most `d`, and let
`u_i : Z_i → X` be étale maps that cover `X`, with `Z_{ij} = Z_i ×_X Z_j`. For every sheaf `F` of `Λ`-modules on `X`,
apply `R^{2d} f_!` to the maps `⊕_{i,j} u_{ij!} u_{ij}^* F → ⊕_i u_{i!} u_i^* F → F`, where the first map is the
difference of the two projections. The result is exact, and its last map is an epimorphism. The functor `R^{2d} f_!`
commutes with direct sums (and with all colimits).

SGA writes `R^{2d} (f u_i)_! u_i^* F` for `R^{2d} f_! (u_{i!} u_i^* F)`; that these are the same is not proved here. SGA
forgets to say that the family covers `X`. SGA: `F` any torsion sheaf; here `Λ` is a ring killed by a positive integer,
`S` is quasi-compact and quasi-separated, and the `u_i` need not be separated or of finite type. -/
theorem exact_topLowerShriek_of_etale_family {ι : Type u} (Z : ι → X.Etale) (F : EtaleModules.{u, 0} Λ X)
    (hZ : ⋃ i, Set.range (ExposeXVII.structureMap (Z i)).base = Set.univ) :
    ((ShortComplex.mk _ _ (ExposeXVII.familyDifference_comp_counit Λ F Z)).map (topLowerShriek Λ f j d)).Exact ∧
      Epi ((topLowerShriek Λ f j d).map (ExposeXVII.familyCounit Λ F Z)) ∧
      PreservesColimitsOfSize.{u, u} (topLowerShriek Λ f j d) := by
  have hT := isLeftAdjoint_topLowerShriek Λ m hm hΛ f j d hd
  have hT' : PreservesFiniteColimits (topLowerShriek Λ f j d) := inferInstance
  have h₀ : ∀ T : ShortComplex (EtaleModules.{u, 0} Λ X), T.Exact ∧ Epi T.g →
      (T.map (topLowerShriek Λ f j d)).Exact ∧ Epi ((topLowerShriek Λ f j d).map T.g) :=
    ((Functor.preservesFiniteColimits_tfae (topLowerShriek Λ f j d)).out 4 2).1 hT'
  have h := h₀ (ShortComplex.mk _ _ (ExposeXVII.familyDifference_comp_counit Λ F Z))
    (ExposeXVII.exact_familyDifference_familyCounit Λ F Z hZ)
  exact ⟨h.1, h.2, inferInstance⟩

end Schemes

end SGA.SGA4.ExposeXVIII
