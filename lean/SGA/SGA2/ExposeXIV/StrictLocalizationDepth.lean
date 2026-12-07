/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA2.ExposeXIV.DepthSmoothBaseChange
import SGA.SGA2.ExposeXIV.DepthStrata
import SGA.SGA2.ExposeXIV.EtaleDepthConverse
import SGA.SGA2.ExposeXIV.EtaleDepthLowestDegree
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.HenselianRings.StrictHenselizationDirectedSystem
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.HenselianRings.StrictHenselizationStalkSections

/-!
# SGA 2, XIV.1.1 3° (iii): étale depth of complexes and strict localizations

Let `U` be a retrocompact open subset of `X`, with complement `Y`. Let `K` be a complex of abelian étale sheaves on `X`,
with degrees bounded below, whose cohomology sheaves are torsion, of orders which are invertible on `X`.

* `HasEtaleDepthComplex.strictLocalization`: if `K` has étale `Y`-depth `≥ n`, so has its inverse image on every strict
  localization of `X`.
* `hasEtaleDepthComplex_iff_strictLocalization` (XIV.1.1 3°, (i) ⇔ (iii)): `K` has étale `Y`-depth `≥ n` if and only if,
  for every geometric point of `Y`, with strict localization `X̄`, the restriction `H^p(X̄, K) → H^p(Ū, K)` is bijective
  for `p < n - 1` and injective for `p = n - 1`.

SGA does not suppose that the cohomology sheaves are torsion.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry Stacks.EtaleCohomology Pretriangulated Triangulated

attribute [local instance] HasDerivedCategory.standard

namespace SGA.SGA2.ExposeXIV

variable {X : Scheme.{u}} {U : X.Opens} {K : EtaleDerived X}

/-- Direct images from a retrocompact open subset commute with strict localization. -/
theorem commutesWithOpenDirectImage_of_strictHenselization (B : BigEtaleSite.{u}) (hX : B.Contains X)
    (ξ : GeometricPoint X) [QuasiCompact U.ι] {a : ℤ} (hK : K.IsGE a) (ht : HasInvertibleTorsion X K) :
    CommutesWithOpenDirectImage U K (strictHenselizationToBase B X hX ξ) := by
  obtain ⟨α, _, _, ⟨a₀⟩, G, _⟩ := exists_directed_nbhd B X hX ξ
  let N := nbhdSystem B X hX ξ G a₀
  let E : (nbhdIndex a₀)ᵒᵖ ⥤ Scheme.{u} := N ⋙ Scheme.Etale.forget X ⋙ Over.forget X
  let c : Cone E := nbhdCone B X hX ξ G a₀
  let pE : E ⟶ (Functor.const (nbhdIndex a₀)ᵒᵖ).obj X :=
    { app := fun i ↦ (N.obj i).hom
      naturality := fun i i' b ↦ by
        show (N.map b).left ≫ (N.obj i').hom = (N.obj i).hom ≫ 𝟙 X
        simpa using (N.map b).w }
  have hsm : ∀ i, Smooth (pE.app i) := fun i ↦ by
    have : Etale (pE.app i) := (N.obj i).prop
    infer_instance
  have haff : ∀ ⦃i i' : (nbhdIndex a₀)ᵒᵖ⦄ (b : i ⟶ i'), IsAffineHom (E.map b) := fun i i' b ↦ by
    have h₁ : IsAffine (E.obj i) := inferInstanceAs (IsAffine (N.obj i).left)
    have h₂ : IsAffine (E.obj i') := inferInstanceAs (IsAffine (N.obj i').left)
    exact isAffineHom_of_isAffine _
  have hcE : ∀ i, c.π.app i ≫ pE.app i = strictHenselizationToBase B X hX ξ :=
    nbhdCone_π_comp_hom B X hX ξ G a₀
  have hc : IsLimit c := nbhdConeIsLimit B X hX ξ G a₀
  have hq : QuasiSeparated U.ι := quasiSeparated_of_isOpenImmersion U.ι
  have htU : HasInvertibleTorsion X ((etaleAbelianDerivedInverseImage.{u, 0} U.ι).obj K) :=
    HasInvertibleTorsion.inverseImage (𝟙 X) U.ι ht
  have sq := isPullback_morphismRestrict (strictHenselizationToBase B X hX ξ) U
  exact isIso_unboundedBaseChange U.ι (strictHenselizationToBase B X hX ξ) _ _ sq.w _
    (isGE_derivedInverseImage U.ι K a hK) fun F hF ↦ hF.elim fun e ↦
      smoothLimitBaseChange_holds (nbhdIndex a₀) X E pE hsm haff c hc (strictHenselizationToBase B X hX ξ) hcE
        U.toScheme _ U.ι _ _ sq.flip F (htU.homology_plus e)

/-- If `K` has étale `Y`-depth `≥ n`, so has its inverse image on every strict localization. -/
theorem HasEtaleDepthComplex.strictLocalization (B : BigEtaleSite.{u}) (hX : B.Contains X) (ξ : GeometricPoint X)
    [QuasiCompact U.ι] {a : ℤ} (hK : K.IsGE a) (ht : HasInvertibleTorsion X K) {n : ℤ}
    (h : HasEtaleDepthComplex U K n) :
    HasEtaleDepthComplex (strictHenselizationToBase B X hX ξ ⁻¹ᵁ U)
      ((etaleAbelianDerivedInverseImage.{u, 0} (strictHenselizationToBase B X hX ξ)).obj K) n :=
  (commutesWithOpenDirectImage_of_strictHenselization B hX ξ hK ht).hasEtaleDepthComplex h

/-- The stalk of a sheaf is zero if its inverse image on the strict localization has no sections. -/
theorem isZero_stalk_of_subsingleton_sections (B : BigEtaleSite.{u}) (hX : B.Contains X) (ξ : GeometricPoint X)
    (G : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1})
    (h : Subsingleton (((smallEtalePullbackAb (strictHenselizationToBase B X hX ξ)).obj G).obj.obj
      (op (Scheme.Etale.mk (𝟙 (strictHenselization B X hX ξ)))))) :
    IsZero ((Scheme.etaleStalkAb ξ).obj G) := by
  let f := strictHenselizationToBase B X hX ξ
  let s := geometricPointToStrictHenselization B X hX ξ
  let G' := (smallEtalePullbackAb f).obj G
  have h₁ : IsZero (G'.obj.obj (op (Scheme.Etale.mk (𝟙 (strictHenselization B X hX ξ))))) :=
    AddCommGrpCat.isZero_of_subsingleton _
  have h₂ : IsZero ((Sheaf.Γ (Scheme.smallEtaleTopology (strictHenselization B X hX ξ)) AddCommGrpCat.{u + 1}).obj G') :=
    h₁.of_iso ((Sheaf.ΓNatIsoSheafSections _ _ (isTerminalEtaleMkId _)).app G')
  have h₃ := isIso_strictHenselizationSectionsToStalkAb B X hX ξ
  have h₄ : IsZero ((smallEtaleStalkAb s).obj G') :=
    h₂.of_iso (asIso ((strictHenselizationSectionsToStalkAb B X hX ξ).app G')).symm
  have h₅ : IsZero ((smallEtaleStalkAb (s ≫ f)).obj G) := h₄.of_iso ((smallEtaleStalkPullbackAbIso f s).symm.app G)
  have hs : s ≫ f = ξ.hom := geometricPointToStrictHenselization_comp B X hX ξ
  rw [hs] at h₅
  exact h₅

/-- The inverse image on a strict localization of the triangle `K → Rι_* ι^* K → C →`. -/
theorem exists_distTriang_of_commutes {W : Scheme.{u}} {f : W ⟶ X} (hc : CommutesWithOpenDirectImage U K f)
    {C : EtaleDerived X} {v : (openDerived U).obj K ⟶ C} {w : C ⟶ K⟦(1 : ℤ)⟧}
    (hT : Triangle.mk (openUnit U K) v w ∈ distTriang (EtaleDerived X)) :
    ∃ (v' : (openDerived (f ⁻¹ᵁ U)).obj ((etaleAbelianDerivedInverseImage.{u, 0} f).obj K) ⟶
        (etaleAbelianDerivedInverseImage.{u, 0} f).obj C)
      (w' : (etaleAbelianDerivedInverseImage.{u, 0} f).obj C ⟶
        ((etaleAbelianDerivedInverseImage.{u, 0} f).obj K)⟦(1 : ℤ)⟧),
      Triangle.mk (openUnit (f ⁻¹ᵁ U) ((etaleAbelianDerivedInverseImage.{u, 0} f).obj K)) v' w' ∈
        distTriang (EtaleDerived W) := by
  obtain ⟨e, he⟩ := exists_iso_openUnit_of_isIso hc
  exact ⟨_, _, distTriang_of_iso ((etaleAbelianDerivedInverseImage.{u, 0} f).map_distinguished _ hT) (Iso.refl _) e
    (by rw [Iso.refl_hom, Category.id_comp]; exact he)⟩

/-- The stalk of the lowest cohomology sheaf of the cone at a point of `U`. -/
theorem isZero_stalk_cone_of_mem {C : EtaleDerived X} {v : (openDerived U).obj K ⟶ C} {w : C ⟶ K⟦(1 : ℤ)⟧}
    (hT : Triangle.mk (openUnit U K) v w ∈ distTriang (EtaleDerived X)) (m : ℤ) (ξ : GeometricPoint X)
    (hξ : geomPoint ξ ∈ U) :
    IsZero ((Scheme.etaleStalkAb ξ).obj ((DerivedCategory.homologyFunctor _ m).obj C)) := by
  let G := (DerivedCategory.homologyFunctor _ m).obj C
  obtain ⟨s', hs'⟩ := exists_lift_opens_of_closedPoint_mem U ξ.hom hξ
  have hU := isZero_inverseImage_cone hT
  have h₂ : IsZero ((etaleAbelianInverseImage.{u, 0} U.ι).obj G) :=
    ((DerivedCategory.homologyFunctor _ m).map_isZero hU).of_iso
      ((Functor.mapDerivedCategoryHomologyFunctorIso (etaleAbelianInverseImage.{u, 0} U.ι) m).symm.app C)
  have h₃ : IsZero ((smallEtalePullbackAb U.ι).obj G) :=
    h₂.of_iso ((Scheme.etalePullbackAbIsoSmallEtalePullbackAb U.ι).symm.app G)
  have h₄ : IsZero ((smallEtaleStalkAb (s' ≫ U.ι)).obj G) :=
    ((smallEtaleStalkAb s').map_isZero h₃).of_iso ((smallEtaleStalkPullbackAbIso U.ι s').symm.app G)
  rw [hs'] at h₄
  exact h₄

/-- A complex `C` in degrees `≥ m`: if its inverse image on the strict localization has no maps from `ℤ[-m]`, the stalk of
its lowest cohomology sheaf is zero. -/
theorem isZero_stalk_of_subsingleton_hom (B : BigEtaleSite.{u}) (hX : B.Contains X) (ξ : GeometricPoint X)
    {C : EtaleDerived X} {m : ℤ} (hC : C.IsGE m)
    (h : Subsingleton (etaleConstantIntegers.{u, 0} (strictHenselization B X hX ξ) m ⟶
      (etaleAbelianDerivedInverseImage.{u, 0} (strictHenselizationToBase B X hX ξ)).obj C)) :
    IsZero ((Scheme.etaleStalkAb ξ).obj ((DerivedCategory.homologyFunctor _ m).obj C)) := by
  let f := strictHenselizationToBase B X hX ξ
  let G := (DerivedCategory.homologyFunctor _ m).obj C
  let D := (etaleAbelianDerivedInverseImage.{u, 0} f).obj C
  have hD : D.IsGE m := isGE_derivedInverseImage f C m hC
  have hsec : Subsingleton (((DerivedCategory.homologyFunctor _ m).obj D).obj.obj
      (op (Scheme.Etale.mk (𝟙 (strictHenselization B X hX ξ))))) :=
    (homEquivSectionsOfIsGE D m).symm.injective.subsingleton
  refine isZero_stalk_of_subsingleton_sections B hX ξ G ?_
  let i : (DerivedCategory.homologyFunctor _ m).obj D ≅ (smallEtalePullbackAb f).obj G :=
    (Functor.mapDerivedCategoryHomologyFunctorIso (etaleAbelianInverseImage.{u, 0} f) m).app C ≪≫
      (smallEtalePullbackAbIsoInverseImage f).symm.app G
  have i' := ((sheafToPresheaf _ _).mapIso i).app (op (Scheme.Etale.mk (𝟙 (strictHenselization B X hX ξ))))
  have h₁ := AddCommGrpCat.isZero_of_subsingleton (((DerivedCategory.homologyFunctor _ m).obj D).obj.obj
    (op (Scheme.Etale.mk (𝟙 (strictHenselization B X hX ξ)))))
  exact AddCommGrpCat.isZero_iff_subsingleton.1 (h₁.of_iso i'.symm)

/-- A complex that starts in degree `b` is in degrees `≥ c` if its lowest cohomology sheaves vanish up to degree `c`. -/
theorem isGE_of_forall_lowest {A : Type*} [Category* A] [Abelian A] [HasDerivedCategory A] {C : DerivedCategory A}
    {b c : ℤ} (hb : C.IsGE b)
    (h : ∀ m : ℤ, m < c → C.IsGE m → IsZero ((DerivedCategory.homologyFunctor A m).obj C)) : C.IsGE c := by
  have key (k : ℕ) : b + k ≤ c → C.IsGE (b + k) := by
    induction k with
    | zero => exact fun _ ↦ by simpa using hb
    | succ k ih =>
      intro hk
      have hk' : b + (k : ℤ) < c := by push_cast at hk; lia
      have hC := ih hk'.le
      have hz := h _ hk' hC
      rw [DerivedCategory.isGE_iff] at hC ⊢
      intro i hi
      rcases lt_or_eq_of_le (show i ≤ b + k by push_cast at hi; lia) with h1 | rfl
      · exact hC i h1
      · exact hz
  rcases le_total b c with hbc | hbc
  · have h1 := key (c - b).toNat (by lia)
    rwa [show b + ((c - b).toNat : ℤ) = c by lia] at h1
  · exact DerivedCategory.TStructure.t.isGE_of_ge C c b hbc

/-- **XIV.1.1 3°, (iii) ⇒ (i)**. -/
theorem hasEtaleDepthComplex_of_strictLocalization (B : BigEtaleSite.{u}) (hX : B.Contains X) [QuasiCompact U.ι]
    {a : ℤ} (hK : K.IsGE a) (ht : HasInvertibleTorsion X K) {n : ℤ}
    (h : ∀ ξ : GeometricPoint X, geomPoint ξ ∉ U → ∀ p : ℤ,
      (p < n - 1 → Function.Bijective (etaleDerivedCohomologyRestriction.{u, 0}
        (strictHenselizationToBase B X hX ξ ⁻¹ᵁ U).ι p
        ((etaleAbelianDerivedInverseImage.{u, 0} (strictHenselizationToBase B X hX ξ)).obj K))) ∧
      (p = n - 1 → Function.Injective (etaleDerivedCohomologyRestriction.{u, 0}
        (strictHenselizationToBase B X hX ξ ⁻¹ᵁ U).ι p
        ((etaleAbelianDerivedInverseImage.{u, 0} (strictHenselizationToBase B X hX ξ)).obj K)))) :
    HasEtaleDepthComplex U K n := by
  obtain ⟨C, v, w, hT⟩ := distinguished_cocone_triangle (openUnit U K)
  refine isCoconnected_of_distTriang hT (isGE_of_forall_lowest (hasEtaleDepthComplex_of_isGE hK v w hT) ?_)
  intro m hmn hC
  refine isZero_of_forall_isZero_smallEtaleStalkAb _ fun ξ ↦ ?_
  by_cases hξ : geomPoint ξ ∈ U
  · exact isZero_stalk_cone_of_mem hT m ξ hξ
  · obtain ⟨v', w', hT'⟩ := exists_distTriang_of_commutes
      (commutesWithOpenDirectImage_of_strictHenselization B hX ξ hK ht) hT
    have hinj : Function.Injective (etaleDerivedCohomologyRestriction.{u, 0}
        (strictHenselizationToBase B X hX ξ ⁻¹ᵁ U).ι (m + 1)
        ((etaleAbelianDerivedInverseImage.{u, 0} (strictHenselizationToBase B X hX ξ)).obj K)) := by
      rcases lt_or_eq_of_le (Int.add_one_le_of_lt hmn) with h1 | h1
      · exact ((h ξ hξ (m + 1)).1 h1).1
      · exact (h ξ hξ (m + 1)).2 h1
    exact isZero_stalk_of_subsingleton_hom B hX ξ hC
      ⟨fun x y ↦ (eq_zero_of_restriction hT' m ((h ξ hξ m).1 hmn).2 hinj x).trans
        (eq_zero_of_restriction hT' m ((h ξ hξ m).1 hmn).2 hinj y).symm⟩

/-- **XIV.1.1 3°, (i) ⇔ (iii)**: let `U` be a retrocompact open subset of `X` with complement `Y`, and `K` a complex with
degrees bounded below, whose cohomology sheaves are torsion, of orders which are invertible on `X`. Then `K` has étale
`Y`-depth `≥ n` if and only if, for every geometric point of `Y`, with strict localization `X̄`, the restriction
`H^p(X̄, K) → H^p(Ū, K)` is bijective for `p < n - 1` and injective for `p = n - 1`.

Compared with SGA: the hypothesis on torsion is added. -/
theorem hasEtaleDepthComplex_iff_strictLocalization (B : BigEtaleSite.{u}) (hX : B.Contains X) [QuasiCompact U.ι]
    {a : ℤ} (hK : K.IsGE a) (ht : HasInvertibleTorsion X K) {n : ℤ} :
    HasEtaleDepthComplex U K n ↔ ∀ ξ : GeometricPoint X, geomPoint ξ ∉ U → ∀ p : ℤ,
      (p < n - 1 → Function.Bijective (etaleDerivedCohomologyRestriction.{u, 0}
        (strictHenselizationToBase B X hX ξ ⁻¹ᵁ U).ι p
        ((etaleAbelianDerivedInverseImage.{u, 0} (strictHenselizationToBase B X hX ξ)).obj K))) ∧
      (p = n - 1 → Function.Injective (etaleDerivedCohomologyRestriction.{u, 0}
        (strictHenselizationToBase B X hX ξ ⁻¹ᵁ U).ι p
        ((etaleAbelianDerivedInverseImage.{u, 0} (strictHenselizationToBase B X hX ξ)).obj K))) :=
  ⟨fun h ξ _ p ↦ ⟨((h.strictLocalization B hX ξ hK ht).restriction_top p).1,
    fun hp ↦ ((h.strictLocalization B hX ξ hK ht).restriction_top p).2 hp.le⟩,
    hasEtaleDepthComplex_of_strictLocalization B hX hK ht⟩

end SGA.SGA2.ExposeXIV
