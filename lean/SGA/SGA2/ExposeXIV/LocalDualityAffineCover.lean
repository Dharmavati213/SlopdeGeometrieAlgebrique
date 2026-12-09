/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA2.ExposeXIV.AffineCoverLefschetz
import SGA.SGA2.ExposeXIV.LocalDualityStatement
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ConstructibleComplexes.EtaleModulesCtfPullback
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedLowerShriek.ThickeningInvariance
import StacksFrontier.Algebra.Homology.DerivedCategory.MapDerivedCategoryPlusNatIso

/-!
# SGA 2 XIV.4.3 over a complete strictly local base

* `subsingleton_etaleDerivedCohomology_of_pointDelta_le_of_etale_cover`: XIV.3.7 (ii) ⇒ (i) on a scheme `X₁` étale
  over `X` that is a union of `c + 1` affine opens: `Hⁱ(X₁, K|_{X₁}) = 0` for `i > n + c`.
* `hasEtaleDepthComplex_derivedLowerShriek_of_affine_cover`: XIV.4.3 over a complete strictly local base, with
  `T = {t}`, from `AffineLefschetzStatement` (XIV.3.1) and `EtaleLocalDualityStatement` (SGA 5 duality).
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry Stacks.EtaleCohomology IsLocalRing

attribute [local instance] HasDerivedCategory.standard
  etaleModuleInverseImage_preservesFiniteLimits etaleModuleInverseImage_preservesFiniteColimits

namespace SGA.SGA2.ExposeXIV

/-- The support of an inverse image `g^* F` lies over the support of `F`. -/
theorem smallEtaleSupport_pullbackAb_subset_preimage {X₁ X : Scheme.{u}} (g : X₁ ⟶ X)
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}) :
    smallEtaleSupport ((smallEtalePullbackAb g).obj F) ⊆ g ⁻¹' smallEtaleSupport F := by
  rw [smallEtaleSupport_subset_iff]
  intro s hs
  exact ((smallEtaleSupport_subset_iff F _).1 le_rfl ⟨s.residueField, s.hom ≫ g⟩ hs).of_iso
    ((smallEtaleStalkPullbackAbIso g s.hom).app F)

/-- A scheme separated over an affine scheme has affine diagonal. -/
theorem isAffineHom_diagonal_terminal_of_isSeparated {U : Scheme.{u}} {R : CommRingCat.{u}} (f : U ⟶ Spec R)
    [IsSeparated f] : IsAffineHom (pullback.diagonal (terminal.from U)) := by
  have : IsSeparated (terminal.from U) := by
    rw [show terminal.from U = f ≫ terminal.from (Spec R) from terminal.hom_ext _ _]
    infer_instance
  infer_instance

/-- **XIV.3.7, (ii) ⇒ (i), on a scheme étale over `X` that is a union of `c + 1` affine opens**, from XIV.3.1
(`AffineLefschetzStatement`) and Mayer–Vietoris. Let `S = Spec A` be strictly local, excellent, of characteristic zero,
`f : X ⟶ S` locally of finite type, and `K` a complex on `X` with degrees bounded below whose cohomology sheaves are
torsion, such that `j ≤ n` and `δ(x) ≤ n - j` wherever a geometric stalk of `ℋ^j(K)` at `x` is not zero. Let
`g : X₁ ⟶ X` be étale, with `X₁` a union of `c + 1` affine opens and with affine diagonal. Then
`Hⁱ(X₁, K|_{X₁}) = 0` for `i > n + c`. -/
theorem subsingleton_etaleDerivedCohomology_of_pointDelta_le_of_etale_cover (hL : AffineLefschetzStatement.{u})
    (A : CommRingCat.{u}) [StrictlyHenselianLocalRing A] [Algebra ℚ A] (hA : IsExcellent A) {X : Scheme.{u}}
    (f : X ⟶ Spec A) [LocallyOfFiniteType f] (K : EtaleDerived X) (a : ℤ) [K.IsGE a]
    (hK : ∀ j : ℤ, Stacks.Torsion.torsionSheafProperty X.smallEtaleTopology
      ((DerivedCategory.homologyFunctor _ j).obj K))
    (n : ℤ) (hn : ∀ j : ℤ, ∀ x ∈ smallEtaleSupport ((DerivedCategory.homologyFunctor _ j).obj K),
      j ≤ n ∧ pointDelta f x ≤ (n - j).toNat)
    {X₁ : Scheme.{u}} [IsAffineHom (pullback.diagonal (terminal.from X₁))] (g : X₁ ⟶ X) [Etale g]
    (c : ℕ) (V : Fin (c + 1) → X₁.Opens) (hV : ∀ k, IsAffineOpen (V k)) (hcov : ⨆ k, V k = ⊤)
    (i : ℤ) (hi : n + c < i) :
    Subsingleton (etaleDerivedCohomology.{u, 0} X₁ i ((etaleAbelianDerivedInverseImage.{u, 0} g).obj K)) := by
  have : ((etaleAbelianDerivedInverseImage.{u, 0} g).obj K).IsGE a := isGE_derivedInverseImage g K a inferInstance
  refine subsingleton_etaleDerivedCohomology_of_isGE (n + c) a _ (fun q i hi ↦ ?_) i hi
  -- `ℋ^q(g^* K) = g^* ℋ^q(K)`
  let e : (DerivedCategory.homologyFunctor _ q).obj ((etaleAbelianDerivedInverseImage.{u, 0} g).obj K) ≅
      (smallEtalePullbackAb g).obj ((DerivedCategory.homologyFunctor _ q).obj K) :=
    (Functor.mapDerivedCategoryHomologyFunctorIso (etaleAbelianInverseImage.{u, 0} g) q).app K ≪≫
      (Scheme.etalePullbackAbIsoSmallEtalePullbackAb g).app _
  refine (Iso.homCongr (Iso.refl _) ((DerivedCategory.singleFunctor _ q).mapIso e)).subsingleton_congr.2 ?_
  by_cases hq : q ≤ n
  · refine subsingleton_etaleDerivedCohomology_single _ q i fun p hp ↦ ?_
    refine subsingleton_sheafH_of_affine_cover _ (n - q).toNat (fun W hW r hr ↦ ?_) c V hV hcov p (by lia)
    refine subsingleton_H_smallEtaleOpensRestrict_of_pointDelta_le hL A hA (g ≫ f) _
      (torsionSheafProperty_smallEtalePullbackAb g _ (hK q)) (n - q).toNat (fun x hx ↦ ?_) W hW r hr
    rw [pointDelta_comp_of_etale]
    exact (hn q _ (smallEtaleSupport_pullbackAb_subset_preimage g _ hx)).2
  · -- the support of `ℋ^q(K)` is empty, so `ℋ^q(K) = 0`
    have hempty : smallEtaleSupport ((DerivedCategory.homologyFunctor _ q).obj K) = ∅ :=
      Set.eq_empty_of_forall_notMem fun x hx ↦ hq (hn q x hx).1
    have h := smallEtaleSupport_pullbackAb_subset_preimage g ((DerivedCategory.homologyFunctor _ q).obj K)
    rw [hempty, Set.preimage_empty] at h
    exact subsingleton_single_of_isZero (isZero_of_smallEtaleSupport_eq_empty _ (Set.subset_empty_iff.1 h)) q i

/-- A compactification of `f` is also one of `𝟙 ≫ f`, with the same open immersion and the same proper map. -/
def compactificationIdComp {U S : Scheme.{u}} {f : U ⟶ S} (c : CompactificationOf (Over.mk f)) :
    CompactificationOf (Over.mk (𝟙 U ≫ f)) :=
  ⟨StructuredArrow.mk (Y := Over.mk c.toBase) (Over.homMk (U := Over.mk (𝟙 U ≫ f)) c.immersion
      (by rw [Category.id_comp]; exact Over.w c.obj.hom)),
    c.property⟩

/-- `R_!(𝟙 ≫ f)(𝟙^* F) ≅ R_!f(F)`, through the same compactification. -/
def derivedLowerShriekIdCompIso (Λ : Type) [Ring Λ] {U S : Scheme.{u}} {f : U ⟶ S}
    (c : CompactificationOf (Over.mk f)) (F : DerivedCategory.Plus (EtaleModules.{u, 0} Λ U)) :
    (derivedLowerShriek.{u, 0} (𝟙 U ≫ f) (compactificationIdComp c) Λ).obj
        ((etaleModuleInverseImage.{u, 0} Λ (𝟙 U)).mapDerivedCategoryPlus.obj F) ≅
      (derivedLowerShriek.{u, 0} f c Λ).obj F :=
  (derivedLowerShriek.{u, 0} f c Λ).mapIso
    ((Stacks.DerivedFunctor.mapDerivedCategoryPlusNatIso (etaleModuleInverseImageIdIso.{u, 0} Λ U)).app F ≪≫
      Functor.mapDerivedCategoryPlusIdIso.app F)

/-- **SGA 2 XIV.4.3, over a complete strictly local base**, from the affine Lefschetz theorem XIV.3.1
(`AffineLefschetzStatement`, from SGA 4 XIX, which uses resolution of singularities) and SGA 5 duality
(`EtaleLocalDualityStatement`). Let `S = Spec A` be complete, strictly local, excellent, of characteristic zero, with
closed point `t`; let `f : U ⟶ S` be separated of finite type, `m` a power of a prime, and `F` a bounded complex of
sheaves of `ℤ/mℤ`-modules on `U` with constructible cohomology. Suppose `prof_u(F) ≥ n - δ_t(u)` at every point `u`
of `U`. Let `e : U₁ ⟶ U` be étale, where `U₁` is a union of `c + 1` affine opens and has affine diagonal, and let
`f₁ = e ∘ f`. Then `prof_t(R_!f₁(F|_{U₁})) ≥ n - c`.

How this differs from SGA: SGA takes any excellent `S` of characteristic zero and any closed `T`; here `S` is complete
and strictly local and `T = {t}` (SGA's proof reduces to this case by 4.2.1, which is not formalized). SGA takes
`U₁ = U` (that is `e = 𝟙 U`; `U` has affine diagonal by `isAffineHom_diagonal_terminal_of_isSeparated`); here any `U₁`
étale over `U` is allowed, as in clause (b) of `EtaleLocalDualityStatement`, so `R_!f(F)` appears as
`R_!(𝟙 ≫ f)(𝟙^* F)`. `F` is also bounded above (SGA reduces to this case by truncation). `R_!f₁` is computed through
any compactification of `f₁` (Stacks' `derivedLowerShriek`). -/
theorem hasEtaleDepthComplex_derivedLowerShriek_of_etale_affine_cover (hL : AffineLefschetzStatement.{u})
    (hD : EtaleLocalDualityStatement.{u}) (A : CommRingCat.{u}) [IsNoetherianRing A]
    [StrictlyHenselianLocalRing A] [Algebra ℚ A] (hAc : IsAdicComplete (maximalIdeal A) A)
    (hA : IsExcellent A)
    {U : Scheme.{u}} (f : U ⟶ Spec A) [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f]
    (m : ℕ) (hm : IsPrimePow m) (F : DerivedCategory.Plus (EtaleModules.{u, 0} (ZMod m) U))
    (hF : IsBoundedConstructible m F) (B : BigEtaleSite.{u}) (hU : B.Contains U) (n : ℤ)
    (hii : ∀ (x : U) (d : ℕ), pointDelta f x = d →
      HasEtaleDepthComplexAtPoint B hU ((plusToEtaleDerived (ZMod m) U).obj F) x (n - d))
    {U₁ : Scheme.{u}} [IsAffineHom (pullback.diagonal (terminal.from U₁))] (e : U₁ ⟶ U) [Etale e]
    (c : ℕ) (V : Fin (c + 1) → U₁.Opens) (hV : ∀ k, IsAffineOpen (V k)) (hcov : ⨆ k, V k = ⊤)
    (cpt : CompactificationOf (Over.mk (e ≫ f))) :
    HasEtaleDepthComplex (puncturedSpec A) ((plusToEtaleDerived (ZMod m) (Spec A)).obj
      ((derivedLowerShriek.{u, 0} (e ≫ f) cpt (ZMod m)).obj
        ((etaleModuleInverseImage.{u, 0} (ZMod m) e).mapDerivedCategoryPlus.obj F))) (n - c) := by
  obtain ⟨DF, a, hDFa, hDFt, hloc, hglob⟩ := hD A hAc U f m hm F hF
  have := hDFa
  -- `(**)`: the stalks of `ℋ^q(D F)` over `x` vanish for `q > -n - δ(x)` (as in the proof of 4.2)
  have hn : ∀ j : ℤ, ∀ x ∈ smallEtaleSupport ((DerivedCategory.homologyFunctor _ j).obj DF),
      j ≤ -n ∧ pointDelta f x ≤ (-n - j).toNat := by
    intro j x hx
    obtain ⟨d, hd⟩ := exists_pointDelta_eq_natCast f x
    have hj : ¬ (-n - d < j) := fun hlt ↦ ((hloc B hU x d hd n).1 (hii x d hd)) j hlt hx
    refine ⟨by lia, ?_⟩
    rw [hd]
    exact_mod_cast (show d ≤ (-n - j).toNat by lia)
  -- `Hⁱ(U₁, D F) = 0` for `i > -n + c`, by Mayer–Vietoris on the `c + 1` affine opens
  refine (hglob U₁ e cpt (n - c)).2 fun i hi ↦ ?_
  exact subsingleton_etaleDerivedCohomology_of_pointDelta_le_of_etale_cover hL A hA f DF a hDFt (-n) hn e c V hV
    hcov i (by lia)

/-- **SGA 2 XIV.4.3, over a complete strictly local base**, in SGA's form (`U₁ = U`), from the affine Lefschetz
theorem XIV.3.1 (`AffineLefschetzStatement`, from SGA 4 XIX, which uses resolution of singularities) and SGA 5
duality (`EtaleLocalDualityStatement`). Let `S = Spec A` be complete, strictly local, excellent, of characteristic
zero, with closed point `t`; let `f : U ⟶ S` be separated of finite type, with `U` a union of `c + 1` affine opens;
let `m` be a power of a prime, and `F` a bounded complex of sheaves of `ℤ/mℤ`-modules on `U` with constructible
cohomology. Suppose `prof_u(F) ≥ n - δ_t(u)` at every point `u` of `U`. Then `prof_t(R_!f(F)) ≥ n - c`.

How this differs from SGA: SGA takes any excellent `S` of characteristic zero and any closed `T`; here `S` is complete
and strictly local and `T = {t}` (SGA's proof reduces to this case by 4.2.1, which is not formalized). `F` is also
bounded above (SGA reduces to this case by truncation). `R_!f` is computed through any compactification of `f`
(Stacks' `derivedLowerShriek`). Depth of `R_!f(F)` is that of the underlying complex of abelian sheaves. -/
theorem hasEtaleDepthComplex_derivedLowerShriek_of_affine_cover (hL : AffineLefschetzStatement.{u})
    (hD : EtaleLocalDualityStatement.{u}) (A : CommRingCat.{u}) [IsNoetherianRing A]
    [StrictlyHenselianLocalRing A] [Algebra ℚ A] (hAc : IsAdicComplete (maximalIdeal A) A)
    (hA : IsExcellent A)
    {U : Scheme.{u}} (f : U ⟶ Spec A) [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f]
    (m : ℕ) (hm : IsPrimePow m) (F : DerivedCategory.Plus (EtaleModules.{u, 0} (ZMod m) U))
    (hF : IsBoundedConstructible m F) (B : BigEtaleSite.{u}) (hU : B.Contains U) (n : ℤ)
    (hii : ∀ (x : U) (d : ℕ), pointDelta f x = d →
      HasEtaleDepthComplexAtPoint B hU ((plusToEtaleDerived (ZMod m) U).obj F) x (n - d))
    (c : ℕ) (V : Fin (c + 1) → U.Opens) (hV : ∀ k, IsAffineOpen (V k)) (hcov : ⨆ k, V k = ⊤)
    (cpt : CompactificationOf (Over.mk f)) :
    HasEtaleDepthComplex (puncturedSpec A) ((plusToEtaleDerived (ZMod m) (Spec A)).obj
      ((derivedLowerShriek.{u, 0} f cpt (ZMod m)).obj F)) (n - c) := by
  have := isAffineHom_diagonal_terminal_of_isSeparated f
  exact (hasEtaleDepthComplex_derivedLowerShriek_of_etale_affine_cover hL hD A hAc hA f m hm F hF B hU n hii
    (𝟙 U) c V hV hcov (compactificationIdComp cpt)).of_iso
    ((plusToEtaleDerived (ZMod m) (Spec A)).mapIso (derivedLowerShriekIdCompIso (ZMod m) cpt F))

end SGA.SGA2.ExposeXIV
