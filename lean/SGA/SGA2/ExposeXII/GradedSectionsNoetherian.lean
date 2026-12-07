/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA2.ExposeXII.GradedSectionsCoherent
import StacksFrontier.AlgebraicGeometry.Perfect.PseudoCoherentComplex.Locality

/-!
# SGA 2, Exposé XII, 5.3 and 5.5 over any noetherian base

Let `f : X → S` be proper, `S` locally noetherian, `L` an invertible module on `X`, ample relative to `S`.

* `IsFiniteGradedImage`: the graded module `⨁ f_*(G(m))` (`m ≥ m₀`) over `⨁ f_*(L^m)` is of finite type. This is a condition on
  the affine open sets of `S`.
* `isCoherent_iff_isFiniteGradedImage` (5.3 in degree `0`): a quasi-coherent module `G` satisfies it if and only if it is
  coherent.
* `isZero_of_isZero_pushforward_twistPow`: `G = 0` if `f_*(G(m)) = 0` for `m` large.
* `vanishing_tfae_noetherian` (5.5): the three conditions of 5.5 are equivalent, for `S` noetherian.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace
open Stacks.GradedSections (sectionRing)
open Stacks.TwistedSections (twistModule)
open Stacks.Divisors (twistPow)

attribute [local instance] HasDerivedCategory.standard

namespace SGA.SGA2.ExposeXII

section Monoidal

attribute [local instance] Stacks.SheafOfModules.monoidalCategoryPresheafOfModules
  Stacks.SheafOfModules.symmetricCategoryPresheafOfModules
  Stacks.SheafInternalHom.isMonoidal_localIso
  Stacks.SheafInternalHom.isLocalization_sheafify Stacks.SheafInternalHom.monoidalCategory
  Stacks.SheafInternalHom.sheafifyMonoidal Stacks.SheafInternalHom.braidedCategory
  Stacks.SheafInternalHom.schemeMonoidalCategory
  Stacks.SectionRingGeometric.schemeBraidedCategory
  Stacks.SectionRingGeometric.schemePreadditive
  Stacks.SectionRingGeometric.schemeTensorRightAdditive

variable {X S : Scheme.{u}} (f : X ⟶ S) (L : X.Modules) [Stacks.Ample.IsInvertibleModule X L]

/-- The graded module `⨁ f_*(G(m))` (`m ≥ m₀`) is of finite type over `⨁ f_*(L^m)`: for every affine open `B ⊆ S`, the module
`⨁ Γ(f⁻¹B, G(m))` is of finite type over `⨁ Γ(f⁻¹B, L^m)`. -/
def IsFiniteGradedImage (G : X.Modules) (m₀ : ℤ) : Prop :=
  ∀ B : S.Opens, IsAffineOpen B →
    Module.Finite (sectionRing (pullbackInvertible (f ⁻¹ᵁ B).ι L))
      (twistModule (twistPow (pullbackInvertible (f ⁻¹ᵁ B).ι L) ((Scheme.Modules.restrictFunctor (f ⁻¹ᵁ B).ι).obj G) m₀)
        (pullbackInvertible (f ⁻¹ᵁ B).ι L))

variable (hL : Stacks.RelativeAmple.IsRelativelyAmple f L)

include hL in
/-- **XII.5.3** in degree `0`, over any locally noetherian base: let `f : X → S` be proper, `S` locally noetherian, `L`
invertible on `X` and ample relative to `S`, and `G` a quasi-coherent module on `X`. Then `G` is coherent if and only if the
graded module `⨁ f_*(G(m))` (`m ≥ m₀`) is of finite type.

In SGA the module is over a graded algebra `𝒮` with `X ⊆ Proj(𝒮)`; here it is over `⨁ f_*(L^m)`. -/
theorem isCoherent_iff_isFiniteGradedImage [IsProper f] [IsLocallyNoetherian S] (G : X.Modules) [G.IsQuasicoherent] (m₀ : ℤ) :
    SheafOfModules.IsCoherent G ↔ IsFiniteGradedImage f L G m₀ := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have key : ∀ B : S.Opens, IsAffineOpen B →
      (SheafOfModules.IsCoherent ((Scheme.Modules.restrictFunctor (f ⁻¹ᵁ B).ι).obj G) ↔
      Module.Finite (sectionRing (pullbackInvertible (f ⁻¹ᵁ B).ι L))
        (twistModule (twistPow (pullbackInvertible (f ⁻¹ᵁ B).ι L) ((Scheme.Modules.restrictFunctor (f ⁻¹ᵁ B).ι).obj G) m₀)
          (pullbackInvertible (f ⁻¹ᵁ B).ι L))) := by
    intro B hB
    have : IsAffine B.toScheme := hB
    have : IsNoetherianRing Γ(B.toScheme, ⊤) :=
      IsLocallyNoetherian.component_noetherian (X := B.toScheme) ⟨⊤, isAffineOpen_top B.toScheme⟩
    let g : (f ⁻¹ᵁ B).toScheme ⟶ Spec (.of Γ(B.toScheme, ⊤)) := f ∣_ B ≫ B.toScheme.isoSpec.hom
    exact isCoherent_iff_finite_twistModule g (pullbackInvertible (f ⁻¹ᵁ B).ι L) (hL.2 B hB) _ m₀
  refine ⟨fun hG B hB ↦ (key B hB).1 (Modules.isCoherent_restrict G (f ⁻¹ᵁ B)), fun h ↦ ?_⟩
  refine Stacks.AlgebraicGeometry.PerfectCohomology.isCoherent_of_cover_restrict G
    (fun B : S.affineOpens ↦ f ⁻¹ᵁ (B : S.Opens)) ?_ fun B ↦ (key B B.2).2 (h B B.2)
  rw [IsOpenCover, ← Scheme.Hom.preimage_iSup, iSup_affineOpens_eq_top S, Scheme.Hom.preimage_top]

include hL in
/-- A quasi-coherent module `G` is zero if `f_*(G(m)) = 0` for `m` large. -/
theorem isZero_of_isZero_pushforward_twistPow (G : X.Modules) [G.IsQuasicoherent] (m₀ : ℕ)
    (h : ∀ m : ℕ, m₀ ≤ m → IsZero ((Scheme.Modules.pushforward f).obj (twistPow L G (m : ℤ)))) : IsZero G := by
  refine Stacks.AlgebraicGeometry.TopDegreeBaseChange.isZero_of_isZero_restrict_cover
    (fun B : S.affineOpens ↦ f ⁻¹ᵁ (B : S.Opens))
    (by rw [← Scheme.Hom.preimage_iSup, iSup_affineOpens_eq_top S, Scheme.Hom.preimage_top]) G fun B ↦ ?_
  refine isZero_of_forall_hom_twistPow_eq_zero (pullbackInvertible (f ⁻¹ᵁ (B : S.Opens)).ι L) (hL.2 B B.2) _ m₀ fun m hm φ ↦ ?_
  refine hom_eq_zero_of_isZero_pushforward (f ∣_ (B : S.Opens)) _ ?_ φ
  have h0 : ∀ {P Q : Scheme.{u}} (k : P ⟶ Q) (N : P.Modules), Nonempty (((Scheme.Modules.pushforward k).rightDerivedPlus
      ((0 : ℕ) : ℤ)).obj N ≅ (Scheme.Modules.pushforward k).obj N) := fun k N ↦
    ⟨((Stacks.DerivedIndexing.rightDerivedIso (Scheme.Modules.pushforward k) 0).app N).symm ≪≫
      (Scheme.Modules.pushforward k).rightDerivedZeroIsoSelf.app N⟩
  refine ((Scheme.Modules.restrictFunctor (B : S.Opens).ι).map_isZero (h m hm)).of_iso ?_
  exact ((Scheme.Modules.pushforward (f ∣_ (B : S.Opens))).mapIso (restrictTwistPowIso (f ⁻¹ᵁ (B : S.Opens)) G L m)).symm ≪≫
    (h0 (f ∣_ (B : S.Opens)) _).some.symm ≪≫
      ProjectiveCoherentImage.higherDirectImageRestrictObjIso f (B : S.Opens) (twistPow L G m) 0 ≪≫
        (Scheme.Modules.restrictFunctor (B : S.Opens).ι).mapIso (h0 f _).some

include hL in
/-- **XII.5.5**: let `f : X → S` be proper, `S` noetherian, `L` invertible on `X` and ample relative to `S`, `Z ⊆ X` closed with
complement `U`, with inclusion `g : U → X`, `h = f ∘ g`, `F` a quasi-coherent module on `U`, and `m₀` an integer. The following
are equivalent:
(i) `⨁ h_*(F(m))` (`m ≥ m₀`) is of finite type, and `Rⁱh_*(F(m)) = 0` for `0 < i ≤ n` and `m` large;
(ii) `g_*F` is coherent, and `Rⁱg_*F = 0` for `0 < i ≤ n`;
(ii bis) `g_*F` is coherent, and has depth `> n + 1` at the points of `Z`.

In (i), `h_*(F(m))` is written as `f_*(g_*(F)(m))`. In SGA the graded modules are over a graded algebra `𝒮` with
`X ⊆ Proj(𝒮)`; here they are over `⨁ f_*(L^m)`. -/
theorem vanishing_tfae_noetherian [IsProper f] [IsNoetherian S] (Z : Closeds X) (F : (complementOpen Z).toScheme.Modules)
    [F.IsQuasicoherent] (n : ℕ) (m₀ : ℤ) :
    List.TFAE [
      IsFiniteGradedImage f L ((Scheme.Modules.pushforward (complementOpen Z).ι).obj F) m₀ ∧
        ∃ m₁ : ℕ, ∀ m : ℕ, m₁ ≤ m → ∀ i : ℕ, 0 < i → i ≤ n → IsZero
          (((Scheme.Modules.pushforward ((complementOpen Z).ι ≫ f)).rightDerived i).obj (openTwist L (complementOpen Z) F m)),
      SheafOfModules.IsCoherent ((Scheme.Modules.pushforward (complementOpen Z).ι).obj F) ∧
        ∀ i : ℕ, 0 < i → i ≤ n → IsZero (((Scheme.Modules.pushforward (complementOpen Z).ι).rightDerived i).obj F),
      SheafOfModules.IsCoherent ((Scheme.Modules.pushforward (complementOpen Z).ι).obj F) ∧
        ∀ x : X, x ∈ Z → ((n + 2 : ℕ) : ℕ∞) ≤
          ExposeIII.moduleStalkDepth ((Scheme.Modules.pushforward (complementOpen Z).ι).obj F) x] := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have hqc : ∀ i : ℕ, (((Scheme.Modules.pushforward (complementOpen Z).ι).rightDerived i).obj F).IsQuasicoherent := by
    intro i
    have : (((Scheme.Modules.pushforward (complementOpen Z).ι).rightDerivedPlus (i : ℤ)).obj F).IsQuasicoherent :=
      Stacks.AlgebraicGeometry.Tag01XJQcohInduction.higherDirectImage_isQuasicoherent (complementOpen Z).ι F _
    exact Scheme.Modules.isQuasicoherent_of_iso
      ((Stacks.DerivedIndexing.rightDerivedIso (Scheme.Modules.pushforward (complementOpen Z).ι) i).app F).symm
  have hq : ((Scheme.Modules.pushforward (complementOpen Z).ι).obj F).IsQuasicoherent :=
    have := hqc 0
    Scheme.Modules.isQuasicoherent_of_iso ((Scheme.Modules.pushforward (complementOpen Z).ι).rightDerivedZeroIsoSelf.app F)
  rw [← isCoherent_iff_isFiniteGradedImage f L hL _ m₀]
  -- coherence in degrees where the direct images vanish
  have hcoh : SheafOfModules.IsCoherent ((Scheme.Modules.pushforward (complementOpen Z).ι).obj F) →
      ∀ k : ℕ, (∀ i : ℕ, 0 < i → i ≤ k →
        IsZero (((Scheme.Modules.pushforward (complementOpen Z).ι).rightDerived i).obj F)) → ∀ i ≤ k,
      SheafOfModules.IsCoherent (((Scheme.Modules.pushforward (complementOpen Z).ι).rightDerived i).obj F) := by
    intro hF k hk i hi
    rcases Nat.eq_zero_or_pos i with rfl | h
    · exact Stacks.AlgebraicGeometry.CoherentDevissage.isCoherent_of_iso (R := X.ringCatSheaf)
        ((Scheme.Modules.pushforward (complementOpen Z).ι).rightDerivedZeroIsoSelf.app F)
    · exact Stacks.AlgebraicGeometry.CoherentDevissage.isCoherent_of_isZero (R := X.ringCatSheaf) (hk i h hi)
  tfae_have 2 ↔ 3 := and_congr_right fun h ↦ forall_isZero_rightDerived_iff_depth Z F h n
  tfae_have 2 → 1 := by
    rintro ⟨hF, h⟩
    obtain ⟨m₁, hm₁⟩ := exists_isIso_asymptoticMap f L hL (complementOpen Z) F n (hcoh hF n h)
    refine ⟨hF, m₁, fun m hm i h0 hi ↦ ?_⟩
    have := hm₁ m hm i (by omega)
    have h1 : IsZero ((Scheme.Modules.pushforward f).obj
        (twistPow L (((Scheme.Modules.pushforward (complementOpen Z).ι).rightDerived i).obj F) (m : ℤ))) :=
      (Scheme.Modules.pushforward f).map_isZero ((twistPowFunctor L (m : ℤ)).map_isZero (h i h0 hi))
    exact h1.of_iso (asIso (asymptoticMap f L (complementOpen Z) F (m : ℤ) i))
  tfae_have 1 → 2 := by
    rintro ⟨hF, m₁, hm₁⟩
    refine ⟨hF, fun i ↦ ?_⟩
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      intro h0 hi
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0.ne'
      obtain ⟨m₂, hm₂⟩ := exists_isIso_asymptoticMap f L hL (complementOpen Z) F k
        (hcoh hF k fun q hq hqk ↦ ih q (by omega) hq (by omega))
      have := hqc (k + 1)
      refine isZero_of_isZero_pushforward_twistPow f L hL _ (max m₁ m₂) fun m hm ↦ ?_
      have := hm₂ m (le_trans (le_max_right _ _) hm) (k + 1) le_rfl
      exact (hm₁ m (le_trans (le_max_left _ _) hm) (k + 1) h0 hi).of_iso
        (asIso (asymptoticMap f L (complementOpen Z) F (m : ℤ) (k + 1))).symm
  tfae_finish

end Monoidal

end SGA.SGA2.ExposeXII
