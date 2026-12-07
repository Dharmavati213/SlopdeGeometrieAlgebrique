/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA2.ExposeXII.GradedDirectImages
import SGA.SGA2.ExposeXII.GradedSectionsNoetherian

/-!
# SGA 2, Exposé XII, 5.2 and 5.3 over any locally noetherian base

Let `f : X → S` be proper, `S` locally noetherian, `L` invertible on `X` and ample relative to `S`, `g : U → X` an open immersion,
`h = f ∘ g`, and `F` a quasi-coherent module on `U`.

* `IsLocallyFiniteGradedDirectImage`: the graded module `⨁ Rⁱh_*(F(m))` (`m ≥ m₀`) is of finite type over `⨁ f_*(L^k)`
  (`k ≥ 0`). This is a condition on each affine open set of `S`.
* `forall_isCoherent_iff_isLocallyFiniteGradedDirectImage` (5.2).
* `isLocallyFiniteGradedDirectImage_of_isCoherent` (5.3 a)).
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace

attribute [local instance] HasDerivedCategory.standard

namespace SGA.SGA2.ExposeXII

variable {U X S : Scheme.{u}} (g : U ⟶ X) [IsOpenImmersion g] (f : X ⟶ S) (L : X.Modules)
  [Stacks.Ample.IsInvertibleModule X L] (F : U.Modules)

/-- XII.5.2 (ii) in degree `i`, over any base: the graded module `⨁ Rⁱh_*(F(m))` (`m ≥ m₀`) is of finite type over `⨁ f_*(L^k)`
(`k ≥ 0`). This says that it is of finite type over each affine open `B ⊆ S`; `B` is written as `Spec Γ(B)`, and over `B` the module
is the one that belongs to the parts of `U`, `X`, `L` and `F` above `B`. -/
def IsLocallyFiniteGradedDirectImage (i : ℕ) (m₀ : ℤ) : Prop :=
  ∀ (B : S.Opens) (hB : IsAffineOpen B), haveI : IsAffine B.toScheme := hB
    IsFiniteGradedDirectImage (g ∣_ (f ⁻¹ᵁ B)) (f ∣_ B ≫ B.toScheme.isoSpec.hom) (pullbackInvertible (f ⁻¹ᵁ B).ι L)
      ((Scheme.Modules.restrictFunctor (g ⁻¹ᵁ (f ⁻¹ᵁ B)).ι).obj F) i m₀

variable (hL : Stacks.RelativeAmple.IsRelativelyAmple f L) [IsProper f] [IsLocallyNoetherian S]

include hL in
/-- **XII.5.2** over any locally noetherian base: let `f : X → S` be proper, `S` locally noetherian, `L` invertible on `X` and
ample relative to `S`, `g : U → X` an open immersion, `h = f ∘ g`, `F` a quasi-coherent module on `U`, and `n`, `m₀` integers. The
following are equivalent:
(i) `Rⁱg_*F` is coherent for `i ≤ n`;
(ii) the graded module `⨁ Rⁱh_*(F(m))` (`m ≥ m₀`) is of finite type for `i ≤ n`.

In SGA the modules are over a graded algebra `𝒮` with `X ⊆ Proj(𝒮)`. Here `f` is proper (as in the proof), and the modules are over
`⨁ f_*(L^k)`, `k ≥ 0`. -/
theorem forall_isCoherent_iff_isLocallyFiniteGradedDirectImage [F.IsQuasicoherent] (n : ℕ) (m₀ : ℤ) :
    (∀ i ≤ n, SheafOfModules.IsCoherent (((Scheme.Modules.pushforward g).rightDerived i).obj F)) ↔
      ∀ i ≤ n, IsLocallyFiniteGradedDirectImage g f L F i m₀ := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  -- the part of `Rⁱg_*F` above `B`
  let e : ∀ (B : S.Opens) (i : ℕ), ((Scheme.Modules.pushforward (g ∣_ (f ⁻¹ᵁ B))).rightDerived i).obj
      ((Scheme.Modules.restrictFunctor (g ⁻¹ᵁ (f ⁻¹ᵁ B)).ι).obj F) ≅
      (Scheme.Modules.restrictFunctor (f ⁻¹ᵁ B).ι).obj (((Scheme.Modules.pushforward g).rightDerived i).obj F) := fun B i ↦
    (Stacks.DerivedIndexing.rightDerivedIso (Scheme.Modules.pushforward (g ∣_ (f ⁻¹ᵁ B))) i).app _ ≪≫
      ProjectiveCoherentImage.higherDirectImageRestrictObjIso g (f ⁻¹ᵁ B) F i ≪≫
        (Scheme.Modules.restrictFunctor (f ⁻¹ᵁ B).ι).mapIso
          ((Stacks.DerivedIndexing.rightDerivedIso (Scheme.Modules.pushforward g) i).app F).symm
  have key : ∀ (B : S.Opens) (hB : IsAffineOpen B), haveI : IsAffine B.toScheme := hB
      ((∀ i ≤ n, SheafOfModules.IsCoherent ((Scheme.Modules.restrictFunctor (f ⁻¹ᵁ B).ι).obj
        (((Scheme.Modules.pushforward g).rightDerived i).obj F))) ↔
      ∀ i ≤ n, IsFiniteGradedDirectImage (g ∣_ (f ⁻¹ᵁ B)) (f ∣_ B ≫ B.toScheme.isoSpec.hom)
        (pullbackInvertible (f ⁻¹ᵁ B).ι L) ((Scheme.Modules.restrictFunctor (g ⁻¹ᵁ (f ⁻¹ᵁ B)).ι).obj F) i m₀) := by
    intro B hB
    have : IsAffine B.toScheme := hB
    have : IsNoetherianRing Γ(B.toScheme, ⊤) :=
      IsLocallyNoetherian.component_noetherian (X := B.toScheme) ⟨⊤, isAffineOpen_top B.toScheme⟩
    let fB : (f ⁻¹ᵁ B).toScheme ⟶ Spec (.of Γ(B.toScheme, ⊤)) := f ∣_ B ≫ B.toScheme.isoSpec.hom
    have hq : ((Scheme.Modules.restrictFunctor (g ⁻¹ᵁ (f ⁻¹ᵁ B)).ι).obj F).IsQuasicoherent := inferInstance
    refine Iff.trans ?_ (forall_isCoherent_iff_isFiniteGradedDirectImage (g ∣_ (f ⁻¹ᵁ B)) fB
      (pullbackInvertible (f ⁻¹ᵁ B).ι L) (hL.2 B hB) _ n m₀)
    refine forall₂_congr fun i _ ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · exact Stacks.AlgebraicGeometry.CoherentDevissage.isCoherent_of_iso (R := (f ⁻¹ᵁ B).toScheme.ringCatSheaf) (e B i)
    · exact Stacks.AlgebraicGeometry.CoherentDevissage.isCoherent_of_iso (R := (f ⁻¹ᵁ B).toScheme.ringCatSheaf) (e B i).symm
  constructor
  · intro h i hi B hB
    exact (key B hB).1 (fun j hj ↦ have := h j hj; Modules.isCoherent_restrict _ (f ⁻¹ᵁ B)) i hi
  · intro h i hi
    refine Stacks.AlgebraicGeometry.PerfectCohomology.isCoherent_of_cover_restrict _
      (fun B : S.affineOpens ↦ f ⁻¹ᵁ (B : S.Opens)) ?_ fun B ↦ (key B B.2).2 (fun j hj ↦ h j hj B B.2) i hi
    rw [IsOpenCover, ← Scheme.Hom.preimage_iSup, iSup_affineOpens_eq_top S, Scheme.Hom.preimage_top]

include hL in
/-- **XII.5.3** a) over any locally noetherian base: let `f : X → S` be proper, `S` locally noetherian, `L` invertible on `X` and
ample relative to `S`, and `G` coherent on `X`. Then the graded module `⨁ Rⁱf_*(G(m))` (`m ≥ m₀`) is of finite type, for all `i`
and `m₀`.

In SGA the modules are over a graded algebra `𝒮` with `X ⊆ Proj(𝒮)`; here they are over `⨁ f_*(L^k)`, `k ≥ 0`. -/
theorem isLocallyFiniteGradedDirectImage_of_isCoherent (G : X.Modules) (hG : SheafOfModules.IsCoherent G) (i : ℕ) (m₀ : ℤ) :
    IsLocallyFiniteGradedDirectImage (𝟙 X) f L G i m₀ := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have hq : G.IsQuasicoherent := _root_.isQuasicoherent_of_isCoherent G
  refine (forall_isCoherent_iff_isLocallyFiniteGradedDirectImage (𝟙 X) f L G hL i m₀).1 (fun j _ ↦ ?_) i le_rfl
  have := AlgebraicGeometry.ProperCoherenceWitness.higherDirectImageIsCoherent X X (𝟙 X) inferInstance inferInstance G hG j
  exact Stacks.AlgebraicGeometry.CoherentDevissage.isCoherent_of_iso (R := X.ringCatSheaf)
    ((Stacks.DerivedIndexing.rightDerivedIso (Scheme.Modules.pushforward (𝟙 X)) j).app G)

end SGA.SGA2.ExposeXII
