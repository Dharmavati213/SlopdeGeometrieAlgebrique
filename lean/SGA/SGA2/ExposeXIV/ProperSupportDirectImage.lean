/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA2.ExposeXIV.ProperSupportDepth
import SGA.Foundations.Triangulated.KilledObjectsUnique
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ProperBaseChange.OpenBaseChange
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ProperBaseChange.CompositeMorphismBaseChange
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ProperBaseChange.BaseChangeShortExact
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Duality.ProperCurveDualityPlusBridge
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedLowerShriek.FiniteComposition

/-!
# SGA 2, XIV.4.0 for `g` proper: `H^i_{Z!}(X/S, F) = H^i_Z(X, F)`

Let `g : X ⟶ S`, `T` the complement of an open set `V` of `S`, and `Z = g⁻¹(T)`.

* `nonempty_iso_directImage_supportedDerived`: `Rg_* RΓ_Z K ≅ RΓ_T Rg_* K`, for any `g` and any complex `K`
  of abelian étale sheaves on `X`. The proof: `Rg_*` of the triangle `RΓ_Z K ⟶ K ⟶ Rι_* ι^* K ⟶` has first
  vertex killed by restriction to `V` (base change along the open immersion `V ⟶ S`) and third vertex of the
  form `Rι_{V*}(M)`, so its first vertex is `RΓ_T Rg_* K` (`Functor.nonempty_iso_killedCoreflector_of_distTriang`).
* `properSupportedCohomologyEquivOfProper` (XIV.4.0, `g` proper): with `R_!g` computed through the trivial
  compactification, where it is `Rg_*` (Stacks' `derivedLowerShriekOfProperIso`),
  `H^i_{Z!}(X/S, G) ≅ H^i_Z(X, G)`.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry Stacks.EtaleCohomology Pretriangulated

attribute [local instance] HasDerivedCategory.standard

namespace SGA.SGA2.ExposeXIV

variable {X S : Scheme.{u}} (g : X ⟶ S) (V : S.Opens)

/-- **`Rg_* RΓ_Z = RΓ_T Rg_*`**: for any `g : X ⟶ S`, any open `V ⊆ S` with complement `T`, and any complex `K`
of abelian étale sheaves on `X`, `Rg_*(RΓ_Z K) ≅ RΓ_T(Rg_* K)`, where `Z = g⁻¹(T)`. -/
theorem nonempty_iso_directImage_supportedDerived (K : EtaleDerived X) :
    Nonempty ((etaleAbelianDerivedDirectImage.{u, 0} g).obj ((supportedDerived (g ⁻¹ᵁ V)).obj K) ≅
      (supportedDerived V).obj ((etaleAbelianDerivedDirectImage.{u, 0} g).obj K)) := by
  obtain ⟨a, δ, hT⟩ := supportedDerived_distTriang (g ⁻¹ᵁ V) K
  have hT' := (etaleAbelianDerivedDirectImage.{u, 0} g).map_distinguished _ hT
  have hsq : IsPullback (g ⁻¹ᵁ V).ι (g ∣_ V) g V.ι := (isPullback_morphismRestrict g V).flip
  have hA : (etaleAbelianDerivedInverseImage.{u, 0} V.ι).killedObjects
      ((etaleAbelianDerivedDirectImage.{u, 0} g).obj ((supportedDerived (g ⁻¹ᵁ V)).obj K)) := by
    have := isIso_etaleAbelianDerivedBaseChange_of_isOpenImmersion.{u, 0} g V.ι (g ⁻¹ᵁ V).ι (g ∣_ V) hsq
    have h₀ : IsZero ((etaleAbelianDerivedInverseImage.{u, 0} (g ⁻¹ᵁ V).ι).obj
        ((supportedDerived (g ⁻¹ᵁ V)).obj K)) := ((supportedCoreflector (g ⁻¹ᵁ V)).obj K).property
    exact ((etaleAbelianDerivedDirectImage.{u, 0} (g ∣_ V)).map_isZero h₀).of_iso
      (asIso ((etaleAbelianDerivedBaseChange.{u, 0} g V.ι (g ⁻¹ᵁ V).ι (g ∣_ V) hsq.w).app _))
  let e₃ : (etaleAbelianDerivedDirectImage.{u, 0} g).obj ((openDerived (g ⁻¹ᵁ V)).obj K) ≅
      (etaleAbelianDerivedDirectImage.{u, 0} V.ι).obj ((etaleAbelianDerivedDirectImage.{u, 0} (g ∣_ V)).obj
        ((etaleAbelianDerivedInverseImage.{u, 0} (g ⁻¹ᵁ V).ι).obj K)) :=
    ((etaleAbelianDerivedDirectImageCompIso'.{u, 0} (g ⁻¹ᵁ V).ι g _ rfl).app _).symm ≪≫
      (etaleAbelianDerivedDirectImageCompIso'.{u, 0} (g ∣_ V) V.ι _ (morphismRestrict_ι g V).symm).app _
  exact Functor.nonempty_iso_killedCoreflector_of_distTriang (etaleAbelianDerivedAdjunction.{u, 0} V.ι)
    (isIso_map_openUnit (U := V)) _ hT' hA _ e₃

variable (Λ : Type) [Ring Λ]

/-- **SGA 2 XIV.4.0, `g` proper**: `H^i_{Z!}(X/S, G) ≅ H^i_Z(X, G)`, where `Z = g⁻¹(T)` and `T` is the complement
of `V`. The left side is `properSupportedCohomology Λ (CompactificationOf.ofProper g) V G i`, written out (the
group `H^i(S, RΓ_T R_!g(G))`, with `R_!g` computed through the trivial compactification of `g`); the right side
is `H^i(X, RΓ_Z G)`.

How this differs from SGA: `G` is a bounded below complex of sheaves of `Λ`-modules, for any ring `Λ`, and both
sides are computed on the underlying complex of abelian sheaves; SGA takes abelian sheaves (`Λ = ℤ`). SGA does
not fix the compactification; here it is the trivial one, `X` itself. -/
def properSupportedCohomologyEquivOfProper [IsProper g] (G : DerivedCategory.Plus (EtaleModules.{u, 0} Λ X))
    (i : ℤ) :
    etaleDerivedCohomology.{u, 0} S i ((supportedDerived V).obj ((plusToEtaleDerived Λ S).obj
      ((derivedLowerShriek.{u, 0} g (CompactificationOf.ofProper g) Λ).obj G))) ≃+
      etaleDerivedCohomology.{u, 0} X i ((supportedDerived (g ⁻¹ᵁ V)).obj ((plusToEtaleDerived Λ X).obj G)) :=
  let e₁ : (plusToEtaleDerived Λ S).obj ((derivedLowerShriek.{u, 0} g (CompactificationOf.ofProper g) Λ).obj G) ≅
      (etaleAbelianDerivedDirectImage.{u, 0} g).obj ((plusToEtaleDerived Λ X).obj G) :=
    (plusToEtaleDerived Λ S).mapIso ((derivedLowerShriekOfProperIso Λ g).app G) ≪≫
      (etaleModuleForgetDerived.{u, 0} Λ S).mapIso ((etaleModuleDerivedDirectImagePlusIso Λ g).app G) ≪≫
      (etaleModuleDerivedDirectImageForgetIsoUnconditional.{u, 0} Λ g).app (DerivedCategory.Plus.ι.obj G)
  let β := (supportedDerived V).mapIso e₁ ≪≫
    (nonempty_iso_directImage_supportedDerived g V ((plusToEtaleDerived Λ X).obj G)).some.symm
  (AddEquiv.mk' ((Iso.refl _).homCongr β) (fun x y ↦ by
    simp only [Iso.homCongr_apply, Iso.refl_inv, Category.id_comp, Preadditive.add_comp])).trans
    (etaleDerivedCohomologyDirectImageEquiv.{u, 0} g i _)

end SGA.SGA2.ExposeXIV
