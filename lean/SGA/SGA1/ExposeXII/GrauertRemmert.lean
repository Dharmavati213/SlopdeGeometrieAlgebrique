/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXII.NormalCoveringsFullyFaithful

/-!
# SGA 1, XII.5.4: the theorem of Grauert and Remmert

Let `X` be a normal analytic space over `ℂ`, `Y` a closed analytic subset with dense complement `U`, and `U'` a normal finite covering
of `U`. A `NormalExtension` of `U'` is a normal finite covering of `X` with an isomorphism from its part over `U` to `U'`.

* `NormalExtension.existsUnique_iso`: two extensions are isomorphic over `X`, by exactly one isomorphism that is compatible with the
  isomorphisms over `U`. This is the uniqueness in XII.5.4.
* `GrauertRemmertStatement`: if `U'` is étale over `U` off a nowhere dense closed analytic subset of `X`, then an extension exists. This
  is the existence in XII.5.4. It is only stated. SGA's proof uses resolution of singularities of analytic spaces.
-/

noncomputable section

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry Topology Filter AnalyticGeometry LocallyRingedSpace

namespace SGA.SGA1.ExposeXII

/-- XII.5.4: a normal finite covering of `X` that extends a space `r : U' ⟶ X` over the complement of `Y`. -/
structure NormalExtension {X U' : LocallyRingedSpace.{0}} (s : X ⟶ specField ℂ) (r : U' ⟶ X) {Y : Set X} (hY : IsClosed Y) where
  /-- The covering. -/
  X' : LocallyRingedSpace.{0}
  /-- Its structure morphism. -/
  p : X' ⟶ X
  t2 : T2Space X'.toPresheafedSpace
  isAnalytic : IsAnalyticSpaceOver ℂ X' (p ≫ s)
  isNormal : IsNormalSpace X'
  isFiniteCovering : IsFiniteCovering p
  /-- The part over the complement of `Y` is `U'`. -/
  e : X'.restrict (partOver p hY).isOpenEmbedding ≅ U'
  e_comp : e.hom ≫ r = partOverι p hY ≫ p

namespace NormalExtension

variable {X U' : LocallyRingedSpace.{0}} {s : X ⟶ specField ℂ} {r : U' ⟶ X} {Y : Set X}

/-- The morphism over `X` between two extensions, and its uniqueness. -/
theorem existsUnique_hom (hX : IsAnalyticSpaceOver ℂ X s) (hY : IsAnalyticSubset Y) (hdense : Dense Yᶜ)
    (E E' : NormalExtension s r hY.isClosed) :
    ∃! u : E.X' ⟶ E'.X', u ≫ E'.p = E.p ∧
      partOverι E.p hY.isClosed ≫ u = E.e.hom ≫ E'.e.inv ≫ partOverι E'.p hY.isClosed := by
  have := E'.t2
  have hv : (E.e.hom ≫ E'.e.inv ≫ partOverι E'.p hY.isClosed) ≫ E'.p = partOverι E.p hY.isClosed ≫ E.p := by
    rw [Category.assoc, Category.assoc, ← E'.e_comp, Iso.inv_hom_id_assoc, E.e_comp]
  have hbij := bijective_restrict_of_isFiniteCovering hX E.isAnalytic E'.isAnalytic E.isFiniteCovering
    E'.isFiniteCovering E.isNormal hY hdense
  obtain ⟨⟨u, hu⟩, hu'⟩ := hbij.2 ⟨_, hv⟩
  refine ⟨u, ⟨hu, congrArg Subtype.val hu'⟩, ?_⟩
  rintro w ⟨hw, hw'⟩
  have e := hbij.1 (a₁ := ⟨w, hw⟩) (a₂ := ⟨u, hu⟩) ((Subtype.ext hw').trans hu'.symm)
  exact congrArg Subtype.val e

/-- XII.5.4 (uniqueness): two extensions of `U'` are isomorphic over `X`, by exactly one isomorphism that is compatible with the
isomorphisms over `U`. SGA assumes that `X` is normal; this is not used. -/
theorem existsUnique_iso (hX : IsAnalyticSpaceOver ℂ X s) (hY : IsAnalyticSubset Y) (hdense : Dense Yᶜ)
    (E E' : NormalExtension s r hY.isClosed) :
    ∃! φ : E.X' ≅ E'.X', φ.hom ≫ E'.p = E.p ∧
      partOverι E.p hY.isClosed ≫ φ.hom = E.e.hom ≫ E'.e.inv ≫ partOverι E'.p hY.isClosed := by
  obtain ⟨u, ⟨hu, hu'⟩, huu⟩ := existsUnique_hom hX hY hdense E E'
  obtain ⟨w, ⟨hw, hw'⟩, -⟩ := existsUnique_hom hX hY hdense E' E
  have hid (F : NormalExtension s r hY.isClosed) (v : F.X' ⟶ F.X') (hv : v ≫ F.p = F.p)
      (hv' : partOverι F.p hY.isClosed ≫ v = partOverι F.p hY.isClosed) : v = 𝟙 _ := by
    refine (existsUnique_hom hX hY hdense F F).unique ⟨hv, ?_⟩ ⟨Category.id_comp _, ?_⟩
    · rw [hv', Iso.hom_inv_id_assoc]
    · rw [Category.comp_id, Iso.hom_inv_id_assoc]
  have huw : u ≫ w = 𝟙 _ := by
    refine hid E _ (by rw [Category.assoc, hw, hu]) ?_
    rw [← Category.assoc, hu', Category.assoc, Category.assoc, hw', Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc]
  have hwu : w ≫ u = 𝟙 _ := by
    refine hid E' _ (by rw [Category.assoc, hu, hw]) ?_
    rw [← Category.assoc, hw', Category.assoc, Category.assoc, hu', Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc]
  refine ⟨⟨u, w, huw, hwu⟩, ⟨hu, hu'⟩, ?_⟩
  rintro φ ⟨hφ, hφ'⟩
  exact Iso.ext (huu φ.hom ⟨hφ, hφ'⟩)

end NormalExtension

/-- XII.5.4 (existence; proved in `GrauertRemmertProof`): the theorem of Grauert and Remmert. Let `X` be a normal analytic space over `ℂ`, `Y` a closed
analytic subset with dense complement `U`, and `U'` a normal finite covering of `U`. If `U'` is étale over `U` off a nowhere dense closed
analytic subset `S` of `X`, then `U'` extends to a normal finite covering of `X`.

Analytic spaces are Hausdorff, as in SGA. "Étale" means local isomorphism (as in XII.1). "Finite covering" is `IsFiniteCovering`. -/
def GrauertRemmertStatement : Prop :=
  ∀ (X : LocallyRingedSpace.{0}) (s : X ⟶ specField ℂ), IsAnalyticSpaceOver ℂ X s → T2Space X.toPresheafedSpace →
    IsNormalSpace X → ∀ (Y : Set X) (hY : IsAnalyticSubset Y), Dense Yᶜ →
      ∀ (U' : LocallyRingedSpace.{0}) (r : U' ⟶ X.restrict (partOver (𝟙 X) hY.isClosed).isOpenEmbedding),
        T2Space U'.toPresheafedSpace → IsAnalyticSpaceOver ℂ U' ((r ≫ partOverι (𝟙 X) hY.isClosed) ≫ s) →
          IsNormalSpace U' → IsFiniteCovering r → ∀ S : Set X, IsAnalyticSubset S → interior S = ∅ →
            (∀ u : U', (r ≫ partOverι (𝟙 X) hY.isClosed).base u ∉ S → ∃ (W : Opens U') (_ : u ∈ W),
              LocallyRingedSpace.IsOpenImmersion (U'.ofRestrict W.isOpenEmbedding ≫ r)) →
                Nonempty (NormalExtension s (r ≫ partOverι (𝟙 X) hY.isClosed) hY.isClosed)

end SGA.SGA1.ExposeXII
