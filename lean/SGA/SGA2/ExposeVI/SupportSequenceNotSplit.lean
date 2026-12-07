/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA2.ExposeV.SupportObjectPullback
import SGA.SGA2.ExposeVI.SheafExtRestriction

/-!
# SGA 2, VI.1.7: the sequence does not split locally

In VI.1.7, SGA says that the exact sequence `0 → 𝒪_{X,Z''} → 𝒪_{X,Z} → 𝒪_{X,Z'} → 0` splits locally. This is false. Take an integral scheme
`X = Z` and a closed subset `Z'` that is not empty and not `X`. Then every map `𝒪_{X,Z'} → 𝒪_X` is zero
(`eq_zero_of_ne_top`), because `𝒪_X` has no sections with support in `Z'`. But `𝒪_{X,Z'}` is not zero
(`not_isZero_moduleClosedSupport`). So no map `𝒪_X → 𝒪_{X,Z'}` has a section (`not_exists_section`).

The same holds on every open subset that meets `Z'`, because it is integral too. The theorem VI.1.8 that SGA deduces is true.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite TopologicalSpace AlgebraicGeometry

set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA2.ExposeVI

variable {X : Scheme.{u}}

/-- `𝒪_{X,Z}` is not zero, if `Z` is not empty. -/
theorem not_isZero_moduleClosedSupport (Z : Closeds X) (x : X) (hx : x ∈ Z) :
    ¬ IsZero (moduleClosedSupport X.ringCatSheaf Z) := by
  intro h
  let W : Scheme.{u} := Spec (X.residueField x)
  let f : W ⟶ X := X.fromSpecResidueField x
  let O : W.Modules := SheafOfModules.unit W.ringCatSheaf
  let e₁ := moduleClosedSupportHomEquiv W.ringCatSheaf (Z.preimage f.continuous) O
  let e := (ExposeV.supportObjectPushforwardHomEquiv f.base f.toRingCatSheafHom Z O).trans e₁
  -- the global section `1` has its support in the inverse image of `Z`, which is everything
  have htop : Z.preimage f.continuous = ⊤ := by
    refine SetLike.coe_injective (Set.eq_univ_of_forall fun w => ?_)
    change f w ∈ Z
    have : f w = x := by
      have hw : f w ∈ Set.range (X.fromSpecResidueField x) := ⟨w, rfl⟩
      rw [Scheme.range_fromSpecResidueField] at hw
      exact hw
    rwa [this]
  let F := (SheafOfModules.toSheaf W.ringCatSheaf).obj O
  let one : F.obj.obj (op ⊤) := (1 : W.presheaf.obj (op ⊤))
  have hmem : one ∈ ExposeI.gammaZ F (Z.preimage f.continuous) := by
    rw [htop, ExposeI.gammaZ, ExposeI.gammaZSections_top F ⊤]
    trivial
  let a : ExposeI.gammaZ F (Z.preimage f.continuous) := ⟨one, hmem⟩
  have h0 : e.symm a = 0 := h.eq_of_src _ _
  have h1 : a = 0 := by
    rw [← e.apply_symm_apply a, h0, map_zero]
  have h2 : (1 : W.presheaf.obj (op ⊤)) = 0 := congrArg Subtype.val h1
  let w : W := IsLocalRing.closedPoint (X.residueField x)
  have h3 := congrArg (W.presheaf.germ ⊤ w trivial).hom h2
  rw [map_one, map_zero] at h3
  exact one_ne_zero h3

variable [IsIntegral X]

/-- On an integral scheme, every map `𝒪_{X,Z} → 𝒪_X` is zero, if `Z` is not `X`. -/
theorem eq_zero_of_ne_top (Z : Closeds X) (x : X) (hx : x ∉ Z)
    (s : moduleClosedSupport X.ringCatSheaf Z ⟶ SheafOfModules.unit X.ringCatSheaf) : s = 0 := by
  let e := moduleClosedSupportHomEquiv X.ringCatSheaf Z (SheafOfModules.unit X.ringCatSheaf)
  have hker : ∀ a : X.presheaf.obj (op ⊤),
      X.presheaf.map (homOfLE (inf_le_left : (⊤ : X.Opens) ⊓ Z.compl ≤ ⊤)).op a = 0 → a = 0 := by
    intro a ha
    have : Nonempty ((⊤ : X.Opens) ⊓ Z.compl : X.Opens) := ⟨⟨x, trivial, hx⟩⟩
    have hinj := map_injective_of_isIntegral (X := X)
      (homOfLE (inf_le_left : (⊤ : X.Opens) ⊓ Z.compl ≤ ⊤))
    exact hinj (ha.trans (map_zero _).symm)
  apply e.injective
  rw [map_zero]
  apply Subtype.ext
  exact hker _ (e s).property

/-- VI.1.7: the sequence does not split. On an integral scheme, let `Z'` be a closed subset that is not empty and not `X`. Then no map
`𝒪_X → 𝒪_{X,Z'}` has a section. -/
theorem not_exists_section (Z : Closeds X) (x : X) (hx : x ∈ Z) (y : X) (hy : y ∉ Z)
    (p : SheafOfModules.unit X.ringCatSheaf ⟶ moduleClosedSupport X.ringCatSheaf Z) :
    ¬ ∃ s : moduleClosedSupport X.ringCatSheaf Z ⟶ SheafOfModules.unit X.ringCatSheaf,
      s ≫ p = 𝟙 _ := by
  rintro ⟨s, hs⟩
  refine not_isZero_moduleClosedSupport Z x hx ((IsZero.iff_id_eq_zero _).mpr ?_)
  rw [← hs, eq_zero_of_ne_top Z y hy s, zero_comp]

end SGA.SGA2.ExposeVI
