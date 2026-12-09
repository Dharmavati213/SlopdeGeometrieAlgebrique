/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA4.ExposeXVI.AbhyankarCoverDense

/-!
# SGA 4 XVI 3.5: `X'` is smooth over `S`, and the extension is unique

Notation of XVI 3.5 (see `SGA.SGA4.ExposeXVI.AbhyankarCoverDense`): `p : X ⟶ S` is smooth, `t = 0` defines a smooth divisor `Y`
relative to `S`, `U = X - Y`, `X' = X[z]/(zⁿ - t)` and `U' = U ×_X X'`.

* `smooth_rootCoverMap_comp`: if `n` is invertible on `X`, then `X'` is smooth over `S`. Near `Y` this is SGA 1 XIII 5.4
  (`exists_smooth_globalKummer`); over `U` the map `X' ⟶ X` is étale (`etale_kummerCover`).
* `full_faithful_fEtPullback_rootCoverOpen`: XVI 3.5, uniqueness. Restriction from the étale coverings of `X'` to those of `U'`
  is fully faithful. As in SGA, this is XVI 3.2.1 for `X'`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace SGA.SGA4.ExposeXVI

open SGA.SGA1 SGA.SGA1.ExposeV
open SGA.SGA1.ExposeXIII hiding FEt

variable {X S : Scheme.{u}} {p : X ⟶ S} {t : Γ(X, ⊤)} {n : ℕ}

/-- Over `U`, the map `X' ⟶ X` is étale, if `n` is invertible on `X`. -/
theorem etale_rootCoverMap_restrict (hn : IsUnit (n : Γ(X, ⊤))) : Etale (rootCoverMap t n ∣_ X.basicOpen t) := by
  have hi : Set.range (X.basicOpen t).ι = ((⨅ _ : Unit, X.basicOpen t : X.Opens) : Set X) := by
    rw [Scheme.Opens.range_ι, iInf_const]
  have he : Etale (pullback.snd (rootCoverMap t n) (X.basicOpen t).ι) :=
    etale_kummerCover (f := fun _ : Unit ↦ t) Set.univ hi hn
  have h₁ : rootCoverMap t n ∣_ X.basicOpen t =
      (pullbackRestrictIsoRestrict (rootCoverMap t n) (X.basicOpen t)).inv ≫ pullback.snd (rootCoverMap t n) (X.basicOpen t).ι := by
    rw [Iso.eq_inv_comp, pullbackRestrictIsoRestrict_hom_morphismRestrict]
  rw [h₁]
  infer_instance

/-- XVI 3.5: `X' = X[z]/(zⁿ - t)` is smooth over `S`, if `p` is smooth, `t = 0` defines a smooth divisor relative to `S`, and `n` is
invertible on `X`. (SGA asks only that `n` be prime to the residue characteristics of `Y`; then `X'` is smooth over `S` near `Y`.) -/
theorem smooth_rootCoverMap_comp [Smooth p] (hf : IsStrictNormalCrossings p fun _ : Unit ↦ t) (hn : IsUnit (n : Γ(X, ⊤))) :
    Smooth (rootCoverMap t n ≫ p) := by
  have key : ∀ x' : rootCover t n, ∃ W : (rootCover t n).Opens, x' ∈ W ∧ Smooth (W.ι ≫ rootCoverMap t n ≫ p) := by
    intro x'
    by_cases hx : rootCoverMap t n x' ∈ ⋃ _ : Unit, X.zeroLocus {t}
    · obtain ⟨V, hxV, hV⟩ := exists_smooth_globalKummer hf hx (fun _ ↦ n)
      have hI : {i : Unit | rootCoverMap t n x' ∈ X.zeroLocus {t}} = Set.univ :=
        Set.eq_univ_of_forall fun _ ↦ by simpa using hx
      have h₁ : ∀ I : Set Unit, I = Set.univ →
          Smooth ((globalKummerMap (fun _ : Unit ↦ t) I (fun _ ↦ n) ⁻¹ᵁ V).ι ≫ globalKummerMap (fun _ : Unit ↦ t) I (fun _ ↦ n) ≫ p) →
          Smooth ((rootCoverMap t n ⁻¹ᵁ V).ι ≫ rootCoverMap t n ≫ p) := by
        rintro I rfl h
        exact h
      exact ⟨rootCoverMap t n ⁻¹ᵁ V, hxV, h₁ _ hI hV⟩
    · refine ⟨rootCoverOpen t n, ?_, ?_⟩
      · change rootCoverMap t n x' ∈ X.basicOpen t
        by_contra h
        exact hx (Set.mem_iUnion.2 ⟨(), (X.mem_zeroLocus_iff _ _).2 fun g hg ↦ by rw [Set.mem_singleton_iff.1 hg]; exact h⟩)
      · have h₂ : Etale (rootCoverMap t n ∣_ X.basicOpen t) := etale_rootCoverMap_restrict hn
        have h₃ : Smooth (rootCoverMap t n ∣_ X.basicOpen t) := SmoothOfRelativeDimension.smooth 0 _
        have h₄ : Smooth ((X.basicOpen t).ι ≫ p) := IsZariskiLocalAtSource.comp ‹Smooth p› _
        rw [← morphismRestrict_ι_assoc]
        exact MorphismProperty.comp_mem @Smooth _ _ h₃ h₄
  choose W hW hs using key
  exact IsZariskiLocalAtSource.of_iSup_eq_top W (eq_top_iff.2 fun x _ ↦ TopologicalSpace.Opens.mem_iSup.2 ⟨x, hW x⟩) hs

set_option synthInstance.maxHeartbeats 400000 in
/-- **XVI 3.5, uniqueness.** Let `p : X ⟶ S` be smooth, and `t` a function on `X` such that `t = 0` defines a smooth divisor
relative to `S`. Let `X' = X[z]/(zⁿ - t)` and `U' ⊆ X'` the open set where `t` does not vanish. Then restriction from the étale
coverings of `X'` to those of `U'` is fully faithful. So an étale covering of `U'` extends to `X'` in at most one way, up to unique
isomorphism.

Difference from SGA: `n > 0` is invertible on `X` (SGA: `n` is prime to the residue characteristics of `Y`). SGA's `V'` plays no role
here. -/
theorem full_faithful_fEtPullback_rootCoverOpen [Smooth p] (hf : IsStrictNormalCrossings p fun _ : Unit ↦ t)
    (hn : IsUnit (n : Γ(X, ⊤))) (hn0 : n ≠ 0) :
    (FEt.pullback (rootCoverOpen t n).ι).Full ∧ (FEt.pullback (rootCoverOpen t n).ι).Faithful := by
  have : Smooth (rootCoverMap t n ≫ p) := smooth_rootCoverMap_comp hf hn
  have : QuasiCompact (rootCoverOpen t n).ι := by
    have h : rootCoverOpen t n = (rootCover t n).basicOpen ((rootCoverMap t n).appTop t) := Scheme.preimage_basicOpen _ _
    rw [h]
    infer_instance
  exact full_faithful_fEtPullback_of_dense_fibres (rootCoverMap t n ≫ p) (rootCoverOpen t n).ι (dense_fiberι_rootCoverOpen hf hn0)

end SGA.SGA4.ExposeXVI
