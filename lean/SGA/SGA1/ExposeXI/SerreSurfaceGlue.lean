/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXI.SerreSurfaceOffMap
import SGA.SGA1.ExposeXI.SerreSurfaceNearMap
import SGA.Foundations.Projective.ToProj

/-!
# Serre's surface: gluing the map `f` (SGA 1, XI.3)

The map `f : X₁ ⟶ ℙ¹_k` on the blow-up `X₁` of Serre's surface at `a` is glued from two pieces:
near `a` (on the blow-up of `Spec Γ(V, U)`, the pencil followed by `nearMap`) and away from `a`
(`π` followed by the map `g` of `exists_offMap`).

* `exists_glue_of_agree_on_chart`: the gluing, in general. Let `π : X₁ ⟶ V` with `X₁` integral, `a`
  a closed point in an open `U`, `h : B ⟶ X₁` an open immersion onto `π⁻¹ U`, `f₀ : B ⟶ L` and
  `g : V − {a} ⟶ L` with `L` separated. If `f₀` and `π ≫ g` agree on a chart `c : W ⟶ B` lying over
  `V − {a}` with `c ≫ h` dominant, they glue to `f : X₁ ⟶ L`.
-/

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SGA.SGA1.ExposeXI.SerreSurface

section General

variable {X₁ V L B W : Scheme.{u}} [IsIntegral X₁] [L.IsSeparated] (π : X₁ ⟶ V) {a : V}
  (ha : IsClosed ({a} : Set V)) {U : V.Opens} (haU : a ∈ U) (h : B ⟶ X₁) [IsOpenImmersion h]
  (hrange : Set.range h.base = π.base ⁻¹' U) (f₀ : B ⟶ L) (g : (offBase ha).toScheme ⟶ L)
  (c : W ⟶ B) [IsDominant (c ≫ h)]
  (hc : Set.range (c ≫ h ≫ π).base ⊆ Set.range (offBase ha).ι.base)

include haU hrange in
/-- **Gluing a map on a blow-up from a chart near the point and the map away from it.** Let
`π : X₁ ⟶ V` with `X₁` integral, `a ∈ U` a closed point, `h : B ⟶ X₁` an open immersion with image
`π⁻¹ U`, and `L` separated. Let `f₀ : B ⟶ L` and `g : V − {a} ⟶ L`. Suppose `f₀` and `π ≫ g` agree
on `c : W ⟶ B` lying over `V − {a}`, with `c ≫ h` dominant. Then there is `f : X₁ ⟶ L` with
`h ≫ f = f₀` and `f = π ≫ g` over `V − {a}`. -/
theorem exists_glue_of_agree_on_chart
    (hagree : c ≫ f₀ = IsOpenImmersion.lift (offBase ha).ι (c ≫ h ≫ π) hc ≫ g) :
    ∃ f : X₁ ⟶ L, h ≫ f = f₀ ∧ (π ⁻¹ᵁ offBase ha).ι ≫ f = (π ∣_ offBase ha) ≫ g := by
  let W₀ : X₁.Opens := h.opensRange
  let W₁ : X₁.Opens := π ⁻¹ᵁ offBase ha
  let F : Fin 2 → X₁.Opens := ![W₀, W₁]
  have hF : IsOpenCover F := by
    refine IsOpenCover.mk (eq_top_iff.2 fun x _ ↦ ?_)
    rw [TopologicalSpace.Opens.mem_iSup]
    by_cases hx : π.base x = a
    · refine ⟨0, ?_⟩
      change x ∈ Set.range h.base
      rw [hrange]
      change π.base x ∈ U
      rw [hx]
      exact haU
    · exact ⟨1, hx⟩
  let f₀' : W₀.toScheme ⟶ L := h.isoOpensRange.inv ≫ f₀
  let f₁' : W₁.toScheme ⟶ L := (π ∣_ offBase ha) ≫ g
  let G : ∀ j, (F j).toScheme ⟶ L :=
    Fin.cases (motive := fun j ↦ (F j).toScheme ⟶ L) f₀'
      (Fin.cases (motive := fun j ↦ (F j.succ).toScheme ⟶ L) f₁' fun i ↦ i.elim0)
  -- agreement on `W₀ ⊓ W₁`, checked on the dense chart `W`
  have key : X₁.homOfLE (inf_le_left : W₀ ⊓ W₁ ≤ W₀) ≫ f₀' =
      X₁.homOfLE (inf_le_right : W₀ ⊓ W₁ ≤ W₁) ≫ f₁' := by
    let O := W₀ ⊓ W₁
    have hcO : Set.range (c ≫ h).base ⊆ Set.range O.ι.base := by
      rintro _ ⟨w, rfl⟩
      rw [Scheme.Opens.range_ι]
      refine ⟨⟨c.base w, rfl⟩, ?_⟩
      obtain ⟨y, hy⟩ := hc ⟨w, rfl⟩
      change (c ≫ h ≫ π).base w ∈ ({a}ᶜ : Set V)
      rw [← hy]
      exact y.2
    let ι : W ⟶ O.toScheme := IsOpenImmersion.lift O.ι (c ≫ h) hcO
    have hι : ι ≫ O.ι = c ≫ h := IsOpenImmersion.lift_fac _ _ _
    have : IsDominant (ι ≫ O.ι) := by rw [hι]; infer_instance
    have : IsDominant ι := IsDominant.of_comp_of_isOpenImmersion ι O.ι
    refine ext_of_isDominant ι ?_
    have h1 : ι ≫ X₁.homOfLE (inf_le_left : W₀ ⊓ W₁ ≤ W₀) ≫ h.isoOpensRange.inv = c := by
      rw [← cancel_mono h, Category.assoc, Category.assoc, Scheme.Hom.isoOpensRange_inv_comp,
        Scheme.homOfLE_ι, hι]
    have h2 : ι ≫ X₁.homOfLE (inf_le_right : W₀ ⊓ W₁ ≤ W₁) ≫ (π ∣_ offBase ha) =
        IsOpenImmersion.lift (offBase ha).ι (c ≫ h ≫ π) hc := by
      rw [← cancel_mono (offBase ha).ι, Category.assoc, Category.assoc, morphismRestrict_ι,
        Scheme.homOfLE_ι_assoc, reassoc_of% hι, IsOpenImmersion.lift_fac]
    simp only [f₀', f₁', ← Category.assoc] at h1 h2 ⊢
    rw [h1, h2]
    exact hagree
  have hG : ∀ j k, X₁.homOfLE (inf_le_left : F j ⊓ F k ≤ F j) ≫ G j =
      X₁.homOfLE inf_le_right ≫ G k := by
    intro j k
    fin_cases j <;> fin_cases k
    · rfl
    · exact key
    · have e := congrArg (X₁.homOfLE (inf_comm W₁ W₀).le ≫ ·) key
      simp only [← Category.assoc, Scheme.homOfLE_homOfLE] at e
      exact e.symm
    · rfl
  refine ⟨Scheme.glueOpens F hF G hG, ?_, ?_⟩
  · have h0 : W₀.ι ≫ Scheme.glueOpens F hF G hG = f₀' := Scheme.ι_glueOpens F hF G hG 0
    rw [← h.isoOpensRange_hom_ι, Category.assoc, h0]
    simp only [f₀', Iso.hom_inv_id_assoc]
  · exact Scheme.ι_glueOpens F hF G hG 1

end General

end SGA.SGA1.ExposeXI.SerreSurface
