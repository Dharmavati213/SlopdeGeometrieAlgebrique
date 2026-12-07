/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeIII.ExtensionObstruction
import SGA.SGA1.ExposeIII.ExtensionPseudoTorsor

/-!
# SGA 1, Exposé III, 5.2 and 5.4, if `X` is smooth only near `g₀(Y₀)`

Let `Y₀` be a closed subscheme of an `S`-scheme `Y`, defined by an ideal of square zero, and
`g₀ : Y₀ ⟶ X` an `S`-morphism. SGA asks that `X` is smooth over `S` "at least at the points of
`g₀(Y₀)`". `ExtensionPseudoTorsor` and `ExtensionObstruction` ask that `X` is smooth over `S`. Here are
the same results with SGA's condition. "Smooth at `x`" means: smooth on an open neighbourhood of `x`.

* `exists_mem_nonempty_liftsOverBase_of_smooth_near`: extensions exist locally (III.5.2);
* `extensionSheafTorsorOfSmoothNear`: the extensions form a torsor under
  `𝒢 = ℋom(g₀^* Ω_{X/S}, 𝒥)` (III.5.2);
* `extensionObstructionOfSmoothNear_eq_zero_iff`: its class vanishes if and only if `g₀` extends
  (III.5.4).
-/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace
open Stacks.Smooth Stacks.Cohomology.SheafTorsor Stacks.Thickenings

namespace SGA.SGA1.ExposeIII

variable {S X Y Y₀ : Scheme.{u}} (f : X ⟶ S) (p : Y ⟶ S) (i : Y₀ ⟶ Y) [IsClosedImmersion i]
  (g₀ : Y₀ ⟶ X)

/-- III.5.2: let `X` be smooth over `S` at the points of `g₀(Y₀)`. Then `g₀` has an extension in a
neighbourhood of every point of `Y`. -/
theorem exists_extension_of_smooth_near (hsq : i.ker ^ 2 = ⊥) (hg₀ : g₀ ≫ f = i ≫ p)
    (hf : ∀ z : Y₀, ∃ U : X.Opens, g₀ z ∈ U ∧ Smooth (U.ι ≫ f)) (y : Y) :
    ∃ U : Y.Opens, y ∈ U ∧ Nonempty (LiftSet f i g₀ p U) := by
  have hi : Function.Surjective i := (IsFirstOrderThickening.isThickening ⟨inferInstance, hsq⟩).2
  obtain ⟨z, rfl⟩ := hi y
  -- the union `V` of the open subsets on which `f` is smooth contains `g₀(Y₀)`
  let V : X.Opens := ⨆ U : {U : X.Opens // Smooth (U.ι ≫ f)}, U.1
  have hle (U : {U : X.Opens // Smooth (U.ι ≫ f)}) : U.1 ≤ V :=
    le_iSup (fun U : {U : X.Opens // Smooth (U.ι ≫ f)} ↦ U.1) U
  have hVf : Smooth (V.ι ≫ f) := by
    have : IsZariskiLocalAtSource @Smooth.{u} :=
      HasRingHomProperty.instIsZariskiLocalAtSource (Q := RingHom.Smooth)
    refine (IsZariskiLocalAtSource.iff_of_iSup_eq_top (P := @Smooth)
      (fun U : {U : X.Opens // Smooth (U.ι ≫ f)} ↦ V.ι ⁻¹ᵁ U.1) ?_).mpr fun U ↦ ?_
    · refine top_le_iff.mp fun x _ ↦ ?_
      obtain ⟨U, hU⟩ := Opens.mem_iSup.mp x.2
      exact Opens.mem_iSup.mpr ⟨U, hU⟩
    · have hrange : Set.range ((V.ι ⁻¹ᵁ U.1).ι ≫ V.ι) ⊆ Set.range U.1.ι := by
        rw [Scheme.Opens.range_ι]
        rintro _ ⟨t, rfl⟩
        exact t.2
      let l : (V.ι ⁻¹ᵁ U.1).toScheme ⟶ U.1.toScheme := IsOpenImmersion.lift U.1.ι _ hrange
      have hl : l ≫ U.1.ι = (V.ι ⁻¹ᵁ U.1).ι ≫ V.ι := IsOpenImmersion.lift_fac _ _ _
      have : IsOpenImmersion (l ≫ U.1.ι) := by
        rw [hl]
        infer_instance
      have : IsOpenImmersion l := IsOpenImmersion.of_comp l U.1.ι
      have : Smooth (U.1.ι ≫ f) := U.2
      rw [← Category.assoc, ← hl, Category.assoc]
      infer_instance
  have hrange : Set.range g₀ ⊆ Set.range V.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨t, rfl⟩
    obtain ⟨U, htU, hU⟩ := hf t
    exact hle ⟨U, hU⟩ htU
  let g₁ : Y₀ ⟶ V.toScheme := IsOpenImmersion.lift V.ι g₀ hrange
  have hg₁ : g₁ ≫ V.ι = g₀ := IsOpenImmersion.lift_fac _ _ _
  obtain ⟨U, hzU, g, hg, hg'⟩ := exists_extension_of_smooth (V.ι ≫ f) p i hi g₁
    (by rw [← Category.assoc, hg₁, hg₀]) z
  refine ⟨U, hzU, ⟨⟨g ≫ V.ι, by rw [Category.assoc, hg], ?_⟩⟩⟩
  rw [← Category.assoc, hg', Category.assoc, hg₁]

/-- III.5.2 (with `exists_simplyTransitive_addAction_extensions`): if `X` is smooth over `S` at the
points of `g₀(Y₀)`, the sheaf `𝒫(g₀)` of extensions of `g₀` has sections in a neighbourhood of every
point of `Y`. So it is a principal homogeneous sheaf under `𝒢`. -/
theorem exists_mem_nonempty_liftsOverBase_of_smooth_near (hsq : i.ker ^ 2 = ⊥)
    (hg₀ : g₀ ≫ f = i ≫ p)
    (hf : ∀ z : Y₀, ∃ U : X.Opens, g₀ z ∈ U ∧ Smooth (U.ι ≫ f)) (y : Y) :
    ∃ U : Y.Opens, y ∈ U ∧ Nonempty (liftsOverBase i (𝟙 X) p f g₀ U) := by
  obtain ⟨U, hyU, ⟨g, hg₁, hg₂⟩⟩ := exists_extension_of_smooth_near f p i g₀ hsq hg₀ hf y
  exact ⟨U, hyU, ⟨⟨g, hg₁, by rw [hg₂, Category.comp_id]⟩⟩⟩

variable (hsq : i.ker ^ 2 = ⊥) (hg₀ : g₀ ≫ f = i ≫ p)
  (hf : ∀ z : Y₀, ∃ U : X.Opens, g₀ z ∈ U ∧ Smooth (U.ι ≫ f))

/-- III.5.2: if `X` is smooth over `S` at the points of `g₀(Y₀)`, the sheaf `𝒫(g₀)` of extensions of
`g₀` is a principal homogeneous sheaf under `𝒢` (here: a torsor on `Y` under `i_* 𝒢`). -/
noncomputable def extensionSheafTorsorOfSmoothNear :
    Torsor Y.carrier (extensionGroupSheaf f i g₀) :=
  torsorOfAction (extensionGroupSheaf f i g₀)
    ⟨liftPresheaf f i g₀ p, isSheaf_liftPresheaf f i g₀ p⟩
    (extensionAct f p i g₀ hsq) (extensionAct_zero f p i g₀ hsq) (extensionAct_add f p i g₀ hsq)
    (map_extensionAct f p i g₀ hsq) (existsUnique_extensionAct_eq f p i g₀ hsq)
    (exists_extension_of_smooth_near f p i g₀ hsq hg₀ hf)

/-- III.5.4: the obstruction class of `g₀`, the class of the torsor `𝒫(g₀)` in `H¹(Y, i_* 𝒢)`. -/
noncomputable def extensionObstructionOfSmoothNear :
    sheafCohomologyOne.{u, u} Y.carrier (extensionGroupSheaf f i g₀) :=
  torsorClassEquivSheafCohomologyOne.{u, u} Y.carrier (extensionGroupSheaf f i g₀)
    (Quotient.mk _ (extensionSheafTorsorOfSmoothNear f p i g₀ hsq hg₀ hf))

/-- III.5.4 (and III.5.2): let `i : Y₀ ⟶ Y` be a closed subscheme with ideal of square zero of an
`S`-scheme `Y`, and `g₀ : Y₀ ⟶ X` an `S`-morphism, such that `X` is smooth over `S` at the points of
`g₀(Y₀)`. The obstruction class of `g₀` vanishes if and only if `g₀` extends to an `S`-morphism
`Y ⟶ X`. As in `extensionObstruction_eq_zero_iff`, the class lies in `H¹(Y, i_* 𝒢)`, where
`𝒢 = ℋom(g₀^* Ω_{X/S}, 𝒥)`. -/
theorem extensionObstructionOfSmoothNear_eq_zero_iff :
    extensionObstructionOfSmoothNear f p i g₀ hsq hg₀ hf = 0 ↔
      ∃ g : Y ⟶ X, g ≫ f = p ∧ i ≫ g = g₀ := by
  refine (torsorClass_eq_zero_iff (extensionSheafTorsorOfSmoothNear f p i g₀ hsq hg₀ hf)).trans ?_
  constructor
  · rintro ⟨b⟩
    obtain ⟨b, hb₁, hb₂⟩ : LiftSet f i g₀ p ⊤ := b
    have : IsIso (i ⁻¹ᵁ (⊤ : Y.Opens)).ι := inferInstanceAs (IsIso (⊤ : Y₀.Opens).ι)
    refine ⟨inv (⊤ : Y.Opens).ι ≫ b, ?_, ?_⟩
    · rw [Category.assoc, hb₁, IsIso.inv_hom_id_assoc]
    · rw [← cancel_epi (i ⁻¹ᵁ (⊤ : Y.Opens)).ι, ← Category.assoc, ← morphismRestrict_ι,
        Category.assoc, IsIso.hom_inv_id_assoc, hb₂]
  · rintro ⟨g, hg₁, hg₂⟩
    exact ⟨(⟨(⊤ : Y.Opens).ι ≫ g, by rw [Category.assoc, hg₁], by
      rw [← Category.assoc, morphismRestrict_ι, Category.assoc, hg₂]⟩ : LiftSet f i g₀ p ⊤)⟩

include hsq hg₀ hf in
/-- III.5.4: if `H¹(Y, i_* 𝒢) = 0`, every `S`-morphism `g₀ : Y₀ ⟶ X`, such that `X` is smooth over `S`
at the points of `g₀(Y₀)`, extends to `Y`. -/
theorem exists_extension_of_smooth_near_of_isZero
    (h : IsZero (sheafCohomologyOne.{u, u} Y.carrier (extensionGroupSheaf f i g₀))) :
    ∃ g : Y ⟶ X, g ≫ f = p ∧ i ≫ g = g₀ :=
  (extensionObstructionOfSmoothNear_eq_zero_iff f p i g₀ hsq hg₀ hf).mp
    ((AddCommGrpCat.isZero_iff_subsingleton.mp h).elim _ _)

end SGA.SGA1.ExposeIII
