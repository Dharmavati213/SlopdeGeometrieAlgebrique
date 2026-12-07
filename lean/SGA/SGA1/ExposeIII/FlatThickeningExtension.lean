/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeIII.ObstructionGroupPrincipal

/-!
# Extending morphisms along a flat infinitesimal thickening (III.5.6)

SGA 1 III.5.6: let `X` be smooth over `S`, `Y` flat over `S = Spec A`, `𝓘 ⊆ A` an ideal with free
`gr^n = 𝓘ⁿ/𝓘ⁿ⁺¹`. The obstruction to extending `gₙ : Yₙ → X` to `Yₙ₊₁` lies in
`H¹(Y₀, 𝒢₀) ⊗ gr^{n+1}`, `𝒢₀ = g₀^* 𝔤_{X₀/S₀}`; so if `H¹(Y₀, 𝒢₀) = 0`, every `gₙ` extends.

This file proves the existence and uniqueness statements for one step, for arbitrary (non-affine)
`Y`, when `𝓘 = 𝔪` is a maximal ideal (the case of III.5.8, III.5.9 and III.7.3):

* `exists_extension_of_flat`: let `Y` be flat over a ring `R`, `𝔪` a maximal ideal, `J ⊆ 𝔪` a
  finitely generated ideal with `𝔪 J = 0`, `Y₀ = V(𝔪 𝒪_Y)` and `X' = V(J 𝒪_Y)`. Every
  `S`-morphism `g : X' ⟶ X` into a smooth `S`-scheme whose restriction `g₀` to `Y₀` has
  `H¹(Y₀, ℋom(g₀^* Ω_{X/S}, 𝒪_{Y₀})) = 0` extends to `Y`;
* `eq_of_extension_of_flat`: the extension is unique if `H⁰(Y₀, ℋom(g₀^* Ω_{X/S}, 𝒪_{Y₀})) = 0`.

For `R = A/𝔪ⁿ⁺²` and `J = 𝔪ⁿ⁺¹/𝔪ⁿ⁺²` this is the step `Yₙ ⊆ Yₙ₊₁` of III.5.6.

## Proof

As in `PicardLifting.lean`: write `J = (a₁, …, a_r)`. Each
`V((a₁, …, aⱼ₊₁) 𝒪_Y) ⊆ V((a₁, …, aⱼ) 𝒪_Y)`
is a first-order thickening cut out by one section whose annihilator is `𝔪 𝒪_Y` (flatness), so its
conormal sheaf is `𝒪_{Y₀}` (`nonempty_conormalSheafIso_of_principal`), and the obstruction group
of the step is `ℋom(g₀^* Ω_{X/S}, 𝒪_{Y₀})` (`ObstructionGroupPrincipal.lean`). This is a
filtration of `𝒢 = ℋom(gₙ^* Ω, 𝒞_{Yₙ/Yₙ₊₁})` with graded pieces `𝒢₀`, used one piece at a time.

The identification `ℋom(g₀^* Ω_{X/S}, 𝒪_{Y₀}) = g₀^* 𝔤_{X₀/S₀}` (base change of `Ω`, Stacks 01V0,
and `ℋom(E, 𝒪)` commuting with pullback for `E` locally free) is not used: the hypotheses are
stated with `ℋom(g₀^* Ω_{X/S}, 𝒪_{Y₀})`. The statement that the obstruction lies in
`H¹(Y₀, 𝒢₀) ⊗ gr^{n+1}`, and non-maximal ideals with free `gr`, are not formalized.
-/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace
open RingedSpaceModuleAdjunction

namespace SGA.SGA1.ExposeIII

open Stacks.Thickenings

attribute [local implicit_reducible]
  TopCat.Sheaf
  structureSheafRing
  SheafOfModules.toSheaf

attribute [local instance] Stacks.Thickenings.hasExtAbelianSheaf

/-- The sheaf `g₀^* 𝔤_{X/S} = ℋom_{𝒪_{Y₀}}(g₀^* Ω_{X/S}, 𝒪_{Y₀})` of a morphism `g₀ : Y₀ ⟶ X` over
`S`, with its sections (an internal hom in the sense of the Stacks Project, Tag 01CO). -/
noncomputable def pullbackTangentSheafHom {S X Y₀ : Scheme.{u}} (π : X ⟶ S) (g₀ : Y₀ ⟶ X) :
    SheafHom Y₀.sheaf ((Scheme.Modules.pullback g₀).obj (Scheme.Hom.relativeDifferentials π))
      (SheafOfModules.unit Y₀.ringCatSheaf) :=
  Stacks.SheafOfModules.internalHomSheafHom Y₀.sheaf _ _

/-- The factorization `incl` of a closed immersion `i = incl ≫ ι` through a closed immersion `ι`,
and its composite with `w`, are closed immersions. -/
lemma isClosedImmersion_of_comp_eq {Y Y₀ X' Z : Scheme.{u}} {v₀ : Y₀ ⟶ Y} (i : X' ⟶ Y)
    [IsClosedImmersion i] (ι : Z ⟶ Y) [IsClosedImmersion ι] (incl : X' ⟶ Z)
    (hincl : incl ≫ ι = i) (w : Y₀ ⟶ X')
    (hw : w ≫ i = v₀) [IsClosedImmersion v₀] :
    IsClosedImmersion incl ∧ IsClosedImmersion (w ≫ incl) := by
  have : IsClosedImmersion (incl ≫ ι) := by rw [hincl]; infer_instance
  have : IsClosedImmersion ((w ≫ incl) ≫ ι) := by rw [Category.assoc, hincl, hw]; infer_instance
  exact ⟨IsClosedImmersion.of_comp_isClosedImmersion incl ι,
    IsClosedImmersion.of_comp_isClosedImmersion _ ι⟩

/-- The finitely many generators of an ideal `J ⊆ 𝔪` with `𝔪 J = 0` lie in `𝔪` and are killed by
`𝔪`. -/
lemma mem_and_mul_eq_zero_of_mem_span {R : Type u} [CommRing R] {𝔪 : Ideal R} {s : Finset R}
    (hJ𝔪 : Ideal.span (s : Set R) ≤ 𝔪)
    (hJ0 : 𝔪 * Ideal.span (s : Set R) = ⊥) : ∀ a ∈ s, a ∈ 𝔪 ∧ ∀ r ∈ 𝔪, r * a = 0 :=
  fun a ha ↦ ⟨hJ𝔪 (Ideal.subset_span ha), fun r hr ↦ by
    have : r * a ∈ 𝔪 * Ideal.span (s : Set R) := Ideal.mul_mem_mul hr (Ideal.subset_span ha)
    rwa [hJ0, Ideal.mem_bot] at this⟩

section Extension

variable {R : Type u} [CommRing R] {Y : Scheme.{u}} (fY : Y ⟶ Spec (.of R)) [Flat fY]
  {𝔪 : Ideal R} {Y₀ : Scheme.{u}} (v₀ : Y₀ ⟶ Y) [IsClosedImmersion v₀]
  (hv₀ : v₀.ker = idealSheafOfBase fY 𝔪)
  {S X : Scheme.{u}} (π : X ⟶ S) (p : Y ⟶ S) (g₀ : Y₀ ⟶ X)

include hv₀

omit [IsClosedImmersion v₀] in
/-- One principal step: for `i : X' ⟶ Y` with ideal `(J + (a)) 𝒪_Y`, `𝔪 a ⊆ J` and `(J : a) ⊆ 𝔪`,
the factorization `X' ⟶ V(J 𝒪_Y)` of `i` is a first-order thickening whose conormal sheaf is
`𝒪_{Y₀}`, pushed forward along `w : Y₀ ⟶ X'`. -/
lemma principalStep (J : Ideal R) {a : R} (ha : a ∈ 𝔪)
    (haJ : ∀ r ∈ 𝔪, r * a ∈ J) (hcolon : ∀ r, r * a ∈ J → r ∈ 𝔪) {X' : Scheme.{u}}
    (i : X' ⟶ Y) [IsClosedImmersion i] (hi : i.ker = idealSheafOfBase fY (J ⊔ Ideal.span {a}))
    (w : Y₀ ⟶ X') (hw : w ≫ i = v₀) (incl : X' ⟶ (idealSheafOfBase fY J).subscheme)
    [IsClosedImmersion incl] [IsClosedImmersion (w ≫ incl)]
    (hincl : incl ≫ (idealSheafOfBase fY J).subschemeι = i) :
    incl.ker ^ 2 = ⊥ ∧ Nonempty (Stacks.Conormal.conormalSheaf incl ≅
        (Scheme.Modules.pushforward w).obj (SheafOfModules.unit Y₀.ringCatSheaf)) := by
  set ι := (idealSheafOfBase fY J).subschemeι with hι
  have hιker : ι.ker = idealSheafOfBase fY J := Scheme.IdealSheafData.ker_subschemeι _
  have hwι : (w ≫ incl) ≫ ι = v₀ := by rw [Category.assoc, hincl, hw]
  obtain ⟨hsq, he⟩ := nonempty_conormalSheafIso_of_principal ι incl w (sectionsHom fY ⊤ a)
    (fun U ↦ by
      rw [hincl, hi, hιker, idealSheafOfBase_ideal, idealSheafOfBase_ideal, Ideal.map_sup,
        Ideal.map_span, Set.image_singleton, globalRestrict_sectionsHom])
    (fun U x ↦ by
      rw [hwι, hv₀, hιker, idealSheafOfBase_ideal, idealSheafOfBase_ideal,
        globalRestrict_sectionsHom]
      refine ⟨fun hx ↦ mem_map_of_mul_mem_map_of_flat (flat_sectionsHom fY U) J 𝔪 a hcolon hx,
        fun hx ↦ ?_⟩
      have h1 : sectionsHom fY U.1 a * x ∈
          (Ideal.span {a}).map (sectionsHom fY U.1) * 𝔪.map (sectionsHom fY U.1) :=
        Ideal.mul_mem_mul (Ideal.mem_map_of_mem _ (Ideal.mem_span_singleton_self a)) hx
      rw [← Ideal.map_mul] at h1
      refine Ideal.map_mono ?_ h1
      rw [Ideal.span_singleton_mul_le_iff]
      intro r hr
      rw [mul_comm]
      exact haJ r hr)
    (fun U ↦ by
      rw [hwι, hv₀, idealSheafOfBase_ideal, globalRestrict_sectionsHom]
      exact Ideal.mem_map_of_mem _ ha)
  exact ⟨hsq, he⟩

/-- III.5.4 for one principal step: with the notation of `principalStep`, an `S`-morphism
`g : X' ⟶ X` into a smooth `S`-scheme, restricting to `g₀` on `Y₀`, extends to `V(J 𝒪_Y)` if
`H¹(Y₀, ℋom(g₀^* Ω_{X/S}, 𝒪_{Y₀})) = 0`. -/
lemma exists_extension_principalStep [Smooth π] (J : Ideal R) {a : R} (ha : a ∈ 𝔪)
    (haJ : ∀ r ∈ 𝔪, r * a ∈ J) (hcolon : ∀ r, r * a ∈ J → r ∈ 𝔪) {X' : Scheme.{u}}
    (i : X' ⟶ Y) [IsClosedImmersion i] (hi : i.ker = idealSheafOfBase fY (J ⊔ Ideal.span {a}))
    (w : Y₀ ⟶ X') (hw : w ≫ i = v₀) (g : X' ⟶ X) (hg : g ≫ π = i ≫ p) (hwg : w ≫ g = g₀)
    (h1 : ∀ y : CategoryTheory.Sheaf.H.{u}
      ((SheafOfModules.toSheaf Y₀.ringCatSheaf).obj (pullbackTangentSheafHom π g₀).obj) 1,
        y = 0) :
    ∃ g' : (idealSheafOfBase fY J).subscheme ⟶ X,
      g' ≫ π = (idealSheafOfBase fY J).subschemeι ≫ p ∧
        ∀ incl : X' ⟶ (idealSheafOfBase fY J).subscheme,
          incl ≫ (idealSheafOfBase fY J).subschemeι = i → incl ≫ g' = g := by
  set ι := (idealSheafOfBase fY J).subschemeι with hι
  have hle : ι.ker ≤ i.ker := by
    rw [Scheme.IdealSheafData.ker_subschemeι, hi]
    exact idealSheafOfBase_mono fY le_sup_left
  set incl := IsClosedImmersion.lift ι i hle
  have hincl : incl ≫ ι = i := IsClosedImmersion.lift_fac ι i hle
  obtain ⟨_, _⟩ := isClosedImmersion_of_comp_eq i ι incl hincl w hw
  obtain ⟨hsq, ⟨e⟩⟩ :=
    principalStep fY v₀ hv₀ J ha haJ hcolon i hi w hw incl hincl
  subst hwg
  obtain ⟨g', hg'π, hg'⟩ := exists_extension_of_conormalSheafIso π incl g w _ (ι ≫ p) hsq
    (by rw [hg, ← hincl, Category.assoc]) e (pullbackTangentSheafHom π (w ≫ g)) h1
  refine ⟨g', hg'π, fun incl' h' ↦ ?_⟩
  obtain rfl : incl' = incl := by rw [← cancel_mono ι, h', hincl]
  exact hg'

/-- III.5.4 for one principal step, uniqueness: with the notation of `principalStep`, if
`H⁰(Y₀, ℋom(g₀^* Ω_{X/S}, 𝒪_{Y₀})) = 0`, two `S`-morphisms `V(J 𝒪_Y) ⟶ X` which agree on `X'`
(and restrict to `g₀` on `Y₀`) are equal. -/
lemma eq_principalStep (J : Ideal R) {a : R} (ha : a ∈ 𝔪)
    (haJ : ∀ r ∈ 𝔪, r * a ∈ J) (hcolon : ∀ r, r * a ∈ J → r ∈ 𝔪) {X' : Scheme.{u}}
    (i : X' ⟶ Y) [IsClosedImmersion i] (hi : i.ker = idealSheafOfBase fY (J ⊔ Ideal.span {a}))
    (w : Y₀ ⟶ X') (hw : w ≫ i = v₀)
    (h0 : Subsingleton ((pullbackTangentSheafHom π g₀).obj.val.obj (op ⊤)))
    (incl : X' ⟶ (idealSheafOfBase fY J).subscheme)
    (hincl : incl ≫ (idealSheafOfBase fY J).subschemeι = i)
    {g' g'' : (idealSheafOfBase fY J).subscheme ⟶ X}
    (hg' : g' ≫ π = (idealSheafOfBase fY J).subschemeι ≫ p)
    (hg'' : g'' ≫ π = (idealSheafOfBase fY J).subschemeι ≫ p)
    (hwg : w ≫ incl ≫ g' = g₀) (heq : incl ≫ g' = incl ≫ g'') : g' = g'' := by
  obtain ⟨_, _⟩ := isClosedImmersion_of_comp_eq i _ incl hincl w hw
  obtain ⟨hsq, ⟨e⟩⟩ :=
    principalStep fY v₀ hv₀ J ha haJ hcolon i hi w hw incl hincl
  subst hwg
  exact eq_of_conormalSheafIso π incl (incl ≫ g') w _ _ hsq e
    (pullbackTangentSheafHom π (w ≫ incl ≫ g')) h0 hg' hg'' rfl heq.symm

/-- III.5.4, step by step: let `𝔪` be maximal and `s` a finite set of elements of `𝔪` killed by
`𝔪`. Every `S`-morphism `g : X' ⟶ X` into a smooth `S`-scheme, defined on a closed subscheme
`i : X' ⟶ Y` with ideal `(s) 𝒪_Y` and restricting to `g₀` on `Y₀`, extends to `Y` if
`H¹(Y₀, ℋom(g₀^* Ω_{X/S}, 𝒪_{Y₀})) = 0`. -/
lemma exists_extension_of_ker_eq_span [Smooth π] (h𝔪 : 𝔪.IsMaximal)
    (h1 : ∀ y : CategoryTheory.Sheaf.H.{u}
      ((SheafOfModules.toSheaf Y₀.ringCatSheaf).obj (pullbackTangentSheafHom π g₀).obj) 1,
        y = 0)
    (s : Finset R) (hs : ∀ a ∈ s, a ∈ 𝔪 ∧ ∀ r ∈ 𝔪, r * a = 0) :
    ∀ {X' : Scheme.{u}} (i : X' ⟶ Y) [IsClosedImmersion i],
      i.ker = idealSheafOfBase fY (Ideal.span (s : Set R)) → ∀ w : Y₀ ⟶ X', w ≫ i = v₀ →
        ∀ g : X' ⟶ X, g ≫ π = i ≫ p → w ≫ g = g₀ → ∃ g' : Y ⟶ X, g' ≫ π = p ∧ i ≫ g' = g := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro X' i _ hi w hw g hg hwg
    have : IsIso i := IsClosedImmersion.isIso_iff_ker_eq_bot.mpr (by
      rw [hi, Finset.coe_empty, Ideal.span_empty, idealSheafOfBase_bot])
    exact ⟨inv i ≫ g, by rw [Category.assoc, hg, IsIso.inv_hom_id_assoc],
      IsIso.hom_inv_id_assoc _ _⟩
  | insert a s has ih =>
    intro X' i _ hi w hw g hg hwg
    have ih' := @ih fun b hb ↦ hs b (Finset.mem_insert_of_mem hb)
    obtain ⟨ha𝔪, ha0⟩ := hs a (Finset.mem_insert_self a s)
    have hJ𝔪 : Ideal.span (s : Set R) ≤ 𝔪 :=
      Ideal.span_le.mpr fun b hb ↦ (hs b (Finset.mem_insert_of_mem hb)).1
    have hspan : Ideal.span ((insert a s : Finset R) : Set R) =
        Ideal.span (s : Set R) ⊔ Ideal.span {a} := by
      rw [Finset.coe_insert, Ideal.span_insert, sup_comm]
    rw [hspan] at hi
    by_cases haJ : a ∈ Ideal.span (s : Set R)
    · rw [sup_eq_left.mpr ((Ideal.span_singleton_le_iff_mem _).mpr haJ)] at hi
      exact ih' i hi w hw g hg hwg
    -- `(J : a) = 𝔪`
    have hcolon : ∀ r, r * a ∈ Ideal.span (s : Set R) → r ∈ 𝔪 := by
      intro r hr
      by_contra hr𝔪
      obtain ⟨c, t, ht, hct⟩ := h𝔪.exists_inv hr𝔪
      refine haJ ?_
      have : a = c * (r * a) + t * a := by rw [← mul_assoc, ← add_mul, hct, one_mul]
      rw [this, ha0 t ht, add_zero]
      exact Ideal.mul_mem_left _ c hr
    set ι := (idealSheafOfBase fY (Ideal.span (s : Set R))).subschemeι with hι
    obtain ⟨h, hπ, hh⟩ := exists_extension_principalStep fY v₀ hv₀ π p g₀ _ ha𝔪
      (fun r hr ↦ by rw [ha0 r hr]; exact Ideal.zero_mem _) hcolon i hi w hw g hg hwg h1
    have hle : ι.ker ≤ i.ker := by
      rw [Scheme.IdealSheafData.ker_subschemeι, hi]
      exact idealSheafOfBase_mono fY le_sup_left
    set incl := IsClosedImmersion.lift ι i hle
    have hincl : incl ≫ ι = i := IsClosedImmersion.lift_fac ι i hle
    obtain ⟨g', hg'π, hg'⟩ := ih' ι (Scheme.IdealSheafData.ker_subschemeι _) (w ≫ incl)
      (by rw [Category.assoc, hincl, hw]) h hπ (by rw [Category.assoc, hh incl hincl, hwg])
    exact ⟨g', hg'π, by rw [← hincl, Category.assoc, hg', hh incl hincl]⟩

/-- III.5.4, uniqueness, step by step: with the notation of `exists_extension_of_ker_eq_span`, if
`H⁰(Y₀, ℋom(g₀^* Ω_{X/S}, 𝒪_{Y₀})) = 0`, two `S`-morphisms `Y ⟶ X` which agree on `X'` (and
restrict to `g₀` on `Y₀`) are equal. -/
lemma eq_of_ker_eq_span (h𝔪 : 𝔪.IsMaximal)
    (h0 : Subsingleton ((pullbackTangentSheafHom π g₀).obj.val.obj (op ⊤)))
    (s : Finset R) (hs : ∀ a ∈ s, a ∈ 𝔪 ∧ ∀ r ∈ 𝔪, r * a = 0) :
    ∀ {X' : Scheme.{u}} (i : X' ⟶ Y) [IsClosedImmersion i],
      i.ker = idealSheafOfBase fY (Ideal.span (s : Set R)) → ∀ w : Y₀ ⟶ X', w ≫ i = v₀ →
        ∀ g' g'' : Y ⟶ X, g' ≫ π = p → g'' ≫ π = p → w ≫ i ≫ g' = g₀ →
          i ≫ g' = i ≫ g'' → g' = g'' := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro X' i _ hi w hw g' g'' _ _ _ heq
    have : IsIso i := IsClosedImmersion.isIso_iff_ker_eq_bot.mpr (by
      rw [hi, Finset.coe_empty, Ideal.span_empty, idealSheafOfBase_bot])
    exact (cancel_epi i).mp heq
  | insert a s has ih =>
    intro X' i _ hi w hw g' g'' hg' hg'' hwg heq
    have ih' := @ih fun b hb ↦ hs b (Finset.mem_insert_of_mem hb)
    obtain ⟨ha𝔪, ha0⟩ := hs a (Finset.mem_insert_self a s)
    have hspan : Ideal.span ((insert a s : Finset R) : Set R) =
        Ideal.span (s : Set R) ⊔ Ideal.span {a} := by
      rw [Finset.coe_insert, Ideal.span_insert, sup_comm]
    rw [hspan] at hi
    by_cases haJ : a ∈ Ideal.span (s : Set R)
    · rw [sup_eq_left.mpr ((Ideal.span_singleton_le_iff_mem _).mpr haJ)] at hi
      exact ih' i hi w hw g' g'' hg' hg'' hwg heq
    have hcolon : ∀ r, r * a ∈ Ideal.span (s : Set R) → r ∈ 𝔪 := by
      intro r hr
      by_contra hr𝔪
      obtain ⟨c, t, ht, hct⟩ := h𝔪.exists_inv hr𝔪
      refine haJ ?_
      have : a = c * (r * a) + t * a := by rw [← mul_assoc, ← add_mul, hct, one_mul]
      rw [this, ha0 t ht, add_zero]
      exact Ideal.mul_mem_left _ c hr
    set ι := (idealSheafOfBase fY (Ideal.span (s : Set R))).subschemeι with hι
    have hle : ι.ker ≤ i.ker := by
      rw [Scheme.IdealSheafData.ker_subschemeι, hi]
      exact idealSheafOfBase_mono fY le_sup_left
    set incl := IsClosedImmersion.lift ι i hle
    have hincl : incl ≫ ι = i := IsClosedImmersion.lift_fac ι i hle
    have hstep : ι ≫ g' = ι ≫ g'' :=
      eq_principalStep fY v₀ hv₀ π p g₀ _ ha𝔪
        (fun r hr ↦ by rw [ha0 r hr]; exact Ideal.zero_mem _) hcolon i hi w hw h0 incl hincl
        (by rw [Category.assoc, hg']) (by rw [Category.assoc, hg''])
        (by rw [← Category.assoc incl, hincl, hwg])
        (by rw [← Category.assoc, hincl, heq, ← hincl, Category.assoc])
    exact ih' ι (Scheme.IdealSheafData.ker_subschemeι _) (w ≫ incl)
      (by rw [Category.assoc, hincl, hw]) g' g'' hg' hg''
      (by rw [Category.assoc, ← Category.assoc incl, hincl, hwg]) hstep

/-- III.5.6, one step, for `𝓘 = 𝔪` maximal, existence: let `Y` be flat over a ring `R`, `𝔪` a
maximal ideal, `J ⊆ 𝔪` a finitely generated ideal with `𝔪 J = 0`, `v₀ : Y₀ ⟶ Y` the closed
subscheme `V(𝔪 𝒪_Y)` and `i : X' ⟶ Y` the closed subscheme `V(J 𝒪_Y)`. Let `X` be smooth over
`S`, `Y` an `S`-scheme and `g : X' ⟶ X` an `S`-morphism with restriction `g₀` to `Y₀`. If
`H¹(Y₀, ℋom(g₀^* Ω_{X/S}, 𝒪_{Y₀})) = 0`, `g` extends to an `S`-morphism `Y ⟶ X`.

Differences from SGA: SGA's `𝒢₀ = g₀^* 𝔤_{X₀/S₀}` appears as `ℋom(g₀^* Ω_{X/S}, 𝒪_{Y₀})` (the two
are isomorphic, by base change of `Ω` and since `Ω_{X/S}` is locally free; not formalized); the
graded pieces are free over the field `R/𝔪` (SGA allows any ideal with locally free `gr^n`); the
statement that the obstruction lies in `H¹(Y₀, 𝒢₀) ⊗ gr^{n+1}` is not formalized. -/
theorem exists_extension_of_flat [Smooth π] (h𝔪 : 𝔪.IsMaximal)
    (h1 : ∀ y : CategoryTheory.Sheaf.H.{u}
      ((SheafOfModules.toSheaf Y₀.ringCatSheaf).obj (pullbackTangentSheafHom π g₀).obj) 1,
        y = 0)
    {J : Ideal R} (hJfg : J.FG) (hJ𝔪 : J ≤ 𝔪) (hJ0 : 𝔪 * J = ⊥) {X' : Scheme.{u}}
    (i : X' ⟶ Y) [IsClosedImmersion i] (hi : i.ker = idealSheafOfBase fY J) (w : Y₀ ⟶ X')
    (hw : w ≫ i = v₀) (g : X' ⟶ X) (hg : g ≫ π = i ≫ p) (hwg : w ≫ g = g₀) :
    ∃ g' : Y ⟶ X, g' ≫ π = p ∧ i ≫ g' = g := by
  obtain ⟨s, rfl⟩ := hJfg
  exact exists_extension_of_ker_eq_span fY v₀ hv₀ π p g₀ h𝔪 h1 s
    (mem_and_mul_eq_zero_of_mem_span hJ𝔪 hJ0) i hi w hw g hg hwg

/-- III.5.6, one step, for `𝓘 = 𝔪` maximal, uniqueness: with the notation of
`exists_extension_of_flat` (`X` need not be smooth), if `H⁰(Y₀, ℋom(g₀^* Ω_{X/S}, 𝒪_{Y₀})) = 0`,
two `S`-morphisms `Y ⟶ X` which agree on `X' = V(J 𝒪_Y)` and restrict to `g₀` on `Y₀` are
equal. -/
theorem eq_of_extension_of_flat (h𝔪 : 𝔪.IsMaximal)
    (h0 : Subsingleton ((pullbackTangentSheafHom π g₀).obj.val.obj (op ⊤)))
    {J : Ideal R} (hJfg : J.FG) (hJ𝔪 : J ≤ 𝔪) (hJ0 : 𝔪 * J = ⊥) {X' : Scheme.{u}}
    (i : X' ⟶ Y) [IsClosedImmersion i] (hi : i.ker = idealSheafOfBase fY J) (w : Y₀ ⟶ X')
    (hw : w ≫ i = v₀) {g' g'' : Y ⟶ X} (hg' : g' ≫ π = p) (hg'' : g'' ≫ π = p)
    (hwg : w ≫ i ≫ g' = g₀) (heq : i ≫ g' = i ≫ g'') : g' = g'' := by
  obtain ⟨s, rfl⟩ := hJfg
  exact eq_of_ker_eq_span fY v₀ hv₀ π p g₀ h𝔪 h0 s (mem_and_mul_eq_zero_of_mem_span hJ𝔪 hJ0) i
    hi w hw g' g'' hg' hg'' hwg heq

end Extension

end SGA.SGA1.ExposeIII
