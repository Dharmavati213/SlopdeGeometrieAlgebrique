/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA2.ExposeXII.RelativeExistence
import SGA.SGA2.ExposeXII.RegularOnFibres
import SGA.SGA2.ExposeXII.RelativeFundamentalGroup
import SGA.SGA2.ExposeXII.FlatPurityAscent
import SGA.SGA2.ExposeXII.NormalFlatnessPicard

/-!
# SGA 2, Exposé XII, 3.4 and 4.9 over a base

Let `f : X → W` be proper and flat, `W` affine and noetherian, `L` ample on `X`, `t` a section of `L` that is regular on
every fibre, and `X₀ = V(t)`.

* `leff_zeroScheme_of_relativeDepth`: **XII.3.4**. If the fibres have depth `≥ 2` at their closed points, and `≥ 3` at
  those on `X₀`, then `Leff(X, X₀)`.
* `isEquivalence_pullback_zeroScheme_of_relativeDepth`: **XII.4.9 a)**. If the fibres have depth `≥ 3` at their closed
  points, and if the local rings of the fibres at the closed points outside `X₀` are pure, then the étale coverings of
  `X` and of `X₀` are the same, and `π₁(X₀) → π₁(X)` is an isomorphism.
* `picardRestrictionsBijective_zeroScheme_of_relativeDepth`: **XII.4.9 b)**, the same for `Pic`, with parafactorial rings.
* `isParafactorial_stalk_of_flat`: **XII.4.8**, the parafactorial case.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry IsLocalRing Opposite

namespace SGA.SGA2.ExposeXII

open SGA.SGA1.ExposeV SGA.SGA2.ExposeX SGA.SGA2.ExposeXI
open Stacks.FundamentalGroup (Neighborhood)
open Stacks.Algebraization

/-- **XII.4.8, parafactorial case**: let `f : X → Y` be a flat morphism with `X` locally noetherian, `x ∈ X` and
`y = f(x)`. If the local ring `𝒪_{X_y,x}` of the fibre is parafactorial and has depth `≥ 3`, then `𝒪_{X,x}` is
parafactorial.

Compared with SGA: `Y` need not be locally noetherian. The local ring of the fibre is written `𝒪_{X,x}/𝔪_y 𝒪_{X,x}`. -/
theorem isParafactorial_stalk_of_flat {X Y : Scheme.{u}} [IsLocallyNoetherian X] (f : X ⟶ Y) [Flat f] (x : X)
    [Nontrivial (X.presheaf.stalk x ⧸ (maximalIdeal (Y.presheaf.stalk (f x))).map (f.stalkMap x).hom)]
    (hdepth : 3 ≤ Module.depth
      (X.presheaf.stalk x ⧸ (maximalIdeal (Y.presheaf.stalk (f x))).map (f.stalkMap x).hom)
      (maximalIdeal (X.presheaf.stalk x ⧸ (maximalIdeal (Y.presheaf.stalk (f x))).map (f.stalkMap x).hom))
      (X.presheaf.stalk x ⧸ (maximalIdeal (Y.presheaf.stalk (f x))).map (f.stalkMap x).hom))
    (hpara : IsParafactorial
      (X.presheaf.stalk x ⧸ (maximalIdeal (Y.presheaf.stalk (f x))).map (f.stalkMap x).hom)) :
    IsParafactorial (X.presheaf.stalk x) := by
  let : Algebra (Y.presheaf.stalk (f x)) (X.presheaf.stalk x) := (f.stalkMap x).hom.toAlgebra
  have : Module.Flat (Y.presheaf.stalk (f x)) (X.presheaf.stalk x) := Flat.stalkMap f x
  exact isParafactorial_of_isNormallyFlat (X.presheaf.stalk x)
    ((maximalIdeal (Y.presheaf.stalk (f x))).map (f.stalkMap x).hom)
    (isNormallyFlat_map_maximalIdeal (R := Y.presheaf.stalk (f x))) hdepth hpara

variable {X W : Scheme.{u}} [IsAffine W] [IsLocallyNoetherian W] (f : X ⟶ W) [IsProper f] [Flat f]
  (L : X.Modules) [Stacks.Ample.IsInvertibleModule X L] (hL : Stacks.Ample.IsAmple X L)
  (t : Γ(L, ⊤)) (ht : IsRegularOnFibres f (zeroScheme X L t))

include hL ht in
/-- **XII.3.4**: let `f : X → W` be proper and flat, `W` affine and noetherian, `L` ample on `X`, `t ∈ Γ(X, L)` regular
on every fibre, and `X₀ = V(t)`. Suppose that the fibres of `f` have depth `≥ 2` at their closed points, and depth `≥ 3`
at the closed points that lie on `X₀`. Then `Leff(X, X₀)`.

Compared with SGA: `W` is affine (in SGA: any locally noetherian `S`); `f` is proper with an ample module (in SGA:
projective). -/
theorem leff_zeroScheme_of_relativeDepth (hdepth : HasRelativeDepthGT f (Stacks.Ample.unitModule X) 1)
    (hdepth₀ : ∀ (s : W) (z : f.fiber s), IsClosed ({z} : Set (f.fiber s)) →
      f.fiberι s z ∈ (zeroScheme X L t).support →
      ((2 : ℕ) : ℕ∞) < sheafDepthAt ((Scheme.Modules.pullback (f.fiberι s)).obj (Stacks.Ample.unitModule X)) z) :
    haveI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
    Leff X (zeroScheme X L t) := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  refine ⟨lef_zeroScheme_of_relativeDepth f L hL t hdepth ht.notMem_support, fun F hF ↦ ?_⟩
  obtain ⟨G, ⟨e⟩⟩ := isCompletionOfCoherent_zeroScheme_of_relativeDepth f L hL t F (ht.isRegularAlong F hF)
    (ht.isFlatOver_zero F hF) (ht.hasRelativeDepthGT_zero F hF 1 hdepth₀)
  obtain ⟨V, hV, hfree⟩ := exists_isFiniteLocallyFree_restrict_of_completion_iso _ F hF G e
  have : IsLocallyNoetherian V.toScheme := isLocallyNoetherian_of_isOpenImmersion V.ι
  exact ⟨V, hV, restrictCoherentModules V.ι G, hfree,
    ⟨(completionRestrictOpenIso V.ι _ G).symm ≪≫ Functor.isoWhiskerRight e _⟩⟩

omit [IsAffine W] [IsLocallyNoetherian W] [IsProper f] [Flat f] in
/-- The local ring of the fibre at `x` is not zero. -/
theorem nontrivial_stalk_fibre (x : X) : Nontrivial
    (X.presheaf.stalk x ⧸ (maximalIdeal (W.presheaf.stalk (f x))).map (f.stalkMap x).hom) := by
  refine Ideal.Quotient.nontrivial_iff.2 fun h ↦ ?_
  have hle : (maximalIdeal (W.presheaf.stalk (f x))).map (f.stalkMap x).hom ≤ maximalIdeal (X.presheaf.stalk x) :=
    Ideal.map_le_iff_le_comap.2 fun a ha ↦ by
      rw [Ideal.mem_comap, mem_maximalIdeal]
      exact fun hu ↦ ha (isUnit_of_map_unit (f.stalkMap x).hom a hu)
  rw [h] at hle
  exact (maximalIdeal.isMaximal (X.presheaf.stalk x)).ne_top (top_le_iff.1 hle)

attribute [local instance] nontrivial_stalk_fibre

include hL in
omit [Flat f] in
/-- Outside an open neighbourhood of `X₀`, the local ring of the fibre has depth `> n`, if the fibres have depth `> n` at
their closed points. -/
theorem lt_depth_stalk_fibre_of_notMem (n : ℕ) (hdepth : HasRelativeDepthGT f (Stacks.Ample.unitModule X) n)
    {V : X.Opens} (hV : ((zeroScheme X L t).support : Set X) ⊆ V) {x : X} (hx : x ∉ V) :
    ((n + 1 : ℕ) : ℕ∞) ≤ Module.depth
      (X.presheaf.stalk x ⧸ (maximalIdeal (W.presheaf.stalk (f x))).map (f.stalkMap x).hom)
      (maximalIdeal (X.presheaf.stalk x ⧸ (maximalIdeal (W.presheaf.stalk (f x))).map (f.stalkMap x).hom))
      (X.presheaf.stalk x ⧸ (maximalIdeal (W.presheaf.stalk (f x))).map (f.stalkMap x).hom) := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  let A := W.presheaf.stalk (f x)
  let B := X.presheaf.stalk x
  let : Algebra A B := (f.stalkMap x).hom.toAlgebra
  have h1 := hdepth.le_sheafFibreDepth_of_forall x fun y hy hxy ↦ eq_of_specializes_of_notMem f L hL t hV hx hxy hy
  let e : B ≃ₗ[B] ((Stacks.Ample.unitModule X).presheaf.stalk x) := (ExposeVII.unitStalkIso X x).toLinearEquiv
  have h2 : ((n + 1 : ℕ) : ℕ∞) ≤ fibreDepth A B B := h1.trans_eq (fibreDepth_congr e).symm
  rw [depth_quotient_eq]
  refine h2.trans_eq ?_
  refine Module.depth_eq_depth_of_linearEquiv _ (Submodule.quotEquivOfEq _ _ ?_)
  rw [smul_eq_mul, Ideal.mul_top]
  rfl

variable (hdepth : HasRelativeDepthGT f (Stacks.Ample.unitModule X) 2)

include hL ht hdepth

/-- The case of `XII.3.4` used in 4.9: the fibres have depth `≥ 3` at all their closed points. -/
theorem leff_zeroScheme_of_relativeDepthGT_two :
    haveI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
    Leff X (zeroScheme X L t) :=
  leff_zeroScheme_of_relativeDepth f L hL t ht
    (fun s z hz ↦ lt_of_le_of_lt (by norm_num) (hdepth s z hz)) fun s z hz _ ↦ hdepth s z hz

/-- **XII.4.9 a)**: let `f : X → W` be proper and flat, `W` affine and noetherian, `L` ample on `X`, `t ∈ Γ(X, L)` regular
on every fibre, and `X₀ = V(t)`. Suppose that the fibres of `f` have depth `≥ 3` at their closed points, and that the
local rings of the fibres at the closed points outside `X₀` are pure. Then `X' ↦ X' ×_X X₀` is an equivalence between
the étale coverings of `X` and those of `X₀`, and `π₁(X₀) → π₁(X)` is an isomorphism.

Compared with SGA: `W` is affine (in SGA: any locally noetherian `S`); `f` is proper with an ample module (in SGA:
projective). A point that is closed in its fibre is written as a point with no other specialization in the fibre, and
the local ring of the fibre is written `𝒪_x/𝔪𝒪_x`. -/
theorem isEquivalence_pullback_zeroScheme_of_relativeDepth
    (hpure : ∀ x : X, x ∉ (zeroScheme X L t).support → (∀ y : X, x ⤳ y → f y = f x → y = x) →
      IsPure (X.presheaf.stalk x ⧸ (maximalIdeal (W.presheaf.stalk (f x))).map (f.stalkMap x).hom)) :
    (FEt.pullback (zeroScheme X L t).subschemeι).IsEquivalence ∧
      ∀ (Ω : Type u) [Field Ω] (y : Spec (.of Ω) ⟶ (zeroScheme X L t).subscheme),
        Function.Bijective (etaleFundamentalGroup.map Ω (zeroScheme X L t).subschemeι y) := by
  have := isNoetherian_of_isProper_of_isAffine f
  have : (FEt.pullback (zeroScheme X L t).subschemeι).IsEquivalence := by
    refine isEquivalence_pullback_of_leff (leff_zeroScheme_of_relativeDepthGT_two f L hL t ht hdepth) fun U x hx ↦ ?_
    have hU := Neighborhood.support_subset_open X (zeroScheme X L t) U
    have h3 := lt_depth_stalk_fibre_of_notMem f L hL t 2 hdepth hU hx
    refine (isPure_stalk_of_flat f x (le_trans (by norm_num) h3)
      (hpure x (fun h ↦ hx (hU h)) fun y hxy hy ↦ ?_)).hasPurity
    exact eq_of_specializes_of_notMem f L hL t hU hx hxy hy
  exact ⟨this, fun Ω _ y ↦ SGA.SGA1.ExposeX.bijective_map_of_isEquivalence _ Ω y⟩

/-- **XII.4.9 b)**: let `f : X → W` be proper and flat, `W` affine and noetherian, `L` ample on `X`, `t ∈ Γ(X, L)` regular
on every fibre, `X₀ = V(t)` with ideal `ℐ`, and `X_m = V(t^{m+1})`. Suppose that the fibres of `f` have depth `≥ 3` at
their closed points, that the local rings of the fibres at the closed points outside `X₀` are parafactorial, and that
`Hⁱ(X₀, ℐⁿ⁺¹/ℐⁿ⁺²) = 0` for `n ≥ m` and `i = 1, 2`. Then `Pic(X) → Pic(U) → Pic(X_n)` are bijective for every open
`U ⊇ X₀` and every `n ≥ m`; in particular `Pic(X) → Pic(X_m)` is.

Compared with SGA: as in 4.9 a); the module `𝒪_{X₀}(-n-1)` is written `ℐⁿ⁺¹/ℐⁿ⁺²`, and the cohomology of `X₀` replaces
the direct images `Rⁱf_{0*}`, because `W` is affine. -/
theorem picardRestrictionsBijective_zeroScheme_of_relativeDepth (m : ℕ)
    (hvan : ∀ n ≥ m, LayerCohomologyVanishes (zeroScheme X L t) n 1 ∧ LayerCohomologyVanishes (zeroScheme X L t) n 2)
    (hpara : ∀ x : X, x ∉ (zeroScheme X L t).support → (∀ y : X, x ⤳ y → f y = f x → y = x) →
      IsParafactorial (X.presheaf.stalk x ⧸ (maximalIdeal (W.presheaf.stalk (f x))).map (f.stalkMap x).hom)) :
    haveI := isNoetherian_of_isProper_of_isAffine f
    PicardRestrictionsBijective (zeroScheme X L t) m := by
  have := isNoetherian_of_isProper_of_isAffine f
  refine picardLefschetzStatement X (zeroScheme X L t) m
    (leff_zeroScheme_of_relativeDepthGT_two f L hL t ht hdepth) hvan fun U hU x hx ↦ ?_
  have h3 := lt_depth_stalk_fibre_of_notMem f L hL t 2 hdepth hU hx
  refine isParafactorial_stalk_of_flat f x h3 (hpara x (fun h ↦ hx (hU h)) fun y hxy hy ↦ ?_)
  exact eq_of_specializes_of_notMem f L hL t hU hx hxy hy

end SGA.SGA2.ExposeXII
