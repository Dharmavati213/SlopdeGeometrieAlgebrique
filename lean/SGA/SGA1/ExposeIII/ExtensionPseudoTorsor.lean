/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeIII.Schemes
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.InfinitesimalDeformationThickenedBaseGlobalLift
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.InfinitesimalDeformationThickenedBaseAction

/-!
# The sheaf of extensions of a morphism, over any base (III.5.1–III.5.4)

SGA 1 III.5.1: let `X`, `Y` be schemes over `S`, `Y₀ ⊆ Y` a closed subscheme defined by an ideal
`𝒥` of square zero and `g₀ : Y₀ → X` an `S`-morphism. The sheaf `𝒫(g₀)` on `Y` of extensions of
`g₀` is formally principal homogeneous under `𝒢 = ℋom_{𝒪_{Y₀}}(g₀^* Ω¹_{X/S}, 𝒥)`; it is principal
homogeneous if `X` is smooth over `S` (III.5.2). III.5.3 and III.5.4 are the same statements for
`gₙ : Yₙ → Xₙ` over `Sₙ ⊆ Sₙ₊₁`.

`ExtensionTorsor.lean` and `RelativeExtension.lean` prove these for an affine thickening and in
Čech form over an affine base. Here they are proved for arbitrary schemes, from the Stacks Project
in Lean (Tags 04FJ, 04FK, 0CK2:
`Stacks.Thickenings.exists_simplyTransitive_addAction_liftsOverBaseOfBase`):

* `exists_simplyTransitive_addAction_extensions`: III.5.1;
* `exists_mem_nonempty_liftsOverBase`: the local existence of extensions for `X` smooth, which
  with III.5.1 is III.5.2;
* `exists_simplyTransitive_addAction_relativeExtensions`: III.5.3, given the map of conormal
  sheaves `gₙ^* 𝒞_{Xₙ/Xₙ₊₁} ⟶ 𝒞_{Yₙ/Yₙ₊₁}`;
* `exists_simplyTransitive_addAction_globalRelativeExtensions`: the last assertion of III.5.4
  (the global extensions form a principal homogeneous space under `H⁰(Y₀, 𝒢)`).

The sheaf of groups is the one of the Stacks Project: its sections over an open `U` of `Y` are
`Stacks.Thickenings.deformationHomSections i g₀ f U`, the morphisms
`(g₀^* Ω_{X/S})|_{U ∩ Y₀} ⟶ 𝒞_{Y₀/Y}|_{U ∩ Y₀}`, where `𝒞_{Y₀/Y} = 𝒥/𝒥² = 𝒥` is the conormal
sheaf. The formulas `𝒢 = g₀^* 𝔤_{X/S} ⊗ 𝒥` (III.5.2) and
`𝒢 = ℋom(g₀^* Ω¹_{X₀/S₀}, gr^{n+1}_{𝓘 𝒪_Y}(𝒪_Y))` (III.5.3) are not formalized. The obstruction
class of III.5.4 is in `ExtensionObstruction.lean`.
-/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open RingedSpaceModuleAdjunction
open Stacks.Immersion Stacks.Thickenings

namespace SGA.SGA1.ExposeIII

section Extensions

variable {S X Y Y₀ : Scheme.{u}} (f : X ⟶ S) (p : Y ⟶ S) (i : Y₀ ⟶ Y) [IsClosedImmersion i]
  (g₀ : Y₀ ⟶ X)

/-- III.5.1, for arbitrary schemes: let `f : X ⟶ S`, `p : Y ⟶ S`, let `i : Y₀ ⟶ Y` be a closed
subscheme with ideal of square zero and `g₀ : Y₀ ⟶ X` an `S`-morphism. For an open `U` of `Y`,
`Stacks.Thickenings.liftsOverBase i (𝟙 X) p f g₀ U` is the set `𝒫(g₀)(U)` of `S`-morphisms
`g : U ⟶ X` extending `g₀` on `U ∩ Y₀`, and `Stacks.Thickenings.deformationHomSections i g₀ f U`
is the group of sections over `U ∩ Y₀` of `𝒢 = ℋom_{𝒪_{Y₀}}(g₀^* Ω_{X/S}, 𝒞_{Y₀/Y})`. The group
`𝒢(U)` acts on `𝒫(g₀)(U)`, compatibly with restriction to smaller opens, and simply
transitively: `𝒫(g₀)` is formally principal homogeneous under `𝒢`.

This is SGA's statement; `𝒥` appears as the conormal sheaf `𝒞_{Y₀/Y} = 𝒥/𝒥²` (and `𝒥² = 0`). -/
theorem exists_simplyTransitive_addAction_extensions (hsq : i.ker ^ 2 = ⊥)
    (hg₀ : g₀ ≫ f = i ≫ p) :
    ∃ act : ∀ U : Y.Opens, deformationHomSections i g₀ f U →
        liftsOverBase i (𝟙 X) p f g₀ U → liftsOverBase i (𝟙 X) p f g₀ U,
      (∀ (U : Y.Opens) (c : liftsOverBase i (𝟙 X) p f g₀ U), act U 0 c = c) ∧
        (∀ (U : Y.Opens) (θ η : deformationHomSections i g₀ f U)
          (c : liftsOverBase i (𝟙 X) p f g₀ U), act U (θ + η) c = act U θ (act U η c)) ∧
        (∀ (U U' : Y.Opens) (hU : U' ≤ U) (θ : deformationHomSections i g₀ f U)
          (c : liftsOverBase i (𝟙 X) p f g₀ U),
          liftsOverBaseRestrict i (𝟙 X) p f g₀ hU (act U θ c)
            = act U' (moduleHomSections.restrict (i.preimage_mono hU) θ)
                (liftsOverBaseRestrict i (𝟙 X) p f g₀ hU c)) ∧
        ∀ (U : Y.Opens) (b₀ c₀ : liftsOverBase i (𝟙 X) p f g₀ U),
          ∃! θ : deformationHomSections i g₀ f U, act U θ b₀ = c₀ := by
  have sq : IsPullback (𝟙 X) f f (𝟙 S) := IsPullback.id_horiz f
  have ci : i ≫ p = (g₀ ≫ f) ≫ 𝟙 S := by rw [Category.comp_id, hg₀]
  -- the conormal sheaf of `𝟙 S` is zero, so the zero map is compatible with the base
  have hA : IsBaseCompatibleConormalMap i (𝟙 X) (𝟙 S) f f p g₀ sq.w ci 0 :=
    (isZero_modulePullback_immersionConormalSheaf_of_isIso (j := 𝟙 S) (g₀ ≫ f)).eq_of_src _ _
  exact exists_simplyTransitive_addAction_liftsOverBaseOfBase hsq sq ci hA

/-- III.5.2 (with `exists_simplyTransitive_addAction_extensions`): if `X` is smooth over `S`, the
sheaf `𝒫(g₀)` of extensions of `g₀` has sections in a neighbourhood of every point of `Y`, so it
is a principal homogeneous sheaf under `𝒢`.

SGA asks smoothness only at the points of `g₀(Y₀)`, and also writes `𝒢 = g₀^* 𝔤_{X/S} ⊗ 𝒥`; here
`f` is smooth everywhere and that formula is not proved. -/
theorem exists_mem_nonempty_liftsOverBase [Smooth f] (hsq : i.ker ^ 2 = ⊥)
    (hg₀ : g₀ ≫ f = i ≫ p) (y : Y) :
    ∃ U : Y.Opens, y ∈ U ∧ Nonempty (liftsOverBase i (𝟙 X) p f g₀ U) := by
  have hi : Function.Surjective i :=
    (IsFirstOrderThickening.isThickening ⟨inferInstance, hsq⟩).2
  obtain ⟨z, rfl⟩ := hi y
  obtain ⟨U, hzU, g, hg₁, hg₂⟩ := exists_extension_of_smooth f p i hi g₀ hg₀ z
  exact ⟨U, hzU, ⟨⟨g, hg₁, by rw [hg₂, Category.comp_id]⟩⟩⟩

end Extensions

section Relative

variable {X X' Y Y' Z Z' : Scheme.{u}} {i : Y ⟶ Y'} {j : X ⟶ X'} {k : Z ⟶ Z'}
  [IsClosedImmersion i] [IsImmersion j] [IsImmersion k]
  {h : X ⟶ Z} {h' : X' ⟶ Z'} {p' : Y' ⟶ Z'} {g : Y ⟶ X}

/-- III.5.3, for arbitrary schemes, given the map of conormal sheaves: let `k : Sₙ ⟶ Sₙ₊₁` be an
immersion, `Xₙ = Xₙ₊₁ ×_{Sₙ₊₁} Sₙ` (`sq`), `i : Yₙ ⟶ Yₙ₊₁` a closed subscheme with ideal of square
zero, over `Sₙ₊₁`, and `g = gₙ : Yₙ ⟶ Xₙ` an `Sₙ`-morphism. Then the sheaf `𝒫(gₙ)` on `Yₙ₊₁` of
`Sₙ₊₁`-morphisms `Yₙ₊₁ ⟶ Xₙ₊₁` extending `gₙ` is formally principal homogeneous under
`ℋom_{𝒪_{Yₙ}}(gₙ^* Ω_{Xₙ/Sₙ}, 𝒞_{Yₙ/Yₙ₊₁})` (Stacks Project, Tag 0CK2).

Two differences from SGA. The hypothesis `hA` asks for a map `A : gₙ^* 𝒞_{Xₙ/Xₙ₊₁} ⟶ 𝒞_{Yₙ/Yₙ₊₁}`
compatible with the base; there is at most one, and one exists as soon as `gₙ` has an extension
(`Stacks.Thickenings.isBaseCompatibleConormalMap_of_globalLift`, used in
`exists_simplyTransitive_addAction_globalRelativeExtensions`). And the group is not rewritten as
`ℋom_{𝒪_{Y₀}}(g₀^* Ω¹_{X₀/S₀}, gr^{n+1}_{𝓘 𝒪_Y}(𝒪_Y))`. -/
theorem exists_simplyTransitive_addAction_relativeExtensions (hsq : i.ker ^ 2 = ⊥)
    (sq : IsPullback j h h' k) (ci : i ≫ p' = (g ≫ h) ≫ k)
    {A : (modulePullback g.toLRSHom.toShHom).obj (immersionConormalSheaf j) ⟶
      immersionConormalSheaf i}
    (hA : IsBaseCompatibleConormalMap i j k h h' p' g sq.w ci A) :
    ∃ act : ∀ V : Y'.Opens, deformationHomSections i g h V →
        liftsOverBase i j p' h' g V → liftsOverBase i j p' h' g V,
      (∀ (V : Y'.Opens) (c : liftsOverBase i j p' h' g V), act V 0 c = c) ∧
        (∀ (V : Y'.Opens) (θ η : deformationHomSections i g h V)
          (c : liftsOverBase i j p' h' g V), act V (θ + η) c = act V θ (act V η c)) ∧
        (∀ (V V' : Y'.Opens) (hV : V' ≤ V) (θ : deformationHomSections i g h V)
          (c : liftsOverBase i j p' h' g V),
          liftsOverBaseRestrict i j p' h' g hV (act V θ c)
            = act V' (moduleHomSections.restrict (i.preimage_mono hV) θ)
                (liftsOverBaseRestrict i j p' h' g hV c)) ∧
        ∀ (V : Y'.Opens) (b₀ c₀ : liftsOverBase i j p' h' g V),
          ∃! θ : deformationHomSections i g h V, act V θ b₀ = c₀ :=
  exists_simplyTransitive_addAction_liftsOverBaseOfBase hsq sq ci hA

/-- III.5.4, last assertion, for arbitrary schemes: with the notation of
`exists_simplyTransitive_addAction_relativeExtensions`, if `gₙ` has a global extension
`b : Yₙ₊₁ ⟶ Xₙ₊₁`, the set of all global extensions is a principal homogeneous space under the
group `H⁰(Yₙ, 𝒢)` of global sections of `𝒢 = ℋom_{𝒪_{Yₙ}}(gₙ^* Ω_{Xₙ/Sₙ}, 𝒞_{Yₙ/Yₙ₊₁})`.

No smoothness is needed for this assertion. The obstruction class in `H¹(Y₀, 𝒢)` of III.5.4 is
not constructed, and `𝒢` is not rewritten as `g₀^* 𝔤_{X₀/S₀} ⊗ gr^{n+1}`. -/
theorem exists_simplyTransitive_addAction_globalRelativeExtensions (hsq : i.ker ^ 2 = ⊥)
    (sq : IsPullback j h h' k) (ci : i ≫ p' = (g ≫ h) ≫ k)
    {b : Y' ⟶ X'} (hb₁ : b ≫ h' = p') (hb₂ : i ≫ b = g ≫ j) :
    ∃ act : deformationHomSections i g h ⊤ →
        liftsOverBase i j p' h' g ⊤ → liftsOverBase i j p' h' g ⊤,
      (∀ c : liftsOverBase i j p' h' g ⊤, act 0 c = c) ∧
        (∀ (θ η : deformationHomSections i g h ⊤) (c : liftsOverBase i j p' h' g ⊤),
          act (θ + η) c = act θ (act η c)) ∧
          ∀ c₀ c₁ : liftsOverBase i j p' h' g ⊤, ∃! θ : deformationHomSections i g h ⊤,
            act θ c₀ = c₁ :=
  exists_simplyTransitive_addAction_liftsOverBaseOfGlobalLift hsq sq ci hb₁ hb₂

end Relative

end SGA.SGA1.ExposeIII
