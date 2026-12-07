/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeIII.ExtensionObstruction
import SGA.SGA1.ExposeIII.FormalIsomorphismFlat
import SGA.SGA1.ExposeIII.AutomorphismsThickening
import StacksFrontier.AlgebraicGeometry.Thickenings.BaseChange

/-!
# Uniqueness of smooth infinitesimal lifts (III.6.7, III.6.10)

SGA 1 III.6.7: if `H²(X₀, 𝒢) = 0`, a smooth `Sₙ₊₁`-scheme `Xₙ₊₁` reducing to `Xₙ` exists, and it
is unique up to isomorphism if moreover `H¹(X₀, 𝒢) = 0`. III.6.10: the same for the formal
scheme obtained step by step.

This file proves the uniqueness halves, for arbitrary schemes (no separatedness, no affine
cover):

* `exists_iso_of_isZero_sheafCohomologyOne`: two flat lifts `X`, `X'` of `X₀` across a first
  order thickening `S₀ ⊆ S`, with `X'` smooth, are isomorphic over `S` by an isomorphism inducing
  the identity on `X₀`, as soon as the group of III.5.4 attached to `X₀ ⟶ X'` along `X₀ ⊆ X` has
  vanishing `H¹`. The proof is III.5.4 (`exists_extension_of_isZero_sheafCohomologyOne`) followed
  by III.4.2 (`isIso_of_isPullback`), which is how SGA reads III.6.2.
* `exists_isoSeq_of_smooth_formal_lifts`: III.6.10, uniqueness, over a noetherian local ring
  with `𝓘 = 𝔪`, from III.5.8 (`exists_isoSeq_of_flat`).

The existence half of III.6.7 is in `SmoothLiftExistence.lean` (Čech route of III.6.3, with the
identification of the band with a quasi-coherent module as a hypothesis).
-/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Stacks.Cohomology.SheafTorsor

namespace SGA.SGA1.ExposeIII

/-- III.6.7 (uniqueness), for arbitrary schemes: let `S` be locally noetherian, `j : S₀ ⟶ S` a
closed immersion whose ideal has square zero (SGA: `Sₙ ⊆ Sₙ₊₁`), `X₀` an `S₀`-scheme and
`X`, `X'` two `S`-schemes reducing to `X₀` (cartesian squares `k`, `k'`), with `X` flat and `X'`
smooth over `S`. If `H¹(X, k_* 𝒢) = 0` for `𝒢 = ℋom(k'^* Ω_{X'/S}, 𝒞_{X₀/X})`, there is an
isomorphism `X ≅ X'` over `S` inducing the identity on `X₀`.

Differences from SGA: SGA writes `𝒢 = 𝔤_{X₀/S₀} ⊗ gr^{n+1}` and takes `H¹` on `X₀`. Here `𝒢` is the
group of III.5.4 for the morphism `k' : X₀ ⟶ X'` along `X₀ ⊆ X`; it is isomorphic to SGA's
(`k'^* Ω_{X'/S} = Ω_{X₀/S₀}` by base change, `𝒞_{X₀/X} = f₀^* 𝒞_{S₀/S}` by flatness), but that
identification is not formalized in this generality (see `ObstructionGroupFree.lean` over a local
ring). `H¹` is `sheafCohomologyOne` of the pushforward to `X` (`k` is a homeomorphism). `X` need
only be flat. The closed immersion instance on `k` follows from `hk`. -/
theorem exists_iso_of_isZero_sheafCohomologyOne {S S₀ X₀ X X' : Scheme.{u}}
    [IsLocallyNoetherian S] (j : S₀ ⟶ S) [IsClosedImmersion j] (hj : j.ker ^ 2 = ⊥)
    (f₀ : X₀ ⟶ S₀) (f : X ⟶ S) [Flat f] (f' : X' ⟶ S) [Smooth f'] {k : X₀ ⟶ X}
    [IsClosedImmersion k] {k' : X₀ ⟶ X'} (hk : IsPullback k f₀ f j)
    (hk' : IsPullback k' f₀ f' j)
    (h : IsZero (sheafCohomologyOne.{u, u} X.carrier (extensionGroupSheaf f' k k'))) :
    ∃ e : X ≅ X', e.hom ≫ f' = f ∧ k ≫ e.hom = k' := by
  have hjs : Function.Surjective j :=
    (Stacks.Thickenings.IsFirstOrderThickening.isThickening ⟨inferInstance, hj⟩).2
  have hk2 : k.ker ^ 2 = ⊥ :=
    Stacks.Thickenings.ker_pow_eq_bot_of_isPullback hk inferInstance hj
  obtain ⟨g, hg₁, hg₂⟩ := exists_extension_of_isZero_sheafCohomologyOne f' f k k' hk2
    (by rw [hk'.w, hk.w]) h
  have : IsIso g := isIso_of_comp_eq_of_isPullback hjs hk hk' g hg₁ hg₂
  exact ⟨asIso g, hg₁, hg₂⟩

section Formal

variable {A : Type u} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
  {X Y : ℕ → Scheme.{u}} {p : ∀ n, X n ⟶ adicThickening A (IsLocalRing.maximalIdeal A) n}
  {q : ∀ n, Y n ⟶ adicThickening A (IsLocalRing.maximalIdeal A) n}
  {iX : ∀ n, X n ⟶ X (n + 1)} {iY : ∀ n, Y n ⟶ Y (n + 1)}

/-- III.6.10 (uniqueness): let `A` be a noetherian local ring with residue field `k` and
`Sₙ = Spec (A ⧸ 𝔪ⁿ⁺¹)`. Two formal schemes `𝔛 = (Xₙ)`, `𝔜 = (Yₙ)` smooth over `Spf A` (towers of
smooth `Sₙ`-schemes with cartesian transition squares) reducing to the same `X₀` (an isomorphism
`e₀ : Y₀ ≅ X₀` over `k`) are isomorphic, compatibly with `e₀`, if `H¹(X₀, 𝔤_{X₀/k}) = 0`.

Differences from SGA: SGA's III.6.10 is stated over an affine `S` with an ideal `𝓘` whose graded
pieces are locally free; here `S = Spec A` with `A` local noetherian and `𝓘 = 𝔪` (the case used
in III.7). `𝔜` need only be flat. This is III.5.8 (`exists_isoSeq_of_flat`) read as the
uniqueness statement of III.6.10. -/
theorem exists_isoSeq_of_smooth_formal_lifts
    (hX : ∀ n, IsPullback (iX n) (p n) (p (n + 1))
      (adicThickeningSucc A (IsLocalRing.maximalIdeal A) n))
    (hY : ∀ n, IsPullback (iY n) (q n) (q (n + 1))
      (adicThickeningSucc A (IsLocalRing.maximalIdeal A) n))
    [∀ n, Smooth (p n)] [∀ n, Flat (q n)]
    (h1 : ∀ y : CategoryTheory.Sheaf.H.{u}
      ((SheafOfModules.toSheaf (X 0).ringCatSheaf).obj (tangentSheafHom (p 0)).obj) 1, y = 0)
    (e₀ : Y 0 ≅ X 0) (he₀ : e₀.hom ≫ p 0 = q 0) :
    ∃ e : ∀ n, Y n ≅ X n, e 0 = e₀ ∧ (∀ n, (e n).hom ≫ p n = q n) ∧
      ∀ n, iY n ≫ (e (n + 1)).hom = (e n).hom ≫ iX n :=
  exists_isoSeq_of_flat hX hY h1 e₀ he₀

end Formal

end SGA.SGA1.ExposeIII
