/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.CategoryTheory.Endomorphism
import SGA.SGA1.ExposeIII.Thickening
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.MapDerivationActionGlobalBase

/-!
# Automorphisms and isomorphisms of infinitesimal extensions (III.6.1, III.6.2)

SGA 1 III.6.1: let `Xₙ₊₁` over `Sₙ₊₁` reduce to `Xₙ` over `Sₙ`. The sheaf of
`Sₙ₊₁`-automorphisms of `Xₙ₊₁` inducing the identity on `Xₙ` is canonically isomorphic, as a sheaf
of groups, to `𝒢 = 𝔤_{X₀/S₀} ⊗ gr^{n+1}_𝓘(𝒪_S)`. III.6.2: for two smooth `Xₙ₊₁`, `X'ₙ₊₁` reducing
to `Xₙ`, the sheaf of `Sₙ₊₁`-isomorphisms inducing the identity on `Xₙ` is a principal homogeneous
sheaf under `𝒢`.

`Torsor.lean` and `Deformation.lean` prove the affine forms. Here, for arbitrary schemes and from
the Stacks Project in Lean (Tags 02H5, 0CK2,
`Stacks.Thickenings.derivationActionGlobalEquivOfBase`), we prove the statements on global
sections, with the group `Hom_{𝒪_{Xₙ}}(Ω_{Xₙ/Sₙ}, 𝒞_{Xₙ/Xₙ₊₁})` of global sections of
`ℋom(Ω_{Xₙ/Sₙ}, 𝒞_{Xₙ/Xₙ₊₁})`, where `𝒞_{Xₙ/Xₙ₊₁}` is the conormal sheaf (the ideal of `Xₙ` in
`Xₙ₊₁`, of square zero):

* `autThickeningEquivHom`: III.6.1, an isomorphism of groups;
* `thickeningHomEquivHom`: III.6.2, a bijection for every choice of base point (every
  `Sₙ₊₁`-morphism `Xₙ₊₁ ⟶ X'ₙ₊₁` inducing the identity on `Xₙ`);
* `thickeningHom_ext`: the corresponding uniqueness statement, the step of the uniqueness part of
  III.5.8.

What is not formalized: the identification of `ℋom(Ω_{Xₙ/Sₙ}, 𝒞_{Xₙ/Xₙ₊₁})` with
`𝔤_{X₀/S₀} ⊗ gr^{n+1}_𝓘(𝒪_S)` (which uses that `Xₙ₊₁` is smooth over `Sₙ₊₁`); the compatibility
with restriction to opens, i.e. the statements for sheaves (the results here apply to every open
subscheme of `Xₙ₊₁`). In III.6.2 the morphisms are isomorphisms by III.4.2
(`isIso_of_comp_eq_of_isPullback`), and they exist locally for smooth schemes by
`exists_iso_of_smooth` in `Thickening.lean`.
-/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Stacks.Thickenings

namespace SGA.SGA1.ExposeIII

section Hom

variable {X X' X'₂ Z Z' : Scheme.{u}} {i : X ⟶ X'} {i₂ : X ⟶ X'₂} {k : Z ⟶ Z'}
  [IsClosedImmersion i] [IsImmersion i₂] [IsImmersion k]
  {h : X ⟶ Z} {p : X' ⟶ Z'} {p₂ : X'₂ ⟶ Z'}

/-- III.6.2, on global sections, for arbitrary schemes: let `k : Sₙ ⟶ Sₙ₊₁` be an immersion,
`i : Xₙ ⟶ Xₙ₊₁` a closed immersion with ideal of square zero over it (`w`), and
`Xₙ = X'ₙ₊₁ ×_{Sₙ₊₁} Sₙ` (`sq₂`). For every `Sₙ₊₁`-morphism `b₀ : Xₙ₊₁ ⟶ X'ₙ₊₁` inducing the
identity on `Xₙ`, the set of all such morphisms is in bijection with
`Hom_{𝒪_{Xₙ}}(Ω_{Xₙ/Sₙ}, 𝒞_{Xₙ/Xₙ₊₁})`, by `θ ↦ θ ⬝ b₀` (Stacks Project, Tag 0CK2).

SGA's statement is that the sheaf of isomorphisms is principal homogeneous under
`𝒢 = 𝔤_{X₀/S₀} ⊗ gr^{n+1}`. This is its statement on global sections (it applies to every open
subscheme of `Xₙ₊₁`), with `ℋom(Ω_{Xₙ/Sₙ}, 𝒞_{Xₙ/Xₙ₊₁})` not identified with `𝒢`, for morphisms
rather than isomorphisms (they are isomorphisms when `Xₙ₊₁` is flat over a locally noetherian
`Sₙ₊₁`, by `isIso_of_comp_eq_of_isPullback`), and without the local existence (which uses
smoothness). Nothing is assumed smooth or flat here. -/
noncomputable def thickeningHomEquivHom (hsq : i.ker ^ 2 = ⊥) (w : i ≫ p = h ≫ k)
    (sq₂ : IsPullback i₂ h p₂ k) (b₀ : X' ⟶ X'₂) (hb₀ : b₀ ≫ p₂ = p) (hib₀ : i ≫ b₀ = i₂) :
    (Stacks.Smooth.pullbackCotangentSheaf h (𝟙 X) ⟶ conormalModules i) ≃
      {b : X' ⟶ X'₂ // b ≫ p₂ = p ∧ i ≫ b = i₂} :=
  (derivationActionGlobalEquivOfBase (a := 𝟙 X) (a' := b₀) hsq sq₂
    (by rw [Category.id_comp, w]) (by rw [Category.id_comp, hib₀]) hb₀).trans
    (Equiv.subtypeEquivRight fun b ↦ by rw [Category.id_comp])

/-- III.5.8, uniqueness, one step, for arbitrary schemes: with the notation of
`thickeningHomEquivHom`, if `Hom_{𝒪_{Xₙ}}(Ω_{Xₙ/Sₙ}, 𝒞_{Xₙ/Xₙ₊₁}) = 0`, two `Sₙ₊₁`-morphisms
`Xₙ₊₁ ⟶ X'ₙ₊₁` inducing the identity on `Xₙ` are equal.

In III.5.8 the hypothesis is `H⁰(X₀, 𝔤_{X₀/k}) = 0`, for formal schemes flat over a complete local
ring; the passage from that hypothesis to the vanishing of this group of homomorphisms
(`𝒞_{Xₙ/Xₙ₊₁} = 𝒪_{X₀} ⊗ 𝔪ⁿ⁺¹/𝔪ⁿ⁺²` by flatness) is not formalized here; `FormalUniqueness.lean`
does it for affine formal schemes. -/
theorem thickeningHom_ext (hsq : i.ker ^ 2 = ⊥) (w : i ≫ p = h ≫ k)
    (sq₂ : IsPullback i₂ h p₂ k)
    [Subsingleton (Stacks.Smooth.pullbackCotangentSheaf h (𝟙 X) ⟶ conormalModules i)]
    {b b' : X' ⟶ X'₂} (hb : b ≫ p₂ = p) (hib : i ≫ b = i₂) (hb' : b' ≫ p₂ = p)
    (hib' : i ≫ b' = i₂) : b = b' :=
  congrArg Subtype.val ((thickeningHomEquivHom hsq w sq₂ b hb hib).symm.injective
    (Subsingleton.elim (α := Stacks.Smooth.pullbackCotangentSheaf h (𝟙 X) ⟶ conormalModules i)
      ((thickeningHomEquivHom hsq w sq₂ b hb hib).symm ⟨b, hb, hib⟩)
      ((thickeningHomEquivHom hsq w sq₂ b hb hib).symm ⟨b', hb', hib'⟩)))

end Hom

/-- III.6.2, complement (III.4.2): if moreover `Sₙ₊₁` is locally noetherian, `k : Sₙ ⟶ Sₙ₊₁` is a
closed immersion with the same underlying space and `Xₙ₊₁` is flat over `Sₙ₊₁`, every
`Sₙ₊₁`-morphism `Xₙ₊₁ ⟶ X'ₙ₊₁` inducing the identity on `Xₙ` is an isomorphism, so that the set
described by `thickeningHomEquivHom` is the set of isomorphisms of SGA's statement. -/
theorem isIso_of_comp_eq_of_isPullback {X X' X'₂ Z Z' : Scheme.{u}} [IsLocallyNoetherian Z']
    {i : X ⟶ X'} {i₂ : X ⟶ X'₂} {k : Z ⟶ Z'} [IsClosedImmersion k] (hk : Function.Surjective k)
    {h : X ⟶ Z} {p : X' ⟶ Z'} {p₂ : X'₂ ⟶ Z'} [Flat p] (sq : IsPullback i h p k)
    (sq₂ : IsPullback i₂ h p₂ k) (b : X' ⟶ X'₂) (hb : b ≫ p₂ = p) (hib : i ≫ b = i₂) : IsIso b :=
  isIso_of_isPullback p p₂ k hk sq sq₂ b hb (𝟙 X) (by rw [Category.id_comp, hib])

section Aut

/-- The group of automorphisms of `X'` over `Z'` inducing the identity on `i : X ⟶ X'`. -/
def autThickening {X X' Z' : Scheme.{u}} (i : X ⟶ X') (p : X' ⟶ Z') : Subgroup (Aut X') where
  carrier := {e | e.hom ≫ p = p ∧ i ≫ e.hom = i}
  one_mem' := ⟨Category.id_comp p, Category.comp_id i⟩
  mul_mem' {e e'} he he' := by
    refine ⟨?_, ?_⟩
    · change (e'.hom ≫ e.hom) ≫ p = p
      rw [Category.assoc, he.1, he'.1]
    · change i ≫ e'.hom ≫ e.hom = i
      rw [← Category.assoc, he'.2, he.2]
  inv_mem' {e} he :=
    ⟨(Iso.inv_comp_eq (α := e)).mpr he.1.symm, (Iso.comp_inv_eq (α := e)).mpr he.2.symm⟩

variable {X X' Z Z' : Scheme.{u}} {i : X ⟶ X'} {k : Z ⟶ Z'} [IsClosedImmersion i] [IsImmersion k]
  {h : X ⟶ Z} {p : X' ⟶ Z'}

/-- The bijection of `thickeningHomEquivHom` for `X'ₙ₊₁ = Xₙ₊₁`, based at the identity. -/
noncomputable def selfMapEquiv (hsq : i.ker ^ 2 = ⊥) (sq : IsPullback i h p k) :
    (Stacks.Smooth.pullbackCotangentSheaf h (𝟙 X) ⟶ conormalModules i) ≃
      {b : X' ⟶ X' // b ≫ p = p ∧ i ≫ b = 𝟙 X ≫ i} :=
  derivationActionGlobalEquivOfBase (a := 𝟙 X) (a' := 𝟙 X') hsq sq
    (by rw [Category.id_comp, sq.w]) (by rw [Category.comp_id, Category.id_comp])
    (Category.id_comp p)

lemma selfMapEquiv_add (hsq : i.ker ^ 2 = ⊥) (sq : IsPullback i h p k)
    (θ η : Stacks.Smooth.pullbackCotangentSheaf h (𝟙 X) ⟶ conormalModules i) :
    (selfMapEquiv hsq sq (θ + η)).1 = (selfMapEquiv hsq sq θ).1 ≫ (selfMapEquiv hsq sq η).1 :=
  derivationActionGlobalEquivOfBase_comp hsq sq _ _ _ θ η

lemma selfMapEquiv_zero (hsq : i.ker ^ 2 = ⊥) (sq : IsPullback i h p k) :
    (selfMapEquiv hsq sq 0).1 = 𝟙 X' := by
  -- the identity is `E θ₀` for some `θ₀`, and `E (θ₀ + θ₀) = 𝟙 ≫ 𝟙 = E θ₀` forces `θ₀ = 0`
  obtain ⟨θ₀, hθ₀⟩ := (selfMapEquiv hsq sq).surjective
    ⟨𝟙 X', Category.id_comp p, by rw [Category.comp_id, Category.id_comp]⟩
  have h1 : (selfMapEquiv hsq sq θ₀).1 = 𝟙 X' := congrArg Subtype.val hθ₀
  have h2 : selfMapEquiv hsq sq (θ₀ + θ₀) = selfMapEquiv hsq sq θ₀ :=
    Subtype.ext (by rw [selfMapEquiv_add, h1, Category.id_comp])
  have h3 : θ₀ = 0 := by simpa using (selfMapEquiv hsq sq).injective h2
  rw [← h3, h1]

/-- The automorphism of `X'` attached to a homomorphism `θ : Ω_{X/Z} ⟶ 𝒞_{X/X'}`; its inverse is
attached to `-θ`. -/
noncomputable def autOfHom (hsq : i.ker ^ 2 = ⊥) (sq : IsPullback i h p k)
    (θ : Stacks.Smooth.pullbackCotangentSheaf h (𝟙 X) ⟶ conormalModules i) : autThickening i p :=
  ⟨{ hom := (selfMapEquiv hsq sq θ).1
     inv := (selfMapEquiv hsq sq (-θ)).1
     hom_inv_id := by rw [← selfMapEquiv_add, add_neg_cancel, selfMapEquiv_zero]
     inv_hom_id := by rw [← selfMapEquiv_add, neg_add_cancel, selfMapEquiv_zero] },
    (selfMapEquiv hsq sq θ).2.1, (selfMapEquiv hsq sq θ).2.2.trans (Category.id_comp i)⟩

/-- An automorphism of `X'` over `Z'` inducing the identity on `X`, as a self-map. -/
def selfMapOfAut (e : autThickening i p) : {b : X' ⟶ X' // b ≫ p = p ∧ i ≫ b = 𝟙 X ≫ i} :=
  ⟨e.1.hom, e.2.1, e.2.2.trans (Category.id_comp i).symm⟩

/-- III.6.1, on global sections, for arbitrary schemes: let `k : Sₙ ⟶ Sₙ₊₁` be an immersion and
`Xₙ = Xₙ₊₁ ×_{Sₙ₊₁} Sₙ` (`sq`), with `i : Xₙ ⟶ Xₙ₊₁` a closed immersion with ideal of square zero.
The group of `Sₙ₊₁`-automorphisms of `Xₙ₊₁` inducing the identity on `Xₙ` is isomorphic to the
additive group `Hom_{𝒪_{Xₙ}}(Ω_{Xₙ/Sₙ}, 𝒞_{Xₙ/Xₙ₊₁})`; in particular it is commutative
(Stacks Project, Tags 02H5 and 0CK2).

SGA's statement is an isomorphism of sheaves of groups with `𝒢 = 𝔤_{X₀/S₀} ⊗ gr^{n+1}_𝓘(𝒪_S)`.
This is its statement on global sections (it applies to every open subscheme of `Xₙ₊₁`); the
compatibility with restriction is not stated, and `ℋom(Ω_{Xₙ/Sₙ}, 𝒞_{Xₙ/Xₙ₊₁})` is not identified
with `𝒢` (the identification uses that `Xₙ₊₁` is smooth, or flat with `Ω` locally free). No
smoothness or flatness is needed for the statement proved here. -/
noncomputable def autThickeningEquivHom (hsq : i.ker ^ 2 = ⊥) (sq : IsPullback i h p k) :
    autThickening i p ≃*
      Multiplicative (Stacks.Smooth.pullbackCotangentSheaf h (𝟙 X) ⟶ conormalModules i) :=
  MulEquiv.symm (show Multiplicative
      (Stacks.Smooth.pullbackCotangentSheaf h (𝟙 X) ⟶ conormalModules i) ≃* autThickening i p from
    { toFun := fun θ ↦ autOfHom hsq sq θ.toAdd
      invFun := fun e ↦ Multiplicative.ofAdd ((selfMapEquiv hsq sq).symm (selfMapOfAut e))
      left_inv := fun θ ↦ congrArg Multiplicative.ofAdd
        ((Equiv.symm_apply_eq (selfMapEquiv hsq sq)).mpr (Subtype.ext rfl))
      right_inv := fun e ↦ Subtype.ext (Iso.ext
        (congrArg Subtype.val ((selfMapEquiv hsq sq).apply_symm_apply (selfMapOfAut e))))
      map_mul' := fun θ η ↦ by
        refine Subtype.ext (Iso.ext ?_)
        change (selfMapEquiv hsq sq (θ.toAdd + η.toAdd)).1 =
          (selfMapEquiv hsq sq η.toAdd).1 ≫ (selfMapEquiv hsq sq θ.toAdd).1
        rw [add_comm, selfMapEquiv_add] })

end Aut

end SGA.SGA1.ExposeIII
