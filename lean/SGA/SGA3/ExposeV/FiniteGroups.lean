/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeV.QuotientGluing

/-!
# SGA 3, Exposé V, Theorem 4.1 for finite constant groups

Let a finite group `G` act (on the right, by automorphisms `T g`) on a scheme `X`. The groupoid is
`X₁ = ∐_{g ∈ G} X ⇉ X = X₀`, with `d₁` the identity and `d₀` the map `T g` on the component `g`;
`d₁` is finite locally free, and `d₀ d₁⁻¹(x)` is the orbit of `x`. The action need not be free, so
the groupoid need not be an equivalence relation. V.4.1 (i)–(iii) is then SGA 1 V.1.8 and V.1.3.

Missing: the cokernel in the category of ringed spaces, openness of `p`, and (iii) at the points of
`X ×_Y X` which are not pairs of points of `X`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry SGA.SGA1.ExposeV

namespace SGA.SGA3.ExposeV

variable {G : Type u} {X Y : Scheme.{u}} {T : G → (X ⟶ X)} {p : X ⟶ Y}

/-- A cofork on the pair `∐_{g ∈ G} X ⇉ X` is a morphism invariant under all the `T g`. -/
lemma comp_π_eq (s : Cofork (Sigma.desc T) (Sigma.desc fun _ : G ↦ 𝟙 X)) (g : G) :
    T g ≫ s.π = s.π := by
  simpa using congrArg (Sigma.ι (fun _ : G ↦ X) g ≫ ·) s.condition

/-- The quotient of a scheme by a family of endomorphisms `T g` (SGA 1 V.1) is the cokernel of the
pair `∐_{g ∈ G} X ⇉ X` with components `T g` and the identity. -/
noncomputable def isColimitOfIsQuotientOfGroup (h : IsQuotient T p) :
    IsColimit (Cofork.ofπ (f := Sigma.desc T) (g := Sigma.desc fun _ : G ↦ 𝟙 X) p
      (Sigma.hom_ext _ _ fun g ↦ by simp [h.comp_eq g])) :=
  Cofork.IsColimit.mk _ (fun s ↦ h.desc s.π (comp_π_eq s))
    (fun s ↦ (h.existsUnique s.π (comp_π_eq s)).exists.choose_spec)
    fun s _ hm ↦ h.hom_ext
      (hm.trans (h.existsUnique s.π (comp_π_eq s)).exists.choose_spec.symm)

/-- V.4.1 (i)–(iii) for a finite group `G` acting on the right on `X` such that every orbit lies in
an affine open subset: there is a morphism `p : X ⟶ Y` which is the cokernel of `∐_{g ∈ G} X ⇉ X`
in the category of schemes, integral and surjective, whose fibres are the orbits of `G`. -/
theorem exists_quotient_of_finiteGroup [Group G] [Finite G] (hT : IsRightAction T)
    (hb : ∀ x, ∃ U : X.Opens, IsAffineOpen U ∧ ∀ g, T g x ∈ U) :
    ∃ (Y : Scheme.{u}) (p : X ⟶ Y), IsQuotient T p ∧ IsIntegralHom p ∧ Surjective p ∧
      ∀ x y : X, p x = p y ↔ ∃ g, T g x = y := by
  obtain ⟨Y, p, hTp, _, hsec⟩ := (isAdmissible_iff_forall_exists_isAffineOpen_orbit hT).mpr hb
  refine ⟨Y, p, isQuotient_of_sectionsAreInvariant hT fun U _ ↦ hsec U,
    isIntegralHom_of_sectionsAreInvariant hT fun U _ ↦ hsec U,
    surjective_of_sectionsAreInvariant hT hTp fun U _ ↦ hsec U,
    fun x y ↦ ⟨(surjective_and_orbit_of_sectionsAreInvariant hT fun U _ ↦ hsec U).2 x y, ?_⟩⟩
  rintro ⟨g, rfl⟩
  rw [← Scheme.Hom.comp_apply, hTp]

/-- V.4.1 (ii) for a finite group: if `X` is affine, so is the quotient. -/
theorem isAffine_quotient_of_finiteGroup [Group G] [Finite G] (hT : IsRightAction T)
    (h : IsQuotient T p) [IsAffine X] : IsAffine Y := isAffine_of_isQuotient hT h

end SGA.SGA3.ExposeV
