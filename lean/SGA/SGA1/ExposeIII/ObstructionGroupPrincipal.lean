/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeIII.ExtensionObstruction
import SGA.SGA1.ExposeIII.PicardLifting
import SGA.Foundations.QuasiCoherent.InternalHomClosedPushforward

/-!
# The group `𝒢` of III.5 when the conormal sheaf is a structure sheaf

SGA 1 III.5.3–III.5.6: for `Yₙ ⊆ Yₙ₊₁` and `gₙ : Yₙ → X`, the sheaf of extensions of `gₙ` is a
torsor under `𝒢 = ℋom(gₙ^* Ω_{X/S}, 𝒞_{Yₙ/Yₙ₊₁})`, and SGA rewrites it as
`𝒢ₙ = g₀^* 𝔤_{X₀/S₀} ⊗ gr^{n+1}`; for `Y` flat with free `gr^{n+1}` of rank `r`, `𝒞_{Yₙ/Yₙ₊₁}` is
`𝒪_{Y₀}^r` and `Hⁱ(Yₙ₊₁, 𝒢ₙ) = Hⁱ(Y₀, 𝒢₀)^r`.

This file proves the rank-one case of that identification, for an arbitrary first-order
thickening `u : Z ⟶ Z'` whose conormal sheaf is the direct image `ι_* N` of a module on a closed
subscheme `ι : W ⟶ Z`:

* `extensionGroupSheafIso`: the obstruction group `u_* 𝒢` of `ExtensionObstruction.lean` is
  `(ι ≫ u)_* ℋom(g₀^* Ω_{X/S}, N)`, for `g₀ = ι ≫ h` (`h : Z ⟶ X` the morphism to extend);
* `sheafHAddEquiv_extensionGroupSheaf`: hence `Hⁿ(Z', u_* 𝒢) ≅ Hⁿ(W, ℋom(g₀^* Ω_{X/S}, N))`;
* `exists_extension_of_conormalSheafIso`, `eq_of_conormalSheafIso`: the extension of `h` to `Z'`
  exists if `H¹(W, ℋom(g₀^* Ω, N)) = 0` (`X` smooth over `S`) and is unique if
  `H⁰(W, ℋom(g₀^* Ω, N)) = 0`;
* `conormalSheafIsoOfPrincipal`: the hypothesis holds with `N = 𝒪_W` for the principal thickenings
  of `PicardLifting.lean` (`Z'` cut out in an ambient scheme by one more section `a`, whose
  annihilator is the ideal of `W`).

`FlatThickeningExtension.lean` refines `Yₙ ⊆ Yₙ₊₁` into such principal steps, one for each basis
vector of `gr^{n+1}`, instead of identifying `𝒞_{Yₙ/Yₙ₊₁}` with `𝒪_{Y₀}^r` (the device of
`PicardLifting.lean`).
-/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace
open RingedSpaceModuleAdjunction Stacks.Cohomology.SheafTorsor

namespace SGA.SGA1.ExposeIII

attribute [local implicit_reducible]
  TopCat.Sheaf
  structureSheafRing
  SheafOfModules.toSheaf

attribute [local instance] Stacks.Thickenings.hasExtAbelianSheaf

section Group

variable {S X Z Z' W : Scheme.{u}} (f : X ⟶ S) (u : Z ⟶ Z') [IsClosedImmersion u] (h : Z ⟶ X)
  (ι : W ⟶ Z) (N : W.Modules)

/-- III.5.3–III.5.4, the group `𝒢` for a conormal sheaf which is a direct image: if
`𝒞_{Z/Z'} ≅ ι_* N` for `ι : W ⟶ Z`, the obstruction group `u_* ℋom(h^* Ω_{X/S}, 𝒞_{Z/Z'})` is
`(ι ≫ u)_* ℋom((ι ≫ h)^* Ω_{X/S}, N)`, for any internal hom `H₀` of the last pair. In SGA,
`W = Y₀`, `N = 𝒪_{Y₀}` (or `gr^{n+1} ⊗ 𝒪_{Y₀}`), and the right side is `g₀^* 𝔤 ⊗ gr^{n+1}`. -/
noncomputable def extensionGroupSheafIso
    (e : Stacks.Conormal.conormalSheaf u ≅ (Scheme.Modules.pushforward ι).obj N)
    (H₀ : SheafHom W.sheaf
      ((Scheme.Modules.pullback (ι ≫ h)).obj (Scheme.Hom.relativeDifferentials f)) N) :
    extensionGroupSheaf f u h ≅
      (SheafOfModules.toSheaf Z'.ringCatSheaf).obj
        ((Scheme.Modules.pushforward (ι ≫ u)).obj H₀.obj) :=
  (SheafOfModules.toSheaf Z'.ringCatSheaf).mapIso
    ((Scheme.Modules.pushforward u).mapIso
      (AlgebraicGeometry.SheafHom.objIsoOfIsoRight e (extensionSheafHom f u h)
          (Stacks.SheafOfModules.canonicalSheafHom _ _) ≪≫
        AlgebraicGeometry.SheafHom.objIsoPushforward ι _ N _
          (Stacks.SheafOfModules.canonicalSheafHom _ N) ≪≫
        (Scheme.Modules.pushforward ι).mapIso
          (AlgebraicGeometry.SheafHom.objIsoOfIsoLeft
            ((Scheme.Modules.pullbackComp ι h).app _) _ H₀)) ≪≫
      (Scheme.Modules.pushforwardComp ι u).app H₀.obj)

/-- III.5.4, the cohomology of `𝒢` for a conormal sheaf which is a direct image along a closed
immersion: `Hⁿ(Z', u_* 𝒢) ≅ Hⁿ(W, ℋom((ι ≫ h)^* Ω_{X/S}, N))`. -/
noncomputable def sheafHAddEquiv_extensionGroupSheaf [IsClosedImmersion (ι ≫ u)]
    (e : Stacks.Conormal.conormalSheaf u ≅ (Scheme.Modules.pushforward ι).obj N)
    (H₀ : SheafHom W.sheaf
      ((Scheme.Modules.pullback (ι ≫ h)).obj (Scheme.Hom.relativeDifferentials f)) N) (n : ℕ) :
    CategoryTheory.Sheaf.H.{u} (extensionGroupSheaf f u h) n ≃+
      CategoryTheory.Sheaf.H.{u} ((SheafOfModules.toSheaf W.ringCatSheaf).obj H₀.obj) n :=
  (Stacks.Thickenings.cohomologyEquivOfIso (extensionGroupSheafIso f u h ι N e H₀) n).trans
    (Stacks.Cohomology.ClosedImmersion.sheafHAddEquivPushforward (ι ≫ u) H₀.obj n).symm

/-- The global sections of `u_* 𝒢` are those of `ℋom((ι ≫ h)^* Ω_{X/S}, N)`. -/
noncomputable def extensionGroupSheafTopEquiv
    (e : Stacks.Conormal.conormalSheaf u ≅ (Scheme.Modules.pushforward ι).obj N)
    (H₀ : SheafHom W.sheaf
      ((Scheme.Modules.pullback (ι ≫ h)).obj (Scheme.Hom.relativeDifferentials f)) N) :
    (extensionGroupSheaf f u h).presheaf.obj (op ⊤) ≃ H₀.obj.val.obj (op ⊤) :=
  ((sheafSections (Opens.grothendieckTopology Z'.carrier) AddCommGrpCat.{u}).obj (op ⊤)).mapIso
    (extensionGroupSheafIso f u h ι N e H₀) |>.addCommGroupIsoToAddEquiv.toEquiv

/-- III.5.4, the obstruction group vanishes: if `𝒞_{Z/Z'} ≅ ι_* N` for a closed immersion
`ι ≫ u`, and `H¹(W, ℋom((ι ≫ h)^* Ω_{X/S}, N)) = 0`, then `H¹(Z', u_* 𝒢) = 0`. -/
theorem isZero_sheafCohomologyOne_extensionGroupSheaf [IsClosedImmersion (ι ≫ u)]
    (e : Stacks.Conormal.conormalSheaf u ≅ (Scheme.Modules.pushforward ι).obj N)
    (H₀ : SheafHom W.sheaf
      ((Scheme.Modules.pullback (ι ≫ h)).obj (Scheme.Hom.relativeDifferentials f)) N)
    (h1 : ∀ y : CategoryTheory.Sheaf.H.{u} ((SheafOfModules.toSheaf W.ringCatSheaf).obj H₀.obj) 1,
      y = 0) :
    IsZero (sheafCohomologyOne.{u, u} Z'.carrier (extensionGroupSheaf f u h)) := by
  refine (Stacks.Thickenings.sheafCohomologyOneExtEquiv Z'.carrier _).isZero_iff.mpr ?_
  refine AddCommGrpCat.isZero_iff_subsingleton.mpr ⟨fun a b ↦ ?_⟩
  refine (sheafHAddEquiv_extensionGroupSheaf f u h ι N e H₀ 1).injective ?_
  rw [h1 (sheafHAddEquiv_extensionGroupSheaf f u h ι N e H₀ 1 a),
    h1 (sheafHAddEquiv_extensionGroupSheaf f u h ι N e H₀ 1 b)]

/-- III.5.4, existence of the extension, when the conormal sheaf is a direct image: let
`f : X ⟶ S` be smooth, `u : Z ⟶ Z'` a closed immersion of `S`-schemes with ideal of square zero,
`h : Z ⟶ X` an `S`-morphism, and assume `𝒞_{Z/Z'} ≅ ι_* N` for a closed immersion
`ι ≫ u : W ⟶ Z'`. If `H¹(W, ℋom((ι ≫ h)^* Ω_{X/S}, N)) = 0`, `h` extends to an `S`-morphism
`Z' ⟶ X`. -/
theorem exists_extension_of_conormalSheafIso [Smooth f] (p' : Z' ⟶ S) (hsq : u.ker ^ 2 = ⊥)
    (hh : h ≫ f = u ≫ p') [IsClosedImmersion (ι ≫ u)]
    (e : Stacks.Conormal.conormalSheaf u ≅ (Scheme.Modules.pushforward ι).obj N)
    (H₀ : SheafHom W.sheaf
      ((Scheme.Modules.pullback (ι ≫ h)).obj (Scheme.Hom.relativeDifferentials f)) N)
    (h1 : ∀ y : CategoryTheory.Sheaf.H.{u} ((SheafOfModules.toSheaf W.ringCatSheaf).obj H₀.obj) 1,
      y = 0) :
    ∃ g : Z' ⟶ X, g ≫ f = p' ∧ u ≫ g = h :=
  exists_extension_of_isZero_sheafCohomologyOne f p' u h hsq hh
    (isZero_sheafCohomologyOne_extensionGroupSheaf f u h ι N e H₀ h1)

/-- III.5.4, uniqueness of the extension, when the conormal sheaf is a direct image: with the
notation of `exists_extension_of_conormalSheafIso` (no smoothness needed), if
`H⁰(W, ℋom((ι ≫ h)^* Ω_{X/S}, N)) = 0`, two `S`-morphisms `Z' ⟶ X` extending `h` are equal. -/
theorem eq_of_conormalSheafIso (p' : Z' ⟶ S) (hsq : u.ker ^ 2 = ⊥)
    (e : Stacks.Conormal.conormalSheaf u ≅ (Scheme.Modules.pushforward ι).obj N)
    (H₀ : SheafHom W.sheaf
      ((Scheme.Modules.pullback (ι ≫ h)).obj (Scheme.Hom.relativeDifferentials f)) N)
    (h0 : Subsingleton (H₀.obj.val.obj (op ⊤))) {g g' : Z' ⟶ X} (hg : g ≫ f = p')
    (hg' : g' ≫ f = p') (hug : u ≫ g = h) (hug' : u ≫ g' = h) : g = g' := by
  have : Subsingleton ((extensionGroupSheaf f u h).presheaf.obj (op ⊤)) :=
    (extensionGroupSheafTopEquiv f u h ι N e H₀).subsingleton
  let b : Stacks.Smooth.LiftSet f u h p' ⊤ := ⟨(⊤ : Z'.Opens).ι ≫ g, by
    rw [Category.assoc, hg], by rw [← Category.assoc, morphismRestrict_ι, Category.assoc, hug]⟩
  let c : Stacks.Smooth.LiftSet f u h p' ⊤ := ⟨(⊤ : Z'.Opens).ι ≫ g', by
    rw [Category.assoc, hg'], by rw [← Category.assoc, morphismRestrict_ι, Category.assoc, hug']⟩
  obtain ⟨σ, hσ, -⟩ := existsUnique_extensionAct_eq f p' u h hsq ⊤ b c
  rw [Subsingleton.elim σ 0, extensionAct_zero] at hσ
  exact (cancel_epi (⊤ : Z'.Opens).ι).mp (congrArg Subtype.val hσ)

end Group

section Principal

variable {Y Z Z₁ Z₀ : Scheme.{u}}

/-- The conormal sheaf of a principal thickening (the setting of
`isFirstOrderThickening_and_nonempty_idealSheafIso_of_principal`): if `Z₁ ⊆ Z ⊆ Y` with the ideal
of `Z₁` that of `Z` plus `(a)`, and `w ≫ u : Z₀ ⟶ Z` a closed subscheme whose ideal is the
annihilator of `a` modulo the ideal of `Z`, then `Z₁ ⊆ Z` is a first-order thickening and
`𝒞_{Z₁/Z} ≅ w_* 𝒪_{Z₀}`. -/
theorem nonempty_conormalSheafIso_of_principal (ι : Z ⟶ Y) [IsClosedImmersion ι]
    (u : Z₁ ⟶ Z) [IsClosedImmersion u] (w : Z₀ ⟶ Z₁) [IsClosedImmersion (w ≫ u)]
    (a : Γ(Y, ⊤))
    (hu : ∀ U : Y.affineOpens,
      (u ≫ ι).ker.ideal U = ι.ker.ideal U ⊔ Ideal.span {Stacks.Thickenings.globalRestrict Y a U.1})
    (hv : ∀ (U : Y.affineOpens) (x : Γ(Y, U.1)),
      Stacks.Thickenings.globalRestrict Y a U.1 * x ∈ ι.ker.ideal U ↔ x ∈ ((w ≫ u) ≫ ι).ker.ideal U)
    (ha : ∀ U : Y.affineOpens,
      Stacks.Thickenings.globalRestrict Y a U.1 ∈ ((w ≫ u) ≫ ι).ker.ideal U) :
    u.ker ^ 2 = ⊥ ∧ Nonempty (Stacks.Conormal.conormalSheaf u ≅
      (Scheme.Modules.pushforward w).obj (SheafOfModules.unit Z₀.ringCatSheaf)) := by
  obtain ⟨hfo, ⟨e⟩⟩ :=
    isFirstOrderThickening_and_nonempty_idealSheafIso_of_principal ι u (w ≫ u) a hu hv ha
  exact ⟨hfo.2, ⟨Scheme.Hom.conormalSheafIsoPushforward u hfo.2 w _ e⟩⟩

end Principal

end SGA.SGA1.ExposeIII
