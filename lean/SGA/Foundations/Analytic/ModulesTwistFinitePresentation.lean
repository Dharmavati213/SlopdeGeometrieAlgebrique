/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Analytic.ModulesTwist
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.LocalOnCover.FinitePresentationSlice
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.LocalOnCover.FiniteType
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.ModuleTypesUnderEquivalence

/-!
# Twists of finitely presented modules on a locally ringed space

For a line cocycle `𝓛` on a locally ringed space `X` (`SGA.Foundations.Analytic.ModulesTwist`)
and an `𝒪_X`-module `M`, the twist `M ⊗ 𝓛^{⊗n}` is isomorphic to `M` on every open `W ⊆ Uₖ`
(`twistOverIso`, on the slice site over `W`). Finite presentation and finite type are local on a
covering family (Stacks 03DN, `Stacks.SheafOfModules.isFinitePresentation_iff_exists_cover_…`)
and stable under restriction to a slice and under isomorphism, so twists of finitely presented
(resp. finite type) modules are finitely presented (resp. of finite type):
`isFinitePresentation_twist`, `isFiniteType_twist`.

This is the locally ringed space version of `Scheme.LineBundle.isQuasicoherent_twist`.
References: EGA 0_I 5.4; Hartshorne II.5; Stacks Project, Tag 03DN.
-/

set_option backward.isDefEq.respectTransparency false

universe u

open CategoryTheory TopologicalSpace Opposite

namespace AlgebraicGeometry.LocallyRingedSpace.LineCocycle

variable {X : LocallyRingedSpace.{u}} (𝓛 : X.LineCocycle)

/-- On the slice site over an open `W ⊆ Uₖ`, the twist `M ⊗ 𝓛^{⊗n}` is isomorphic to `M`, by the
`k`-th trivialization (`twistEquiv`). -/
noncomputable def twistOverIso (k : 𝓛.ι) {W : Opens X.carrier} (hW : W ≤ 𝓛.U k)
    (M : X.Modules) (n : ℤ) :
    SheafOfModules.over (𝓛.twist M n) W ≅ SheafOfModules.over M W :=
  (SheafOfModules.fullyFaithfulForget _).preimageIso <|
    _root_.PresheafOfModules.isoMk
      (fun V ↦ (𝓛.twistEquiv (M := M) (n := n) k ((leOfHom V.unop.hom).trans hW)).toModuleIso)
      (fun V V' f ↦ by
        ext s
        exact 𝓛.twistToModule_twistResHom k ((leOfHom V.unop.hom).trans hW)
          (leOfHom f.unop.left) s)

/-- The twist of a finitely presented `𝒪_X`-module by a line cocycle is finitely presented
(EGA 0_I 5.4; locally ringed space version of `Scheme.LineBundle.isQuasicoherent_twist`). -/
theorem isFinitePresentation_twist (M : X.Modules) [M.IsFinitePresentation] (n : ℤ) :
    (𝓛.twist M n).IsFinitePresentation := by
  refine (Stacks.SheafOfModules.isFinitePresentation_iff_exists_cover_isFinitePresentation
    (𝓛.twist M n)).mpr ⟨𝓛.ι, 𝓛.U, (Opens.coversTop_iff _ _).mpr 𝓛.iSup_eq_top, fun k ↦ ?_⟩
  exact Stacks.SheafOfModules.Intrinsic.isFinitePresentation_of_iso.{u, u, u}
    (𝓛.twistOverIso k le_rfl M n).symm
    (Stacks.SheafOfModules.isFinitePresentation_over M inferInstance (𝓛.U k))

/-- The twist of an `𝒪_X`-module of finite type by a line cocycle is of finite type. -/
theorem isFiniteType_twist (M : X.Modules) [M.IsFiniteType] (n : ℤ) :
    (𝓛.twist M n).IsFiniteType := by
  refine (Stacks.SheafOfModules.isFiniteType_iff_exists_cover_isFiniteType
    (𝓛.twist M n)).mpr ⟨𝓛.ι, 𝓛.U, (Opens.coversTop_iff _ _).mpr 𝓛.iSup_eq_top, fun k ↦ ?_⟩
  exact Stacks.SheafOfModules.Intrinsic.isFiniteType_of_iso.{u, u, u}
    (𝓛.twistOverIso k le_rfl M n).symm
    (Stacks.SheafOfModules.Site.isFiniteType_over_of_isFiniteType (M := M) (𝓛.U k)
      inferInstance)

end AlgebraicGeometry.LocallyRingedSpace.LineCocycle
