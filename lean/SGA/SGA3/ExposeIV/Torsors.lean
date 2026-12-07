/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.GroupScheme.Quotient
import SGA.SGA1.ExposeXI.PrincipalBundle
import StacksFrontier.AlgebraicGeometry.GroupScheme.OverField.Action
import StacksFrontier.AlgebraicGeometry.GroupScheme.OverField.Torsor

/-!
# SGA 3, Exposé IV, §5.1: principal homogeneous bundles

SGA's actions are on the right; ours are on the left, as in mathlib (pass from one to the other by
`g ↦ g⁻¹`).

* 5.1.0, 5.1.1, 5.1.4, 5.1.5 (Stacks 0498–049A).
* 5.1.6, (i) ⇔ (ii), for the fpqc topology and `G` flat and quasi-compact over `S` (SGA 1 XI.4.2).
* 5.1.7, for the fppf topology: an fppf quotient (`IsFppfQuotient`) is the quotient by a free
  action, and it has the universal property of the quotient sheaf.

Missing: 5.1.2, 5.1.3, 5.1.6 (iii), (iv), 5.1.7 (i) ⇒ (ii) in general, 5.1.8, and quotients of
sheaves of groups (5.2, 5.3).
-/

universe w v u

open CategoryTheory Limits Opposite MonoidalCategory CartesianMonoidalCategory MonObj
  AlgebraicGeometry

namespace SGA.SGA3.ExposeIV

section General

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] (G X : C) [GrpObj G]
  [ModObj G X]

/-- IV.5.1.0: `X` is formally principal homogeneous under `G` (`G × X ⟶ X × X`,
`(g, x) ↦ (g • x, x)`, is an isomorphism) iff `G(T)` acts simply transitively on `X(T)`, whenever
`X(T)` is not empty, for every `T`. -/
theorem isFormallyPrincipalHomogeneous_iff :
    IsPseudoTorsor G X ↔ ∀ (T : C) (x y : T ⟶ X), ∃! g : T ⟶ G, g • x = y :=
  isPseudoTorsor_iff_forall_existsUnique_smul G X

/-- IV.5.1.4: a formally principal homogeneous object is trivial iff it has a section. -/
theorem isTrivial_iff_nonempty_section (h : IsPseudoTorsor G X) :
    IsTrivialPseudoTorsor G X ↔ Nonempty (𝟙_ C ⟶ X) := isTrivial_iff_exists_globalSection G X h

end General

section Schemes

variable {S : Scheme.{u}} {H X Q : Over S} [GrpObj H] [ModObj H X]

/-- IV.5.1.5, for schemes and the fpqc topology: principal homogeneous bundles. -/
alias IsFpqcTorsor := AlgebraicGeometry.IsFpqcTorsor

/-- IV.5.1.5, for schemes and the fppf topology: principal homogeneous bundles. -/
alias IsFppfTorsor := AlgebraicGeometry.IsFppfTorsor

/-- IV.5.1.6, (i) ⇔ (ii), for the fpqc topology: let `G` be flat and quasi-compact over `S`. Then
`P` is a principal homogeneous bundle under `G` iff it is formally principal homogeneous and
faithfully flat and quasi-compact over `S`. -/
alias isPrincipalBundle_iff := SGA.SGA1.ExposeXI.isPrincipalBundle_iff

variable {q : X ⟶ Q}

/-- IV.5.1.7, (ii) ⇒ (i), freeness: if `X ⟶ Q` is an fppf quotient by `H`, then `H` acts freely. -/
theorem isFreeAction_of_isFppfQuotient (h : IsFppfQuotient H q) : IsFreeAction H X := by
  rw [isFreeAction_iff_mono_leftSMul]
  refine ⟨fun {Z} a b hab ↦ h.isPullback.hom_ext ?_ ?_⟩
  · rw [← ModObj.leftSMul_fst, reassoc_of% hab]
  · rw [← ModObj.leftSMul_snd, reassoc_of% hab]

/-- IV.5.1.7, (i): the action of `H` on `X` is effective: an fppf quotient by `H` is the cokernel
of the action and the projection `H ×_S X ⇉ X` in `Sch/S`. -/
noncomputable def isColimitOfIsFppfQuotient (h : IsFppfQuotient H q) :
    IsColimit (Cofork.ofπ q h.w) := h.isColimit

/-- IV.4.6.5, IV.5.1.7: an fppf quotient by `H` represents the fppf quotient sheaf: a section over
`X` of an fppf sheaf which is invariant under `H` comes from a unique section over `Q`. -/
theorem existsUnique_section_of_isFppfQuotient (h : IsFppfQuotient H q)
    {F : (Over S)ᵒᵖ ⥤ Type w} (hF : Presieve.IsSheaf (Scheme.fppfTopology.over S) F)
    (s : F.obj (op X)) (hs : F.map γ[H,X].op s = F.map (snd H X).op s) :
    ∃! t : F.obj (op Q), F.map q.op t = s := h.existsUnique_map_eq hF s hs

end Schemes

end SGA.SGA3.ExposeIV
