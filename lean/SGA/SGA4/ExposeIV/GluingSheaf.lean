/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA4.ExposeI.ProAdjoints
import SGA.SGA4.ExposeIV.CanonicalTopology
import SGA.SGA4.ExposeIV.GluedTopoi
import SGA.Foundations.Ind.Extension

/-!
# SGA 4 IV 9.6: the gluing sheaf

Let `U` and `F` be topoi. A gluing functor `ρ : U → F` is a left exact accessible functor (9.5.1).
It is the same thing as a functor that admits a pro-adjoint (`hasProAdjoint_iff_gluing`). Its
pro-adjoint is a functor `σ : F → Pro(U)` with `Hom(σ(Y), X) = Hom(Y, ρ(X))`. A functor `σ : F →
Pro(U)` comes from a gluing functor if and only if the presheaves `Y ↦ Hom(σ(Y), X)`, `X ∈ U`, are
sheaves for the canonical topology (`exists_gluing_iff_isSheaf`).

The last sentence of 9.6 says this with "sheaves with values in `Pro(U)°`" (II 6.1): this is
`exists_gluing_iff_isSheaf_op`, through `isSheaf_op_iff` (a pro-object is a cofiltered limit of
objects of `U`, so the sheaf condition for the representables `X ∈ U` is enough).
-/

universe w u u'

open CategoryTheory Limits Opposite

namespace SGA.SGA4.ExposeIV

variable {U : Type u} [Category.{w} U] [hU : IsTopos U] {F : Type u'} [Category.{w} F]
  [hF : IsTopos F]

/-- IV.9.6, first statement: a functor between topoi is a gluing functor (left exact and accessible)
if and only if it admits a pro-adjoint. -/
theorem hasProAdjoint_iff_gluing (ρ : U ⥤ F) :
    ρ.HasProAdjoint ↔ PreservesFiniteLimits ρ ∧ ρ.IsAccessible.{w} :=
  Functor.hasProAdjoint_iff hU.isGrothendieckTopos.exists_isCardinalLocallyPresentable
    hF.isGrothendieckTopos.exists_isCardinalLocallyPresentable

/-- The presheaf `Y ↦ Hom(σ(Y), X)` on `F`, for `σ : F → Pro(U)` and `X ∈ U`. -/
noncomputable abbrev gluingPresheaf (σ : F ⥤ Pro U) (X : U) : Fᵒᵖ ⥤ Type w :=
  σ.op ⋙ yoneda.obj (Pro.of.obj X)

/-- IV.9.6: the functor `σ : F → Pro(U)` is the pro-adjoint of `ρ : U → F`, that is, there is a
bijection `Hom(Y, ρ(X)) = Hom(σ(Y), X)`, natural in `X ∈ U` and `Y ∈ F`. -/
def IsProAdjointOf (σ : F ⥤ Pro U) (ρ : U ⥤ F) : Prop :=
  Nonempty (ρ ⋙ yoneda ≅ Pro.of ⋙ yoneda ⋙ (Functor.whiskeringLeft _ _ _).obj σ.op)

omit hU hF in
/-- A functor `σ : F → Pro(U)` is the pro-adjoint of some functor `ρ : U → F` if and only if the
presheaves `Y ↦ Hom(σ(Y), X)` are representable. -/
theorem exists_isProAdjointOf_iff (σ : F ⥤ Pro U) :
    (∃ ρ : U ⥤ F, IsProAdjointOf σ ρ) ↔ ∀ X : U, (gluingPresheaf σ X).IsRepresentable := by
  constructor
  · rintro ⟨ρ, ⟨e⟩⟩ X
    exact ⟨ρ.obj X, ⟨Functor.representableByEquiv.symm (e.app X)⟩⟩
  · intro h
    let G : U ⥤ Fᵒᵖ ⥤ Type w := Pro.of ⋙ yoneda ⋙ (Functor.whiskeringLeft _ _ _).obj σ.op
    have hG (X : U) : (yoneda (C := F)).essImage (G.obj X) := by
      obtain ⟨Y, ⟨r⟩⟩ := h X
      exact ⟨Y, ⟨Functor.representableByEquiv r⟩⟩
    exact ⟨Functor.essImage.liftFunctor G yoneda hG,
      ⟨Functor.essImage.liftFunctorCompIso G yoneda hG⟩⟩

omit hU hF in
/-- IV.9.6: if `σ` is the pro-adjoint of `ρ`, then `ρ` admits a pro-adjoint: it is a gluing functor.
-/
theorem IsProAdjointOf.hasProAdjoint {σ : F ⥤ Pro U} {ρ : U ⥤ F} (h : IsProAdjointOf σ ρ) :
    ρ.HasProAdjoint := by
  obtain ⟨e⟩ := h
  intro Y
  rw [Functor.isProRepresentable_iff_mem_essImage]
  refine ⟨op (σ.obj Y), ⟨NatIso.ofComponents (fun X ↦ ((e.app X).app (op Y)).symm) ?_⟩⟩
  intro X X' a
  ext b
  have := ConcreteCategory.congr_hom (NatTrans.congr_app (e.inv.naturality a) (op Y)) b
  exact this

/-- IV.9.6: a functor `σ : F → Pro(U)` comes from a gluing functor `ρ : U → F` if and only if for
all `X ∈ U` the presheaf `Y ↦ Hom(σ(Y), X)` is a sheaf for the canonical topology of `F`. -/
theorem exists_gluing_iff_isSheaf (σ : F ⥤ Pro U) :
    (∃ ρ : U ⥤ F, PreservesFiniteLimits ρ ∧ ρ.IsAccessible.{w} ∧ IsProAdjointOf σ ρ) ↔
      ∀ X : U, Presieve.IsSheaf (Sheaf.canonicalTopology F) (gluingPresheaf σ X) := by
  constructor
  · rintro ⟨ρ, -, -, h⟩ X
    have hX := (exists_isProAdjointOf_iff σ).1 ⟨ρ, h⟩ X
    exact Sheaf.isSheaf_of_isRepresentable _
  · intro h
    obtain ⟨ρ, hρ⟩ := (exists_isProAdjointOf_iff σ).2 fun X ↦ isRepresentable_of_isSheaf _ (h X)
    obtain ⟨h₁, h₂⟩ := (hasProAdjoint_iff_gluing ρ).1 hρ.hasProAdjoint
    exact ⟨ρ, h₁, h₂, hρ⟩

omit hU hF in
/-- IV.9.6: `ρ` is determined by `σ` up to isomorphism. -/
theorem nonempty_iso_of_isProAdjointOf {σ : F ⥤ Pro U} {ρ ρ' : U ⥤ F} (h : IsProAdjointOf σ ρ)
    (h' : IsProAdjointOf σ ρ') : Nonempty (ρ ≅ ρ') := by
  obtain ⟨e⟩ := h
  obtain ⟨e'⟩ := h'
  exact ⟨Functor.FullyFaithful.whiskeringRight Yoneda.fullyFaithful U |>.preimageIso
    (X := ρ) (Y := ρ') (e ≪≫ e'.symm)⟩

omit hU hF in
/-- `Y ↦ Hom(σ(Y), Z)` for a pro-object `Z`. -/
noncomputable abbrev proPresheaf (σ : F ⥤ Pro U) : Pro U ⥤ Fᵒᵖ ⥤ Type w :=
  yoneda ⋙ (Functor.whiskeringLeft _ _ _).obj σ.op

omit hU hF in
/-- The presheaf `Y ↦ Hom(σ(Y), Z)` is the presheaf of mathlib's sheaf condition for `σ.op`, with
values in `Pro(U)°`, at the object `Z`. -/
noncomputable def coyonedaOpIso (σ : F ⥤ Pro U) (Z : Pro U) :
    σ.op ⋙ coyoneda.obj (op (op Z)) ≅ (proPresheaf σ).obj Z :=
  NatIso.ofComponents (fun Y ↦ Equiv.toIso (opEquiv (op Z) (op (σ.obj Y.unop))))
    fun _ ↦ rfl

omit hU hF in
/-- **IV.9.6**, the last sentence in SGA's words: `σ : F → Pro(U)` is a sheaf with values in
`Pro(U)°` (II 6.1, for the canonical topology of `F`) iff the presheaves `Y ↦ Hom(σ(Y), X)`,
`X ∈ U`, are sheaves: a pro-object is a cofiltered limit of objects of `U`. -/
theorem isSheaf_op_iff (J : GrothendieckTopology F) (σ : F ⥤ Pro U) :
    Presheaf.IsSheaf J σ.op ↔ ∀ X : U, Presieve.IsSheaf J (gluingPresheaf σ X) := by
  constructor
  · intro h X
    exact Presieve.isSheaf_iso J (coyonedaOpIso σ (Pro.of.obj X)) (h (op (Pro.of.obj X)))
  · intro h E
    refine Presieve.isSheaf_iso J (coyonedaOpIso σ E.unop).symm ?_
    obtain ⟨I, _, _, K, ι, ⟨hc⟩⟩ := Ind.exists_isColimit E.unop.unop
    have hl : IsLimit ((proPresheaf σ).mapCone (Cocone.mk E.unop.unop ι).op) :=
      isLimitOfPreserves (proPresheaf σ) hc.op
    rw [← isSheaf_iff_isSheaf_of_type]
    refine ObjectProperty.prop_of_isLimit
      (P := (Presheaf.IsSheaf J : ObjectProperty (Fᵒᵖ ⥤ Type w))) hl fun j ↦ ?_
    rw [isSheaf_iff_isSheaf_of_type]
    exact h (unop (K.obj (unop j)))

/-- **IV.9.6**: `σ : F → Pro(U)` comes from a gluing functor `ρ : U → F` iff `σ` is a sheaf with
values in `Pro(U)°` for the canonical topology of `F`. -/
theorem exists_gluing_iff_isSheaf_op (σ : F ⥤ Pro U) :
    (∃ ρ : U ⥤ F, PreservesFiniteLimits ρ ∧ ρ.IsAccessible.{w} ∧ IsProAdjointOf σ ρ) ↔
      Presheaf.IsSheaf (Sheaf.canonicalTopology F) σ.op := by
  rw [exists_gluing_iff_isSheaf, isSheaf_op_iff]

end SGA.SGA4.ExposeIV
