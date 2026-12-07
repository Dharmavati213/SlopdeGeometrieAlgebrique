/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA2.ExposeVI.AffineHomColimit
import SGA.SGA2.ExposeII.ConnectingSequenceExtension
import SGA.SGA2.ExposeVII.SupportedExtLocalization

/-!
# SGA 2, VI.2.3 a) on a noetherian affine scheme, in all degrees

`R` is a noetherian ring, `I` is an ideal of `R`, `Y = V(I)`, and `M` is a finite `R`-module. Put
`L(N) = Hom_R(M, Γ_I N)`. The sheaf `ℰxtⁱ_Y(M~, N~)` is the sheaf of the module `RⁱL(N)` (`schemeClosedExtTildeIso`). Here
we show that `RⁱL(N)` is the direct limit of the modules `Extⁱ(M / IᵏM, N)`.

* `supportedHomColimitIso`: the case `i = 0`;
* `extColimitIsoRightDerived`: all degrees. It is compatible with the long exact sequences in `N`;
* `schemeClosedExtTildeIsoExtColimit`: VI.2.3 a) for `R` noetherian, `M` finite, `N` any module.
-/

noncomputable section

universe v u v' u'

open CategoryTheory Limits Opposite TopologicalSpace AlgebraicGeometry
open SGA.SGA2.ExposeII SGA.SGA2.ExposeIV

namespace SGA.SGA2.ExposeVI

set_option backward.isDefEq.respectTransparency false

section DerivedSequence

variable {C : Type u} [Category.{v} C] [Abelian C] [EnoughInjectives C]
  {D : Type u'} [Category.{v'} D] [Abelian D]

/-- The right derived functors of a left exact functor, with the boundary maps of their long exact sequences. -/
def rightDerivedConnectingSequence (L : C ⥤ D) [L.Additive] [PreservesFiniteLimits L] : ConnectingSequence C D where
  obj := L.rightDerived
  δ _ hS n := (Stacks.Cohomology.RightDerivedCoEdge.rδ L).δ hS n
  map_δ _ hS n := (Stacks.Cohomology.RightDerivedCoEdge.rδ L).map_g_δ hS n
  δ_map _ hS n := (Stacks.Cohomology.RightDerivedCoEdge.rδ L).δ_map_f hS n
  exact_left _ hS n := (Stacks.Cohomology.RightDerivedCoEdge.rδ L).exact_δ₁ hS n
  exact_right _ hS n := (Stacks.Cohomology.RightDerivedCoEdge.rδ L).exact_δ₂ hS n

variable (L : C ⥤ D) [L.Additive] [PreservesFiniteLimits L]

theorem rightDerivedConnectingSequence_vanishesOnInjectives :
    (rightDerivedConnectingSequence L).VanishesOnInjectives :=
  fun E _ n ↦ L.isZero_rightDerived_obj_injective_succ n E

theorem rightDerivedConnectingSequence_boundaryNatural :
    (rightDerivedConnectingSequence L).BoundaryNatural :=
  fun φ hS hT n ↦ ((Stacks.Cohomology.RightDerivedCoEdge.rδ L).δ_naturality hS hT φ n).symm

end DerivedSequence

variable {R : CommRingCat.{u}} (I : Ideal R) (M : ModuleCat.{u} R)

/-- A map from `M / IᵏM` to `N` gives a map from `M` to the elements of `N` killed by a power of `I`. -/
def quotientHomToSupported (N : ModuleCat.{u} R) (k : ℕ)
    (f : ModuleCat.of R (M ⧸ (I ^ k • ⊤ : Submodule R M)) ⟶ N) : M →ₗ[R] powerTorsion I N :=
  (f.hom.comp (Submodule.mkQ _)).codRestrict (powerTorsion I N) fun x ↦
    (mem_powerTorsion_iff I N _).2 ⟨k, fun a ha ↦ by
      change a • f.hom (Submodule.mkQ _ x) = 0
      rw [← map_smul, ← map_smul]
      have h : Submodule.mkQ (I ^ k • ⊤ : Submodule R M) (a • x) = 0 :=
        (Submodule.Quotient.mk_eq_zero _).2 (Submodule.smul_mem_smul ha trivial)
      rw [h, map_zero]⟩

theorem quotientHomToSupported_apply (N : ModuleCat.{u} R) (k : ℕ)
    (f : ModuleCat.of R (M ⧸ (I ^ k • ⊤ : Submodule R M)) ⟶ N) (x : M) :
    (quotientHomToSupported I M N k f x : N) = f.hom (Submodule.mkQ _ x) := rfl

/-- The maps `Hom(M / IᵏM, N) → Hom(M, Γ_I N)`, functorially in `N`. -/
def supportedHomCocone : Cocone ((adicQuotientDiagram I M).op ⋙ linearCoyoneda R (ModuleCat.{u} R)) where
  pt := supportedHomFunctor I M
  ι :=
    { app := fun k =>
        { app := fun N => ModuleCat.ofHom
            { toFun := quotientHomToSupported I M N k.unop.unop
              map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ Subtype.ext rfl
              map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ Subtype.ext rfl }
          naturality := fun _ _ _ ↦ ModuleCat.hom_ext (LinearMap.ext fun _ ↦
            LinearMap.ext fun _ ↦ Subtype.ext rfl) }
      naturality := fun _ _ _ ↦ NatTrans.ext (funext fun _ ↦ ModuleCat.hom_ext (LinearMap.ext fun _ ↦
        LinearMap.ext fun _ ↦ Subtype.ext rfl)) }

theorem supportedHomCocone_bijective [Module.Finite R M] (N : ModuleCat.{u} R) :
    Function.Bijective ((colimit.desc _ (supportedHomCocone I M)).app N) := by
  let Q := (adicQuotientDiagram I M).op ⋙ linearCoyoneda R (ModuleCat.{u} R)
  have hrep (x : (colimit Q).obj N) : ∃ (k : (ℕᵒᵖ)ᵒᵖ) (f : (Q.obj k).obj N),
      (colimit.ι Q k).app N f = x := by
    have : PreservesFilteredColimitsOfSize.{0, 0} (forget (ModuleCat.{u} R)) :=
      preservesFilteredColimitsOfSize_of_univLE.{u, u, 0, 0} _
    exact Concrete.isColimit_exists_rep (Q ⋙ (evaluation _ _).obj N)
      (isColimitOfPreserves ((evaluation _ _).obj N) (colimit.isColimit _)) x
  have hι (k : (ℕᵒᵖ)ᵒᵖ) (f : (Q.obj k).obj N) :
      (colimit.desc _ (supportedHomCocone I M)).app N ((colimit.ι Q k).app N f) =
        quotientHomToSupported I M N k.unop.unop f :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (colimit.ι_desc (supportedHomCocone I M) k) N) f
  constructor
  · intro x y hxy
    obtain ⟨i, f, rfl⟩ := hrep x
    obtain ⟨j, g, rfl⟩ := hrep y
    rw [hι, hι] at hxy
    apply Concrete.isColimit_rep_eq_of_exists (Q ⋙ (evaluation _ _).obj N)
      (D := ((evaluation _ _).obj N).mapCocone (colimit.cocone Q)) f g
    refine ⟨op (op (max i.unop.unop j.unop.unop)),
      (homOfLE (le_max_left _ _)).op.op, (homOfLE (le_max_right _ _)).op.op, ?_⟩
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro m
    obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ m
    exact congrArg Subtype.val (LinearMap.congr_fun hxy m)
  · intro φ
    let φ' : M →ₗ[R] powerTorsion I N := φ
    -- a power of `I` kills the values on generators
    obtain ⟨s, hs⟩ := (Module.Finite.fg_top : (⊤ : Submodule R M).FG)
    choose k hk using fun x : M ↦ (mem_powerTorsion_iff I N (φ' x : N)).1 (φ' x).2
    let K := s.sup k
    have hker : (I ^ K • ⊤ : Submodule R M) ≤ LinearMap.ker ((powerTorsion I N).subtype.comp φ') := by
      refine Submodule.smul_le.2 fun a ha x hxt ↦ ?_
      clear hxt
      have hx : x ∈ Submodule.span R (s : Set M) := hs ▸ Submodule.mem_top
      change (φ' (a • x) : N) = 0
      induction hx using Submodule.span_induction with
      | mem y hy =>
        rw [map_smul]
        exact hk y a (Ideal.pow_le_pow_right (Finset.le_sup (f := k) hy) ha)
      | zero => rw [smul_zero, map_zero]; rfl
      | add y z _ _ hy hz => rw [smul_add, map_add, Submodule.coe_add, hy, hz, add_zero]
      | smul r y _ hy => rw [smul_comm, map_smul, Submodule.coe_smul, hy, smul_zero]
    let f : ModuleCat.of R (M ⧸ (I ^ K • ⊤ : Submodule R M)) ⟶ N :=
      ModuleCat.ofHom (Submodule.liftQ _ _ hker)
    refine ⟨(colimit.ι Q (op (op K))).app N f, ?_⟩
    rw [hι]
    exact LinearMap.ext fun x ↦ Subtype.ext rfl

/-- The direct limit of `Hom(M / IᵏM, N)` is `Hom(M, Γ_I N)`, functorially in `N`, for `M` finite. -/
def supportedHomColimitIso [Module.Finite R M] :
    extColimitFunctor (adicQuotientDiagram I M) 0 ≅ supportedHomFunctor I M :=
  have : IsIso (colimit.desc _ (supportedHomCocone I M)) := by
    have (N : ModuleCat.{u} R) : IsIso ((colimit.desc _ (supportedHomCocone I M)).app N) :=
      (ConcreteCategory.isIso_iff_bijective _).mpr (supportedHomCocone_bijective I M N)
    exact NatIso.isIso_of_isIso_app _
  (colimitIsoFlipCompColim _).symm ≪≫
    HasColimit.isoOfNatIso (Functor.isoWhiskerLeft (adicQuotientDiagram I M).op extZeroIsoHomFunctor) ≪≫
    asIso (colimit.desc _ (supportedHomCocone I M))

variable [IsNoetherianRing R] [Module.Finite R M]

/-- The direct limit of the modules `Extⁱ(M / IᵏM, N)` is `RⁱL(N)`, where `L(N) = Hom(M, Γ_I N)`, functorially in `N`. -/
def extColimitIsoRightDerived (i : ℕ) :
    extColimitFunctor (adicQuotientDiagram I M) i ≅ (supportedHomFunctor I M).rightDerived i :=
  have := ExposeVII.supportedHomFunctor_preservesFiniteLimits I M
  ConnectingSequence.extendNatIso (extColimitConnectingSequence (adicQuotientDiagram I M))
    (rightDerivedConnectingSequence (supportedHomFunctor I M))
    (extColimitConnectingSequence_vanishesOnInjectives _)
    (rightDerivedConnectingSequence_vanishesOnInjectives _)
    (fun φ hS hT n ↦ extColimitδ_naturality_coefficients _ φ hS hT n)
    (rightDerivedConnectingSequence_boundaryNatural _)
    (supportedHomColimitIso I M ≪≫ (supportedHomFunctor I M).rightDerivedZeroIsoSelf.symm) i

/-- **VI.2.3 a)** on an affine scheme `Spec(R)`, `R` noetherian, with `Y = V(I)`, for a finite module `M` and any module
`N`: the sheaf `ℰxtⁱ_Y(M~, N~)` is the sheaf of the module `lim Extⁱ(M / IᵏM, N)`.

Compared with SGA: `X` is affine (SGA reduces to this case), and the isomorphism is not compared with the map `φ` of SGA,
except for `i = 0`, where it comes from the maps `Hom(M / IᵏM, N) → Hom(M, Γ_I N)`. The isomorphism of `RⁱL(N)` with the limit
of the `Extⁱ` is the unique one which is compatible with the long exact sequences. -/
def schemeClosedExtTildeIsoExtColimit (i : ℕ) (N : ModuleCat.{u} R) :
    (schemeClosedExt (tilde M) (affineSupportClosed I) i).obj (tilde N) ≅
      tilde ((extColimitFunctor (adicQuotientDiagram I M) i).obj N) :=
  schemeClosedExtTildeIso I M i N ≪≫
    (tilde.functor R).mapIso ((extColimitIsoRightDerived I M i).app N).symm

end SGA.SGA2.ExposeVI
