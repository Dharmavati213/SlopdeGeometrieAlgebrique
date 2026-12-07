/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Analytic.ModulesHomAnalytification
import SGA.Foundations.Analytic.ModulesHomStalk
import StacksFrontier.Topology.Sheaves.Modules.Recovery17.PullbackInternalHom

/-!
# Inverse images of `ℋom` along flat morphisms, given the comparison morphism

For a morphism of locally ringed spaces `f : X ⟶ Y` and `𝒪_Y`-modules `M`, `N`, the canonical
comparison `f^* ℋom(M, N) ⟶ ℋom(f^* M, f^* N)` is characterized by the section formula
`f^*φ(f^*t) = f^*(φ(t))` for local homomorphisms `φ` of `ℋom(M, N)` and local sections `t` of `M`
(`IsSheafHomPullbackComparison`). This file shows:

* `isIso_of_isSheafHomPullbackComparison`: such a morphism is an isomorphism when `f` is flat and
  `M` is of finite presentation (Stacks Project, Tag 0C6I). This is Axiom Math's
  `Stacks.SheafHomPullback.pullbackSheafHomComparison_isIso`, applied to `ℋom(M, N)` presented as
  a Stacks `SheafHom` package (`sheafHomPackage`, through `homOnOverEquiv`);
* `top_eq_of_isSheafHomPullbackComparison`: on global sections it sends the section attached to
  `α : M ⟶ N` to the section attached to `f^* α` (both agree on unit sections, and morphisms out
  of `f^* M` are determined by their composite with the unit);
* `sheafHomPullbackStatement_of_comparison`: hence `SheafHomPullbackStatement` follows from the
  existence of the comparison morphism (`SheafHomPullbackComparisonStatement`), which is proved in
  `SGA.Foundations.Analytic.ModulesHomPullbackComparison` (`sheafHomPullbackComparisonStatement`,
  `sheafHomPullbackStatement`).
-/

universe u

noncomputable section

open CategoryTheory Limits TopologicalSpace Opposite

namespace AlgebraicGeometry.LocallyRingedSpace.Modules

variable {X Y : LocallyRingedSpace.{u}} (f : X ⟶ Y)

/-- A morphism `c : f^* ℋom(M, N) ⟶ ℋom(f^* M, f^* N)` satisfies the section formula of the
canonical comparison: for opens `U ≤ V` of `Y`, a local homomorphism `φ` of `M` to `N` over `V`
and a section `t` of `M` over `U`, the local homomorphism over `f⁻¹(V)` attached to `φ` by `c`
(through the adjunction `f^* ⊣ f_*`) sends `f^* t` to `f^*(φ(t))`. -/
def IsSheafHomPullbackComparison {M N : Y.Modules}
    (c : (pullback f).obj (sheafHom M N) ⟶ sheafHom ((pullback f).obj M) ((pullback f).obj N)) :
    Prop :=
  ∀ (V U : Opens Y) (hUV : U ≤ V) (φ : HomOn M N V) (t : M.presheaf.obj (op U)),
    HomOn.app (M := (pullback f).obj M) (N := (pullback f).obj N) (U := (Opens.map f.base).obj V)
      (((pullbackPushforwardAdjunction f).homEquiv _ _ c).val.app (op V) φ)
        ((Opens.map f.base).obj U) ((Opens.map f.base).monotone hUV)
          (((pullbackPushforwardAdjunction f).unit.app M).val.app (op U) t) =
      ((pullbackPushforwardAdjunction f).unit.app N).val.app (op U) (φ.app U hUV t)

/-- The canonical comparison `f^* ℋom(M, N) ⟶ ℋom(f^* M, f^* N)` exists (EGA 0_I 4.4.6): there
is a morphism satisfying the section formula (`IsSheafHomPullbackComparison`). Proved in
`SGA.Foundations.Analytic.ModulesHomPullbackComparison` (`sheafHomPullbackComparisonStatement`). -/
def SheafHomPullbackComparisonStatement : Prop :=
  ∀ ⦃X Y : LocallyRingedSpace.{u}⦄ (f : X ⟶ Y) (M N : Y.Modules),
    ∃ c : (pullback f).obj (sheafHom M N) ⟶ sheafHom ((pullback f).obj M) ((pullback f).obj N),
      IsSheafHomPullbackComparison f c

variable {f} in
/-- A comparison morphism satisfying the section formula sends, on global sections, the section
of `f^* ℋom(M, N)` coming from the section of `ℋom(M, N)` attached to `α : M ⟶ N` to the section
attached to `f^* α`. -/
theorem top_eq_of_isSheafHomPullbackComparison {M N : Y.Modules}
    {c : (pullback f).obj (sheafHom M N) ⟶ sheafHom ((pullback f).obj M) ((pullback f).obj N)}
    (hc : IsSheafHomPullbackComparison f c) (α : M ⟶ N) :
    c.val.app (op ⊤) (pullbackGlobalSectionsMap f (sheafHom M N) (homOnTopEquiv.symm α)) =
      homOnTopEquiv.symm ((pullback f).map α) := by
  have h1 : c.val.app (op ⊤) (pullbackGlobalSectionsMap f (sheafHom M N) (homOnTopEquiv.symm α)) =
      HomOn.restrict (M := (pullback f).obj M) (N := (pullback f).obj N)
        (U := (Opens.map f.base).obj ⊤)
        (((pullbackPushforwardAdjunction f).homEquiv _ _ c).val.app (op ⊤) (homOnTopEquiv.symm α))
        (TopCat.Sheaf.top_le_map_top f.base) := by
    erw [pullbackGlobalSectionsMap_apply, Adjunction.homEquiv_unit]
    exact PresheafOfModules.naturality_apply c.val
      (homOfLE (TopCat.Sheaf.top_le_map_top f.base)).op _
  rw [h1]
  apply homOnTopEquiv.injective
  rw [Equiv.apply_symm_apply]
  apply ((pullbackPushforwardAdjunction f).homEquiv _ _).injective
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, Adjunction.homEquiv_unit,
    Adjunction.unit_naturality]
  ext U t
  have h2 := hc ⊤ U.unop le_top (homOnTopEquiv.symm α) t
  rw [Adjunction.homEquiv_unit] at h2
  exact h2

/-- `ℋom(M, N)` as an internal-Hom package of Axiom Math's Stacks library (`SheafHom`): its
sections over `U` are identified with morphisms `M|_U ⟶ N|_U` on the site over `U` by
`homOnOverEquiv`. -/
def sheafHomPackage {Z : LocallyRingedSpace.{u}} (M N : Z.Modules) :
    _root_.SheafHom Z.toSheafedSpace.sheaf M N where
  obj := sheafHom M N
  sectionsEquiv U :=
    { toEquiv := homOnOverEquiv U
      map_add' _ _ := rfl }
  restrict_natural _ _ _ _ _ := rfl
  smul_natural _ _ _ _ _ _ := rfl

/-- Stacks Project, Tag 0C6I: if the maps on stalks of `f` are flat and `M` is of finite
presentation, a comparison morphism `f^* ℋom(M, N) ⟶ ℋom(f^* M, f^* N)` satisfying the section
formula is an isomorphism (Axiom Math's
`Stacks.SheafHomPullback.pullbackSheafHomComparison_isIso`). -/
theorem isIso_of_isSheafHomPullbackComparison (hf : ∀ x : X, (f.stalkMap x).hom.Flat)
    {M N : Y.Modules} [M.IsFinitePresentation]
    {c : (pullback f).obj (sheafHom M N) ⟶ sheafHom ((pullback f).obj M) ((pullback f).obj N)}
    (hc : IsSheafHomPullbackComparison f c) : IsIso c := by
  have : SheafOfModules.IsFinitePresentation.{u}
      (R := _root_.structureSheafRing Y.toRingedSpace) M := ‹_›
  exact Stacks.SheafHomPullback.pullbackSheafHomComparison_isIso (X := X.toRingedSpace)
    (Y := Y.toRingedSpace) f.toShHom hf M N (sheafHomPackage M N) (sheafHomPackage _ _)
    ⟨c, fun V U i s t ↦ hc V U (leOfHom i) s t⟩

/-- `SheafHomPullbackStatement` (inverse images commute with `ℋom` out of finitely presented
modules along flat morphisms, compatibly with global sections) follows from the existence of the
canonical comparison morphism (`SheafHomPullbackComparisonStatement`), by Stacks 0C6I
(`isIso_of_isSheafHomPullbackComparison`) and `top_eq_of_isSheafHomPullbackComparison`. -/
theorem sheafHomPullbackStatement_of_comparison
    (h : SheafHomPullbackComparisonStatement.{u}) : SheafHomPullbackStatement.{u} := by
  intro X Y f hf M N _
  obtain ⟨c, hc⟩ := h f M N
  have := isIso_of_isSheafHomPullbackComparison f hf hc
  exact ⟨asIso c, fun α ↦ top_eq_of_isSheafHomPullbackComparison hc α⟩

end AlgebraicGeometry.LocallyRingedSpace.Modules
