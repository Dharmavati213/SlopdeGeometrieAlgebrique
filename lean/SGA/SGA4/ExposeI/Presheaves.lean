/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.CategoryTheory.Yoneda
import Mathlib.CategoryTheory.Limits.Constructions.LimitsOfProductsAndEqualizers
import Mathlib.CategoryTheory.Limits.FilteredColimitCommutesFiniteLimit
import Mathlib.CategoryTheory.Limits.Types.Filtered
import Mathlib.CategoryTheory.Limits.FinallySmall
import Mathlib.CategoryTheory.Limits.Presheaf
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
import Mathlib.CategoryTheory.Sites.Sieves.Presheaf
import Mathlib.CategoryTheory.Functor.KanExtension.Adjunction
import Mathlib.CategoryTheory.Functor.KanExtension.Dense
import Mathlib.CategoryTheory.Functor.Flat
import Mathlib.CategoryTheory.Comma.Presheaf.Basic
import Mathlib.CategoryTheory.Functor.ReflectsIso.Jointly
import Mathlib.CategoryTheory.Generator.Abelian
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
import Mathlib.CategoryTheory.EffectiveEpi.Basic

/-!
# SGA 4 I §§1–7: universes, presheaves, Kan extensions, generating families

SGA 4 I §§1–6 are general category theory, almost all in mathlib. The items are recorded here
in SGA's numbering, for categories `C : Type u` with hom sets in `Type v`.

**Universes (I 0–1, appendix).** A universe `𝒰` is modelled by a Lean universe level: a
`𝒰`-set is a term of `Type v`, a `𝒰`-category is a category with hom sets in `Type v`
(`[Category.{v} C]`), a small category is a `SmallCategory`, and `Ĉ` is `Cᵒᵖ ⥤ Type v`. Changing
the universe `𝒰 ⊂ 𝒱` is composing with `uliftFunctor`. The appendix on universes (Grothendieck
universes inside set theory, strongly inaccessible cardinals) is not formalized; the axiom of
universes is the meta-level hierarchy `Type v : Type (v + 1)`.

* I 1.4: Yoneda (`yoneda_full_faithful`, `nonempty_yonedaEquiv`), representability is
  independent of the universe (`isRepresentable_comp_uliftFunctor_iff`).
* I 2.3, 2.4.2, 2.8, 2.8.1, 2.11, 2.12: limits from products and equalizers, the finite-limit
  test, filtered colimits of sets commute with finite limits, adjoints and limits.
* I 3.1, 3.4: limits in `Ĉ` are computed pointwise; every presheaf is a colimit of
  representables.
* I 4.1–4.2: sieves are the subobjects of `h_X`.
* I 5.1, 5.2, 5.6, 5.11: `u_! ⊣ u^* ⊣ u_*`, left exactness of `u_!` for flat `u`, full
  faithfulness of `u_!`, `Ĉ/F ≃ (C/F)^`.
* I 6.2, 7.1, 7.2, 7.12: conservative families, generating families, dense functors,
  injective cogenerators.

Pseudo-filtered categories (I 2.7, 2.10) are in `LimitTests` and `Adjoints`, I 5.6 in
`SievesAndKanExtensions` and `LimitTests`, generating families (I 7.2–7.13) in
`GeneratingFamilies` and `GeneratingFamiliesCounts`. Missing: I 2.9 and 3.2 for general "species of
structures defined by finite projective limits" (mathlib treats each algebraic structure as a
value category); the rest is listed in `notes/topics/sga4-open-items.md`.
-/

universe w v u v' u'

open CategoryTheory Limits Opposite

namespace SGA.SGA4.ExposeI

variable {C : Type u} [Category.{v} C]

/-- I.1.4: the Yoneda functor `h : C → Ĉ` is fully faithful. -/
theorem yoneda_full_faithful :
    (yoneda : C ⥤ Cᵒᵖ ⥤ Type v).Full ∧ (yoneda : C ⥤ Cᵒᵖ ⥤ Type v).Faithful :=
  ⟨inferInstance, inferInstance⟩

/-- I.1.4 (Yoneda lemma): `Hom(h_X, F) ≅ F(X)` for a presheaf `F` (mathlib `yonedaEquiv`). -/
theorem nonempty_yonedaEquiv (X : C) (F : Cᵒᵖ ⥤ Type v) :
    Nonempty ((yoneda.obj X ⟶ F) ≃ F.obj (op X)) :=
  ⟨yonedaEquiv⟩

/-- I.1.4.2: a presheaf is representable if and only if it is so after enlarging the universe
`𝒰 ⊂ 𝒱` (composition with `uliftFunctor`). -/
theorem isRepresentable_comp_uliftFunctor_iff (F : Cᵒᵖ ⥤ Type v) :
    (F ⋙ uliftFunctor.{w}).IsRepresentable ↔ F.IsRepresentable :=
  Functor.isRepresentable_comp_uliftFunctor_iff

/-- I.2.3: a category with products and kernels of pairs of arrows has all limits. -/
theorem hasLimits_of_hasProducts_of_hasEqualizers [HasProducts.{w} C] [HasEqualizers C] :
    HasLimitsOfSize.{w, w} C :=
  has_limits_of_hasEqualizers_and_products

/-- I.2.3 (finite version): a category with a final object and fibre products has all finite
limits. -/
theorem hasFiniteLimits_of_hasTerminal_of_hasPullbacks [HasTerminal C] [HasPullbacks C] :
    HasFiniteLimits C :=
  hasFiniteLimits_of_hasTerminal_and_pullbacks

/-- I.2.4.2: a functor out of a category with a final object and fibre products is left exact as
soon as it preserves the final object and fibre products. -/
theorem preservesFiniteLimits_of_preservesTerminal_of_preservesPullbacks [HasTerminal C]
    [HasPullbacks C] {D : Type u'} [Category.{v'} D] (G : C ⥤ D)
    [PreservesLimitsOfShape (Discrete PEmpty.{1}) G] [PreservesLimitsOfShape WalkingCospan G] :
    PreservesFiniteLimits G :=
  preservesFiniteLimits_of_preservesTerminal_and_pullbacks G

/-- I.2.8: in the category of sets, filtered colimits (over essentially small filtered
categories) commute with finite limits. -/
theorem preservesFiniteLimits_colim_types (K : Type u) [Category.{v} K] [Small.{w} K]
    [IsFiltered K] : PreservesFiniteLimits (colim : (K ⥤ Type w) ⥤ Type w) :=
  filtered_colim_preservesFiniteLimits_of_types

/-- I.2.8.1: two elements `x_i ∈ F(i)`, `x_j ∈ F(j)` have the same image in a filtered colimit of
sets if and only if they become equal in some `F(k)`. -/
theorem filteredColimit_types_eq_iff {J : Type u} [Category.{v} J] [IsFilteredOrEmpty J]
    (F : J ⥤ Type w) [HasColimit F] {i j : J} {xi : F.obj i} {xj : F.obj j} :
    colimit.ι F i xi = colimit.ι F j xj ↔
      ∃ (k : J) (f : i ⟶ k) (g : j ⟶ k), F.map f xi = F.map g xj :=
  Types.FilteredColimit.colimit_eq_iff F

/-- I.2.11: a functor admitting a left adjoint commutes with all limits. -/
theorem preservesLimits_of_isRightAdjoint {D : Type u'} [Category.{v'} D] (G : C ⥤ D)
    [G.IsRightAdjoint] : PreservesLimitsOfSize.{w, w} G :=
  inferInstance

/-- I.2.12: if `I` has an essentially small initial family of objects (`InitiallySmall`) and `C`
has small limits, then `C` has limits indexed by `I`. -/
theorem hasLimitsOfShape_of_initiallySmall (I : Type u') [Category.{v'} I] [InitiallySmall.{w} I]
    [HasLimitsOfSize.{w, w} C] : HasLimitsOfShape I C :=
  Limits.hasLimitsOfShape_of_initiallySmall I C

/-- I.3.1: the category `Ĉ` of presheaves on a small category has all small limits and colimits,
and they are computed objectwise (the evaluation functors commute with them). -/
theorem presheaf_hasLimits_hasColimits_evaluation (C : Type v) [SmallCategory C] (X : Cᵒᵖ) :
    HasLimitsOfSize.{v, v} (Cᵒᵖ ⥤ Type v) ∧ HasColimitsOfSize.{v, v} (Cᵒᵖ ⥤ Type v) ∧
      PreservesLimitsOfSize.{v, v} ((evaluation Cᵒᵖ (Type v)).obj X) ∧
      PreservesColimitsOfSize.{v, v} ((evaluation Cᵒᵖ (Type v)).obj X) :=
  ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩

/-- I.3.4: every presheaf `F` is the colimit of the representable presheaves `h_X` over the
category `C/F` of pairs `(X, x ∈ F(X))` (the tautological cocone is a colimit). -/
theorem nonempty_isColimit_tautologicalCocone (F : Cᵒᵖ ⥤ Type v) :
    Nonempty (IsColimit (Presheaf.tautologicalCocone F)) :=
  ⟨Presheaf.isColimitTautologicalCocone F⟩

/-- I.4.2: a sieve on `X` is determined by the corresponding subfunctor of `h_X`: the sieve of
the inclusion `S ↪ h_X` is `S`. -/
theorem sieveOfSubfunctor_functorInclusion {X : C} (S : Sieve X) :
    Sieve.sieveOfSubfunctor S.functorInclusion = S :=
  Sieve.sieveOfSubfunctor_functorInclusion

section KanExtension

variable {C : Type v} [SmallCategory C] {D : Type v} [SmallCategory D]

/-- I.5.1: for a functor `u : C → D` between small categories, the restriction functor
`u^* : D̂ → Ĉ` has a left adjoint `u_!` and a right adjoint `u_*` (the Kan extensions). -/
theorem restriction_isRightAdjoint_isLeftAdjoint (f : C ⥤ D) :
    ((Functor.whiskeringLeft Cᵒᵖ Dᵒᵖ (Type v)).obj f.op).IsRightAdjoint ∧
      ((Functor.whiskeringLeft Cᵒᵖ Dᵒᵖ (Type v)).obj f.op).IsLeftAdjoint :=
  ⟨(f.op.lanAdjunction (Type v)).isRightAdjoint, (f.op.ranAdjunction (Type v)).isLeftAdjoint⟩

/-- I.5.2, special case: for a flat functor `u : C → D` between small categories (SGA's
"left exact" when `C` has finite limits), `u_!` is left exact. -/
theorem lan_preservesFiniteLimits (f : C ⥤ D) [RepresentablyFlat f] :
    PreservesFiniteLimits (f.op.lan : (Cᵒᵖ ⥤ Type v) ⥤ (Dᵒᵖ ⥤ Type v)) :=
  lan_preservesFiniteLimits_of_flat (Type v) f

/-- I.5.6, (i) ⇒ (iii): for `u : C → D` fully faithful, the unit `id → u^* u_!` is an
isomorphism (so `u_!` is fully faithful). -/
theorem isIso_lanAdjunction_unit (f : C ⥤ D) [f.Full] [f.Faithful] :
    IsIso (f.op.lanAdjunction (Type v)).unit :=
  inferInstance

end KanExtension

/-- I.5.11: for a presheaf `F` on `C`, `Ĉ/F` is equivalent to the category of presheaves on the
category `C/F` of pairs `(X, x ∈ F(X))`. -/
theorem nonempty_overEquivPresheaf (F : Cᵒᵖ ⥤ Type v) :
    Nonempty (Over F ≌ ((CostructuredArrow yoneda F)ᵒᵖ ⥤ Type v)) :=
  ⟨overEquivPresheafCostructuredArrow F⟩

/-- I.6.2: in a category with kernels of pairs, a conservative family of functors that preserve
these kernels is faithful. -/
theorem jointlyFaithful_of_jointlyReflectIsomorphisms [HasEqualizers C] {I : Type w}
    {D : I → Type u'} [∀ i, Category.{v'} (D i)] (F : ∀ i, C ⥤ D i)
    [∀ i, PreservesLimitsOfShape WalkingParallelPair (F i)]
    (hF : JointlyReflectIsomorphisms F) : JointlyFaithful F :=
  JointlyFaithful.of_jointly_reflects_isIso_of_mono (F := F) fun _ _ f _ hf ↦
    have := hf
    hF.isIso f

/-- I.7.1–7.2: for `u : C → E` full, `C` "generates `E` by strict epimorphisms" (`u` is dense:
every object of `E` is canonically the colimit of the objects of `C` over it) if and only if the
restricted Yoneda functor `E → Ĉ` is fully faithful. -/
theorem isDense_iff_fullyFaithful_restrictedULiftYoneda {E : Type u'} [Category.{v'} E]
    (f : C ⥤ E) [f.Full] :
    f.IsDense ↔ Nonempty (Presheaf.restrictedULiftYoneda.{w} f).FullyFaithful :=
  Functor.isDense_iff_fullyFaithful_restrictedULiftYoneda f

/-- I.7.12, abelian case: a Grothendieck abelian category has enough injectives and an injective
cogenerator. -/
theorem enoughInjectives_and_exists_injective_coseparator {A : Type u} [Category.{v} A]
    [Abelian A] [IsGrothendieckAbelian.{v} A] :
    EnoughInjectives A ∧ ∃ G : A, Injective G ∧ IsCoseparator G := by
  refine ⟨inferInstance, ?_⟩
  obtain ⟨G, hG⟩ := HasSeparator.hasSeparator (C := A)
  exact Abelian.has_injective_coseparator G hG

end SGA.SGA4.ExposeI
