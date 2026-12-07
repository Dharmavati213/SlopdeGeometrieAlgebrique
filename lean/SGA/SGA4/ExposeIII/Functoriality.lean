/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.CategoryTheory.Sites.Continuous
import Mathlib.CategoryTheory.Sites.CoverLifting
import Mathlib.CategoryTheory.Sites.CoverPreserving
import Mathlib.CategoryTheory.Sites.Pullback
import Mathlib.CategoryTheory.Sites.InducedTopology
import Mathlib.CategoryTheory.Sites.DenseSubsite.InducedTopology
import Mathlib.CategoryTheory.Sites.DenseSubsite.SheafEquiv
import Mathlib.CategoryTheory.Sites.Over
import StacksFrontier.CategoryTheory.Sites.CoverLifting
import StacksFrontier.CategoryTheory.Sites.Continuous
import StacksFrontier.CategoryTheory.Sites.Cocontinuous.LowerShriekExistence
import StacksFrontier.CategoryTheory.Sites.Localization.SheavesOverRepresentable
import StacksFrontier.CategoryTheory.Sites.Topos.PresheafLocalization
import StacksFrontier.CategoryTheory.Sites.Cocontinuous.OpenMapFunctor

/-!
# SGA 4 III: functoriality of categories of sheaves

Continuous and cocontinuous functors, the induced topology, the comparison lemma and
localization, recorded in SGA's numbering. Mathlib has the definitions (`Functor.IsContinuous`,
`Functor.IsCocontinuous`, `Functor.inducedTopology`, `GrothendieckTopology.over`) and the
comparison lemma (`Functor.IsDenseSubsite.sheafEquiv`); the Stacks Project in Lean adds the
pullback along a cocontinuous functor (Stacks 00XL), the lower shriek functors (00XR, 00XT) and
`Sh(C/X) ≃ Sh(C)/aX` (00Y1).

**Notation.** SGA writes `u_s : D~ → C~` for the restriction `F ↦ F ∘ u` along a continuous
`u : C → D`, and `u^s` for its left adjoint. Mathlib calls these
`Functor.sheafPushforwardContinuous` and `Functor.sheafPullback`. (Stacks' docstrings follow the
Stacks Project, which swaps the letters.) For a cocontinuous `u`, SGA's `u^*` and `u_*` are
Stacks' `Functor.sheafPullbackCocontinuous` and mathlib's `Functor.sheafPushforwardCocontinuous`.

Missing: III 1.2 (ii)/(iii) ⇒ (i), the converse of III 2.2, the converse of III 2.6 (`u_!` fully
faithful and subcanonical topologies ⇒ `u` fully faithful), III 3.3 (covering families for the
induced topology when `u` commutes with fibre products), III 3.5–3.7 (topologies induced from the
canonical topology of `C~`; coarsest and finest topologies for families of functors), III 4.1
(ii) ⇒ (i), the change-of-universe clauses of III 1.5 and 2.3, the compatibilities III 5.5.
-/

universe w w' v₁ v₂ u₁ u₂

open CategoryTheory Limits Opposite

namespace SGA.SGA4.ExposeIII

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  (J : GrothendieckTopology C) (K : GrothendieckTopology D)

/-- III.1.5 (first half): if `u : C → D` is continuous, then `F ∘ u` is a sheaf for every sheaf of
sets `F` on `D` in any universe, i.e. continuity does not depend on the universe. -/
theorem isSheaf_comp_of_isContinuous (u : C ⥤ D) [u.IsContinuous J K] (F : Sheaf K (Type w)) :
    Presieve.IsSheaf J (u.op ⋙ F.obj) :=
  u.op_comp_isSheaf_of_types J K F

/-- III.1.2, (i) ⇒ (iii): for a continuous functor `u`, the left adjoint `u_!` of the restriction
of presheaves sends bicovering morphisms to bicovering morphisms. -/
theorem W_map_of_isContinuous {A : Type w} [Category.{w'} A] (u : C ⥤ D)
    (H : (Cᵒᵖ ⥤ A) ⥤ Dᵒᵖ ⥤ A) (adj : H ⊣ (Functor.whiskeringLeft Cᵒᵖ Dᵒᵖ A).obj u.op)
    [u.IsContinuous J K] {G G' : Cᵒᵖ ⥤ A} (f : G ⟶ G') (hf : J.W f) : K.W (H.map f) :=
  Functor.W_map_of_adjunction_of_isContinuous J K u H adj f hf

/-- III.1.3 (1): for a continuous functor `u : C → D`, the restriction `u_s : D~ → C~` has a left
adjoint `u^s` (mathlib's `sheafPullback`, constructed as `a ∘ u_! ∘ i`). -/
theorem sheafPushforwardContinuous_isRightAdjoint {A : Type w} [Category.{w'} A] (u : C ⥤ D)
    [u.IsContinuous J K] [HasWeakSheafify K A] [∀ F : Cᵒᵖ ⥤ A, u.op.HasLeftKanExtension F] :
    (u.sheafPushforwardContinuous A J K).IsRightAdjoint :=
  (u.sheafAdjunctionLowerShriek A J K).isRightAdjoint

/-- III.1.3 (3): `u^s` is left exact as soon as `u_!` on presheaves is. -/
theorem sheafPullback_preservesFiniteLimits {A : Type w} [Category.{w'} A] (u : C ⥤ D)
    [u.IsContinuous J K] [∀ F : Cᵒᵖ ⥤ A, u.op.HasLeftKanExtension F] [HasSheafify K A]
    [HasSheafify J A] [PreservesFiniteLimits (u.op.lan : (Cᵒᵖ ⥤ A) ⥤ (Dᵒᵖ ⥤ A))] :
    PreservesFiniteLimits (u.sheafPullback A J K) :=
  Functor.sheafPullbackConstruction.preservesFiniteLimits u A J K

/-- III.1.6: a continuous functor preserves covering sieves. -/
theorem coverPreserving_of_isContinuous (u : C ⥤ D) [u.IsContinuous J K] :
    CoverPreserving J K u :=
  CoverPreserving.of_isContinuous u J K

/-- III.1.6, converse: a functor that preserves covering sieves and is compatible with gluing
(e.g. commutes with fibre products) is continuous. -/
theorem isContinuous_of_coverPreserving {u : C ⥤ D}
    (hc : CompatiblePreserving.{max u₁ v₁ u₂ v₂} K u)
    (hp : CoverPreserving J K u) : u.IsContinuous J K :=
  Functor.isContinuous_of_coverPreserving hc hp

/-- III.1.6, for flat functors: continuity is equivalent to the preservation of covering
sieves. -/
theorem isContinuous_iff_coverPreserving (u : C ⥤ D) [RepresentablyFlat u] :
    u.IsContinuous J K ↔ CoverPreserving J K u :=
  Functor.isContinuous_iff_coverPreserving

/-- III.2.2, (i) ⇒ (ii): if `u` is cocontinuous, the right Kan extension `û_*` sends sheaves to
sheaves. -/
theorem ran_isSheaf_of_isCocontinuous {A : Type w} [Category.{w'} A] (u : C ⥤ D)
    [u.IsCocontinuous J K] [∀ F : Cᵒᵖ ⥤ A, u.op.HasPointwiseRightKanExtension F]
    (F : Sheaf J A) : Presheaf.IsSheaf K (u.op.ran.obj F.obj) :=
  CategoryTheory.ran_isSheaf_of_isCocontinuous u K F

/-- III.2.3 (Stacks 00XL): for a cocontinuous `u : C → D`, the functor `u^* = a ∘ û^* ∘ i` is left
adjoint to `u_*` and is exact. -/
theorem sheafPullbackCocontinuous_isLeftAdjoint_exact {A : Type w} [Category.{w'} A] (u : C ⥤ D)
    [u.IsCocontinuous J K] [HasSheafify J A] [HasFiniteLimits A]
    [∀ F : Cᵒᵖ ⥤ A, u.op.HasPointwiseRightKanExtension F] :
    (u.sheafPullbackCocontinuous A J K).IsLeftAdjoint ∧
      PreservesFiniteLimits (u.sheafPullbackCocontinuous A J K) ∧
      PreservesFiniteColimits (u.sheafPullbackCocontinuous A J K) :=
  ⟨inferInstance, inferInstance, inferInstance⟩

/-- III.2.5: for an adjoint pair `v ⊣ u` with `v : D → C`, `u : C → D` between small sites (in
the same universe), `u` is continuous if and only if `v` is cocontinuous (Stacks 09VR for
(i) ⇒ (ii); mathlib for (ii) ⇒ (i), which holds for all sites). -/
theorem isContinuous_iff_isCocontinuous {C D : Type u₁} [SmallCategory C] [SmallCategory D]
    (J : GrothendieckTopology C) (K : GrothendieckTopology D) {u : C ⥤ D} {v : D ⥤ C}
    (adj : v ⊣ u) : u.IsContinuous J K ↔ v.IsCocontinuous K J :=
  ⟨fun _ ↦ adj.isCocontinuous_leftAdjoint_of_isContinuous K J,
    fun _ ↦ adj.isContinuous_of_isCocontinuous K J⟩

/-- III.2.6: if `u : C → D` is continuous and cocontinuous, restriction `u_s = u^*` has a left
adjoint `u_!` and a right adjoint `u_*`; if moreover `u` is fully faithful, `u_*` is fully
faithful (the counit `u^* u_* → id` is an isomorphism). -/
theorem sheafPushforwardContinuous_adjoints {A : Type w} [Category.{w'} A] (u : C ⥤ D)
    [u.IsContinuous J K] [u.IsCocontinuous J K] [HasWeakSheafify K A]
    [∀ F : Cᵒᵖ ⥤ A, u.op.HasLeftKanExtension F]
    [∀ F : Cᵒᵖ ⥤ A, u.op.HasPointwiseRightKanExtension F] :
    (u.sheafPushforwardContinuous A J K).IsRightAdjoint ∧
      (u.sheafPushforwardContinuous A J K).IsLeftAdjoint :=
  ⟨(u.sheafAdjunctionLowerShriek A J K).isRightAdjoint,
    (u.sheafAdjunctionCocontinuous A J K).isLeftAdjoint⟩

/-- III.2.6 (full faithfulness): for `u` continuous, cocontinuous and fully faithful, the counit
`u^* u_* F → F` is an isomorphism (Stacks 00XT). -/
theorem isIso_sheafAdjunctionCocontinuous_counit {A : Type w} [Category.{w'} A] (u : C ⥤ D)
    [u.IsContinuous J K] [u.IsCocontinuous J K] [u.Full] [u.Faithful]
    [∀ F : Cᵒᵖ ⥤ A, u.op.HasPointwiseRightKanExtension F] :
    IsIso (u.sheafAdjunctionCocontinuous A J K).counit :=
  Functor.isIso_sheafAdjunctionCocontinuous_counit u A J K

/-- III.3.1: the topology induced by `u : C → D` on `C` is the finest one making `u` continuous. -/
theorem le_inducedTopology_iff (u : C ⥤ D) (J : GrothendieckTopology C) :
    J ≤ u.inducedTopology K ↔ u.IsContinuous J K :=
  Functor.le_inducedTopology_iff

/-- III.3.2: a sieve `S` on `X` covers for the induced topology if and only if, after every base
change `Y → X`, the image of `S` under `u_!` is a bicovering morphism. -/
theorem mem_inducedTopology_iff [LocallySmall.{max u₁ v₁ u₂ v₂} C] (u : C ⥤ D) (X : C)
    (S : Sieve X) (G : (Cᵒᵖ ⥤ Type (max u₁ v₁ u₂ v₂)) ⥤ Dᵒᵖ ⥤ Type (max u₁ v₁ u₂ v₂))
    (adj : G ⊣ (Functor.whiskeringLeft Cᵒᵖ Dᵒᵖ (Type (max u₁ v₁ u₂ v₂))).obj u.op) :
    S ∈ (u.inducedTopology K) X ↔ ∀ ⦃Y : C⦄ (f : Y ⟶ X),
      K.W (G.map (Sieve.shrinkFunctor.{max u₁ v₁ u₂ v₂} (S.pullback f)).ι) :=
  Functor.mem_inducedTopology_iff X S G adj

/-- III.4.1 (comparison lemma), (i) ⇒ (ii): if `u : C → D` exhibits `(C, J)` as a dense subsite
of `(D, K)` (`u` is cover-dense and locally fully faithful, and `J` is induced), restriction
`D~ → C~` is an equivalence. Stated for sheaves with values in any `A` with the needed limits. -/
theorem nonempty_sheafEquiv_of_isDenseSubsite {A : Type w} [Category.{w'} A] (u : C ⥤ D)
    [u.IsDenseSubsite J K] [∀ X, HasLimitsOfShape (StructuredArrow X u.op) A] :
    Nonempty (Sheaf J A ≌ Sheaf K A) :=
  ⟨Functor.IsDenseSubsite.sheafEquiv J K u A⟩

/-- III.5.2: for `X ∈ C`, the functor `j_X : C/X → C` is continuous and cocontinuous for the
induced topology on `C/X`. -/
theorem over_forget_isContinuous_isCocontinuous (X : C) :
    (Over.forget X).IsContinuous (J.over X) J ∧ (Over.forget X).IsCocontinuous (J.over X) J :=
  ⟨inferInstance, inferInstance⟩

/-- III.5.4, `X` representable (Stacks 00Y1): `(C/X)~ ≃ C~/a(h_X)`, for sheaves of sets in the hom
universe of `C`. -/
theorem nonempty_sheafOverEquiv (X : C) [HasWeakSheafify J (Type v₁)]
    [J.WEqualsLocallyBijective (Type v₁)] :
    Nonempty (Sheaf (J.over X) (Type v₁) ≌
      Over ((presheafToSheaf J (Type v₁)).obj (yoneda.obj X))) :=
  ⟨OverShriek.sheafEquivalence J⟩

/-- III.5.4, `X` a presheaf, partial (Stacks 09X6): for a presheaf `G` on a small site, the sheaves
on the site `C/G` are equivalent to `C~/a(G)`. Only the existence of the equivalence is recorded,
not its compatibility with restriction. -/
theorem nonempty_sheafOverEquiv_presheaf {C : Type v₁} [SmallCategory C]
    (J : GrothendieckTopology C) (G : Cᵒᵖ ⥤ Type v₁) :
    Nonempty (Sheaf ((CostructuredArrow.proj yoneda G).restrictedTopology J) (Type v₁) ≌
      Over ((presheafToSheaf J (Type v₁)).obj G)) :=
  Stacks.Sites.PresheafLocalization.nonempty_sheafEquiv_over_sheafification G J

/-- III.2.7, cocontinuity (Stacks 00XQ): for an open map `f : X → Y` of topological spaces (e.g. an
open embedding), `U ↦ f(U)` is cocontinuous from `Ouv(X)` to `Ouv(Y)`. Its continuity for an open
embedding is not restated. -/
theorem isOpenMap_functor_isCocontinuous {X Y : TopCat.{w}} {f : X ⟶ Y} (hf : IsOpenMap f) :
    hf.functor.IsCocontinuous (Opens.grothendieckTopology X) (Opens.grothendieckTopology Y) :=
  StacksOpenMapSite.isCocontinuous_isOpenMapFunctor hf

end SGA.SGA4.ExposeIII
