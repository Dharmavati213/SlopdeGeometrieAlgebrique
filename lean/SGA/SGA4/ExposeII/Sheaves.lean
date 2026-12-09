/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.CategoryTheory.Sites.Pretopology
import Mathlib.CategoryTheory.Sites.Canonical
import Mathlib.CategoryTheory.Sites.Closed
import Mathlib.CategoryTheory.Sites.EffectiveEpimorphic
import Mathlib.CategoryTheory.Sites.EqualizerSheafCondition
import Mathlib.CategoryTheory.Sites.ConcreteSheafification
import Mathlib.CategoryTheory.Sites.LeftExact
import Mathlib.CategoryTheory.Sites.Limits
import Mathlib.CategoryTheory.Sites.Localization
import Mathlib.CategoryTheory.Sites.LocallyBijective
import Mathlib.CategoryTheory.Sites.Adjunction
import Mathlib.CategoryTheory.Sites.Abelian
import Mathlib.CategoryTheory.Sites.EpiMono
import Mathlib.CategoryTheory.Sites.RegularEpi
import Mathlib.CategoryTheory.Generator.Sheaf
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.SheafOfModules
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
import StacksFrontier.CategoryTheory.Sites.QuasiCompact.FiniteCoproducts
import StacksFrontier.CategoryTheory.Sites.Topology.SieveSheafification
import StacksFrontier.CategoryTheory.Sites.Modules.InverseImage.GrpSheaf

/-!
# SGA 4 II: topologies and sheaves

SGA 4 II is in mathlib: Grothendieck topologies (`GrothendieckTopology`), pretopologies, sheaves
of sets (`Presieve.IsSheaf`) and with values in a category (`Presheaf.IsSheaf`, which is SGA's
definition II 6.1 verbatim), the plus construction and sheafification, limits and colimits of
sheaves, and locally surjective / bijective morphisms (SGA's covering and bicovering morphisms).
The items are recorded here in SGA's numbering.

**Site size (II 3.0.2).** SGA's `𝒰`-sites, categories with `𝒰`-small hom sets and a small
topologically generating family, have no single class in mathlib; one uses a small site, an
essentially small site, or a site with a small dense subsite (`Functor.IsDenseSubsite`, as for
mathlib's small étale site). On such sites sheafification into `Type v` exists (II 3.4, mathlib
`HasSheafify`); on an arbitrary site `C : Type u` with `Category.{v} C` it exists into
`Type (max u v)`. See `CategoryTheory.isGrothendieckTopos_sheaf_of_isDenseSubsite`.

Missing: II 3.6 for sheaves of sets (sheafification and change of universe; Stacks has the
abelian case), II 4.3 in full (universality of all colimits and effectivity of equivalence
relations in `C~`; coproducts, filtered colimits and regular epimorphisms are done), II 4.4
(ii) ⇒ (i) outside the subcanonical case, II 4.6.3–4.7 (the canonical topology and disjoint sums,
effective equivalence relations), II 5.4–5.5 (every left exact localization of `Ĉ` comes from a
topology; only the injectivity of `J ↦ C~` is formalized), II 6.3.1 beyond groups.
-/

universe w v u v' u'

open CategoryTheory Limits Opposite

namespace SGA.SGA4.ExposeII

variable {C : Type u} [Category.{v} C]

/-- II.1.1.1: a finite intersection of covering sieves is a covering sieve. -/
theorem inter_mem (J : GrothendieckTopology C) {X : C} {R S : Sieve X} (hR : R ∈ J X)
    (hS : S ∈ J X) : R ⊓ S ∈ J X :=
  J.intersection_covering hR hS

/-- II.1.1.5: the topologies on `C` form a complete lattice. -/
theorem nonempty_completeLattice : Nonempty (CompleteLattice (GrothendieckTopology C)) :=
  ⟨inferInstance⟩

/-- II.1.4: the topology defined by a pretopology: a sieve covers if and only if it contains a
covering family. -/
theorem mem_toGrothendieck [HasPullbacks C] (K : Pretopology C) {X : C} (S : Sieve X) :
    S ∈ K.toGrothendieck X ↔ ∃ R ∈ K X, R ≤ S.arrows :=
  Iff.rfl

/-- II.2.2: for a set of presheaves, there is a finest topology for which they are all sheaves:
every presheaf of the set is a sheaf for `Sheaf.finestTopology`, and every topology for which they
are sheaves is coarser. -/
theorem finestTopology_spec (Ps : Set (Cᵒᵖ ⥤ Type w)) :
    (∀ P ∈ Ps, Presieve.IsSheaf (Sheaf.finestTopology Ps) P) ∧
      ∀ J : GrothendieckTopology C, (∀ P ∈ Ps, Presieve.IsSheaf J P) →
        J ≤ Sheaf.finestTopology Ps :=
  ⟨fun _ hP ↦ Sheaf.sheaf_for_finestTopology Ps hP, Sheaf.le_finestTopology Ps⟩

/-- II.2.3 / 2.4: for a topology defined by a pretopology, a presheaf is a sheaf if and only if it
satisfies the sheaf condition for the covering families of the pretopology. -/
theorem isSheaf_pretopology_iff [HasPullbacks C] (K : Pretopology C) (P : Cᵒᵖ ⥤ Type w) :
    Presieve.IsSheaf K.toGrothendieck P ↔ ∀ {X : C}, ∀ R ∈ K X, Presieve.IsSheafFor P R :=
  Presieve.isSheaf_pretopology K

/-- II.2.5: the representable presheaves are sheaves for the canonical topology (the finest
topology for which all representable presheaves are sheaves). -/
theorem isSheaf_yoneda_obj_canonicalTopology (X : C) :
    Presieve.IsSheaf (Sheaf.canonicalTopology C) (yoneda.obj X) :=
  Sheaf.isSheaf_yoneda_obj X

/-- II.2.6, non-universal form: a sieve `R` on `X` is strictly epimorphic (`X` is the colimit of
the objects of `R`) if and only if every representable presheaf satisfies the sheaf condition
for `R`. -/
theorem effectiveEpimorphic_iff_isSheafFor_yoneda {X : C} (S : Sieve X) :
    S.EffectiveEpimorphic ↔ ∀ Y : C, Presieve.IsSheafFor (yoneda.obj Y) S.arrows :=
  Sieve.EffectiveEpimorphic.iff_forall_isSheafFor_yoneda S

/-- II.2.7: being a sheaf does not depend on the universe: `P` is a sheaf if and only if its
image under `𝒰 ⊂ 𝒱` (composition with `uliftFunctor`) is a sheaf. -/
theorem isSheaf_comp_uliftFunctor_iff (J : GrothendieckTopology C) (P : Cᵒᵖ ⥤ Type w) :
    Presieve.IsSheaf J (P ⋙ uliftFunctor.{w'}) ↔ Presieve.IsSheaf J P :=
  Presieve.isSheaf_comp_uliftFunctor_iff J

/-- II.3.2 (4): if `F` is a sheaf, the canonical map `ℓ(F) : F → LF` to the plus construction is
an isomorphism. -/
theorem isIso_toPlus_of_isSheaf (J : GrothendieckTopology C) {P : Cᵒᵖ ⥤ Type (max u v)}
    (hP : Presheaf.IsSheaf J P) : IsIso (J.toPlus P) :=
  J.isIso_toPlus_of_isSheaf P hP

/-- II.3.2 (5): applying the plus construction twice gives a sheaf: `LLF` is a sheaf. -/
theorem isSheaf_plusObj_plusObj (J : GrothendieckTopology C) (P : Cᵒᵖ ⥤ Type (max u v)) :
    Presheaf.IsSheaf J (J.plusObj (J.plusObj P)) :=
  GrothendieckTopology.Plus.isSheaf_plus_plus J P

/-- II.3.4–3.5: the associated sheaf functor `a : Ĉ → C~` exists, is left adjoint to the inclusion
and is left exact. On a site `C : Type u` with hom sets in `Type v` it takes values in
`Type (max u v)`; for a small site this is `Type v`. -/
theorem presheafToSheaf_isLeftAdjoint_preservesFiniteLimits (J : GrothendieckTopology C) :
    (presheafToSheaf J (Type (max u v))).IsLeftAdjoint ∧
      PreservesFiniteLimits (presheafToSheaf J (Type (max u v))) :=
  ⟨(sheafificationAdjunction J _).isLeftAdjoint, inferInstance⟩

/-- II.4.1: the category of sheaves has small limits (computed sectionwise) and small colimits. -/
theorem sheaf_hasLimits_hasColimits (J : GrothendieckTopology C) :
    HasLimitsOfSize.{max u v, max u v} (Sheaf J (Type (max u v))) ∧
      HasColimitsOfSize.{max u v, max u v} (Sheaf J (Type (max u v))) :=
  ⟨inferInstance, Sheaf.instHasColimitsOfSize⟩

/-- II.4.2: in the category of sheaves of sets, a morphism that is a monomorphism and an
epimorphism is an isomorphism. -/
theorem sheaf_balanced (J : GrothendieckTopology C) [HasSheafify J (Type w)] :
    Balanced (Sheaf J (Type w)) :=
  inferInstance

/-- II.4.3 (1), for coproducts: sums of sheaves of sets are universal (stable under base change);
together with `sheaf_finitaryExtensive`, finite sums are disjoint. Universality of arbitrary
colimits is not formalized. -/
theorem sheaf_coproduct_isUniversalColimit (J : GrothendieckTopology C) {I : Type (max u v)}
    (F : I → Sheaf J (Type (max u v))) [HasCoproduct F] :
    IsUniversalColimit (Cofan.mk (∐ F) (Sigma.ι F)) :=
  Sheaf.coproduct_isUniversalColimit F

/-- II.4.3 (1)–(2), finite part: the category of sheaves of sets is finitary extensive (finite
sums are disjoint and universal). -/
theorem sheaf_finitaryExtensive (J : GrothendieckTopology C) [HasSheafify J (Type w)] :
    FinitaryExtensive (Sheaf J (Type w)) :=
  inferInstance

/-- II.4.3 (2) for single morphisms: in the category of sheaves of sets on a small site every
epimorphism is effective (regular). -/
theorem sheaf_isRegularEpiCategory {C : Type v} [SmallCategory C] (J : GrothendieckTopology C) :
    IsRegularEpiCategory (Sheaf J (Type v)) :=
  inferInstance

/-- II.4.3 (4): filtered colimits of sheaves with values in `A` are exact when they are in `A`
(e.g. sheaves of sets or of abelian groups). -/
theorem sheaf_hasExactColimitsOfShape {A : Type u'} [Category.{v'} A] (J : GrothendieckTopology C)
    [HasFiniteLimits A] [HasSheafify J A] (K : Type w) [Category.{w'} K] [HasColimitsOfShape K A]
    [HasExactColimitsOfShape K A] : HasExactColimitsOfShape K (Sheaf J A) :=
  Sheaf.hasExactColimitsOfShape J

/-- II.4.4, for sheaves: a morphism of sheaves of sets is an epimorphism if and only if it is
locally surjective (a "covering morphism"). -/
theorem sheaf_epi_iff_isLocallySurjective (J : GrothendieckTopology C) [HasSheafify J (Type w)]
    {F G : Sheaf J (Type w)} (f : F ⟶ G) : Epi f ↔ Sheaf.IsLocallySurjective f :=
  (Sheaf.isLocallySurjective_iff_epi f).symm

/-- II.4.4.4 (with II 5.5, injectivity): a topology is determined by its category of sheaves:
two topologies with the same sheaves are equal. -/
theorem topology_eq_iff_same_sheaves {J₁ J₂ : GrothendieckTopology C} :
    J₁ = J₂ ↔ ∀ P : Cᵒᵖ ⥤ Type (max v u), Presieve.IsSheaf J₁ P ↔ Presieve.IsSheaf J₂ P :=
  CategoryTheory.topology_eq_iff_same_sheaves

/-- II.4.10: the sheaves `a(h_X)` (more generally the free sheaves on the `h_X` with coefficients in
a generating family of `A`) form a generating family of the category of sheaves. -/
theorem sheaf_isSeparating {A : Type u'} [Category.{v'} A] [HasCoproducts.{v} A]
    (J : GrothendieckTopology C) [HasWeakSheafify J A] {ι : Type w} {S : ι → A}
    (hS : ObjectProperty.IsSeparating (.ofObj S)) :
    ObjectProperty.IsSeparating
      (.ofObj (fun (⟨X, i⟩ : C × ι) ↦ Sheaf.freeYoneda J X (S i))) :=
  Sheaf.isSeparating J hS

/-- II.5.3: a morphism of presheaves is bicovering (in `J.W`) if and only if its associated
morphism of sheaves is an isomorphism. -/
theorem W_iff {A : Type u'} [Category.{v'} A] (J : GrothendieckTopology C) [HasWeakSheafify J A]
    {P₁ P₂ : Cᵒᵖ ⥤ A} (f : P₁ ⟶ P₂) : J.W f ↔ IsIso ((presheafToSheaf J A).map f) :=
  J.W_iff f

/-- II.5.2–5.3: a morphism of presheaves of sets is bicovering if and only if it is locally
injective and locally surjective (SGA: bicovering = covering and its diagonal covering). -/
theorem W_iff_isLocallyInjective_and_isLocallySurjective (J : GrothendieckTopology C)
    {P₁ P₂ : Cᵒᵖ ⥤ Type (max u v)} (f : P₁ ⟶ P₂) :
    J.W f ↔ Presheaf.IsLocallyInjective J f ∧ Presheaf.IsLocallySurjective J f :=
  J.W_iff_isLocallyBijective f

/-- II.5.3 for sieves (with II 5.5, Stacks): on a small site, a sieve `S` on `X` is a covering sieve
if and only if the associated morphism of sheaves `a(S) → a(h_X)` is an isomorphism. -/
theorem mem_iff_isIso_sheafify_functorInclusion {C : Type v} [SmallCategory C]
    (J : GrothendieckTopology C) (X : C) (S : Sieve X) :
    S ∈ J X ↔ IsIso ((presheafToSheaf J (Type v)).map S.functorInclusion) :=
  sieve_sheafification_iff J X S

/-- II.6.1–6.2: a presheaf `F` with values in `A` is a sheaf if and only if, for every covering
sieve `R` of `X`, `F(X)` is the projective limit of the `F(Y)` over `R` (mathlib's definition
`Presheaf.IsSheaf` is SGA's: each `Hom(S, F(-))` is a sheaf of sets). -/
theorem isSheaf_iff_isLimit {A : Type u'} [Category.{v'} A] (J : GrothendieckTopology C)
    (P : Cᵒᵖ ⥤ A) :
    Presheaf.IsSheaf J P ↔
      ∀ ⦃X : C⦄, ∀ S ∈ J X, Nonempty (IsLimit (P.mapCone S.arrows.cocone.op)) :=
  Presheaf.isSheaf_iff_isLimit J P

/-- II.6.3: a presheaf with values in a category of algebraic structures (whose forgetful functor
commutes with limits and reflects isomorphisms) is a sheaf if and only if the underlying presheaf
of sets is one. -/
theorem isSheaf_iff_isSheaf_forget {A : Type u'} [Category.{max u v} A] (J : GrothendieckTopology C)
    (P : Cᵒᵖ ⥤ A) (s : A ⥤ Type (max v u)) [HasLimits A] [PreservesLimits s]
    [s.ReflectsIsomorphisms] : Presheaf.IsSheaf J P ↔ Presheaf.IsSheaf J (P ⋙ s) :=
  Presheaf.isSheaf_iff_isSheaf_forget J P s

open scoped Stacks.SheafLimitsProd in
/-- II.6.3.1, for groups (Stacks): sheaves of groups are the group objects of the category of
sheaves of sets (for the cartesian structure given by the products of sheaves). The cases of
monoids, rings and modules are not formalized. -/
theorem nonempty_sheafGrp_equiv (J : GrothendieckTopology C) :
    Nonempty (Sheaf J GrpCat.{max u v} ≌ Grp (Sheaf J (Type (max u v)))) :=
  ⟨Sites.GrpSheaf.equivalence J⟩

/-- II.6.5: an adjunction `G ⊣ F` between categories of coefficients (e.g. free ⊣ forget) induces
the adjunction `a ∘ G ⊣ F` between the categories of sheaves. -/
theorem sheafCompose_isRightAdjoint {D : Type u'} [Category.{v'} D] {E : Type w}
    [Category.{w'} E] (J : GrothendieckTopology C) {F : D ⥤ E} {G : E ⥤ D} [HasWeakSheafify J D]
    [J.HasSheafCompose F] (adj : G ⊣ F) : (sheafCompose J F).IsRightAdjoint :=
  (Sheaf.adjunction J adj).isRightAdjoint

/-- II.6.7: sheaves of abelian groups (more generally with values in an abelian category) form an
abelian category, which is Grothendieck abelian (AB5 with a generator) on a small site. -/
theorem sheaf_isGrothendieckAbelian {C : Type v} [SmallCategory C] (J : GrothendieckTopology C)
    {A : Type u'} [Category.{v} A] [Abelian A] [IsGrothendieckAbelian.{v} A] [HasSheafify J A] :
    Nonempty (Abelian (Sheaf J A)) ∧ IsGrothendieckAbelian.{v} (Sheaf J A) :=
  ⟨⟨inferInstance⟩, inferInstance⟩

/-- II.6.7 for a sheaf of rings `A` (mathlib): the sheaves of `A`-modules on a small site form a
Grothendieck abelian category (AB 5 with a generator). Site, ring and modules are in one universe;
SGA's (AB 3)* (products) holds in every Grothendieck abelian category. -/
theorem sheafOfModules_isGrothendieckAbelian {C : Type v} [SmallCategory C]
    {J : GrothendieckTopology C} (A : Sheaf J RingCat.{v}) :
    IsGrothendieckAbelian.{v} (SheafOfModules.{v} A) :=
  inferInstance

/-- II.6.9 (via II 6.7 and I 7.12): the category of sheaves of abelian groups on a small site has
enough injectives. -/
theorem sheaf_enoughInjectives {C : Type v} [SmallCategory C] (J : GrothendieckTopology C)
    {A : Type u'} [Category.{v} A] [Abelian A] [IsGrothendieckAbelian.{v} A] [HasSheafify J A] :
    EnoughInjectives (Sheaf J A) :=
  have := (sheaf_isGrothendieckAbelian J (A := A)).2
  IsGrothendieckAbelian.enoughInjectives

end SGA.SGA4.ExposeII
