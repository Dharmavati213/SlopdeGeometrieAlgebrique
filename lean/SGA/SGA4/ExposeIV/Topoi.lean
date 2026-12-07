/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.CategoryTheory.Generator.Sheaf
import Mathlib.CategoryTheory.Generator.Type
import Mathlib.CategoryTheory.EquivalenceRelation
import Mathlib.CategoryTheory.Limits.Shapes.DisjointCoproduct
import Mathlib.CategoryTheory.Sites.Spaces
import Mathlib.CategoryTheory.LocallyCartesianClosed.Over
import Mathlib.CategoryTheory.Action.Basic
import SGA.Foundations.Topos.Basic
import SGA.Foundations.Topos.MorphismOfTopoi
import StacksFrontier.CategoryTheory.Sites.QuasiCompact.FiniteCoproducts
import StacksFrontier.CategoryTheory.Sites.MorphismOfSites.TopologicalComparison
import StacksFrontier.CategoryTheory.Sites.Topos.LocalizationOfTopoi
import StacksFrontier.CategoryTheory.Sites.Subtopos.Subtopoi

/-!
# SGA 4 IV §§1–5: topoi, morphisms of topoi, induced topoi

A topos is a category equivalent to the sheaves of sets on a small site
(`CategoryTheory.IsGrothendieckTopos`, `SGA.Foundations.Topos.Basic`); morphisms of topoi are the
Stacks Project's `MorphismOfTopoi` (an adjoint pair `f⁻¹ ⊣ f_*` with `f⁻¹` left exact), which form
a category `Homtop(E, F)` (`SGA.Foundations.Topos.MorphismOfTopoi`). Without Giraud's theorem,
"let `E` be a topos" is phrased here as "let `(C, J)` be a small site, `E = Sh(C, J)`".

* IV 1.1.2 for `Sh(C)`: finite limits, universal sums (finite ones disjoint), a small generating
  family; (c), effectivity of equivalence relations, is not formalized.
* IV 1.2: Giraud's theorem, recorded as `GiraudStatement`; (i) ⇒ (i') is proved (Stacks 03CI).
* IV 2.1, 2.2, 2.4, 2.6: `Top(X)`, the punctual topos, `B_G` for a discrete group and presheaf
  topoi are topoi.
* IV 3.1–3.2: direct images commute with limits, inverse images with colimits; the category of
  morphisms of topoi and the full faithfulness of `u ↦ u_*` and `u ↦ u^*`.
* IV 4.1, 4.3, 4.7, 4.9.1, 4.9.4: `Top(f)`, the morphism to the punctual topos, morphisms
  defined by cocontinuous functors and by morphisms of sites, and every morphism of topoi comes
  from a morphism of sites after an equivalence (Stacks 03A2).
* IV 5.1–5.2: `E/F` is a topos and `j_F : E/F → E` is a morphism of topoi with
  `j_{F!} ⊣ j_F^* ⊣ j_{F*}` and `j_F^* = (- × F)`.

Missing: Giraud (ii)/(iii)/(iv) ⇒ (i) (with IV 1.1.2 c) for sheaves), IV 1.4–1.8 (sheaves on a
topos are limit-preserving functors; colimit-preserving functors out of a topos are left
adjoints), IV 2.3, 2.5 and 2.7 (`B_G` for topological and pro-groups, big topoi), IV 4.2.3–4.2.4
(morphisms `Top(X) → Top(Y)` for `Y` sober), IV 4.9.4 as an equivalence of categories, IV
5.11–5.12 (morphisms of induced topoi).
-/

universe w v u

open CategoryTheory Limits Opposite

namespace SGA.SGA4.ExposeIV

section Giraud

/-- IV.1.1.2 c): every equivalence relation in `E` is universally effective. -/
def EquivalenceRelationsUniversallyEffective (E : Type u) [Category.{w} E] : Prop :=
  ∀ ⦃R A : E⦄ (p₁ p₂ : R ⟶ A), IsEquivalenceRelation p₁ p₂ →
    IsUniversallyEffectiveEquivalenceRelation p₁ p₂

/-- IV.1.1.2: the exactness conditions a)–d) of Giraud's theorem on a category `E` with hom sets
in `Type w`: finite limits; small sums, disjoint and universal; equivalence relations
universally effective; a small generating family. -/
structure GiraudConditions (E : Type u) [Category.{w} E] : Prop where
  hasFiniteLimits : HasFiniteLimits E
  hasCoproducts : HasCoproducts.{w} E
  coproductsDisjoint : ∀ ι : Type w, CoproductsOfShapeDisjoint E ι
  coproductsUniversal :
    ∀ (ι : Type w) (X : ι → E) (c : Cofan X), IsColimit c → IsUniversalColimit c
  equivalenceRelationsUniversallyEffective : EquivalenceRelationsUniversallyEffective E
  exists_isSeparating : ∃ (ι : Type w) (G : ι → E), (ObjectProperty.ofObj G).IsSeparating

/-- IV.1.2 (Giraud's theorem), (i) ⇔ (ii) (statement only): a category with `w`-small hom sets is
a topos if and only if it satisfies the conditions a)–d) of IV 1.1.2. Not formalized: neither
direction is in mathlib or the Stacks Project in Lean (Stacks 03CI gives (i) ⇒ (i'),
`isGrothendieckTopos_iff_exists_subcanonical_hasFiniteLimits`). -/
def GiraudStatement : Prop :=
  ∀ (E : Type u) [Category.{w} E], IsGrothendieckTopos.{w} E ↔ GiraudConditions E

/-- IV.1.2, (i) ⇔ (i') (Stacks 03CI): a category is a topos if and only if it is equivalent to the
category of sheaves on a small site with finite limits whose topology is subcanonical. -/
theorem isGrothendieckTopos_iff_exists_subcanonical_hasFiniteLimits (E : Type u)
    [Category.{v} E] :
    IsGrothendieckTopos.{w} E ↔
      ∃ (D : Type w) (_ : SmallCategory D) (K : GrothendieckTopology D) (_ : K.Subcanonical)
        (_ : HasFiniteLimits D), Nonempty (E ≌ Sheaf K (Type w)) :=
  ⟨IsGrothendieckTopos.exists_subcanonical_hasFiniteLimits,
    fun ⟨_, _, K, _, _, ⟨e⟩⟩ ↦ (isGrothendieckTopos_sheaf K).of_equivalence e⟩

variable {C : Type w} [SmallCategory C] (J : GrothendieckTopology C)

/-- IV.1.1.2 a), and existence of small sums (b)), for `E = Sh(C)`. -/
theorem sheaf_hasFiniteLimits_hasCoproducts :
    HasFiniteLimits (Sheaf J (Type w)) ∧ HasCoproducts.{w} (Sheaf J (Type w)) :=
  have : HasSheafify J (Type w) := inferInstanceAs (HasSheafify J (Type (max w w)))
  have : HasColimitsOfSize.{w, w} (Sheaf J (Type w)) := Sheaf.instHasColimitsOfSize
  ⟨inferInstance, inferInstance⟩

/-- IV.1.1.2 b), universality, for `E = Sh(C)`: small sums are universal (Stacks). -/
theorem sheaf_coproduct_isUniversalColimit {I : Type w} (F : I → Sheaf J (Type w))
    [HasCoproduct F] : IsUniversalColimit (Cofan.mk (∐ F) (Sigma.ι F)) :=
  Sheaf.coproduct_isUniversalColimit (J := J) F

/-- IV.1.1.2 b), finite sums, for `E = Sh(C)`: `Sh(C)` is finitary extensive, so finite sums are
disjoint and universal. -/
theorem sheaf_finitaryExtensive : FinitaryExtensive (Sheaf J (Type w)) :=
  have : HasSheafify J (Type w) := inferInstanceAs (HasSheafify J (Type (max w w)))
  inferInstance

/-- IV.1.1.2 d), for `E = Sh(C)`: the sheaves `a(h_X)`, `X ∈ C`, form a small generating family. -/
theorem sheaf_exists_isSeparating :
    ∃ (ι : Type w) (G : ι → Sheaf J (Type w)), (ObjectProperty.ofObj G).IsSeparating := by
  have : HasSheafify J (Type w) := inferInstanceAs (HasSheafify J (Type (max w w)))
  exact ⟨C × Unit, _, Sheaf.isSeparating J (S := fun _ : Unit ↦ PUnit.{w + 1})
    (Types.isSeparator_punit.of_le
      (ObjectProperty.singleton_le_iff.2 (ObjectProperty.ofObj_apply _ ())))⟩

end Giraud

section Examples

/-- IV.2.1: for a topological space `X`, the category `Top(X)` of sheaves of sets on `X` is a
topos. -/
theorem isGrothendieckTopos_sheaf_opens (X : Type w) [TopologicalSpace X] :
    IsGrothendieckTopos.{w} (Sheaf (Opens.grothendieckTopology X) (Type w)) :=
  isGrothendieckTopos_sheaf _

/-- IV.2.2: the punctual topos `Set` is a topos. -/
theorem isGrothendieckTopos_punctual : IsGrothendieckTopos.{w} (Type w) :=
  isGrothendieckTopos_type

/-- IV.2.3–2.4, discrete case: for a group (or monoid) `G`, the category `B_G` of `G`-sets is a
topos: it is the category of presheaves of sets on the one-object category `G`. Groups with a
topology (IV 2.3 proper) and pro-groups (IV 2.7) are not formalized. -/
theorem isGrothendieckTopos_action (G : Type w) [Monoid G] :
    IsGrothendieckTopos.{w} (Action (Type w) G) := by
  have : EssentiallySmall.{w} (SingleObj G)ᵒᵖ := essentiallySmall_of_small_of_locallySmall _
  refine (isGrothendieckTopos_sheaf_of_essentiallySmall
    (⊥ : GrothendieckTopology (SingleObj G)ᵒᵖ)).of_equivalence ?_
  exact (Action.functorCategoryEquivalence (Type w) G).trans
    ((opOpEquivalence (SingleObj G)).congrLeft.symm.trans (sheafBotEquivalence _).symm)

/-- IV.2.6: the presheaves of sets on a small category form a topos. -/
theorem isGrothendieckTopos_presheaf (C : Type w) [SmallCategory C] :
    IsGrothendieckTopos.{w} (Cᵒᵖ ⥤ Type w) :=
  CategoryTheory.isGrothendieckTopos_presheaf C

end Examples

section Morphisms

variable {E : Type u} [Category.{v} E] {F : Type u} [Category.{v} F]

/-- IV.3.1.1–3.1.2: the direct image of a morphism of topoi commutes with all limits and the
inverse image with all colimits (and, by definition, with finite limits). -/
theorem morphismOfTopoi_preserves (f : MorphismOfTopoi E F) :
    PreservesLimitsOfSize.{w, w} f.pushforward ∧ PreservesColimitsOfSize.{w, w} f.inverseImage ∧
      PreservesFiniteLimits f.inverseImage :=
  ⟨f.adj.rightAdjoint_preservesLimits, f.adj.leftAdjoint_preservesColimits,
    f.preservesFiniteLimits⟩

/-- IV.3.2: the functor `u ↦ u_*` from the category `Homtop(E, F)` of morphisms of topoi to
the category of functors is fully faithful. -/
theorem pushforwardFunctor_full_faithful :
    (MorphismOfTopoi.pushforwardFunctor E F).Full ∧
      (MorphismOfTopoi.pushforwardFunctor E F).Faithful :=
  ⟨inferInstance, inferInstance⟩

/-- IV.3.2.1: `Hom(u_*, v_*) ≅ Hom(v^*, u^*)`: the contravariant functor `u ↦ u^*` on
`Homtop(E, F)` is fully faithful. -/
theorem inverseImageFunctor_full_faithful :
    (MorphismOfTopoi.inverseImageFunctor E F).Full ∧
      (MorphismOfTopoi.inverseImageFunctor E F).Faithful :=
  ⟨(MorphismOfTopoi.fullyFaithfulInverseImageFunctor E F).full,
    (MorphismOfTopoi.fullyFaithfulInverseImageFunctor E F).faithful⟩

/-- IV.4.1.1: a continuous map `f : X → Y` defines a morphism of topoi `Top(f) : Top(X) → Top(Y)`,
with `Top(f)_* = f_*` and `Top(f)^* = f⁻¹` (Stacks 00X2: `f⁻¹ : Ouv(Y) → Ouv(X)` is a morphism of
sites). -/
noncomputable def topMorphism {X Y : TopCat.{w}} (f : X ⟶ Y) :
    MorphismOfTopoi (Sheaf (Opens.grothendieckTopology X) (Type w))
      (Sheaf (Opens.grothendieckTopology Y) (Type w)) :=
  (StacksZariskiSite.isMorphismOfSites_opensMap f).morphismOfTopoi

/-- IV.4.3: for a site `C`, the global sections functor `Γ` and the constant sheaf functor form a
morphism of topoi `Sh(C) → Set` to the punctual topos (`MorphismOfTopoi.ofGlobalSections`). -/
theorem ofGlobalSections_pushforward {C : Type w} [SmallCategory C]
    (J : GrothendieckTopology C) [HasSheafify J (Type w)] [HasGlobalSectionsFunctor J (Type w)] :
    (MorphismOfTopoi.ofGlobalSections J).pushforward = Sheaf.Γ J (Type w) ∧
      (MorphismOfTopoi.ofGlobalSections J).inverseImage = constantSheaf J (Type w) :=
  ⟨rfl, rfl⟩

/-- IV.4.9.1 (Stacks 00XC): a morphism of sites `C' → C` given by a continuous functor
`u : C ⥤ C'` with left exact `u^s` (`Functor.IsMorphismOfSites`) defines a morphism of topoi
`Sh(C') → Sh(C)` with direct image `u_s` and inverse image `u^s`. -/
theorem isMorphismOfSites_morphismOfTopoi {C C' : Type w} [SmallCategory C] [SmallCategory C']
    {J : GrothendieckTopology C} {J' : GrothendieckTopology C'} {u : C ⥤ C'}
    (h : u.IsMorphismOfSites J J') :
    have := h.isContinuous
    h.morphismOfTopoi.pushforward = u.sheafPushforwardContinuous (Type w) J J' ∧
      h.morphismOfTopoi.inverseImage = u.sheafPullback (Type w) J J' :=
  ⟨rfl, rfl⟩

/-- IV.4.9.4, object level (Stacks 03A2): every morphism of topoi `Sh(C) → Sh(D)` is, up to
isomorphism of direct images, the composite of the equivalence defined by a dense subsite
`v : C ⥤ C'` and the morphism of topoi defined by a morphism of sites `u : D ⥤ C'`. The equivalence
of categories `Homtop(E, Sh(D)) ≃ Morsite(D, E)` is not formalized. -/
theorem morphismOfTopoi_exists_isMorphismOfSites {C : Type w} [SmallCategory C]
    {D : Type w} [SmallCategory D] {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    (f : MorphismOfTopoi (Sheaf J (Type w)) (Sheaf K (Type w))) :
    ∃ (C' : Type w) (_ : SmallCategory C') (J' : GrothendieckTopology C') (v : C ⥤ C')
      (u : D ⥤ C') (_ : v.IsDenseSubsite J J') (_ : _root_.IsMorphismOfSites.{w} u K J'),
      Nonempty (f.pushforward ≅ v.sheafPushforwardCocontinuous (Type w) J J' ⋙
        u.sheafPushforwardContinuous (Type w) K J') := by
  obtain ⟨C', _, J', v, u, hv, hu, -, -, h⟩ :=
    MorphismOfTopoi.exists_isDenseSubsite_isMorphismOfSites_pushforward_iso f
  exact ⟨C', inferInstance, J', v, u, hv, hu, h⟩

end Morphisms

section Localization

variable {C : Type w} [SmallCategory C] {J : GrothendieckTopology C}

/-- IV.5.1: for a sheaf `F` on a small site `C`, the induced category `Sh(C)/F` is a topos: it is
equivalent to the sheaves on the site `C/F` (Stacks 0791, III 5.4). -/
theorem isGrothendieckTopos_over (F : Sheaf J (Type w)) : IsGrothendieckTopos.{w} (Over F) := by
  obtain ⟨-, -, -, -, E, -⟩ := Presheaf.IsSheaf.exists_sheafEquivalence_costructuredArrow_yoneda F.2
  exact (isGrothendieckTopos_sheaf _).of_equivalence E.symm

/-- IV.5.2: for a sheaf `F` on a small site `C`, there is a morphism of topoi
`j_F : Sh(C)/F → Sh(C)` whose inverse image `j_F^*` is right adjoint to the forgetful functor
`j_{F!} : Sh(C)/F → Sh(C)`, and is `H ↦ (H × F → F)` (Stacks 0791, 04GZ). -/
theorem exists_localization_morphismOfTopoi (F : Sheaf J (Type w)) :
    ∃ f : MorphismOfTopoi (Over F) (Sheaf J (Type w)),
      Nonempty (Over.forget F ⊣ f.inverseImage) ∧ Nonempty (f.inverseImage ≅ toOver F) := by
  obtain ⟨-, -, hc, hcc, E, -, ⟨adj⟩⟩ :=
    Presheaf.IsSheaf.exists_sheafEquivalence_costructuredArrow_yoneda F.2
  let j := CostructuredArrow.proj (yoneda : C ⥤ Cᵒᵖ ⥤ Type w) F.obj
  let K := j.restrictedTopology J
  have := adj.rightAdjoint_preservesLimits
  let f : MorphismOfTopoi (Over F) (Sheaf J (Type w)) :=
    { pushforward := E.inverse ⋙ j.sheafPushforwardCocontinuous (Type w) K J
      inverseImage := j.sheafPushforwardContinuous (Type w) K J ⋙ E.functor
      adj := (j.sheafAdjunctionCocontinuous (Type w) K J).comp E.toAdjunction
      preservesFiniteLimits := comp_preservesFiniteLimits _ _ }
  have adj' : Over.forget F ⊣ f.inverseImage :=
    (E.symm.toAdjunction.comp adj).ofNatIsoLeft
      (Functor.isoWhiskerLeft E.inverse (Iso.refl _) ≪≫ (Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight E.counitIso _ ≪≫ Functor.leftUnitor _)
  exact ⟨f, ⟨adj'⟩, ⟨adj'.rightAdjointUniq (forgetAdjToOver F)⟩⟩

end Localization

end SGA.SGA4.ExposeIV
