/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic
import Mathlib.CategoryTheory.Adjunction.Evaluation
import Mathlib.CategoryTheory.Adjunction.Triple
import Mathlib.CategoryTheory.Functor.ReflectsIso.Jointly
import Mathlib.CategoryTheory.Limits.Constructions.Equalizers
import Mathlib.CategoryTheory.Limits.Constructions.FiniteProductsOfBinaryProducts
import Mathlib.CategoryTheory.Limits.Constructions.LimitsOfProductsAndEqualizers
import Mathlib.CategoryTheory.Limits.EssentiallySmall
import Mathlib.CategoryTheory.Limits.Fubini
import Mathlib.CategoryTheory.Pi.Basic
import SGA.SGA4.ExposeI.KanExtensionFormulas
import SGA.SGA4.ExposeI.SetLimits

/-!
# SGA 4, Exposé I, §§1–6: tests for limits and exactness

* 1.1.1: functor categories are small, or have small sets of arrows.
* 2.3, with fibre products: `hasLimitsOfSize_tfae`; the dual form 2.3.1.
* 2.4.2: tests for left exact functors (`preservesFiniteLimits_tfae`).
* 2.5.0: limits commute with limits (`exists_isLimit_uncurry`).
* 2.7.1: amalgamated sums and cokernels make a category pseudo-filtered.
* 2.12: a limit over a category with enough products of pairs (`isLimitProductCone`,
  `limitIsoEqualizer`).
* 3.3: every colimit of presheaves that exists is universal (`isUniversalColimit_presheaf`).
* 5.2, 5.4 (4), 5.7 b): `u_!` is left exact, or fully faithful, for presheaves with values in any
  category `D`.
* 6.1.1: a family of functors is faithful, or conservative, if and only if the functor to the
  product is.
-/

universe w w' v u v' u' v'' u''

open CategoryTheory Limits Opposite

namespace SGA.SGA4.ExposeI

section FunctorCategories

/-- I.1.1.1 a): if `C` and `D` are small, then there is only a small set of functors from `C` to
`D`. (For the arrows between them see b).) -/
theorem small_functor (C : Type u) [Category.{v} C] [Small.{w} C] [LocallySmall.{w} C]
    (D : Type u') [Category.{v'} D] [Small.{w} D] [LocallySmall.{w} D] : Small.{w} (C ⥤ D) := by
  let f (F : C ⥤ D) : Σ o : C → D, ∀ X Y : C, (X ⟶ Y) → (o X ⟶ o Y) :=
    ⟨F.obj, fun X Y g => F.map g⟩
  refine small_of_injective (f := f) fun F G h => ?_
  have key : ∀ p : Σ o : C → D, ∀ X Y : C, (X ⟶ Y) → (o X ⟶ o Y), f G = p →
      ∀ (X Y : C) (g : X ⟶ Y), p.1 X = G.obj X ∧ p.2 X Y g ≍ G.map g := by
    rintro _ rfl X Y g
    exact ⟨rfl, HEq.rfl⟩
  exact Functor.hext (fun X => (key _ h.symm X X (𝟙 X)).1) fun X Y g => (key _ h.symm X Y g).2

/-- I.1.1.1 b): if `C` is small and `D` has small sets of arrows, then so has the category of
functors from `C` to `D`. -/
theorem locallySmall_functor (C : Type u) [Category.{v} C] [Small.{w} C]
    (D : Type u') [Category.{v'} D] [LocallySmall.{w} D] : LocallySmall.{w} (C ⥤ D) where
  hom_small F G := small_of_injective (f := fun (a : F ⟶ G) => (a.app : ∀ X, F.obj X ⟶ G.obj X))
    fun _ _ h => NatTrans.ext h

end FunctorCategories

section Limits

variable (C : Type u) [Category.{v} C]

/-- I.2.3: these are equivalent: `C` has small limits; it has small products and kernels of pairs;
it has small products and fibre products. -/
theorem hasLimitsOfSize_tfae : List.TFAE [HasLimitsOfSize.{w, w} C,
    HasProducts.{w} C ∧ HasEqualizers C, HasProducts.{w} C ∧ HasPullbacks C] := by
  tfae_have 1 → 2 := fun h => ⟨fun J => inferInstance,
    hasLimitsOfShape_of_essentiallySmall.{w} WalkingParallelPair C⟩
  tfae_have 2 → 1 := fun ⟨_, _⟩ => has_limits_of_hasEqualizers_and_products
  tfae_have 1 → 3 := fun h => ⟨fun J => inferInstance,
    hasLimitsOfShape_of_essentiallySmall.{w} WalkingCospan C⟩
  tfae_have 3 → 2 := fun ⟨h, h'⟩ => ⟨h, by
    have : HasFiniteProducts C := hasFiniteProducts_of_hasProducts.{w} C
    exact hasEqualizers_of_hasPullbacks_and_binary_products⟩
  tfae_finish

/-- I.2.3.1, colimits: these are equivalent: `C` has small colimits; it has small sums and cokernels
of pairs; it has small sums and amalgamated sums. -/
theorem hasColimitsOfSize_tfae : List.TFAE [HasColimitsOfSize.{w, w} C,
    HasCoproducts.{w} C ∧ HasCoequalizers C, HasCoproducts.{w} C ∧ HasPushouts C] := by
  tfae_have 1 → 2 := fun h => ⟨fun J => inferInstance,
    Limits.hasColimitsOfShape_of_essentiallySmall.{w} WalkingParallelPair C⟩
  tfae_have 2 → 1 := fun ⟨_, _⟩ => has_colimits_of_hasCoequalizers_and_coproducts
  tfae_have 1 → 3 := fun h => ⟨fun J => inferInstance,
    Limits.hasColimitsOfShape_of_essentiallySmall.{w} WalkingSpan C⟩
  tfae_have 3 → 2 := fun ⟨h, h'⟩ => ⟨h, by
    have : HasFiniteCoproducts C := hasFiniteCoproducts_of_hasCoproducts.{w} C
    exact hasCoequalizers_of_hasPushouts_and_binary_coproducts⟩
  tfae_finish

/-- I.2.3.1, finite limits. -/
theorem hasFiniteLimits_tfae : List.TFAE [HasFiniteLimits C,
    HasFiniteProducts C ∧ HasEqualizers C, HasTerminal C ∧ HasPullbacks C] := by
  tfae_have 1 → 2 := fun h => ⟨inferInstance, inferInstance⟩
  tfae_have 2 → 1 := fun ⟨_, _⟩ => hasFiniteLimits_of_hasEqualizers_and_finite_products
  tfae_have 1 → 3 := fun h => ⟨inferInstance, inferInstance⟩
  tfae_have 3 → 1 := fun ⟨_, _⟩ => hasFiniteLimits_of_hasTerminal_and_pullbacks
  tfae_finish

variable {C}
variable {D : Type u'} [Category.{v'} D]

/-- I.2.4.2: for a functor on a category with finite limits, these are equivalent: it is left exact;
it keeps the final object, products of pairs and kernels of pairs; it keeps the final object and
fibre products. -/
theorem preservesFiniteLimits_tfae [HasFiniteLimits C] (F : C ⥤ D) : List.TFAE
    [PreservesFiniteLimits F,
      PreservesLimitsOfShape (Discrete PEmpty.{1}) F ∧
        PreservesLimitsOfShape (Discrete WalkingPair) F ∧
        PreservesLimitsOfShape WalkingParallelPair F,
      PreservesLimitsOfShape (Discrete PEmpty.{1}) F ∧
        PreservesLimitsOfShape WalkingCospan F] := by
  tfae_have 1 → 2 := fun h => ⟨inferInstance, inferInstance, inferInstance⟩
  tfae_have 2 → 1 := fun ⟨_, _, _⟩ => by
    have := PreservesFiniteProducts.of_preserves_binary_and_terminal F
    exact preservesFiniteLimits_of_preservesEqualizers_and_finiteProducts F
  tfae_have 1 → 3 := fun h => ⟨inferInstance, inferInstance⟩
  tfae_have 3 → 1 := fun ⟨_, _⟩ => preservesFiniteLimits_of_preservesTerminal_and_pullbacks F
  tfae_finish

variable {I : Type u''} [Category.{v''} I] {J : Type w} [Category.{w'} J]

/-- I.2.5.0: let `G(i, j)` be a functor of two variables. Suppose that each `G(i, -)` has a limit,
and that these limits have a limit. Then this is a limit of `G`. (The cones `D.obj i` are the
limits of the `G(i, -)`, and `d` is the limit of these.) -/
theorem exists_isLimit_uncurry {G : I ⥤ J ⥤ C} (D : DiagramOfCones G)
    (Q : ∀ i, IsLimit (D.obj i)) (d : Cone D.conePoints) (hd : IsLimit d) :
    ∃ e : Cone (Functor.uncurry.obj G), Nonempty (IsLimit e) ∧
      Nonempty (coneOfConeUncurry Q e ≅ d) := by
  let e : Cone (Functor.uncurry.obj G) :=
    { pt := d.pt
      π :=
        { app := fun p => d.π.app p.1 ≫ (D.obj p.1).π.app p.2
          naturality := fun p q f => by
            have h := d.w f.1
            have h₁ := (D.map f.1).w q.2
            have h₂ := (D.obj p.1).w f.2
            dsimp at h h₁ h₂ ⊢
            rw [Category.id_comp, ← h]
            refine (Category.assoc _ _ _).trans ?_
            refine (congrArg (d.π.app p.1 ≫ ·) h₁).trans ?_
            rw [← h₂, Category.assoc, (G.map f.1).naturality f.2]
            exact (Category.assoc _ _ _).symm } }
  let a : coneOfConeUncurry Q e ≅ d := Cone.ext (Iso.refl _) fun i =>
    (Q i).hom_ext fun j => by
      refine ((Q i).fac _ j).trans ?_
      exact congrArg (· ≫ (D.obj i).π.app j) (Category.id_comp (d.π.app i)).symm
  exact ⟨e, ⟨IsLimit.ofConeOfConeUncurry Q (hd.ofIsoLimit a.symm)⟩, ⟨a⟩⟩

end Limits

section PseudoFiltered

variable (I : Type u) [Category.{v} I]

/-- I.2.7.1: if `I` has amalgamated sums and cokernels of pairs, then it is pseudo-filtered. Here
are the conditions PS 1) and PS 2). -/
theorem pseudoFiltered_of_hasPushouts [HasPushouts I] [HasCoequalizers I] :
    (∀ ⦃i j j' : I⦄ (a : i ⟶ j) (b : i ⟶ j'), ∃ (k : I) (c : j ⟶ k) (d : j' ⟶ k), a ≫ c = b ≫ d) ∧
      ∀ ⦃i j : I⦄ (a b : i ⟶ j), ∃ (k : I) (c : j ⟶ k), a ≫ c = b ≫ c :=
  ⟨fun _ _ _ a b => ⟨pushout a b, pushout.inl a b, pushout.inr a b, pushout.condition⟩,
    fun _ _ a b => ⟨coequalizer a b, coequalizer.π a b, coequalizer.condition a b⟩⟩

/-- I.2.7.1: if `I` is not empty and has sums of pairs and cokernels of pairs, then it is
filtered. -/
theorem isFiltered_of_hasBinaryCoproducts [Nonempty I] [HasBinaryCoproducts I]
    [HasCoequalizers I] : IsFiltered I where
  cocone_objs i j := ⟨i ⨿ j, coprod.inl, coprod.inr, trivial⟩
  cocone_maps _ _ a b := ⟨coequalizer a b, coequalizer.π a b, coequalizer.condition a b⟩

end PseudoFiltered

section EnoughProducts

variable {C : Type u} [Category.{v} C] {I : Type u'} [Category.{v'} I] {A : Type w} (i : A → I)
  [∀ a b, HasBinaryProduct (i a) (i b)]

section

variable (F : Iᵒᵖ ⥤ C) [HasProduct fun a => F.obj (op (i a))]
  [HasProduct fun p : A × A => F.obj (op (i p.1 ⨯ i p.2))]

/-- The first of the two arrows in I.2.12. -/
noncomputable abbrev pairsFst :
    (∏ᶜ fun a => F.obj (op (i a))) ⟶ ∏ᶜ fun p : A × A => F.obj (op (i p.1 ⨯ i p.2)) :=
  Pi.lift fun p => Pi.π _ p.1 ≫ F.map prod.fst.op

/-- The second of the two arrows in I.2.12. -/
noncomputable abbrev pairsSnd :
    (∏ᶜ fun a => F.obj (op (i a))) ⟶ ∏ᶜ fun p : A × A => F.obj (op (i p.1 ⨯ i p.2)) :=
  Pi.lift fun p => Pi.π _ p.2 ≫ F.map prod.snd.op

variable [HasEqualizer (pairsFst i F) (pairsSnd i F)]

/-- On the kernel of the two arrows, the two ways to go to `F(X)` agree. -/
theorem equalizer_comp_map {X : I} {a b : A} (f : X ⟶ i a) (g : X ⟶ i b) :
    equalizer.ι (pairsFst i F) (pairsSnd i F) ≫ Pi.π _ a ≫ F.map f.op =
      equalizer.ι (pairsFst i F) (pairsSnd i F) ≫ Pi.π _ b ≫ F.map g.op := by
  have h := equalizer.condition (pairsFst i F) (pairsSnd i F) =≫ Pi.π _ (a, b)
  simp only [Category.assoc, Pi.lift_π] at h
  have hf : f.op = (prod.fst : i a ⨯ i b ⟶ i a).op ≫ (prod.lift f g).op := by
    rw [← op_comp, prod.lift_fst]
  have hg : g.op = (prod.snd : i a ⨯ i b ⟶ i b).op ≫ (prod.lift f g).op := by
    rw [← op_comp, prod.lift_snd]
  rw [hf, hg, F.map_comp, F.map_comp]
  simpa only [Category.assoc] using h =≫ F.map (prod.lift f g).op

variable (hi : ∀ X : I, ∃ a, Nonempty (X ⟶ i a))

/-- The kernel of the two arrows of I.2.12, as a cone over `F`. -/
noncomputable def productCone : Cone F where
  pt := equalizer (pairsFst i F) (pairsSnd i F)
  π :=
    { app := fun X => equalizer.ι (pairsFst i F) (pairsSnd i F) ≫ Pi.π _ (hi X.unop).choose ≫
        F.map (hi X.unop).choose_spec.some.op
      naturality := fun X Y f => by
        refine (Category.id_comp _).trans ?_
        rw [Category.assoc, Category.assoc, ← F.map_comp]
        exact equalizer_comp_map i F (hi Y.unop).choose_spec.some
          (f.unop ≫ (hi X.unop).choose_spec.some) }

theorem productCone_π_app {X : I} {a : A} (f : X ⟶ i a) : (productCone i F hi).π.app (op X) =
    equalizer.ι (pairsFst i F) (pairsSnd i F) ≫ Pi.π _ a ≫ F.map f.op :=
  equalizer_comp_map i F _ f

/-- I.2.12: let `F` be a contravariant functor on a category `I`. Suppose that there are objects
`i_a` of `I` such that the products `i_a × i_b` exist, and such that every object has an arrow to
some `i_a`. Then the kernel of the two arrows from the product of the `F(i_a)` to the product of the
`F(i_a × i_b)` is a limit of `F`. -/
noncomputable def isLimitProductCone : IsLimit (productCone i F hi) where
  lift s := equalizer.lift (Pi.lift fun a => s.π.app (op (i a))) (by
    refine Pi.hom_ext _ _ fun p => ?_
    simp only [Category.assoc, Pi.lift_π, Pi.lift_π_assoc]
    rw [s.w, s.w])
  fac s X := by
    refine (equalizer.lift_ι_assoc _ _ _).trans ?_
    rw [Pi.lift_π_assoc]
    exact s.w _
  uniq s m hm := by
    refine equalizer.hom_ext (Pi.hom_ext _ _ fun a => ?_)
    have h := hm (op (i a))
    rw [productCone_π_app i F hi (𝟙 (i a)), op_id, F.map_id, Category.comp_id] at h
    rw [equalizer.lift_ι, Pi.lift_π]
    exact (Category.assoc _ _ _).trans h

include hi in
/-- I.2.12: in this situation the limit of `F` exists. -/
theorem hasLimit_of_products : HasLimit F := ⟨⟨⟨_, isLimitProductCone i F hi⟩⟩⟩

/-- I.2.12, the isomorphism. By `limitIsoEqualizer_hom_ι` it does not depend on choices, and it is
natural in `F`. -/
noncomputable def limitIsoEqualizer [HasLimit F] :
    limit F ≅ equalizer (pairsFst i F) (pairsSnd i F) :=
  (limit.isLimit F).conePointUniqueUpToIso (isLimitProductCone i F hi)

/-- I.2.12: the isomorphism is given by the projections from the limit of `F` to the `F(i_a)`. -/
theorem limitIsoEqualizer_hom_ι [HasLimit F] (a : A) : (limitIsoEqualizer i F hi).hom ≫
    equalizer.ι (pairsFst i F) (pairsSnd i F) ≫ Pi.π _ a = limit.π F (op (i a)) := by
  have h := (limit.isLimit F).conePointUniqueUpToIso_hom_comp (isLimitProductCone i F hi)
    (op (i a))
  rw [productCone_π_app i F hi (𝟙 (i a)), op_id, F.map_id, Category.comp_id] at h
  exact h

end

/-- I.2.12, in SGA's words: if `C` has small limits, and `A` is small, then the limit of every
contravariant functor `F` from `I` to `C` exists. -/
theorem hasLimitsOfShape_of_products [HasLimitsOfSize.{w, w} C]
    (hi : ∀ X : I, ∃ a, Nonempty (X ⟶ i a)) : HasLimitsOfShape Iᵒᵖ C where
  has_limit F := by
    have : HasEqualizers C := hasLimitsOfShape_of_essentiallySmall.{w} WalkingParallelPair C
    exact hasLimit_of_products i F hi

end EnoughProducts

section Universal

variable {C : Type u} [Category.{v} C] {I : Type u'} [Category.{v'} I]

/-- I.3.3: every colimit of presheaves that exists is universal, for any index category. (`C` has
small sets of arrows.) -/
theorem isUniversalColimit_presheaf [LocallySmall.{w} C] {F : I ⥤ Cᵒᵖ ⥤ Type w} {c : Cocone F}
    (hc : IsColimit c) : IsUniversalColimit c :=
  isUniversalColimit_of_evaluation c fun x => by
    have : ∀ a b : Cᵒᵖ, HasProductsOfShape (a ⟶ b) (Type w) := fun a b => by
      have : Small.{w} (a ⟶ b) := small_map (opEquiv a b)
      exact hasLimitsOfShape_of_equivalence (Discrete.equivalence (equivShrink (a ⟶ b)).symm)
    exact type_isUniversalColimit (isColimitOfPreserves ((evaluation Cᵒᵖ (Type w)).obj x) hc)

end Universal

section KanExtension

variable {C : Type w} [SmallCategory C] {C' : Type u} [Category.{w} C'] (f : C ⥤ C')
  (D : Type u') [Category.{v'} D]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The value of `u_! F` at `Y` is a colimit over `(I_u^Y)°`, naturally in `F` (I.5.1.1). This is
mathlib's `lanEvaluationIsoColim`, for a target which need not be small. -/
noncomputable def lanEvaluationIso [HasColimitsOfSize.{w, w} D] (Y : C'ᵒᵖ) :
    f.op.lan ⋙ (evaluation C'ᵒᵖ D).obj Y ≅
      (Functor.whiskeringLeft _ _ D).obj (CostructuredArrow.proj f.op Y) ⋙ colim :=
  NatIso.ofComponents (fun G =>
    IsColimit.coconePointUniqueUpToIso
    (Functor.isPointwiseLeftKanExtensionLeftKanExtensionUnit f.op G Y)
    (colimit.isColimit _)) (fun {G₁ G₂} φ => by
      apply (Functor.isPointwiseLeftKanExtensionLeftKanExtensionUnit f.op G₁ Y).hom_ext
      intro T
      have h₁ := fun (G : Cᵒᵖ ⥤ D) => IsColimit.comp_coconePointUniqueUpToIso_hom
        (Functor.isPointwiseLeftKanExtensionLeftKanExtensionUnit f.op G Y) (colimit.isColimit _) T
      have h₂ := congr_app (f.op.lanUnit.naturality φ) T.left
      dsimp at h₁ h₂ ⊢
      simp only [Category.assoc] at h₁ ⊢
      simp only [Functor.lan, Functor.lanUnit] at h₂ ⊢
      rw [reassoc_of% h₁, NatTrans.naturality_assoc, ← reassoc_of% h₂, h₁,
        ι_colimMap, Functor.whiskerLeft_app]
      rfl)

/-- I.5.2: `u_!` is left exact, if `C` is small, `u` is left exact (mathlib: representably flat,
which is the same when `C` has finite limits), and in `D` filtered colimits commute with finite
limits. -/
theorem lan_preservesFiniteLimits_of_hasExactColimits [HasColimitsOfSize.{w, w} D]
    [HasFiniteLimits D]
    [∀ (K : Type w) [SmallCategory K] [IsFiltered K], HasExactColimitsOfShape K D]
    [RepresentablyFlat f] :
    PreservesFiniteLimits (f.op.lan : (Cᵒᵖ ⥤ D) ⥤ (C'ᵒᵖ ⥤ D)) where
  preservesFiniteLimits J _ _ := by
    apply preservesLimitsOfShape_of_evaluation
    intro Y
    have : IsFiltered (CostructuredArrow f.op Y) :=
      IsFiltered.of_equivalence (structuredArrowOpEquivalence f Y.unop)
    have : PreservesFiniteLimits (colim : (CostructuredArrow f.op Y ⥤ D) ⥤ D) :=
      HasExactColimitsOfShape.preservesFiniteLimits
    have : PreservesLimitsOfShape J
        ((Functor.whiskeringLeft _ _ D).obj (CostructuredArrow.proj f.op Y) ⋙ colim) :=
      inferInstance
    exact preservesLimitsOfShape_of_natIso (lanEvaluationIso f D Y).symm

/-- I.5.4 (4): if `C` is small and has finite limits, and `u` is left exact, then `u_!` is left
exact, for presheaves of sets. The target of `u` need not be small. -/
theorem lan_preservesFiniteLimits_of_preservesFiniteLimits' [HasFiniteLimits C]
    [PreservesFiniteLimits f] :
    PreservesFiniteLimits (f.op.lan : (Cᵒᵖ ⥤ Type w) ⥤ (C'ᵒᵖ ⥤ Type w)) := by
  have := flat_of_preservesFiniteLimits f
  exact @lan_preservesFiniteLimits_of_hasExactColimits _ _ _ _ f (Type w) _ _ _
    (fun K _ _ => ⟨filtered_colim_preservesFiniteLimits_of_types.{w, w, w}⟩) _

/-- I.5.7 b): if `u` is fully faithful, then `id → u^* u_!` is an isomorphism, and `u_!` is fully
faithful, for presheaves with values in any `D` with small colimits. -/
theorem isIso_lanAdjunction_unit_of_fullyFaithful [HasColimitsOfSize.{w, w} D] [f.Full]
    [f.Faithful] : IsIso (f.op.lanAdjunction D).unit ∧
      Nonempty (f.op.lan : (Cᵒᵖ ⥤ D) ⥤ (C'ᵒᵖ ⥤ D)).FullyFaithful := by
  have : IsIso (f.op.lanAdjunction D).unit := inferInstance
  exact ⟨this, ⟨(f.op.lanAdjunction D).fullyFaithfulLOfIsIsoUnit⟩⟩

/-- I.5.7 b): if `u` is fully faithful, then `u^* u_* → id` is an isomorphism, and `u_*` is fully
faithful, for presheaves with values in any `D` with small limits. -/
theorem isIso_ranAdjunction_counit_of_fullyFaithful [HasLimitsOfSize.{w, w} D] [f.Full]
    [f.Faithful] : IsIso (f.op.ranAdjunction D).counit ∧
      Nonempty (f.op.ran : (Cᵒᵖ ⥤ D) ⥤ (C'ᵒᵖ ⥤ D)).FullyFaithful := by
  have : IsIso (f.op.ranAdjunction D).counit := inferInstance
  exact ⟨this, ⟨(f.op.ranAdjunction D).fullyFaithfulROfIsIsoCounit⟩⟩

/-- I.5.6: for a functor `u` from a small category to any category with small sets of arrows, these
are equivalent: `u` is fully faithful; `u_!` is fully faithful; `id → u^* u_!` is an isomorphism;
`u_*` is fully faithful; `u^* u_* → id` is an isomorphism. (`fullyFaithful_tfae` is the case of a
small target.) -/
theorem fullyFaithful_tfae_of_small_source : List.TFAE [Nonempty f.FullyFaithful,
    Nonempty (f.op.lan : (Cᵒᵖ ⥤ Type w) ⥤ (C'ᵒᵖ ⥤ Type w)).FullyFaithful,
    IsIso (f.op.lanAdjunction (Type w)).unit,
    Nonempty (f.op.ran : (Cᵒᵖ ⥤ Type w) ⥤ (C'ᵒᵖ ⥤ Type w)).FullyFaithful,
    IsIso (f.op.ranAdjunction (Type w)).counit] := by
  let t : Adjunction.Triple (f.op.lan : (Cᵒᵖ ⥤ Type w) ⥤ (C'ᵒᵖ ⥤ Type w))
      ((Functor.whiskeringLeft Cᵒᵖ C'ᵒᵖ (Type w)).obj f.op) f.op.ran :=
    ⟨f.op.lanAdjunction (Type w), f.op.ranAdjunction (Type w)⟩
  tfae_have 1 → 3 := fun ⟨h⟩ => by
    have := h.full
    have := h.faithful
    exact (isIso_lanAdjunction_unit_of_fullyFaithful f (Type w)).1
  tfae_have 3 → 2 := fun h => ⟨(f.op.lanAdjunction (Type w)).fullyFaithfulLOfIsIsoUnit⟩
  tfae_have 2 → 1 := fun ⟨h⟩ => by
    have h1 : (f ⋙ (yoneda : C' ⥤ C'ᵒᵖ ⥤ Type w)).FullyFaithful :=
      (Yoneda.fullyFaithful.comp h).ofIso (yonedaCompLanIso f)
    exact ⟨.ofCompFaithful h1⟩
  tfae_have 3 ↔ 5 := t.isIso_unit_iff_isIso_counit
  tfae_have 2 ↔ 4 := ⟨fun ⟨h⟩ => ⟨t.fullyFaithfulEquiv h⟩,
    fun ⟨h⟩ => ⟨t.fullyFaithfulEquiv.symm h⟩⟩
  tfae_finish

end KanExtension

section Families

variable {E : Type u} [Category.{v} E] {I : Type w} {F : I → Type u'} [∀ i, Category.{v'} (F i)]
  (φ : ∀ i, E ⥤ F i)

/-- I.6.1.1: a family of functors is faithful if and only if the functor to the product is. -/
theorem faithful_pi'_iff : (Functor.pi' φ).Faithful ↔ JointlyFaithful φ :=
  ⟨fun _ => ⟨fun h => (Functor.pi' φ).map_injective (funext h)⟩,
    fun h => ⟨fun e => h.map_injective fun i => congrFun e i⟩⟩

/-- I.6.1.1: a family of functors is conservative if and only if the functor to the product is. -/
theorem reflectsIsomorphisms_pi'_iff :
    (Functor.pi' φ).ReflectsIsomorphisms ↔ JointlyReflectIsomorphisms φ := by
  have key {X Y : E} (g : X ⟶ Y) : IsIso ((Functor.pi' φ).map g) ↔ ∀ i, IsIso ((φ i).map g) :=
    isIso_pi_iff _
  exact ⟨fun _ => ⟨fun g hg => by
      have := (key g).2 hg
      exact isIso_of_reflects_iso g (Functor.pi' φ)⟩,
    fun h => ⟨fun g hg => by
      have := (key g).1 hg
      exact h.isIso g⟩⟩

end Families

end SGA.SGA4.ExposeI
