/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.CategoryTheory.Limits.Constructions.Filtered
import StacksFrontier.CategoryTheory.Sites.Subtopos.ClosedImmersion
import StacksFrontier.CategoryTheory.Sites.QuasiCompact.CoveringSetGlobalSections
import SGA.SGA4.ExposeIV.Gluing
import SGA.SGA4.ExposeIV.SubtopoiIntersections
import SGA.SGA4.ExposeIV.LocalNature
import SGA.SGA4.ExposeIV.SubtopoiLattice

/-!
# SGA 4 IV 9.3.3 and 9.4: closed subtopoi

`(C, J)` is a small site, `E` is its topos, and `U` is an open of `E` (a subobject of the final
object). The closed complement of `U` is the class of the objects `G` with `U × G = U`. Such a `G`
has exactly one map from every object that has a map to `U` (`closedComplement_iff`).

* `closedReflection U X`: the object `X_{∁U}`, that is, `U` and `X` glued along `U × X` (9.3.2).
* `closedComplement_tfae`: 9.3.3 a).
* `closedReflectionHomEquiv`: maps from `X_{∁U}` to `G` are maps from `X` to `G` (9.3.4).
* `preservesFilteredColimits_pushforward`, `EpimorphicFamily.map_pushforward`: 9.4.1 a).
* `epi_toClosedReflection`: 9.4.1 b).
* `exists_factorization_closed_iff`: 9.4.2, the universal property.
* `exists_factorization_comp_iff`: 9.4.3.
* `closedComplement_iff_forall`: 9.4.5.
* `isLUB_closedSubtopos`: 9.4.6, in the right form.
-/

universe w v u

open CategoryTheory Limits Opposite

namespace SGA.SGA4.ExposeIV

variable {C : Type w} [SmallCategory C] {J : GrothendieckTopology C} (U : Sheaf J (Type w))

/-- II.4.5: a map to an initial object of a topos is an isomorphism. The empty sum commutes with
base
change. -/
theorem hasStrictInitialObjects_topos (E : Type u) [Category.{w} E] [IsTopos E] :
    HasStrictInitialObjects E where
  out {I A} f hI := by
    have hE := IsTopos.exactness E
    let Z : PEmpty.{w + 1} → E := PEmpty.elim
    let W : PEmpty.{w + 1} → E := PEmpty.elim
    obtain ⟨hA⟩ := hE.nonempty_isColimit_pullback Z (f ≫ hI.to (∐ Z)) W (fun i ↦ i.elim)
      (fun i ↦ i.elim) (fun i ↦ i.elim)
    have hA' : IsInitial A := IsInitial.ofUniqueHom
      (fun Y ↦ Cofan.IsColimit.desc hA fun i ↦ i.elim)
      (fun Y m ↦ Cofan.IsColimit.hom_ext hA _ _ fun i ↦ i.elim)
    exact (hA'.uniqueUpToIso hI).isIso_hom |> fun h ↦ by
      rwa [show (hA'.uniqueUpToIso hI).hom = f from hA'.hom_ext _ _] at h

/-! ### The object `X_{∁U}` -/

section Reflection

variable (X : Sheaf J (Type w))

/-- IV.9.3.2: the object `X_{∁U}`: `U` and `X`, glued along `U × X`. -/
noncomputable abbrev closedReflection : Sheaf J (Type w) :=
  pushout (prod.fst : U ⨯ X ⟶ U) (prod.snd : U ⨯ X ⟶ X)

/-- IV.9.3.2.3: the map `X → X_{∁U}`. -/
noncomputable abbrev toClosedReflection : X ⟶ closedReflection U X :=
  pushout.inr _ _

instance preservesColimitsOfShape_prod (K : Type w) [SmallCategory K] :
    PreservesColimitsOfShape K (prod.functor.obj U) :=
  preservesColimitsOfShape_prodFunctorObj U K

instance preservesPushouts_prod : PreservesColimitsOfShape WalkingSpan (prod.functor.obj U) :=
  preservesColimitsOfShape_prodFunctorObj U WalkingSpan

variable [Mono (terminal.from U)]

omit [Mono (terminal.from U)] in
/-- A map into the closed complement is unique on every object over `U`. -/
theorem hom_ext_of_closedComplement {G T : Sheaf J (Type w)} (hG : closedComplement U G)
    (t : T ⟶ U) (a b : T ⟶ G) : a = b := by
  obtain ⟨h⟩ := (closedComplement_iff U G).1 hG T t
  exact Subsingleton.elim a b

/-- The map `U × X → U × X_{∁U}` becomes an isomorphism with `U`: `X_{∁U}` is in the closed
complement of `U`. -/
theorem closedComplement_closedReflection : closedComplement U (closedReflection U X) := by
  let Φ := prod.functor.obj U
  have hs : IsPushout (Φ.map (prod.fst : U ⨯ X ⟶ U)) (Φ.map (prod.snd : U ⨯ X ⟶ X))
      (Φ.map (pushout.inl _ _)) (Φ.map (pushout.inr _ _)) :=
    (IsPushout.of_hasPushout (prod.fst : U ⨯ X ⟶ U) (prod.snd : U ⨯ X ⟶ X)).map Φ
  -- two maps to `U` are equal
  have hU {T : Sheaf J (Type w)} (a b : T ⟶ U) : a = b := by
    rw [← cancel_mono (terminal.from U)]
    exact Subsingleton.elim _ _
  have h₂ : IsIso (Φ.map (prod.snd : U ⨯ X ⟶ X)) := by
    have h : IsIso (prod.map (𝟙 U) (prod.snd : U ⨯ X ⟶ X)) := by
      refine ⟨prod.lift prod.fst (𝟙 _), ?_, ?_⟩
      · refine Limits.prod.hom_ext (hU _ _) (Limits.prod.hom_ext (hU _ _) ?_)
        simp
      · refine Limits.prod.hom_ext (hU _ _) ?_
        rw [Category.assoc, prod.map_snd, prod.lift_snd_assoc, Category.id_comp]
    exact h
  have h₁ : IsIso (Φ.map (pushout.inl (prod.fst : U ⨯ X ⟶ U) (prod.snd : U ⨯ X ⟶ X))) :=
    hs.isIso_inl_of_isIso
  have hUU : IsIso (prod.fst : U ⨯ U ⟶ U) :=
    ⟨prod.lift (𝟙 U) (𝟙 U), Limits.prod.hom_ext (hU _ _) (hU _ _), prod.lift_fst _ _⟩
  have e : Φ.map (pushout.inl (prod.fst : U ⨯ X ⟶ U) (prod.snd : U ⨯ X ⟶ X)) ≫ prod.fst =
      (prod.fst : U ⨯ U ⟶ U) := hU _ _
  exact @IsIso.of_isIso_fac_left _ _ _ _ _ _ _ _ h₁ hUU e

/-- IV.9.3.4: a map from `X_{∁U}` to an object `G` of the closed complement is the same as a map
from
`X` to `G`. So `X ↦ X_{∁U}` is left adjoint to the inclusion of the closed complement in `E`. -/
noncomputable def closedReflectionHomEquiv {G : Sheaf J (Type w)} (hG : closedComplement U G) :
    (closedReflection U X ⟶ G) ≃ (X ⟶ G) where
  toFun f := toClosedReflection U X ≫ f
  invFun g := pushout.desc ((closedComplement_iff U G).1 hG U (𝟙 U)).some.default g
    (hom_ext_of_closedComplement U hG prod.fst _ _)
  left_inv _ := pushout.hom_ext (hom_ext_of_closedComplement U hG (𝟙 U) _ _)
    (pushout.inr_desc _ _ _)
  right_inv _ := pushout.inr_desc _ _ _

/-- IV.9.3.3 a): for an object `X` these are the same: `X` is of the form `Y_{∁U}`; the map
`X → X_{∁U}` is an isomorphism; `U × X → U` is an isomorphism. -/
theorem closedComplement_tfae : List.TFAE [
    ∃ Y, Nonempty (X ≅ closedReflection U Y),
    IsIso (toClosedReflection U X),
    closedComplement U X] := by
  tfae_have 1 → 3 := fun ⟨Y, ⟨e⟩⟩ ↦
    (closedComplement U).prop_of_iso e.symm (closedComplement_closedReflection U Y)
  tfae_have 3 → 2 := fun hX ↦ by
    let e := closedReflectionHomEquiv U X hX
    have h₁ : toClosedReflection U X ≫ e.symm (𝟙 X) = 𝟙 X := e.apply_symm_apply (𝟙 X)
    refine ⟨e.symm (𝟙 X), h₁, ?_⟩
    refine (closedReflectionHomEquiv U X (closedComplement_closedReflection U X)).injective ?_
    change toClosedReflection U X ≫ e.symm (𝟙 X) ≫ toClosedReflection U X =
      toClosedReflection U X ≫ 𝟙 _
    rw [reassoc_of% h₁, Category.comp_id]
  tfae_have 2 → 1 := fun h ↦ ⟨X, ⟨asIso (toClosedReflection U X)⟩⟩
  tfae_finish

omit [Mono (terminal.from U)] in
/-- IV.9.4.1 b): if `U × X → U` is an epimorphism, then `X → X_{∁U}` is an epimorphism. -/
theorem epi_toClosedReflection [Epi (prod.fst : U ⨯ X ⟶ U)] : Epi (toClosedReflection U X) :=
  inferInstance

omit [Mono (terminal.from U)] in
/-- IV.9.4.1 a), a slip in SGA: `i_*` does not keep the empty covering family. The empty object `Z`
has `Z_{∁U} = U`. So the empty family covers the empty object of the closed part, but it does not
cover `U`, unless `U` is empty. See `EpimorphicFamily.map_pushforward` for non-empty families. -/
theorem isIso_closedReflection_initial {Z : Sheaf J (Type w)} (hZ : IsInitial Z) :
    IsIso (pushout.inl _ _ : U ⟶ closedReflection U Z) := by
  have : HasStrictInitialObjects (Sheaf J (Type w)) := hasStrictInitialObjects_topos _
  have : IsIso (prod.snd : U ⨯ Z ⟶ Z) := hZ.isIso_to _
  infer_instance

end Reflection

/-! ### 9.4.1 a): the direct image -/

section DirectImage

/-- The closed complement is stable under connected colimits. -/
theorem isClosedUnderColimitsOfShape_closedComplement (K : Type w) [SmallCategory K]
    [IsConnected K] : (closedComplement U).IsClosedUnderColimitsOfShape K := by
  refine ObjectProperty.IsClosedUnderColimitsOfShape.mk' ?_
  rintro _ ⟨T, hT⟩
  let Φ := prod.functor.obj U
  let c := Φ.mapCocone (colimit.cocone T)
  have hc : IsColimit c := isColimitOfPreserves Φ (colimit.isColimit T)
  have hT' (k : K) : IsIso (prod.fst : U ⨯ T.obj k ⟶ U) := hT k
  let e : T ⋙ Φ ≅ (Functor.const K).obj U :=
    NatIso.ofComponents (fun k ↦ @asIso _ _ _ _ (prod.fst : U ⨯ T.obj k ⟶ U) (hT' k))
      fun {k l} f ↦ by
        refine (prodFunctorObj_map_comp_fst (F := U) (T.map f)).trans ?_
        exact (Category.comp_id _).symm
  let t : c.pt ≅ U := hc.coconePointsIsoOfNatIso (isColimitConstCocone K U) e
  have h : t.hom = (prod.fst : U ⨯ colimit T ⟶ U) := by
    refine hc.hom_ext fun k ↦ ?_
    refine (IsColimit.comp_coconePointsIsoOfNatIso_hom hc (isColimitConstCocone K U) e k).trans ?_
    refine (Category.comp_id _).trans ?_
    exact (prodFunctorObj_map_comp_fst (F := U) (colimit.ι T k)).symm
  change IsIso (prod.fst : U ⨯ colimit T ⟶ U)
  rw [← h]
  exact t.isIso_hom

variable {U} {D : Type w} [SmallCategory D] {K : GrothendieckTopology D}
  {i : MorphismOfTopoi (Sheaf K (Type w)) (Sheaf J (Type w))}

/-- IV.9.4.1 a): the direct image `i_*` of a closed part commutes with small connected colimits, so
with filtered colimits. (For amalgamated sums see `isClosedImmersion_pushforward`.) -/
theorem preservesColimits_pushforward (hi : i.IsClosedImmersion) (L : Type w) [SmallCategory L]
    [IsConnected L] : PreservesColimitsOfShape L i.pushforward := by
  obtain ⟨hemb, F, -, hF⟩ := hi
  have := hemb.full
  have := hemb.faithful
  have : (i.pushforward.essImage).IsClosedUnderColimitsOfShape L :=
    hF ▸ isClosedUnderColimitsOfShape_closedComplement F L
  have : i.pushforward.toEssImage.IsEquivalence := { }
  have : PreservesColimitsOfShape L (i.pushforward.toEssImage ⋙ i.pushforward.essImage.ι) :=
    inferInstance
  exact preservesColimitsOfShape_of_natIso i.pushforward.toEssImageCompι

/-- IV.9.4.1 a): the direct image `i_*` of a closed part commutes with small filtered colimits. -/
theorem preservesFilteredColimits_pushforward (hi : i.IsClosedImmersion) :
    PreservesFilteredColimitsOfSize.{w, w} i.pushforward :=
  ⟨fun L _ _ ↦ have := IsFiltered.isConnected L; preservesColimits_pushforward hi L⟩

/-- IV.9.4.1 a): the direct image `i_*` of a closed part sends a non-empty epimorphic family to an
epimorphic family. SGA does not say "non-empty"; the empty family is a counterexample, see
`isIso_closedReflection_initial`. -/
theorem EpimorphicFamily.map_pushforward (hi : i.IsClosedImmersion) {ι : Type w} [Nonempty ι]
    {X : ι → Sheaf K (Type w)} {Y : Sheaf K (Type w)} {f : ∀ k, X k ⟶ Y}
    (hf : EpimorphicFamily f) : EpimorphicFamily fun k ↦ i.pushforward.map (f k) := by
  obtain ⟨hemb, F, hF, hPF⟩ := hi
  have := hemb.full
  have := hemb.faithful
  intro Z a b hab
  have hmem (A : Sheaf K (Type w)) : closedComplement F (i.pushforward.obj A) := by
    rw [hPF]
    exact i.pushforward.obj_mem_essImage A
  -- the equalizer of `a` and `b` is in the closed part
  let l (k : ι) : i.pushforward.obj (X k) ⟶ equalizer a b := equalizer.lift _ (hab k)
  have hE : closedComplement F (equalizer a b) := by
    rw [closedComplement_iff]
    intro T t
    let k : ι := Classical.arbitrary ι
    obtain ⟨h⟩ := (closedComplement_iff F _).1 (hmem (X k)) T t
    refine ⟨⟨⟨h.default ≫ l k⟩, fun g ↦ ?_⟩⟩
    rw [← cancel_mono (equalizer.ι a b)]
    exact hom_ext_of_closedComplement F (hmem Y) t _ _
  rw [hPF] at hE
  obtain ⟨B, ⟨e⟩⟩ := hE
  -- so it is the image of a subobject of `Y` through which the family factors
  let m : B ⟶ Y := i.pushforward.preimage (e.hom ≫ equalizer.ι a b)
  have hm : i.pushforward.map m = e.hom ≫ equalizer.ι a b := i.pushforward.map_preimage _
  have hmono : Mono m := by
    have : Mono (i.pushforward.map m) := by
      rw [hm]
      infer_instance
    exact i.pushforward.mono_of_mono_map this
  have hfac (k : ι) : ∃ g : X k ⟶ B, g ≫ m = f k := by
    refine ⟨i.pushforward.preimage (l k ≫ e.inv), i.pushforward.map_injective ?_⟩
    rw [Functor.map_comp, hm, Functor.map_preimage, Category.assoc, e.inv_hom_id_assoc]
    exact equalizer.lift_ι _ _
  have hepi : Epi m := ⟨fun u v huv ↦ hf u v fun k ↦ by
    obtain ⟨g, hg⟩ := hfac k
    rw [← hg, Category.assoc, Category.assoc, huv]⟩
  have hiso : IsIso m := isIso_of_mono_of_epi m
  have hι : IsIso (equalizer.ι a b) := by
    have : IsIso (e.hom ≫ equalizer.ι a b) := by
      rw [← hm]
      infer_instance
    exact IsIso.of_isIso_comp_left e.hom _
  rw [← cancel_epi (equalizer.ι a b), equalizer.condition]

end DirectImage

/-! ### The closed complement as a topos -/

section Inclusion

/-- The sheaves for the topology of the complement are exactly the objects of the closed
complement. -/
theorem isSheaf_complementTopology_iff (G : Sheaf J (Type w)) :
    Presheaf.IsSheaf (complementTopology U) G.obj ↔ closedComplement U G := by
  classical
  refine ⟨closedComplement_of_isSheaf U, fun hG ↦ ?_⟩
  -- over a `V` on which `U` has a section, `G` has exactly one section
  have hone (V : C) (hV : Nonempty (U.obj.obj (op V))) : Nonempty (Unique (G.obj.obj (op V))) := by
    let T : Sheaf J (Type w) := (presheafToSheaf J (Type w)).obj (yoneda.obj V)
    let e (H : Sheaf J (Type w)) : (T ⟶ H) ≃ H.obj.obj (op V) :=
      ((sheafificationAdjunction J (Type w)).homEquiv _ H).trans yonedaEquiv
    obtain ⟨h⟩ := (closedComplement_iff U G).1 hG T ((e U).symm hV.some)
    exact ⟨(e G).symm.unique⟩
  rw [isSheaf_iff_isSheaf_of_type]
  have hG' := (isSheaf_iff_isSheaf_of_type _ _).1 G.property
  intro V S hS x hx
  rw [Presieve.compatible_iff_sieveCompatible] at hx
  let T : Sieve V := S ⊔ supportSieve U V
  let y : Presieve.FamilyOfElements G.obj T.arrows := fun W g hg ↦
    if h : S g then x g h else (hone W (hg.resolve_left h)).some.default
  have hy : y.Compatible := by
    rw [Presieve.compatible_iff_sieveCompatible]
    intro W W' g f hg
    by_cases h : S g
    · have h' : S (f ≫ g) := S.downward_closed h f
      have e₁ : y (f ≫ g) (T.downward_closed hg f) = x (f ≫ g) h' := dite_eq_left h'
      have e₂ : y g hg = x g h := dite_eq_left h
      rw [e₁, e₂]
      exact hx g f h
    · have hW : Nonempty (U.obj.obj (op W)) := hg.resolve_left h
      obtain ⟨u⟩ := hone W' ⟨U.obj.map f.op hW.some⟩
      exact (u.uniq _).trans (u.uniq _).symm
  obtain ⟨t, ht, htu⟩ := hG' T hS y hy
  refine ⟨t, fun W g h ↦ (ht g (Or.inl h)).trans (dite_eq_left h), fun t' ht' ↦ htu t' ?_⟩
  intro W g hg
  by_cases h : S g
  · exact (ht' g h).trans (dite_eq_left h).symm
  · obtain ⟨u⟩ := hone W (hg.resolve_left h)
    exact (u.uniq _).trans (u.uniq _).symm

/-- IV.9.3.5: the inclusion `i` of the closed complement of `U`, as a morphism of topoi. -/
noncomputable abbrev closedInclusion :
    MorphismOfTopoi (Sheaf (complementTopology U) (Type w)) (Sheaf J (Type w)) :=
  GrothendieckTopology.morphismOfTopoiOfLE (le_complementTopology U)

theorem isEmbedding_closedInclusion : (closedInclusion U).IsEmbedding :=
  GrothendieckTopology.isEmbedding_morphismOfTopoiOfLE _

theorem essImage_closedInclusion : (closedInclusion U).pushforward.essImage = closedComplement U :=
    by
  funext G
  refine propext ?_
  rw [← isSheaf_complementTopology_iff]
  refine ⟨?_, fun hG ↦ ⟨⟨G.obj, hG⟩, ⟨ObjectProperty.isoMk _ (Iso.refl G.obj)⟩⟩⟩
  rintro ⟨H, ⟨e⟩⟩
  exact (Presheaf.isSheaf_of_iso_iff ((sheafToPresheaf J (Type w)).mapIso e)).1 H.property

theorem isClosedImmersion_closedInclusion [hU : Mono (terminal.from U)] :
    (closedInclusion U).IsClosedImmersion :=
  ⟨isEmbedding_closedInclusion U, U, hU, (essImage_closedInclusion U).symm⟩

/-- IV.9.4.2: let `E'` be a topos and `g : E' → E` a morphism of topoi. Then `g` factors through the
closed complement of `U`, up to isomorphism, if and only if `g^*(U)` is an initial object. (That the
functor `h ↦ i ∘ h` is fully faithful is 9.1.4, `whiskerRight_bijective`.) -/
theorem exists_factorization_closed_iff {E' : Type (w + 1)} [Category.{w} E'] [IsTopos E']
    (g : MorphismOfTopoi E' (Sheaf J (Type w))) :
    (∃ f : MorphismOfTopoi E' (Sheaf (complementTopology U) (Type w)),
      Nonempty (f.pushforward ⋙ (closedInclusion U).pushforward ≅ g.pushforward)) ↔
      Nonempty (IsInitial (g.inverseImage.obj U)) := by
  rw [exists_factorization_iff _ (isEmbedding_closedInclusion U), essImage_closedInclusion]
  constructor
  · intro h
    have hu (X' : E') : Nonempty (Unique (g.inverseImage.obj U ⟶ X')) := by
      obtain ⟨u⟩ := (closedComplement_iff U _).1
        (h _ (g.pushforward.obj_mem_essImage X')) U (𝟙 U)
      exact ⟨(g.adj.homEquiv U X').unique⟩
    exact ⟨IsInitial.ofUniqueHom (fun X' ↦ (hu X').some.default)
      fun X' m ↦ (hu X').some.uniq m⟩
  · rintro ⟨hI⟩ _ ⟨X', ⟨e⟩⟩
    refine (closedComplement U).prop_of_iso e ((closedComplement_iff U _).2 fun T t ↦ ?_)
    have hstrict : HasStrictInitialObjects E' := hasStrictInitialObjects_topos E'
    have : IsIso (g.inverseImage.map t) := hI.isIso_to _
    have hT : IsInitial (g.inverseImage.obj T) := hI.ofIso (asIso (g.inverseImage.map t)).symm
    have hu : Unique (g.inverseImage.obj T ⟶ X') := ⟨⟨hI.to X' |> fun _ ↦ hT.to X'⟩,
      fun m ↦ hT.hom_ext _ _⟩
    exact ⟨(g.adj.homEquiv T X').symm.unique⟩

/-- IV.9.4.3: let `g : E' → E` be a morphism of topoi, `U' = g^*(U)`, and `h : E'' → E'` another
one.
Then `h` factors through the closed complement of `U'` if and only if `g ∘ h` factors through the
closed complement of `U`. This says that the first closed part is the inverse image of the second.
(SGA says that a square of topoi is 2-cartesian; that also says something about 2-arrows, which
follows
from 9.1.4.) -/
theorem exists_factorization_comp_iff {C' : Type w} [SmallCategory C']
    {J' : GrothendieckTopology C'}
    (g : MorphismOfTopoi (Sheaf J' (Type w)) (Sheaf J (Type w)))
    {E'' : Type (w + 1)} [Category.{w} E''] [IsTopos E'']
    (h : MorphismOfTopoi E'' (Sheaf J' (Type w))) :
    (∃ f : MorphismOfTopoi E'' (Sheaf (complementTopology (g.inverseImage.obj U)) (Type w)),
      Nonempty (f.pushforward ⋙ (closedInclusion (g.inverseImage.obj U)).pushforward ≅
        h.pushforward)) ↔
      ∃ f : MorphismOfTopoi E'' (Sheaf (complementTopology U) (Type w)),
        Nonempty (f.pushforward ⋙ (closedInclusion U).pushforward ≅
          h.pushforward ⋙ g.pushforward) := by
  have := g.preservesFiniteLimits
  have := h.preservesFiniteLimits
  let gh : MorphismOfTopoi E'' (Sheaf J (Type w)) :=
    { pushforward := h.pushforward ⋙ g.pushforward
      inverseImage := g.inverseImage ⋙ h.inverseImage
      adj := g.adj.comp h.adj
      preservesFiniteLimits := comp_preservesFiniteLimits _ _ }
  exact (exists_factorization_closed_iff _ h).trans (exists_factorization_closed_iff U gh).symm

end Inclusion

/-! ### 9.4.5 and 9.4.6: intersections and finite unions -/

section Lattice

/-- For a fixed `G`, the relation "`G` is in the closed complement of `V`" is of local nature in
`V`. -/
theorem isLocalNature_closedComplement (G : Sheaf J (Type w)) :
    IsLocalNature fun V : Sheaf J (Type w) ↦ closedComplement V G := by
  have h := isLocalNature_isIso (terminal.from G)
  have key (V : Sheaf J (Type w)) : IsIso (prod.map (terminal.from G) (𝟙 V)) ↔
      closedComplement V G := by
    have e : prod.map (terminal.from G) (𝟙 V) =
        (prod.braiding G V).hom ≫ (prod.fst : V ⨯ G ⟶ V) ≫ (Limits.prod.leftUnitor V).inv := by
      refine Limits.prod.hom_ext (Subsingleton.elim _ _) ?_
      simp
    rw [e]
    exact (isIso_comp_left_iff _ _).trans (isIso_comp_right_iff _ _)
  exact { baseChange := fun X' X f hX ↦ (key X').1 (h.baseChange f ((key X).2 hX))
          descent := fun f hf hX ↦ (key _).1 (h.descent f hf fun i ↦ (key _).2 (hX i)) }

/-- IV.9.4.5: let `U` be the upper bound of a family of opens `U_i`: there are maps `U_i → U` that
form an epimorphic family. Then the closed complement of `U` is the intersection of the closed
complements of the `U_i`. -/
theorem closedComplement_iff_forall {ι : Type w} {V : ι → Sheaf J (Type w)} (f : ∀ i, V i ⟶ U)
    (hf : EpimorphicFamily f) (G : Sheaf J (Type w)) :
    closedComplement U G ↔ ∀ i, closedComplement (V i) G :=
  ⟨fun h i ↦ (isLocalNature_closedComplement G).baseChange (f i) h,
    fun h ↦ (isLocalNature_closedComplement G).descent f hf h⟩

/-- The sieves of `U₁ × U₂` are the intersections of those of `U₁` and `U₂`. -/
theorem supportSieve_prod (U₁ U₂ : Sheaf J (Type w)) (V : C) :
    supportSieve (U₁ ⨯ U₂) V = supportSieve U₁ V ⊓ supportSieve U₂ V := by
  ext W g
  constructor
  · rintro ⟨z⟩
    exact ⟨⟨(prod.fst : U₁ ⨯ U₂ ⟶ U₁).hom.app _ z⟩, ⟨(prod.snd : U₁ ⨯ U₂ ⟶ U₂).hom.app _ z⟩⟩
  · rintro ⟨⟨x⟩, ⟨y⟩⟩
    obtain ⟨z, -⟩ := Sheaf.exists_section_of_prod U₁ U₂ (op W) x y
    exact ⟨z⟩

/-- The topology of the complement of `U₁ × U₂` is the intersection of those of the complements of
`U₁` and `U₂`. -/
theorem complementTopology_prod (U₁ U₂ : Sheaf J (Type w)) :
    complementTopology (U₁ ⨯ U₂) = complementTopology U₁ ⊓ complementTopology U₂ := by
  refine le_antisymm (le_inf (fun V S h ↦ ?_) (fun V S h ↦ ?_)) fun V S h ↦ ?_
  · change S ⊔ supportSieve (U₁ ⨯ U₂) V ∈ J V at h
    rw [supportSieve_prod] at h
    exact J.superset_covering (sup_le_sup_left inf_le_left S) h
  · change S ⊔ supportSieve (U₁ ⨯ U₂) V ∈ J V at h
    rw [supportSieve_prod] at h
    exact J.superset_covering (sup_le_sup_left inf_le_right S) h
  · have h₁ : S ⊔ supportSieve U₁ V ∈ J V :=
      (inf_le_left : complementTopology U₁ ⊓ complementTopology U₂ ≤ _) V h
    have h₂ : S ⊔ supportSieve U₂ V ∈ J V :=
      (inf_le_right : complementTopology U₁ ⊓ complementTopology U₂ ≤ _) V h
    change S ⊔ supportSieve (U₁ ⨯ U₂) V ∈ J V
    rw [supportSieve_prod]
    refine J.superset_covering ?_ (J.intersection_covering h₁ h₂)
    rintro W g ⟨h₁ | h₁, h₂ | h₂⟩
    · exact Or.inl h₁
    · exact Or.inl h₁
    · exact Or.inl h₂
    · exact Or.inr ⟨h₁, h₂⟩

/-- The closed complement of `U`, as an element of the ordered set of subtopoi. -/
def closedSubtopos : Subtopoi J :=
  ⟨closedComplement U, isSubtopos_closedComplement U⟩

theorem closedSubtopos_eq :
    closedSubtopos U = subtopoiOrderIso (OrderDual.toDual
      ⟨complementTopology U, le_complementTopology U⟩) :=
  Subtype.ext (funext fun G ↦ propext (isSheaf_complementTopology_iff U G).symm)

/-- IV.9.4.6, in the right form: the least upper bound of the closed complements of two opens `U₁`
and `U₂` is the closed complement of `U₁ × U₂`, which is their intersection. SGA prints the union of
the opens; that is the answer for the intersection of the closed parts (9.4.5). -/
theorem isLUB_closedSubtopos (U₁ U₂ : Sheaf J (Type w)) :
    IsLUB {closedSubtopos U₁, closedSubtopos U₂} (closedSubtopos (U₁ ⨯ U₂)) := by
  have key (T T₁ T₂ : Set.Ici J) (h : T.1 = T₁.1 ⊓ T₂.1) :
      IsLUB {subtopoiOrderIso (OrderDual.toDual T₁), subtopoiOrderIso (OrderDual.toDual T₂)}
        (subtopoiOrderIso (OrderDual.toDual T)) := by
    constructor
    · rintro _ (rfl | rfl)
      · exact subtopoiOrderIso.monotone (show T ≤ T₁ from h.le.trans inf_le_left)
      · exact subtopoiOrderIso.monotone (show T ≤ T₂ from h.le.trans inf_le_right)
    · intro Q hQ
      obtain ⟨T', rfl⟩ := subtopoiOrderIso.surjective Q
      have h₁ := subtopoiOrderIso.le_iff_le.1 (hQ (Or.inl rfl))
      have h₂ := subtopoiOrderIso.le_iff_le.1 (hQ (Or.inr rfl))
      refine subtopoiOrderIso.monotone ?_
      change (OrderDual.ofDual T').1 ≤ T.1
      rw [h]
      exact le_inf h₁ h₂
  rw [closedSubtopos_eq, closedSubtopos_eq, closedSubtopos_eq]
  exact key _ _ _ (complementTopology_prod U₁ U₂)

end Lattice

end SGA.SGA4.ExposeIV
