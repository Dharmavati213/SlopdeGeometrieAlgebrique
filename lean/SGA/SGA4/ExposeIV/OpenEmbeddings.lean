/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA4.ExposeIV.OpenSubtopoi
import SGA.SGA4.ExposeIV.InducedMorphisms
import Mathlib.CategoryTheory.Adjunction.Triple


/-!
# SGA 4 IV 9.2.1, 9.2.4 and 9.2.6 for any topos: open embeddings

Let `U` be an open of a topos `E`, i.e. a subobject of the final object, and `j : E/U → E` the
localization morphism (`localizationMorphism`), with `j_! ⊣ j^* ⊣ j_*`.

* `isEmbedding_localizationMorphism`: **9.2.1**, `j` is an embedding of topoi (`j_*` is fully
  faithful), since `j_!` is (`forget_full_faithful`).
* `preservesLimitsOfShape_discrete_forget`: **9.2.4 b)**, `j_!` commutes with products indexed by
  nonempty sets (fibre products and cofiltered limits are `preservesLimitsOfShape_forget`).
* `mono_counit_of_forget_adj`: **9.2.4 c)**, `j_! j^* X → X` is a monomorphism.
* `mem_essImage_pushforward_iff`: the open subtopos of `U` (the essential image of `j_*`)
  consists of the `U`-local objects `Y`, those for which every `U × T → Y` factors uniquely
  through `T` (`IsOpenLocal`).
* `essImage_pushforward_prod`: **9.2.6**, the open subtopos of `U ∩ V = U × V` is the intersection
  of those of `U` and `V` (`isOpenLocal_prod_iff`; the 2-fibre product part of 9.2.6 is 9.2.5,
  i.e. 5.11, in `LocalizationSquare`).

`OpenSubtopoi` has these for the topos of sheaves on a small site.
-/

universe w v u

open CategoryTheory Limits

namespace SGA.SGA4.ExposeIV

section AnyCategory

variable {E : Type u} [Category.{v} E] [HasTerminal E] (U : E) [Mono (terminal.from U)]

/-- IV.9.2.4 b): if `U` is an open, `j_!` (the functor that forgets the map to `U`) commutes with
the products indexed by nonempty sets. -/
theorem preservesLimitsOfShape_discrete_forget (I : Type*) [Nonempty I] :
    PreservesLimitsOfShape (Discrete I) (Over.forget U) where
  preservesLimit {K} := ⟨fun {c} hc ↦ ⟨by
    have hU {T : E} (a b : T ⟶ U) : a = b := by
      rw [← cancel_mono (terminal.from U)]
      exact Subsingleton.elim _ _
    let i₀ : Discrete I := ⟨Classical.arbitrary I⟩
    let lift (s : Cone (K ⋙ Over.forget U)) : Cone K :=
      { pt := Over.mk (s.π.app i₀ ≫ (K.obj i₀).hom)
        π := { app j := Over.homMk (s.π.app j) (hU _ _)
               naturality := by
                 rintro ⟨i⟩ ⟨j⟩ ⟨⟨rfl⟩⟩
                 ext
                 simp } }
    refine
      { lift s := (hc.lift (lift s)).left
        fac s j := congrArg CommaMorphism.left (hc.fac (lift s) j)
        uniq s m hm := ?_ }
    let m' : (lift s).pt ⟶ c.pt := Over.homMk m (hU _ _)
    exact congrArg CommaMorphism.left (hc.uniq (lift s) m' fun j ↦ Over.OverMorphism.ext (hm j))⟩⟩

/-- IV.9.2.4 c): if `U` is an open, then for every right adjoint `R` of `j_!` and every `X`, the map
`j_! R X → X` is a monomorphism (for `R = j^*`: `U × X → X`). -/
theorem mono_counit_of_forget_adj {R : E ⥤ Over U} (adj : Over.forget U ⊣ R) (X : E) :
    Mono (adj.counit.app X) := by
  refine ⟨fun {T} a b hab ↦ ?_⟩
  let T' : Over U := Over.mk (a ≫ (R.obj X).hom)
  let a' : T' ⟶ R.obj X := Over.homMk a
  let b' : T' ⟶ R.obj X := Over.homMk b (by
    rw [← cancel_mono (terminal.from U)]
    exact Subsingleton.elim _ _)
  have h : a' = b' := (adj.homEquiv T' X).symm.injective (by
    rw [adj.homEquiv_counit, adj.homEquiv_counit]
    exact hab)
  exact congrArg CommaMorphism.left h

end AnyCategory

section Topos

variable {E : Type u} [Category.{w} E] [IsTopos E] (U : E) [Mono (terminal.from U)]

/-- **IV.9.2.1** for any topos: if `U` is an open of `E` (a subobject of the final object), the
localization morphism `E/U → E` is an embedding of topoi: `j_*` is fully faithful, because
`j_!` is and `j_! ⊣ j^* ⊣ j_*`. -/
theorem isEmbedding_localizationMorphism : (localizationMorphism U).IsEmbedding := by
  have := (forget_full_faithful U).1
  have := (forget_full_faithful U).2
  let t : Adjunction.Triple (Over.forget U) (Over.star U) (localizationMorphism U).pushforward :=
    ⟨Over.forgetAdjStar U, (localizationMorphism U).adj⟩
  let ff := t.fullyFaithfulEquiv (Functor.FullyFaithful.ofFullyFaithful (Over.forget U))
  exact ⟨ff.full, ff.faithful⟩

end Topos

section Local

variable {E : Type*} [Category* E] [HasBinaryProducts E]

/-- `Y` is `U`-local if every map `U × T → Y` factors uniquely through the projection to `T`. -/
def IsOpenLocal (U Y : E) : Prop :=
  ∀ T : E, Function.Bijective fun f : T ⟶ Y ↦ (prod.snd : U ⨯ T ⟶ T) ≫ f

/-- If `Y` is `W`-local and `W` maps to a subterminal `U`, then `Y` is `U`-local. -/
lemma IsOpenLocal.of_hom {W U Y : E} (h : IsOpenLocal W Y) (p : W ⟶ U)
    (hU : ∀ {T : E} (a b : T ⟶ U), a = b) : IsOpenLocal U Y := by
  intro T
  let q : W ⨯ T ⟶ U ⨯ T := prod.map p (𝟙 T)
  have hq : q ≫ prod.snd = prod.snd := by simp [q]
  refine ⟨fun f g hfg ↦ (h T).1 ?_, fun k ↦ ?_⟩
  · change prod.snd ≫ f = prod.snd ≫ g
    have := congrArg (q ≫ ·) hfg
    simpa only [← Category.assoc, hq] using this
  · obtain ⟨f, hf⟩ := (h T).2 (q ≫ k)
    replace hf : prod.snd ≫ f = q ≫ k := hf
    refine ⟨f, (h (U ⨯ T)).1 ?_⟩
    change prod.snd ≫ prod.snd ≫ f = prod.snd ≫ k
    let r : W ⨯ (U ⨯ T) ⟶ W ⨯ T := prod.map (𝟙 W) prod.snd
    have hr : r ≫ prod.snd = prod.snd ≫ prod.snd := by simp [r]
    have hrq : r ≫ q = prod.snd := by
      refine prod.hom_ext (hU _ _) ?_
      simp [r, q]
    rw [← Category.assoc, ← hr, Category.assoc, hf, ← Category.assoc, hrq]

/-- **IV.9.2.6**, on local objects: for subterminal `U` and `V`, `Y` is `U × V`-local iff it is
`U`-local and `V`-local. -/
theorem isOpenLocal_prod_iff {U V Y : E} (hU : ∀ {T : E} (a b : T ⟶ U), a = b)
    (hV : ∀ {T : E} (a b : T ⟶ V), a = b) :
    IsOpenLocal (U ⨯ V) Y ↔ IsOpenLocal U Y ∧ IsOpenLocal V Y := by
  refine ⟨fun h ↦ ⟨h.of_hom prod.fst hU, h.of_hom prod.snd hV⟩, fun ⟨hu, hv⟩ T ↦ ?_⟩
  let α := prod.associator U V T
  have e : (fun f : T ⟶ Y ↦ (prod.snd : (U ⨯ V) ⨯ T ⟶ T) ≫ f) =
      (fun g : U ⨯ (V ⨯ T) ⟶ Y ↦ α.hom ≫ g) ∘ (fun g : V ⨯ T ⟶ Y ↦ prod.snd ≫ g) ∘
        (fun f : T ⟶ Y ↦ prod.snd ≫ f) := by
    funext f
    simp [α]
  rw [e]
  refine Function.Bijective.comp ?_ ((hu (V ⨯ T)).comp (hv T))
  exact ⟨fun a b hab ↦ by simpa using congrArg (α.inv ≫ ·) hab,
    fun g ↦ ⟨α.inv ≫ g, by simp⟩⟩

end Local

section ToposLocal

variable {E : Type*} [Category* E] [IsTopos E]

/-- Two maps into a subterminal object are equal. -/
lemma eq_of_mono_terminal {U : E} [Mono (terminal.from U)] {T : E} (a b : T ⟶ U) : a = b :=
  (cancel_mono (terminal.from U)).1 (Subsingleton.elim _ _)

/-- An object is in the open subtopos of `U` (the essential image of `j_*`) iff it is `U`-local. -/
theorem mem_essImage_pushforward_iff (U : E) [Mono (terminal.from U)] (Y : E) :
    (localizationMorphism U).pushforward.essImage Y ↔ IsOpenLocal U Y := by
  obtain ⟨h1, h2⟩ := isEmbedding_localizationMorphism U
  let adj := (localizationMorphism U).adj
  rw [← adj.isIso_unit_app_iff_mem_essImage, isIso_iff_yoneda_map_bijective]
  refine forall_congr' fun T ↦ ?_
  have e1 : ∀ x : T ⟶ Y, x ≫ adj.unit.app Y =
      adj.homEquiv T _ ((localizationMorphism U).inverseImage.map x) := by
    intro x
    rw [Adjunction.homEquiv_unit]
    have := adj.unit.naturality x
    simp only [Functor.id_map, Functor.comp_map] at this
    exact this
  have e2 : ∀ f : T ⟶ Y, (prod.snd : U ⨯ T ⟶ T) ≫ f =
      ((Over.forgetAdjStar U).homEquiv _ _).symm ((Over.star U).map f) := by
    intro f
    rw [Adjunction.homEquiv_counit, Over.forgetAdjStar_counit_app, Over.forget_map]
    change prod.snd ≫ f = prod.map (𝟙 U) f ≫ prod.snd
    rw [prod.map_snd]
  calc Function.Bijective (fun x : T ⟶ Y ↦ x ≫ adj.unit.app Y)
      ↔ Function.Bijective (adj.homEquiv T _ ∘
          fun x : T ⟶ Y ↦ (localizationMorphism U).inverseImage.map x) :=
        Iff.of_eq (congrArg _ (funext e1))
    _ ↔ Function.Bijective (fun x : T ⟶ Y ↦ (Over.star U).map x) :=
        Function.Bijective.of_comp_iff' (Equiv.bijective _) _
    _ ↔ Function.Bijective (((Over.forgetAdjStar U).homEquiv _ _).symm ∘
          fun x : T ⟶ Y ↦ (Over.star U).map x) :=
        (Function.Bijective.of_comp_iff' (Equiv.bijective _) _).symm
    _ ↔ Function.Bijective fun f : T ⟶ Y ↦ (prod.snd : U ⨯ T ⟶ T) ≫ f :=
        Iff.of_eq (congrArg _ (funext e2)).symm

/-- **IV.9.2.6**, for any topos: the open subtopos of `U ∩ V = U × V` is the intersection of the
open subtopoi of `U` and of `V` (as full subcategories: the essential images of the direct images
of the localization morphisms). -/
theorem essImage_pushforward_prod (U V : E) [Mono (terminal.from U)] [Mono (terminal.from V)]
    (Y : E) :
    (localizationMorphism (U ⨯ V)).pushforward.essImage Y ↔
      (localizationMorphism U).pushforward.essImage Y ∧
        (localizationMorphism V).pushforward.essImage Y := by
  have : Mono (terminal.from (U ⨯ V)) :=
    ⟨fun _ _ _ ↦ prod.hom_ext (eq_of_mono_terminal _ _) (eq_of_mono_terminal _ _)⟩
  rw [mem_essImage_pushforward_iff, mem_essImage_pushforward_iff, mem_essImage_pushforward_iff]
  exact isOpenLocal_prod_iff eq_of_mono_terminal eq_of_mono_terminal

end ToposLocal

end SGA.SGA4.ExposeIV
