/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA4.ExposeIV.EpimorphicFamilies
import StacksFrontier.CategoryTheory.Sites.Topos.MorphismOfTopoi

/-!
# SGA 4, Exposé IV, 3.4 and 4.3.5: equivalences of topoi, connected topoi

* 3.4: a morphism of topoi is an equivalence (it has a quasi-inverse) if and only if its inverse image
  functor is an equivalence of categories, if and only if its direct image functor is one
  (`hasQuasiInverse_tfae`).
* 4.3.5: for a topos `E`, the functor "constant object" from sets to `E` is fully faithful if and only if
  the final object of `E` is connected and not empty (`constant_fullyFaithful_iff`).
-/

universe w v v' u u'

open CategoryTheory Limits

namespace SGA.SGA4.ExposeIV

section Equivalence

variable {E : Type u} [Category.{v} E] {E' : Type u'} [Category.{v'} E']

/-- IV.3.4: a morphism of topoi `f : E → E'` is an equivalence if there is a morphism `g : E' → E` such that
both composites are isomorphic to the identity. The isomorphisms are given on the inverse images. -/
def HasQuasiInverse (f : MorphismOfTopoi E E') : Prop :=
  ∃ g : MorphismOfTopoi E' E, Nonempty (g.inverseImage ⋙ f.inverseImage ≅ 𝟭 E) ∧
    Nonempty (f.inverseImage ⋙ g.inverseImage ≅ 𝟭 E')

/-- IV.3.4: the conditions are equivalent: `f` has a quasi-inverse; `f^*` is an equivalence of categories;
`f_*` is an equivalence of categories. -/
theorem hasQuasiInverse_tfae (f : MorphismOfTopoi E E') : List.TFAE
    [HasQuasiInverse f, f.inverseImage.IsEquivalence, f.pushforward.IsEquivalence] := by
  tfae_have 1 → 2 := fun ⟨g, ⟨i⟩, ⟨j⟩⟩ =>
    (CategoryTheory.Equivalence.mk f.inverseImage g.inverseImage j.symm i).isEquivalence_functor
  tfae_have 2 → 1 := by
    intro h
    let e := f.inverseImage.asEquivalence
    exact ⟨{ pushforward := f.inverseImage
             inverseImage := e.inverse
             adj := e.symm.toAdjunction
             preservesFiniteLimits := inferInstance }, ⟨e.counitIso⟩, ⟨e.unitIso.symm⟩⟩
  tfae_have 2 → 3 := by
    intro h
    let e := f.inverseImage.asEquivalence
    exact Functor.isEquivalence_of_iso (e.toAdjunction.rightAdjointUniq f.adj)
  tfae_have 3 → 2 := by
    intro h
    let e := f.pushforward.asEquivalence
    exact Functor.isEquivalence_of_iso (e.symm.toAdjunction.leftAdjointUniq f.adj)
  tfae_finish

end Equivalence

section Connected

variable {E : Type u} [Category.{w} E] [IsTopos E]

variable (E) in
/-- The final object of `E` is not empty: it is not an initial object. -/
def HasNonemptyFinal : Prop := ¬ Nonempty (IsInitial (⊤_ E))

variable (E) in
/-- The final object of `E` is connected: if it is the sum of two objects, then one of them is empty. -/
def HasConnectedFinal : Prop :=
  ∀ (A : ULift.{w} Bool → E) (a : ∀ b, A b ⟶ ⊤_ E), Nonempty (IsColimit (Cofan.mk (⊤_ E) a)) →
    ∃ b, Nonempty (IsInitial (A b))

/-- IV.4.3.5: the final object of `E` is connected and not empty if and only if, for every set `I`, the only
maps from the final object to the sum of `I` copies of it are the inclusions, and these are different. -/
theorem bijective_sigma_ι_iff : (∀ I : Type w, Function.Bijective
      (fun i : I => Sigma.ι (fun _ : I => ⊤_ E) i)) ↔ HasNonemptyFinal E ∧ HasConnectedFinal E := by
  have hE := IsTopos.exactness E
  constructor
  · refine fun h => ⟨fun ⟨hI⟩ => ?_, fun A a ⟨hc⟩ => ?_⟩
    · obtain ⟨i, _⟩ := (h PEmpty.{w + 1}).2 (hI.to _)
      exact i.elim
    · let s : ⊤_ E ⟶ ∐ fun _ : ULift.{w} Bool => ⊤_ E :=
        Cofan.IsColimit.desc hc fun b =>
          terminal.from (A b) ≫ Sigma.ι (fun _ : ULift.{w} Bool => ⊤_ E) b
      have hs : ∀ b, a b ≫ s = terminal.from (A b) ≫ Sigma.ι (fun _ : ULift.{w} Bool => ⊤_ E) b :=
        fun b => Cofan.IsColimit.fac hc _ b
      obtain ⟨i, hi⟩ := (h _).2 s
      have hi' : Sigma.ι (fun _ : ULift.{w} Bool => ⊤_ E) i = s := hi
      refine ⟨⟨!i.down⟩, ?_⟩
      refine hE.nonempty_isInitial_of_ne (fun _ : ULift.{w} Bool => ⊤_ E) (i := i) (j := ⟨!i.down⟩)
        (fun hij => ?_) (a ⟨!i.down⟩) (terminal.from _) ?_
      · exact (Bool.not_ne_self i.down) (congrArg ULift.down hij).symm
      · rw [hi', hs]
  · rintro ⟨hne, hconn⟩ I
    constructor
    · intro i j hij
      by_contra h
      exact hne (hE.nonempty_isInitial_of_ne (fun _ : I => ⊤_ E) h (𝟙 _) (𝟙 _) (by
        rw [Category.id_comp, Category.id_comp]
        exact hij))
    · intro s
      classical
      -- the parts of the final object that go to the summands
      let W (i : I) := pullback s (Sigma.ι (fun _ : I => ⊤_ E) i)
      let t (i : I) : W i ⟶ ⊤_ E := pullback.fst _ _
      have ht : ∀ i, t i ≫ s = terminal.from (W i) ≫ Sigma.ι (fun _ : I => ⊤_ E) i := fun i =>
        pullback.condition.trans (congrArg (· ≫ _) (Subsingleton.elim _ _))
      obtain ⟨hW⟩ := hE.nonempty_isColimit_pullback (fun _ : I => ⊤_ E) s W t
        (fun i => pullback.snd _ _) fun i => IsPullback.of_hasPullback _ _
      -- one of the parts is not empty
      obtain ⟨i, hi⟩ : ∃ i, ¬ Nonempty (IsInitial (W i)) := by
        by_contra hall
        push Not at hall
        refine hne ⟨IsInitial.ofUniqueHom
          (fun Y => Cofan.IsColimit.desc hW fun i => (hall i).some.to Y) fun Y m => ?_⟩
        exact Cofan.IsColimit.hom_ext hW _ _ fun i => (hall i).some.hom_ext _ _
      refine ⟨i, ?_⟩
      -- cut the final object into the part that goes to the summand `i` and the rest
      let d : (∐ fun _ : I => ⊤_ E) ⟶ ∐ fun _ : ULift.{w} Bool => ⊤_ E :=
        Sigma.desc fun j => Sigma.ι (fun _ : ULift.{w} Bool => ⊤_ E) ⟨decide (j = i)⟩
      have hd : ∀ j, Sigma.ι (fun _ : I => ⊤_ E) j ≫ d =
          Sigma.ι (fun _ : ULift.{w} Bool => ⊤_ E) ⟨decide (j = i)⟩ := fun j => Sigma.ι_desc _ _
      let P (b : ULift.{w} Bool) := pullback (s ≫ d) (Sigma.ι (fun _ : ULift.{w} Bool => ⊤_ E) b)
      obtain ⟨hP⟩ := hE.nonempty_isColimit_pullback (fun _ : ULift.{w} Bool => ⊤_ E) (s ≫ d) P
        (fun b => pullback.fst _ _) (fun b => pullback.snd _ _)
        fun b => IsPullback.of_hasPullback _ _
      -- each `W j` goes to one of the two parts
      have hWP : ∀ j, Nonempty (W j ⟶ P ⟨decide (j = i)⟩) := fun j =>
        ⟨pullback.lift (t j) (terminal.from _) (by
          rw [← Category.assoc, ht, Category.assoc, hd])⟩
      obtain ⟨⟨b⟩, ⟨hb⟩⟩ := hconn P (fun b => pullback.fst _ _) ⟨hP⟩
      cases b with
      | true =>
        obtain ⟨m⟩ := hWP i
        rw [decide_eq_true (rfl : i = i)] at m
        exact (hi (hE.nonempty_isInitial_of_hom hb m)).elim
      | false =>
        have hj : ∀ j, j ≠ i → Nonempty (IsInitial (W j)) := fun j hji => by
          obtain ⟨m⟩ := hWP j
          rw [decide_eq_false hji] at m
          exact hE.nonempty_isInitial_of_hom hb m
        refine Cofan.IsColimit.hom_ext hW _ _ fun j => ?_
        change t j ≫ Sigma.ι (fun _ : I => ⊤_ E) i = t j ≫ s
        by_cases hji : j = i
        · subst hji
          rw [ht]
          exact congrArg (· ≫ _) (Subsingleton.elim _ _)
        · exact (hj j hji).some.hom_ext _ _

/-- The map from a point to a set `I` given by an element. -/
def pointMap {I : Type w} (i : I) : PUnit.{w + 1} ⟶ I := ↾fun _ => i

/-- A map from a set is determined by its values on the points. -/
theorem pointMap_ext {I J : Type w} {g g' : I ⟶ J} (h : ∀ i, pointMap i ≫ g = pointMap i ≫ g') :
    g = g' := by
  ext i
  exact congrFun (congrArg (fun t : PUnit.{w + 1} ⟶ J => ⇑t) (h i)) PUnit.unit

/-- The set `I` is the sum of its points. -/
def isColimitPointsCofan (I : Type w) :
    IsColimit (Cofan.mk I fun i => (pointMap i : PUnit.{w + 1} ⟶ I)) :=
  Cofan.IsColimit.mk _ (fun s => ↾fun i => s.inj i PUnit.unit) (fun s i => by
    ext ⟨⟩
    rfl) (fun s m hm => by
    ext i
    exact congrFun (congrArg (fun t : PUnit.{w + 1} ⟶ s.pt => ⇑t) (hm i)) PUnit.unit)

/-- IV.4.3.5: let `f : E → (Ens)` be the morphism from a topos `E` to the topos of sets, so that `f^*` is the
functor "constant object". It is fully faithful if and only if the final object of `E` is connected and not
empty. -/
theorem constant_fullyFaithful_iff (f : MorphismOfTopoi E (Type w)) :
    (f.inverseImage.Full ∧ f.inverseImage.Faithful) ↔ HasNonemptyFinal E ∧ HasConnectedFinal E := by
  have := f.preservesFiniteLimits
  have hF : f.inverseImage.IsLeftAdjoint := ⟨_, ⟨f.adj⟩⟩
  rw [← bijective_sigma_ι_iff]
  let F := f.inverseImage
  let p : F.obj PUnit.{w + 1} ≅ ⊤_ E :=
    (Types.isTerminalPUnit.isTerminalObj F PUnit.{w + 1}).uniqueUpToIso terminalIsTerminal
  -- `F I` is the sum of `I` copies of the final object
  have hc (I : Type w) : IsColimit (Cofan.mk (F.obj I) fun i : I => F.map (pointMap i)) :=
    isColimitCofanMkObjOfIsColimit F _ _ (isColimitPointsCofan I)
  have key (I : Type w) : ∃ e : (∐ fun _ : I => ⊤_ E) ≅ F.obj I,
      ∀ i, Sigma.ι (fun _ : I => ⊤_ E) i ≫ e.hom = p.inv ≫ F.map (pointMap i) := by
    let m : (∐ fun _ : I => ⊤_ E) ⟶ F.obj I := Sigma.desc fun i => p.inv ≫ F.map (pointMap i)
    let n : F.obj I ⟶ ∐ fun _ : I => ⊤_ E :=
      Cofan.IsColimit.desc (hc I) fun i => p.hom ≫ Sigma.ι (fun _ : I => ⊤_ E) i
    have h₁ : ∀ i : I, Sigma.ι (fun _ : I => ⊤_ E) i ≫ m = p.inv ≫ F.map (pointMap i) :=
      fun i => Sigma.ι_desc _ _
    have h₂ : ∀ i : I, F.map (pointMap i) ≫ n = p.hom ≫ Sigma.ι (fun _ : I => ⊤_ E) i :=
      fun i => Cofan.IsColimit.fac (hc I) _ i
    refine ⟨⟨m, n, ?_, ?_⟩, h₁⟩
    · refine Sigma.hom_ext _ _ fun i => ?_
      rw [← Category.assoc, h₁, Category.assoc, h₂, Iso.inv_hom_id_assoc, Category.comp_id]
    · refine Cofan.IsColimit.hom_ext (hc I) _ _ fun i => ?_
      change F.map (pointMap i) ≫ n ≫ m = F.map (pointMap i) ≫ 𝟙 _
      rw [← Category.assoc, h₂, Category.assoc, h₁, Iso.hom_inv_id_assoc, Category.comp_id]
  -- the maps from a point to `I` and the maps from the final object to `F I`
  have hpt (I : Type w) : Function.Bijective (fun i : I => Sigma.ι (fun _ : I => ⊤_ E) i) ↔
      Function.Bijective (fun a : PUnit.{w + 1} ⟶ I => F.map a) := by
    obtain ⟨e, he⟩ := key I
    let α : I ≃ (PUnit.{w + 1} ⟶ I) :=
      { toFun := fun i => pointMap i
        invFun := fun a => a PUnit.unit
        left_inv := fun i => rfl
        right_inv := fun a => by
          ext ⟨⟩
          rfl }
    let β : (⊤_ E ⟶ ∐ fun _ : I => ⊤_ E) ≃ (F.obj PUnit.{w + 1} ⟶ F.obj I) := p.symm.homCongr e
    have hαβ : (fun a : PUnit.{w + 1} ⟶ I => F.map a) ∘ α =
        β ∘ fun i : I => Sigma.ι (fun _ : I => ⊤_ E) i := by
      funext i
      change F.map (pointMap i) = p.hom ≫ Sigma.ι (fun _ : I => ⊤_ E) i ≫ e.hom
      rw [he, Iso.hom_inv_id_assoc]
    rw [← Function.Bijective.of_comp_iff _ α.bijective, hαβ,
      Function.Bijective.of_comp_iff' β.bijective]
  constructor
  · rintro ⟨_, _⟩ I
    exact (hpt I).2 ⟨F.map_injective, F.map_surjective⟩
  · intro h
    have hb (I : Type w) := (hpt I).1 (h I)
    constructor
    · refine ⟨fun {I J} g => ?_⟩
      choose a ha using fun i : I => (hb J).2 (F.map (pointMap i) ≫ g)
      have ha' : ∀ i, F.map (a i) = F.map (pointMap i) ≫ g := ha
      let a' : I ⟶ J := ↾fun i => a i PUnit.unit
      have hfac : ∀ i, pointMap i ≫ a' = a i := fun i => by
        ext ⟨⟩
        rfl
      refine ⟨a', ?_⟩
      refine Cofan.IsColimit.hom_ext (hc I) _ _ fun i => ?_
      change F.map (pointMap i) ≫ F.map a' = F.map (pointMap i) ≫ g
      rw [← ha', ← F.map_comp, hfac]
    · refine ⟨fun {I J} g g' hgg => pointMap_ext fun i => (hb J).1 ?_⟩
      have hgg' : F.map g = F.map g' := hgg
      change F.map (pointMap i ≫ g) = F.map (pointMap i ≫ g')
      rw [F.map_comp, F.map_comp, hgg']

end Connected

end SGA.SGA4.ExposeIV
