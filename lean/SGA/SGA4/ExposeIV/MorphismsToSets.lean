/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA4.ExposeIV.OpenSubtopoi

/-!
# SGA 4, Exposé IV, 4.3 and 9.2.1

* 4.3: a topos has exactly one morphism to the topos of sets, up to exactly one isomorphism
  (`nonempty_morphismOfTopoi_type`, `nonempty_unique_hom`).
* 9.2.1: an open part of a topos is determined by its open subtopos
  (`nonempty_iso_of_openSubtopos_eq`).
-/

universe w v u

open CategoryTheory Limits Opposite

namespace SGA.SGA4.ExposeIV

section Sets

variable {E : Type u} [Category.{w} E] [HasTerminal E]

/-- IV.4.3: for a morphism `f` from a topos to the topos of sets, the functor `f_*` is the functor of
global sections. -/
noncomputable def pushforwardIsoGlobalSections (f : MorphismOfTopoi E (Type w)) :
    f.pushforward ≅ coyoneda.obj (op (⊤_ E)) :=
  have := f.preservesFiniteLimits
  let t : f.inverseImage.obj PUnit.{w + 1} ≅ ⊤_ E :=
    (Types.isTerminalPUnit.isTerminalObj f.inverseImage PUnit.{w + 1}).uniqueUpToIso
      terminalIsTerminal
  let a : f.pushforward ⋙ coyoneda.obj (op PUnit.{w + 1}) ≅
      coyoneda.obj (op (f.inverseImage.obj PUnit.{w + 1})) :=
    NatIso.ofComponents (fun X => (f.adj.homEquiv PUnit.{w + 1} X).symm.toIso) (fun {X Y} g => by
      ext a
      exact f.adj.homEquiv_naturality_right_symm a g)
  (Functor.rightUnitor _).symm ≪≫ Functor.isoWhiskerLeft f.pushforward Coyoneda.punitIso.symm ≪≫
    a ≪≫ coyoneda.mapIso t.symm.op

/-- IV.4.3: between two morphisms from a topos to the topos of sets, there is exactly one arrow. (So
it is an isomorphism.) -/
theorem nonempty_unique_hom (f g : MorphismOfTopoi E (Type w)) : Nonempty (Unique (f ⟶ g)) := by
  let e : (f ⟶ g) ≃ (⊤_ E ⟶ ⊤_ E) :=
    (MorphismOfTopoi.homEquiv.trans
      ((pushforwardIsoGlobalSections f).homCongr (pushforwardIsoGlobalSections g))).trans
        (Coyoneda.fullyFaithful.homEquiv.symm.trans (opEquiv _ _))
  exact ⟨e.unique⟩

/-- IV.4.3: a topos has a morphism to the topos of sets. -/
theorem nonempty_morphismOfTopoi_type (E : Type u) [Category.{w} E] [hE : IsTopos E] :
    Nonempty (MorphismOfTopoi E (Type w)) := by
  obtain ⟨C, _, J, ⟨e⟩⟩ := hE.isGrothendieckTopos
  have : HasSheafify J (Type w) := inferInstanceAs (HasSheafify J (Type (max w w)))
  have := (MorphismOfTopoi.ofGlobalSections J).preservesFiniteLimits
  exact ⟨{ pushforward := e.functor ⋙ (MorphismOfTopoi.ofGlobalSections J).pushforward
           inverseImage := (MorphismOfTopoi.ofGlobalSections J).inverseImage ⋙ e.inverse
           adj := (MorphismOfTopoi.ofGlobalSections J).adj.comp e.symm.toAdjunction
           preservesFiniteLimits := comp_preservesFiniteLimits _ _ }⟩

end Sets

section Open

variable {C : Type w} [SmallCategory C] {J : GrothendieckTopology C}

/-- A subobject of the final sheaf has at most one section over each object. -/
theorem subsingleton_sections (V : Sheaf J (Type w)) [Mono (terminal.from V)] (Y : C) :
    Subsingleton (V.obj.obj (op Y)) := by
  have hm : Mono ((sheafToPresheaf J (Type w)).map (terminal.from V)) := inferInstance
  have hm' : Mono (((sheafToPresheaf J (Type w)).map (terminal.from V)).app (op Y)) :=
    inferInstance
  have ht : IsTerminal (((sheafToPresheaf J (Type w)).obj (⊤_ Sheaf J (Type w))).obj (op Y)) :=
    (terminalIsTerminal.isTerminalObj (sheafToPresheaf J (Type w)) _).isTerminalObj
      ((evaluation _ _).obj (op Y)) _
  have hu : Subsingleton
      (((sheafToPresheaf J (Type w)).obj (⊤_ Sheaf J (Type w))).obj (op Y)) :=
    (Types.isTerminalEquivUnique _ ht).instSubsingleton
  exact ((mono_iff_injective _).1 hm').subsingleton

/-- If the topology of the open part `U` contains the sieves of `V`, then `V` has sections where `U`
has sections. -/
theorem nonempty_section_of_openTopology_le {U V : Sheaf J (Type w)} [Mono (terminal.from V)]
    (h : openTopology V ≤ openTopology U) (X : C) (hX : Nonempty (U.obj.obj (op X))) :
    Nonempty (V.obj.obj (op X)) := by
  -- the arrows `Y → X` such that `V` has a section on `Y` cover `X`
  have h₁ : supportSieve V X ∈ J X := by
    have h₂ := h X (supportSieve_mem_openTopology V X) (𝟙 X) hX
    rwa [Sieve.pullback_id] at h₂
  have hV (Y : C) (a b : V.obj.obj (op Y)) : a = b :=
    have := subsingleton_sections V Y
    Subsingleton.elim a b
  let x : Presieve.FamilyOfElements V.obj (supportSieve V X).arrows := fun Y f hf => hf.some
  obtain ⟨s, -, -⟩ := (isSheaf_iff_isSheaf_of_type _ _).1 V.property _ h₁ x
    (fun _ _ _ _ _ _ _ _ _ _ => hV _ _ _)
  exact ⟨s⟩

/-- If `V` has sections where `U` has sections, then there is an arrow from `U` to `V`, for
subobjects of the final sheaf. -/
theorem nonempty_hom_of_nonempty_sections {U V : Sheaf J (Type w)} [Mono (terminal.from V)]
    (h : ∀ X : C, Nonempty (U.obj.obj (op X)) → Nonempty (V.obj.obj (op X))) :
    Nonempty (U ⟶ V) := by
  refine ⟨⟨{ app := fun X => ↾fun x => (h X.unop ⟨x⟩).some, naturality := fun X Y f => ?_ }⟩⟩
  ext x
  have := subsingleton_sections V Y.unop
  exact Subsingleton.elim (α := V.obj.obj (op Y.unop)) _ _

/-- IV.9.2.1: let `U` and `V` be subobjects of the final object, with the same open subtopos. Then
they are isomorphic. (With `openSubtopos`, this says that the opens are the open subtopoi.) -/
theorem nonempty_iso_of_openSubtopos_eq {U V : Sheaf J (Type w)} [Mono (terminal.from U)]
    [Mono (terminal.from V)] (h : openSubtopos U = openSubtopos V) : Nonempty (U ≅ V) := by
  have h' : openTopology U = openTopology V := by
    have h₁ := (subtopoiOrderIso (J := J)).injective h
    exact congrArg Subtype.val (OrderDual.toDual.injective h₁)
  obtain ⟨a⟩ := nonempty_hom_of_nonempty_sections (U := U) (V := V)
    fun X => nonempty_section_of_openTopology_le h'.ge X
  obtain ⟨b⟩ := nonempty_hom_of_nonempty_sections (U := V) (V := U)
    fun X => nonempty_section_of_openTopology_le h'.le X
  have hh {A B : Sheaf J (Type w)} [Mono (terminal.from B)] (f g : A ⟶ B) : f = g :=
    (cancel_mono (terminal.from B)).1 (Subsingleton.elim _ _)
  exact ⟨⟨a, b, hh _ _, hh _ _⟩⟩

end Open

end SGA.SGA4.ExposeIV
