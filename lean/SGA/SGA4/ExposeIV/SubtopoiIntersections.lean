/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.CategoryTheory.Adjunction.Restrict
import SGA.SGA4.ExposeIV.SubtopoiTopologies

/-!
# SGA 4, Exposé IV, 9.1.2 d), 9.1.3 and 9.1.4: intersections of subtopoi, and maps to a subtopos

* 9.1.2 d): a sheaf for several topologies is a sheaf for the topology they generate together.
* 9.1.3: an intersection of subtopoi is a subtopos.
* 9.1.4: a map `g : F → E` factors through an embedding `i : E' → E` if and only if the image of
  `g_*` is contained in that of `i_*`. The factorization is unique.
* 9.1.2 c): a subtopos comes from exactly one finer topology.
-/

universe w v u u'

open CategoryTheory Limits Opposite

namespace SGA.SGA4.ExposeIV

/-- IV.9.1.2 d): a presheaf of sets is a sheaf for all topologies of a family if and only if it is a
sheaf for their least upper bound. -/
theorem isSheaf_iSup_iff {C : Type u} [Category.{v} C] {I : Type*}
    (T : I → GrothendieckTopology C) (F : Cᵒᵖ ⥤ Type w) :
    Presieve.IsSheaf (⨆ i, T i) F ↔ ∀ i, Presieve.IsSheaf (T i) F := by
  refine ⟨fun h i => Presieve.isSheaf_of_le _ (le_iSup T i) h, fun h => ?_⟩
  have hle : (⨆ i, T i) ≤ Sheaf.finestTopology {F} := iSup_le fun i =>
    Sheaf.le_finestTopology _ _ fun G hG => by
      obtain rfl : G = F := hG
      exact h i
  exact Presieve.isSheaf_of_le _ hle (Sheaf.sheaf_for_finestTopology _ rfl)

section

variable {C : Type w} [SmallCategory C] {J : GrothendieckTopology C}

/-- IV.9.1.3: an intersection of subtopoi is a subtopos. (For the empty family this is the whole
topos.) -/
theorem isSubtopos_iInf {I : Type*} (P : I → ObjectProperty (Sheaf J (Type w)))
    (hP : ∀ i, IsSubtopos J (P i)) : IsSubtopos J fun F => ∀ i, P i F := by
  choose T hT hTP using fun i => (subtoposTopologyStatement C J (P i)).1 (hP i)
  refine (subtoposTopologyStatement C J _).2 ⟨J ⊔ ⨆ i, T i, le_sup_left, fun F => ?_⟩
  have hF : Presieve.IsSheaf J F.obj := (isSheaf_iff_isSheaf_of_type _ _).1 F.property
  have hsup : J ⊔ ⨆ i, T i = ⨆ o : Option I, o.elim J T := by
    rw [iSup_option]
    rfl
  rw [isSheaf_iff_isSheaf_of_type, hsup, isSheaf_iSup_iff]
  constructor
  · intro h o
    cases o with
    | none => exact hF
    | some i => exact (isSheaf_iff_isSheaf_of_type _ _).1 ((hTP i F).1 (h i))
  · intro h i
    exact (hTP i F).2 ((isSheaf_iff_isSheaf_of_type _ _).2 (h (some i)))

/-- IV.9.1.2 c): topologies finer than `J` correspond one to one to subtopoi of `Sh(C, J)`. -/
theorem existsUnique_topology {P : ObjectProperty (Sheaf J (Type w))} (hP : IsSubtopos J P) :
    ∃! T : GrothendieckTopology C,
      J ≤ T ∧ ∀ F : Sheaf J (Type w), P F ↔ Presheaf.IsSheaf T F.obj := by
  obtain ⟨T, hT, hTP⟩ := (subtoposTopologyStatement C J P).1 hP
  refine ⟨T, ⟨hT, hTP⟩, fun T' ⟨hT', hTP'⟩ => ?_⟩
  refine topology_eq_iff_same_sheaves.2 fun F => ?_
  constructor
  · intro h
    let F' : Sheaf J (Type w) :=
      ⟨F, (isSheaf_iff_isSheaf_of_type _ _).2 (Presieve.isSheaf_of_le _ hT' h)⟩
    exact (isSheaf_iff_isSheaf_of_type _ _).1
      ((hTP F').1 ((hTP' F').2 ((isSheaf_iff_isSheaf_of_type _ _).2 h)))
  · intro h
    let F' : Sheaf J (Type w) :=
      ⟨F, (isSheaf_iff_isSheaf_of_type _ _).2 (Presieve.isSheaf_of_le _ hT h)⟩
    exact (isSheaf_iff_isSheaf_of_type _ _).1
      ((hTP' F').1 ((hTP F').2 ((isSheaf_iff_isSheaf_of_type _ _).2 h)))

end

section Factorization

variable {E E' F : Type u} [Category.{v} E] [Category.{v} E'] [Category.{v} F]
  (i : MorphismOfTopoi E' E)

/-- IV.9.1.4, the maps between two factorizations: for an embedding `i`, the maps from `f_*` to
`f'_*` are the maps from `i_* f_*` to `i_* f'_*`. -/
theorem whiskerRight_bijective (hi : i.IsEmbedding) (f f' : MorphismOfTopoi F E') :
    Function.Bijective fun α : f.pushforward ⟶ f'.pushforward =>
      Functor.whiskerRight α i.pushforward :=
  (hi.fullyFaithful.whiskeringRight F).map_bijective f.pushforward f'.pushforward

/-- IV.9.1.4, the essential image: a map of topoi `g : F → E` factors through an embedding `i`, up
to isomorphism, if and only if the image of `g_*` is contained in that of `i_*`. -/
theorem exists_factorization_iff (hi : i.IsEmbedding) (g : MorphismOfTopoi F E) :
    (∃ f : MorphismOfTopoi F E', Nonempty (f.pushforward ⋙ i.pushforward ≅ g.pushforward)) ↔
      g.pushforward.essImage ≤ i.pushforward.essImage := by
  constructor
  · rintro ⟨f, ⟨e⟩⟩ X ⟨A, ⟨a⟩⟩
    exact ⟨f.pushforward.obj A, ⟨e.app A ≪≫ a⟩⟩
  · intro h
    have := hi.full
    have := hi.faithful
    have hA (A : F) : i.pushforward.essImage (g.pushforward.obj A) :=
      h _ (g.pushforward.obj_mem_essImage A)
    -- a functor `f_*` with `i_* f_* = g_*`
    let fs : F ⥤ E' := i.pushforward.essImage.lift g.pushforward hA ⋙ i.pushforward.toEssImage.inv
    let e : fs ⋙ i.pushforward ≅ g.pushforward :=
      NatIso.ofComponents (fun A => i.pushforward.essImage.ι.mapIso
        (i.pushforward.toEssImage.asEquivalence.counitIso.app _)) fun {A B} a => by
          have hn := i.pushforward.toEssImage.asEquivalence.counitIso.hom.naturality
            ((i.pushforward.essImage.lift g.pushforward hA).map a)
          exact congrArg (fun t => i.pushforward.essImage.ι.map t) hn
    have adj : i.pushforward ⋙ g.inverseImage ⊣ fs :=
      (g.adj.restrictFullyFaithful (iC := i.pushforward) (iD := 𝟭 F) hi.fullyFaithful
        (Functor.FullyFaithful.id _) (Iso.refl _) ((Functor.leftUnitor _) ≪≫ e.symm))
    have hl : PreservesFiniteLimits i.pushforward :=
      have : PreservesLimitsOfSize.{0, 0} i.pushforward := i.adj.rightAdjoint_preservesLimits
      PreservesLimitsOfSize.preservesFiniteLimits _
    have := g.preservesFiniteLimits
    exact ⟨⟨fs, i.pushforward ⋙ g.inverseImage, adj, comp_preservesFiniteLimits _ _⟩, ⟨e⟩⟩

end Factorization

end SGA.SGA4.ExposeIV
