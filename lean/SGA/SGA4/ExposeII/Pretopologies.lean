/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.CategoryTheory.Sites.ConcreteSheafification
import Mathlib.CategoryTheory.Sites.Coverage
import Mathlib.CategoryTheory.Sites.LocallyBijective
import Mathlib.CategoryTheory.Sites.Pretopology
import SGA.SGA4.ExposeII.SheafColimits

/-!
# SGA 4, Exposé II: pretopologies (1.3, 1.4, 2.4), and small facts on sheaves

A pretopology (1.3) is a set of families of arrows, with conditions PT 0) to PT 3). It is a mathlib
`Precoverage` with these properties: `HasPullbacks` (PT 0), `IsStableUnderBaseChange` (PT 1),
`IsStableUnderComposition` (PT 2), `HasIsos` (PT 3). mathlib's `Pretopology` is the case in which
`C` has all fibre products.

* 1.3.1: if `C` has fibre products, then every topology comes from a pretopology.
* 1.4: a sieve covers if and only if it contains a family of the pretopology.
* 2.4: sheaves and separated presheaves for a pretopology.
* 2.7 (2): "separated" does not depend on the universe.
* 3.1: the presheaf `LF`.
* 5.3.1: bicovering families.
* 6.2 (2): functors that keep limits send sheaves to sheaves.
-/

universe w w' v u u' v'

open CategoryTheory Limits Opposite

namespace SGA.SGA4.ExposeII

section Pretopology

variable {C : Type u} [Category.{v} C]

/-- II.1.3.1: if `C` has fibre products, then every topology is the topology of a pretopology: the
one of all covering families. -/
theorem toGrothendieck_toPretopology [HasPullbacks C] (J : GrothendieckTopology C) :
    J.toPretopology.toGrothendieck = J :=
  (Pretopology.gi C).l_u_eq J

variable (K : Precoverage C) [K.HasPullbacks] [K.IsStableUnderBaseChange]

/-- II.1.4: for the topology of a pretopology, a sieve covers if and only if it contains a family of
the pretopology. -/
theorem mem_toGrothendieck_iff [K.IsStableUnderComposition] [K.HasIsos] {X : C} (S : Sieve X) :
    S ∈ K.toGrothendieck X ↔ ∃ R ∈ K X, R ≤ S.arrows :=
  K.mem_toGrothendieck_iff_of_isStableUnderComposition

/-- II.2.4, sheaves: a presheaf is a sheaf for the topology of a pretopology if and only if it has
the sheaf property for the families of the pretopology. -/
theorem isSheaf_precoverage_iff (P : Cᵒᵖ ⥤ Type w) : Presieve.IsSheaf K.toGrothendieck P ↔
    ∀ ⦃X : C⦄ (R : Presieve X), R ∈ K X → Presieve.IsSheafFor P R :=
  K.isSheaf_toGrothendieck_iff_of_isStableUnderBaseChange P

/-- II.2.4, separated presheaves: the same, with "injective" in place of "bijective". -/
theorem isSeparated_precoverage_iff [K.IsStableUnderComposition] [K.HasIsos] (P : Cᵒᵖ ⥤ Type w) :
    Presieve.IsSeparated K.toGrothendieck P ↔
      ∀ ⦃X : C⦄ (R : Presieve X), R ∈ K X → Presieve.IsSeparatedFor P R := by
  constructor
  · intro h X R hR
    rw [Presieve.isSeparatedFor_iff_generate]
    exact h _ (Precoverage.generate_mem_toGrothendieck hR)
  · intro h X S hS
    obtain ⟨R, hR, hRS⟩ := (mem_toGrothendieck_iff K S).1 hS
    intro x t₁ t₂ h₁ h₂
    exact h R hR (x.restrict hRS) t₁ t₂ (fun Y f hf => h₁ f (hRS _ _ hf))
      fun Y f hf => h₂ f (hRS _ _ hf)

end Pretopology

section Universe

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) (P : Cᵒᵖ ⥤ Type w)

/-- II.2.7 (2), separated presheaves: a presheaf is separated if and only if it is so in a larger
universe. (For sheaves see `isSheaf_comp_uliftFunctor_iff`.) -/
theorem isSeparated_comp_uliftFunctor_iff :
    Presieve.IsSeparated J (P ⋙ uliftFunctor.{w'}) ↔ Presieve.IsSeparated J P := by
  constructor
  · intro h X S hS x t₁ t₂ h₁ h₂
    refine congrArg ULift.down ((h S hS).ext (t₁ := ULift.up t₁) (t₂ := ULift.up t₂) ?_)
    intro Y f hf
    exact congrArg ULift.up ((h₁ f hf).trans (h₂ f hf).symm)
  · intro h X S hS x t₁ t₂ h₁ h₂
    refine ULift.down_injective ((h S hS).ext (t₁ := t₁.down) (t₂ := t₂.down) ?_)
    intro Y f hf
    exact congrArg ULift.down ((h₁ f hf).trans (h₂ f hf).symm)

end Universe

section Bicovering

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)

/-- II.5.3.1: a family `f_i : H_i → K` of maps of presheaves of sets is bicovering (that is, the map
from the sum of the `H_i` to `K` is) if and only if, for every sheaf `F`, the map from `Hom(K, F)` to
the product of the `Hom(H_i, F)` is bijective. -/
theorem bicovering_family_iff {ι : Type w} {H : ι → Cᵒᵖ ⥤ Type w} {K : Cᵒᵖ ⥤ Type w}
    (f : ∀ i, H i ⟶ K) : J.W (presheafSigmaDesc f) ↔ ∀ F : Cᵒᵖ ⥤ Type w, Presheaf.IsSheaf J F →
      Function.Bijective fun (a : K ⟶ F) (i : ι) => f i ≫ a := by
  have e (F : Cᵒᵖ ⥤ Type w) : Function.Bijective
      fun (b : presheafSigma H ⟶ F) (i : ι) => presheafSigmaι H i ≫ b := by
    refine ⟨fun b b' h => presheafSigma_hom_ext H fun i => congrFun h i, fun g =>
      ⟨presheafSigmaDesc g, funext fun i => ?_⟩⟩
    rfl
  refine ⟨fun h F hF => ?_, fun h F hF => ?_⟩
  · exact (e F).comp (h F hF)
  · exact (Function.Bijective.of_comp_iff' (e F) _).1 (h F hF)

end Bicovering

section Plus

open GrothendieckTopology.Plus

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
  {F : Cᵒᵖ ⥤ Type (max u v)} {X : C}

/-- II.3.1 (1): the section of `LF` given by a family of sections on a covering sieve has this
family as restrictions. -/
theorem toPlus_family (S : J.Cover X) (x : Meq F S) (I : S.Arrow) :
    (J.toPlus F).app _ (x I) = (J.plusObj F).map I.f.op (mk x) :=
  toPlus_apply S x I

/-- II.3.1 (2): every section of `LF` comes from a family of sections on a covering sieve. -/
theorem exists_family (x : (J.plusObj F).obj (op X)) : ∃ (S : J.Cover X) (y : Meq F S), x = mk y :=
  exists_rep (J := J) (P := F) (X := X) x

/-- II.3.1 (4): two families of sections give the same section of `LF` if and only if they agree on
a smaller covering sieve. -/
theorem family_eq_iff {S T : J.Cover X} (x : Meq F S) (y : Meq F T) : mk x = mk y ↔
    ∃ (W : J.Cover X) (h₁ : W ⟶ S) (h₂ : W ⟶ T), x.refine h₁ = y.refine h₂ :=
  eq_mk_iff_exists x y

/-- II.3.1 (3): two sections of `F` have the same image in `LF` if and only if they agree on a
covering sieve. -/
theorem toPlus_eq_iff (x y : F.obj (op X)) : (J.toPlus F).app _ x = (J.toPlus F).app _ y ↔
    ∃ S ∈ J X, ∀ ⦃Y : C⦄ (f : Y ⟶ X), S f → F.map f.op x = F.map f.op y := by
  rw [toPlus_eq_mk, toPlus_eq_mk, eq_mk_iff_exists]
  constructor
  · rintro ⟨W, h₁, h₂, h⟩
    refine ⟨W.1, W.2, fun Y f hf => ?_⟩
    exact congrArg (fun m : Meq F W => m ⟨Y, f, hf⟩) h
  · rintro ⟨S, hS, h⟩
    refine ⟨⟨S, hS⟩, homOfLE fun _ _ _ => trivial, homOfLE fun _ _ _ => trivial, ?_⟩
    exact Meq.ext _ _ fun I => h I.f I.hf

end Plus

section Values

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)

/-- II.6.2 (2): a functor that keeps limits sends sheaves to sheaves. (The limits are those over the
categories of arrows of the covering sieves.) -/
theorem isSheaf_comp_of_preservesLimits {D : Type u'} [Category.{v'} D] {D' : Type*} [Category* D']
    (G : D ⥤ D') [PreservesLimitsOfSize.{v, max v u} G] (P : Cᵒᵖ ⥤ D)
    (hP : Presheaf.IsSheaf J P) : Presheaf.IsSheaf J (P ⋙ G) :=
  Presheaf.isSheaf_comp_of_isSheaf J P G hP

end Values

end SGA.SGA4.ExposeII
