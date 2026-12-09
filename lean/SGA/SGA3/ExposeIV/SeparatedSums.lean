/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeIV.SheafRelations

/-!
# SGA 3, Exposé IV, 4.4.5 (i): direct sums of separated presheaves

* `sigmaPresheaf X`: the direct sum `∐ X_i` of presheaves of sets, computed objectwise.
* `isSeparated_sigmaPresheaf`: **4.4.5 (i)**, if no covering sieve is empty, a direct sum of
  separated presheaves is separated. (The note of the edition: without this hypothesis it fails,
  and a direct sum of sheaves need not be a sheaf.)

4.4.5 (ii) is `SectionRelation.IsLocal.isSeparated_quotient` (`SheafRelations`); (iii), amalgamated
sums along monomorphisms, is not done.
-/

universe w v u

open CategoryTheory Opposite

namespace SGA.SGA3.ExposeIV

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)

/-- The direct sum of a family of presheaves of sets, computed objectwise. -/
def sigmaPresheaf {ι : Type w} (X : ι → Cᵒᵖ ⥤ Type w) : Cᵒᵖ ⥤ Type w where
  obj U := Σ i, (X i).obj U
  map f := TypeCat.ofHom fun x ↦ ⟨x.1, (X x.1).map f x.2⟩
  map_id U := by
    ext ⟨i, a⟩
    · rfl
    · exact heq_of_eq (FunctorToTypes.map_id_apply (X i) a)
  map_comp f g := by
    ext ⟨i, a⟩
    · rfl
    · exact heq_of_eq (FunctorToTypes.map_comp_apply (X i) f g a)

/-- **IV.4.4.5 (i)**: if no covering sieve is empty, the direct sum of a family of separated
presheaves is separated. -/
theorem isSeparated_sigmaPresheaf (hJ : ∀ U : C, (⊥ : Sieve U) ∉ J U) {ι : Type w}
    {X : ι → Cᵒᵖ ⥤ Type w} (hX : ∀ i, Presieve.IsSeparated J (X i)) :
    Presieve.IsSeparated J (sigmaPresheaf X) := by
  intro U S hS x t₁ t₂ h₁ h₂
  obtain ⟨V, f, hf⟩ : ∃ (V : C) (f : V ⟶ U), S f := by
    by_contra hne
    push Not at hne
    exact hJ U (by
      convert hS
      ext V f
      simp [hne V f])
  obtain ⟨i, a⟩ : Σ i, (X i).obj (op U) := t₁
  obtain ⟨j, b⟩ : Σ i, (X i).obj (op U) := t₂
  have hij : i = j := by
    have e := (h₁ f hf).trans (h₂ f hf).symm
    exact congrArg Sigma.fst e
  subst hij
  have hab : ∀ ⦃W : C⦄ (g : W ⟶ U), S g → (X i).map g.op a = (X i).map g.op b := by
    intro W g hg
    have e := (h₁ g hg).trans (h₂ g hg).symm
    exact eq_of_heq (Sigma.mk.inj e).2
  let y : Presieve.FamilyOfElements (X i) S.arrows := fun W g _ ↦ (X i).map g.op a
  have := hX i S hS y a b (fun W g _ ↦ rfl) (fun W g hg ↦ (hab g hg).symm)
  rw [this]

end SGA.SGA3.ExposeIV
