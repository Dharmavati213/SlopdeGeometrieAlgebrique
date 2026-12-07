/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import StacksFrontier.AlgebraicGeometry.Etale.FShriekComposition
import StacksFrontier.AlgebraicGeometry.Etale.FShriekSubsheaf
import StacksFrontier.AlgebraicGeometry.Etale.ProperSupportStalk

/-!
# SGA 4, Exposé XVII, 6.1: direct images with proper support

For a separated morphism `f : X → S` locally of finite type, `f_! F` is the subsheaf of `f_* F` of the
sections whose support is proper (6.1.2). We record, from Stacks, its definition by sections, its
compatibility with composition (6.1.3), and its exactness for quasi-finite `f` (6.1.4 (ii)).

Differences with SGA. Abelian sheaves only (SGA 6.1.2, 6.1.3 have pointed sets), on the small étale
site of a big étale site `B`. Missing: 6.1.1, the uniqueness in 6.1.3, and 6.1.4 (i), (iii) for
morphisms that are not quasi-finite.
-/

universe u v

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.SmallEtale Opposite

namespace SGA.SGA4.ExposeXVII

variable (B : BigEtaleSite.{u}) {X Y : B.Scheme} (f : X ⟶ Y)

/-- XVII.6.1.2 (Stacks 0F4X): the sections of `f_! F` over `V` are the sections of `f_* F` over `V`
whose support is proper over `V`. -/
theorem mem_lowerShriek_iff [LocallyOfFiniteType (B.inclusion.map f)]
    [IsSeparated (B.inclusion.map f)]
    (F : Sheaf (SmallEtale.topology B X.obj X.property) AddCommGrpCat.{v})
    (V : SmallEtale B Y.obj Y.property) (s : (directImageSheaf B f F).obj.obj (op V)) :
    s ∈ Set.range ((fShriekSubsheaf B f F).val.arrow.hom.app (op V)) ↔
      properSupportSections B f F V s :=
  mem_range_fShriekSubsheaf_arrow_iff B f F V s

/-- XVII.6.1.3, existence: `f_!` followed by `g_!` is `(g ∘ f)_!`, as functors on abelian sheaves. -/
theorem nonempty_lowerShriek_comp {Z : B.Scheme} (g : Y ⟶ Z)
    [LocallyOfFiniteType (B.inclusion.map f)] [LocallyOfFiniteType (B.inclusion.map g)]
    [LocallyOfFiniteType (B.inclusion.map (f ≫ g))] [IsSeparated (B.inclusion.map f)]
    [IsSeparated (B.inclusion.map g)] :
    Nonempty (properSupportFunctor.{u, v} B f ⋙ properSupportFunctor B g ≅
      properSupportFunctor B (f ≫ g)) :=
  ⟨(properSupportFunctor_compIso B f g).val⟩

/-- XVII.6.1.4 (ii) (Stacks 0F57): if `f` is quasi-finite, then `f_!` is exact on abelian sheaves. -/
theorem lowerShriek_exact [IsSeparated (B.inclusion.map f)]
    [LocallyOfFiniteType (B.inclusion.map f)] [LocallyQuasiFinite (B.inclusion.map f)] :
    exactFunctor _ _ (properSupportFunctor.{u, max (u + 1) v} B f) :=
  properSupportFunctor_exact B f

end SGA.SGA4.ExposeXVII
