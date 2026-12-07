/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeV.GaloisCategoriesEssentiallySmall

/-!
# SGA 1, Exposé V, 5.10: the variant of V.5.9 for a family of fibre functors

Let `(F_s)` be a nonempty family of fibre functors of a Galois category `C`. The set `S` of indices
becomes a groupoid, with `Hom(s, s') = Hom(F_s, F_{s'})`. V.5.9 says that pro-objects of `C` are
profinite local systems on the groupoid of all fibre functors. V.5.10 says that one may take `S`
instead (`proEquivalenceFamilyProfiniteLocalSystems`). The variant of V.5.8 is in `GaloisCategories`
(`mem_essImage_familyEvaluation_iff`).
-/

universe u₁ u₂

namespace SGA.SGA1.ExposeV

open CategoryTheory PreGaloisCategory Functor

variable {C : Type u₁} [Category.{u₂} C] [GaloisCategory C] {S : Type*}
  (Fs : S → FiberFunctors.{u₁, u₂, u₂} C) (s₀ : S)

/-- V.5.10: a functor `ξ` from `S` to topological spaces is a profinite local system if `ξ(s₀)` is
compact, Hausdorff and totally disconnected, and `π_{F_{s₀}}` acts continuously on it. As in V.5.9, it is
enough to ask this for one index `s₀`. -/
def IsProfiniteFamilyLocalSystem (ξ : InducedCategory _ Fs ⥤ TopCat.{u₂}) : Prop :=
  CompactSpace (ξ.obj s₀) ∧ T2Space (ξ.obj s₀) ∧ TotallyDisconnectedSpace (ξ.obj s₀) ∧
    Continuous fun p : Aut (Fs s₀).obj × ξ.obj s₀ ↦
      ξ.map (InducedCategory.homMk (X := s₀) (Y := s₀) (ObjectProperty.homMk p.1.hom)) p.2

instance isClosedUnderIsomorphisms_isProfiniteFamilyLocalSystem :
    ObjectProperty.IsClosedUnderIsomorphisms (IsProfiniteFamilyLocalSystem Fs s₀) where
  of_iso {ξ ξ'} θ := by
    rintro ⟨h₁, h₂, h₃, h₄⟩
    let h : ξ.obj s₀ ≃ₜ ξ'.obj s₀ := TopCat.homeoOfIso (θ.app s₀)
    refine ⟨h.compactSpace, h.symm.isEmbedding.t2Space, h.totallyDisconnectedSpace, ?_⟩
    have key (p : Aut (Fs s₀).obj × ξ'.obj s₀) :
        ξ'.map (InducedCategory.homMk (X := s₀) (Y := s₀) (ObjectProperty.homMk p.1.hom)) p.2 =
          h (ξ.map (InducedCategory.homMk (X := s₀) (Y := s₀) (ObjectProperty.homMk p.1.hom))
            (h.symm p.2)) := by
      have := congrArg (fun k ↦ k (h.symm p.2)) (θ.hom.naturality
        (InducedCategory.homMk (X := s₀) (Y := s₀) (ObjectProperty.homMk p.1.hom)))
      simp only [ConcreteCategory.comp_apply] at this
      rw [show h (ξ.map (InducedCategory.homMk (X := s₀) (Y := s₀) (ObjectProperty.homMk p.1.hom))
        (h.symm p.2)) = _ from this]
      exact congrArg _ (h.apply_symm_apply p.2).symm
    exact (continuous_congr key).mpr
      (h.continuous.comp (h₄.comp (continuous_fst.prodMk (h.symm.continuous.comp continuous_snd))))

/-- V.5.10: the category of profinite local systems on `S`. -/
abbrev FamilyProfiniteLocalSystems : Type _ :=
  ObjectProperty.FullSubcategory (IsProfiniteFamilyLocalSystem Fs s₀)

/-- Profinite local systems on the groupoid of all fibre functors are profinite local systems on `S`,
by restriction. -/
noncomputable def familyProfiniteLocalSystemsEquivalence :
    ProfiniteLocalSystemsAt (Fs s₀).obj ≌ FamilyProfiniteLocalSystems Fs s₀ :=
  haveI : Nonempty S := ⟨s₀⟩
  (inducedFunctor Fs).asEquivalence.symm.congrLeft.congrFullSubcategory (by
    ext ξ
    exact Iff.rfl)

/-- **V.5.10**, the variant of V.5.9: for an essentially small Galois category `C` and a nonempty family
of fibre functors, the category of pro-objects of `C` is equivalent to the category of profinite local
systems on `S`. -/
noncomputable def proEquivalenceFamilyProfiniteLocalSystems [EssentiallySmall.{u₂} C] :
    Pro C ≌ FamilyProfiniteLocalSystems Fs s₀ :=
  (proEquivalenceProfiniteLocalSystemsAt (Fs s₀).obj).trans
    (familyProfiniteLocalSystemsEquivalence Fs s₀)

end SGA.SGA1.ExposeV
