/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.CategoryTheory.Sites.Canonical
import Mathlib.CategoryTheory.Sites.LocallyBijective
import Mathlib.CategoryTheory.Sites.Sieves.Presheaf
import Mathlib.CategoryTheory.Limits.Types.Pullbacks

/-!
# Left exact localizations of presheaves come from topologies

Let `C` be a small category. Let `D` be a full subcategory of the presheaves of sets on `C`, whose
inclusion `G` has a left adjoint `L` that keeps finite limits. Then there is exactly one topology on
`C` whose sheaves are the objects of `D`. A sieve on `X` covers `X` if and only if `L` sends its
inclusion in the presheaf of `X` to an isomorphism. (SGA 4 II 5.5.)

## Main results

* `LeftExactLocalization.topology`: the topology.
* `LeftExactLocalization.isSheaf_iff_essImage`: its sheaves are the objects of `D`.
* `LeftExactLocalization.mem_topology_iff`: its covering sieves.
-/

universe w v u

open CategoryTheory Limits Opposite

namespace CategoryTheory.LeftExactLocalization

variable {C : Type w} [SmallCategory C] {D : Type u} [Category.{v} D]
  {L : (Cᵒᵖ ⥤ Type w) ⥤ D} {G : D ⥤ Cᵒᵖ ⥤ Type w} (adj : L ⊣ G)

include adj in
/-- If `L` inverts the inclusion of a sieve, then the objects of `D` satisfy the sheaf condition for
this sieve. -/
theorem isSheafFor_of_isIso {X : C} (S : Sieve X) [IsIso (L.map S.functorInclusion)]
    {F : Cᵒᵖ ⥤ Type w} (hF : G.essImage F) : Presieve.IsSheafFor F S.arrows := by
  obtain ⟨d, ⟨e⟩⟩ := hF
  refine Presieve.isSheafFor_iso e ?_
  rw [Presieve.isSheafFor_iff_yonedaSheafCondition]
  intro f
  refine ⟨(adj.homEquiv _ _) (inv (L.map S.functorInclusion) ≫ (adj.homEquiv _ _).symm f), ?_, ?_⟩
  · dsimp only
    rw [← adj.homEquiv_naturality_left, IsIso.hom_inv_id_assoc, Equiv.apply_symm_apply]
  · intro g hg
    rw [← Equiv.symm_apply_eq, IsIso.eq_inv_comp, ← adj.homEquiv_naturality_left_symm, hg]

/-- The map from the pullback of a sieve to the sieve. -/
def sievePullbackMap {X Y : C} (S : Sieve X) (f : Y ⟶ X) : (S.pullback f).functor ⟶ S.functor where
  app _ := ↾fun g => ⟨g.1 ≫ f, g.2⟩
  naturality _ _ _ := by
    ext g
    exact Subtype.ext (Category.assoc _ _ _)

/-- The square that defines the pullback of a sieve. -/
theorem isPullback_sieve_pullback {X Y : C} (S : Sieve X) (f : Y ⟶ X) :
    IsPullback (sievePullbackMap S f) (S.pullback f).functorInclusion S.functorInclusion
      (yoneda.map f) := by
  refine ⟨⟨rfl⟩, ⟨evaluationJointlyReflectsLimits _ fun U =>
    (isLimitMapConePullbackConeEquiv _ _).symm ?_⟩⟩
  have h : IsPullback ((sievePullbackMap S f).app U) ((S.pullback f).functorInclusion.app U)
      (S.functorInclusion.app U) ((yoneda.map f).app U) := by
    refine (Types.isPullback_iff _ _ _ _).2 ⟨rfl, ?_, ?_⟩
    · intro g g' h
      exact Subtype.ext h.2
    intro g g' h
    refine ⟨⟨g', ?_⟩, ?_, rfl⟩
    · have h' : g.1 = g' ≫ f := h
      change S (g' ≫ f)
      rw [← h']
      exact g.2
    · exact Subtype.ext h.symm
  exact h.isLimit

/-- The topology defined by a left exact localization of presheaves: the finest one for which the
objects of `D` are sheaves. -/
def topology (_ : L ⊣ G) : GrothendieckTopology C :=
  Sheaf.finestTopology {F | G.essImage F}

theorem isSheaf_of_essImage {F : Cᵒᵖ ⥤ Type w} (hF : G.essImage F) :
    Presieve.IsSheaf (topology adj) F :=
  Sheaf.sheaf_for_finestTopology _ hF

variable [PreservesFiniteLimits L]

/-- A sieve whose inclusion is inverted by `L` is a covering sieve. -/
theorem mem_topology_of_isIso {X : C} (S : Sieve X) [IsIso (L.map S.functorInclusion)] :
    S ∈ topology adj X := by
  refine Sheaf.mem_finestTopology_of_forall_isSheafFor fun F hF Y f => ?_
  have : IsIso (L.map (S.pullback f).functorInclusion) :=
    ((isPullback_sieve_pullback S f).map L).isIso_snd_of_isIso
  exact isSheafFor_of_isIso adj _ hF

variable [G.Full] [G.Faithful]

/-- The unit of the localization is locally injective. -/
instance isLocallyInjective_unit (F : Cᵒᵖ ⥤ Type w) :
    Presheaf.IsLocallyInjective (topology adj) (adj.unit.app F) where
  equalizerSieve_mem {X} x y hxy := by
    let S : Sieve X.unop := Presheaf.equalizerSieve x y
    have hx : S.functorInclusion ≫ yonedaEquiv.symm x =
        S.functorInclusion ≫ yonedaEquiv.symm y := by
      ext U g
      exact g.2
    -- the sieve is the kernel of the pair of sections
    have hl : IsLimit (Fork.ofι S.functorInclusion hx) := Fork.IsLimit.mk _
      (fun s => { app := fun U => ↾fun z => ⟨s.ι.app U z,
                    congrArg (fun t : s.pt ⟶ F => t.app U z) s.condition⟩
                  naturality := fun U V f => by
                    ext z
                    exact Subtype.ext (congrArg (fun t => t z) (s.ι.naturality f)) })
      (fun s => rfl) (fun s m hm => by
        ext U z
        exact Subtype.ext (congrArg (fun t => t.app U z) hm))
    have e : L.map (yonedaEquiv.symm x) = L.map (yonedaEquiv.symm y) := by
      refine (adj.homEquiv _ _).injective ?_
      have hu : yonedaEquiv.symm x ≫ adj.unit.app F = yonedaEquiv.symm y ≫ adj.unit.app F := by
        rw [yonedaEquiv_symm_naturality_right, yonedaEquiv_symm_naturality_right]
        exact congrArg _ hxy
      rw [adj.homEquiv_unit, adj.homEquiv_unit, adj.unit_naturality, adj.unit_naturality]
      exact hu
    have hl' := isLimitForkMapOfIsLimit L hx hl
    have : IsIso (L.map S.functorInclusion) := isIso_limit_cone_parallelPair_of_eq e hl'
    exact mem_topology_of_isIso adj S

/-- The unit of the localization is locally surjective. -/
instance isLocallySurjective_unit (F : Cᵒᵖ ⥤ Type w) :
    Presheaf.IsLocallySurjective (topology adj) (adj.unit.app F) where
  imageSieve_mem {X} t := by
    let S : Sieve X := Presheaf.imageSieve (adj.unit.app F) t
    let τ : yoneda.obj X ⟶ G.obj (L.obj F) := yonedaEquiv.symm t
    let P := pullback τ (adj.unit.app F)
    have hu : IsIso (L.map (adj.unit.app F)) := inferInstance
    have hP : IsIso (L.map (pullback.fst τ (adj.unit.app F))) :=
      ((IsPullback.of_hasPullback τ (adj.unit.app F)).map L).isIso_fst_of_isIso
    let p : P ⟶ S.functor :=
      { app := fun U => ↾fun z => ⟨(pullback.fst τ (adj.unit.app F)).app U z,
          (pullback.snd τ (adj.unit.app F)).app U z,
          (congrArg (fun t => t.app U z) (pullback.condition (f := τ) (g := adj.unit.app F))).symm⟩
        naturality := fun U V f => by
          ext z
          exact Subtype.ext (congrArg (fun t => t z)
            ((pullback.fst τ (adj.unit.app F)).naturality f)) }
    have hp : p ≫ S.functorInclusion = pullback.fst τ (adj.unit.app F) := rfl
    have : IsIso (L.map p ≫ L.map S.functorInclusion) := by
      rw [← L.map_comp, hp]
      exact hP
    have : Mono (L.map S.functorInclusion) := inferInstance
    have : IsSplitEpi (L.map S.functorInclusion) := ⟨⟨⟨inv (L.map p ≫ L.map S.functorInclusion) ≫
      L.map p, by rw [Category.assoc, IsIso.inv_hom_id]⟩⟩⟩
    have : IsIso (L.map S.functorInclusion) := isIso_of_mono_of_isSplitEpi _
    exact mem_topology_of_isIso adj S

/-- The sheaves of the topology defined by a left exact localization are the objects of the
localization. -/
theorem isSheaf_iff_essImage (F : Cᵒᵖ ⥤ Type w) :
    Presheaf.IsSheaf (topology adj) F ↔ G.essImage F := by
  rw [isSheaf_iff_isSheaf_of_type]
  refine ⟨fun hF => ?_, isSheaf_of_essImage adj⟩
  let F' : Sheaf (topology adj) (Type w) := ⟨F, (isSheaf_iff_isSheaf_of_type _ _).2 hF⟩
  let G' : Sheaf (topology adj) (Type w) := ⟨G.obj (L.obj F),
    (isSheaf_iff_isSheaf_of_type _ _).2 (isSheaf_of_essImage adj (G.obj_mem_essImage _))⟩
  let f : F' ⟶ G' := ⟨adj.unit.app F⟩
  have : IsIso f := (Sheaf.isLocallyBijective_iff_isIso f).1
    ⟨isLocallyInjective_unit adj F, isLocallySurjective_unit adj F⟩
  have : IsIso (adj.unit.app F) := inferInstanceAs (IsIso ((sheafToPresheaf _ _).map f))
  exact ⟨L.obj F, ⟨(asIso (adj.unit.app F)).symm⟩⟩

omit [G.Full] [G.Faithful] in
/-- The covering sieves of the topology defined by a left exact localization are the sieves whose
inclusion is inverted by `L`. -/
theorem mem_topology_iff {X : C} (S : Sieve X) :
    S ∈ topology adj X ↔ IsIso (L.map S.functorInclusion) := by
  refine ⟨fun hS => ?_, fun _ => mem_topology_of_isIso adj S⟩
  rw [isIso_iff_coyoneda_map_bijective]
  intro d
  have h := (isSheaf_of_essImage adj (G.obj_mem_essImage d)) S hS
  rw [Presieve.isSheafFor_iff_yonedaSheafCondition] at h
  constructor
  · intro a b hab
    have hab' : L.map S.functorInclusion ≫ a = L.map S.functorInclusion ≫ b := hab
    refine (adj.homEquiv _ _).injective
      ((h (S.functorInclusion ≫ adj.homEquiv _ _ a)).unique rfl ?_)
    rw [← adj.homEquiv_naturality_left, ← adj.homEquiv_naturality_left, hab']
  · intro a
    obtain ⟨g, hg, -⟩ := h (adj.homEquiv _ _ a)
    refine ⟨(adj.homEquiv _ _).symm g, ?_⟩
    change L.map S.functorInclusion ≫ (adj.homEquiv _ _).symm g = a
    rw [← adj.homEquiv_naturality_left_symm, hg, Equiv.symm_apply_apply]

end CategoryTheory.LeftExactLocalization
