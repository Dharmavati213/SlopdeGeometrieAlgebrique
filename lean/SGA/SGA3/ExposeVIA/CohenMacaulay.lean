/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeVIB.Fibres
import StacksFrontier.AlgebraicGeometry.Groupoids.More.CohenMacaulayLocus
import StacksFrontier.AlgebraicGeometry.Morphisms.CohenMacaulay.Locus

/-!
# SGA 3, Exposé VI_A, 1.1.1: group schemes are Cohen–Macaulay

* `isCohenMacaulayAt_hom`: a flat group scheme locally of finite presentation over any base `S` is
  Cohen–Macaulay over `S`.
* `isCohenMacaulayLocalRing_stalk`: 1.1.1 over a field, the local rings of a group scheme locally of finite
  type are Cohen–Macaulay. (SGA works over an artinian local ring `A`, and adds that there are parameters
  `a₁, …, aₙ` such that `𝒪_{G,x}/(a₁, …, aₙ)` is finite and free over `A`.)
-/

set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.GroupScheme MonoidalCategory
open CartesianMonoidalCategory MonObj Topology

namespace SGA.SGA3.ExposeVIA

/-- A morphism locally of finite presentation is Cohen–Macaulay at a point. -/
def CohenMacaulayAt {X Y : Scheme.{u}} (f : X ⟶ Y) (x : X) : Prop :=
  ∃ hf : ∀ y : Y, IsLocallyNoetherian (f.fiber y), Scheme.Hom.IsCohenMacaulayAt f hf x

/-- Being Cohen–Macaulay at a point is compatible with flat base changes locally of finite
presentation. -/
lemma cohenMacaulayAt_iff_of_isPullback {X Y X' Y' : Scheme.{u}} {p : X' ⟶ X} {f' : X' ⟶ Y'}
    {f : X ⟶ Y} {q : Y' ⟶ Y} (h : IsPullback p f' f q) [LocallyOfFinitePresentation f] [Flat q]
    [LocallyOfFinitePresentation q] (x' : X') : CohenMacaulayAt f' x' ↔ CohenMacaulayAt f (p x') := by
  have hf' : LocallyOfFinitePresentation f' := MorphismProperty.of_isPullback h ‹_›
  have hfN := isLocallyNoetherian_fiber_of_locallyOfFinitePresentation f
  have hfN' := isLocallyNoetherian_fiber_of_locallyOfFinitePresentation f'
  have hsN := isLocallyNoetherian_fiber_pullback f q hfN
  have hfst : pullback.fst f q (h.isoPullback.hom x') = p x' := by
    rw [← Scheme.Hom.comp_apply, h.isoPullback_hom_fst]
  -- the canonical isomorphism with the fibre product
  have hiso : CohenMacaulayAt f' x' ↔ CohenMacaulayAt (pullback.snd f q) (h.isoPullback.hom x') := by
    have e : h.isoPullback.hom ≫ pullback.snd f q = f' := h.isoPullback_hom_snd
    have hN : ∀ y, IsLocallyNoetherian ((h.isoPullback.hom ≫ pullback.snd f q).fiber y) := by
      rw [e]
      exact hfN'
    have hc : CohenMacaulayAt f' x' ↔ CohenMacaulayAt (h.isoPullback.hom ≫ pullback.snd f q) x' := by
      rw [e]
    rw [hc]
    constructor
    · rintro ⟨_, h1⟩
      exact ⟨hsN, isCohenMacaulayAt_right_of_comp_of_flatAt h.isoPullback.hom (pullback.snd f q) hsN
        hN x' h1 ((Flat.iff_flat_stalkMap _).mp inferInstance x')⟩
    · rintro ⟨_, h1⟩
      exact ⟨hN, isCohenMacaulayAt_comp h.isoPullback.hom (pullback.snd f q)
        (isLocallyNoetherian_fiber_of_locallyOfFinitePresentation _) hsN hN x'
        (Scheme.Hom.isCohenMacaulayAt_of_isOpenImmersion h.isoPullback.hom
          (isLocallyNoetherian_fiber_of_locallyOfFinitePresentation _) x') h1⟩
  rw [hiso]
  constructor
  · rintro ⟨_, h1⟩
    refine ⟨hfN, ?_⟩
    rw [← hfst]
    exact isCohenMacaulayAt_of_pullback_of_flat_base f q hfN _
      ((Flat.iff_flat_stalkMap q).mp inferInstance _) h1
  · rintro ⟨_, h1⟩
    refine ⟨hsN, isCohenMacaulayAt_pullback f q hfN _ ?_⟩
    rw [← hfst] at h1
    exact h1

/-- VI_A 1.1.1, over any base `S`: a flat group scheme locally of finite presentation over `S` is
Cohen–Macaulay over `S`. -/
theorem isCohenMacaulayAt_hom {S : Scheme.{u}} (G : Over S) [GrpObj G] [Flat G.hom]
    [LocallyOfFinitePresentation G.hom] (x : G.left) : CohenMacaulayAt G.hom x := by
  have := ExposeVIB.isMonHom_toUnit' G
  have e : (toUnit G).left = G.hom := ExposeVIB.toUnit_left_eq G
  let s := G.hom x
  have hne : Nonempty (G.hom.fiber s) := by
    obtain ⟨y, -⟩ := ExposeVIB.exists_fibreFst_eq G x
    exact ⟨y⟩
  obtain ⟨z, hz⟩ := (dense_cohenMacaulayAt_fiber G.hom s).nonempty
  have hzs : G.hom (G.hom.fiberι s z) = s := (G.hom.range_fiberι s).subset ⟨z, rfl⟩
  have hz' : CohenMacaulayAt G.hom (G.hom.fiberι s z) :=
    ⟨isLocallyNoetherian_fiber_of_locallyOfFinitePresentation G.hom, hz⟩
  have hl : LocallyOfFinitePresentation (toUnit G).left := e ▸ ‹_›
  have key := mem_locus_of_hom_eq (toUnit G) ExposeVIB.flatLfp (fun f ↦ {x | CohenMacaulayAt f x})
    (fun h hq x' ↦ by
      have := hq.1
      have := hq.2
      exact cohenMacaulayAt_iff_of_isPullback h x') ⟨‹_›, ‹_›⟩ hzs (by
        change CohenMacaulayAt (toUnit G).left _
        rw [e]
        exact hz')
  change CohenMacaulayAt (toUnit G).left x at key
  rwa [e] at key

/-- Over a field, the fibre is everything. -/
lemma isIso_fiberι {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) (s : Spec (.of k)) :
    IsIso (f.fiberι s) := by
  have hsub : Subsingleton (Spec (.of k)) := inferInstanceAs (Subsingleton (PrimeSpectrum k))
  have hcl : IsClosed ({s} : Set (Spec (.of k))) := by
    rw [show ({s} : Set (Spec (.of k))) = Set.univ from
      Set.eq_univ_of_forall fun t ↦ Subsingleton.elim t s]
    exact isClosed_univ
  rw [isClosed_singleton_iff_isClosedImmersion] at hcl
  have hs : Surjective ((Spec (.of k)).fromSpecResidueField s) :=
    ⟨fun t ↦ ⟨(⊥ : PrimeSpectrum ((Spec (.of k)).residueField s)), Subsingleton.elim _ _⟩⟩
  have hiso : IsIso ((Spec (.of k)).fromSpecResidueField s) :=
    isIso_of_isClosedImmersion_of_surjective _
  exact inferInstanceAs (IsIso (pullback.fst f ((Spec (.of k)).fromSpecResidueField s)))

/-- VI_A 1.1.1, over a field (SGA: over an artinian local ring): the local rings of a group scheme locally
of finite type are Cohen–Macaulay. -/
theorem isCohenMacaulayLocalRing_stalk {k : Type u} [Field k] (G : Over (Spec (.of k))) [GrpObj G]
    [LocallyOfFiniteType G.hom] (x : G.left) :
    have : IsLocallyNoetherian G.left := LocallyOfFiniteType.isLocallyNoetherian G.hom
    IsCohenMacaulayLocalRing (G.left.presheaf.stalk x) := by
  intro hN
  have hl : LocallyOfFinitePresentation G.hom := inferInstance
  obtain ⟨hf, h⟩ := isCohenMacaulayAt_hom G x
  have hiso := isIso_fiberι G.hom (G.hom x)
  have hNf := hf (G.hom x)
  have h1 : IsCohenMacaulayLocalRing ((G.hom.fiber (G.hom x)).presheaf.stalk (G.hom.asFiber x)) := h.2
  have h2 : G.hom.fiberι (G.hom x) (G.hom.asFiber x) = x := G.hom.fiberι_asFiber x
  let e := (asIso ((G.hom.fiberι (G.hom x)).stalkMap (G.hom.asFiber x))).commRingCatIsoToRingEquiv
  have h3 := (isCohenMacaulayLocalRing_iff_of_ringEquiv e).mpr h1
  have key : ∀ (y z : G.left) (_ : y = z), IsCohenMacaulayLocalRing (G.left.presheaf.stalk y) →
      IsCohenMacaulayLocalRing (G.left.presheaf.stalk z) := by
    rintro y _ rfl h
    exact h
  exact key _ _ h2 h3

end SGA.SGA3.ExposeVIA
