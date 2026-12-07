/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA4.ExposeVIII.OpenSubsets
import SGA.Foundations.Etale.AbelianSheaves

/-!
# SGA 4, Exposé VIII, 6.6: supports

Let `F` be an abelian sheaf on the étale site of `X`.

* The support of `F` is the closed set whose complement is the largest open set on which `F` is zero:
  `support`, `subsingleton_sections_iff`.
* The support of a section `s` of `F` over `X` is the closed set whose complement is the largest open
  set on which `s` is zero: `sectionSupport`, `map_eq_zero_iff`.

"On the open set `U`" means: on every étale `X`-scheme whose image lies in `U`.
-/

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry AlgebraicGeometry.Scheme

namespace SGA.SGA4.ExposeVIII

variable {X : Scheme.{u}} (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1})

/-- If étale schemes `V w` cover the image of `W`, then a section of `F` over `W` that is zero on
every `W ×_X V w` is zero. -/
theorem eq_zero_of_cover (W : X.Etale) (V : W.left → X.Etale)
    (hV : ∀ w, (W.hom : W.left ⟶ X) w ∈ etaleRange (V w)) (t : F.obj.obj (op W))
    (ht : ∀ w, F.obj.map (etaleProdFst W (V w)).op t = 0) : t = 0 := by
  have hf : Sieve.ofArrows (fun w => etaleProd W (V w)) (fun w => etaleProdFst W (V w)) ∈
      X.smallEtaleTopology W := by
    rw [ofArrows_mem_smallEtaleTopology_iff]
    refine Set.eq_univ_of_forall fun w => Set.mem_iUnion.2 ⟨w, ?_⟩
    obtain ⟨v, hv⟩ := hV w
    obtain ⟨z, hz, -⟩ := Scheme.Pullback.exists_preimage_pullback w v hv.symm
    exact ⟨z, hz⟩
  have hs : Presieve.IsSheaf X.smallEtaleTopology (F.obj ⋙ forget AddCommGrpCat.{u + 1}) :=
    (isSheaf_iff_isSheaf_of_type _ _).1
      (GrothendieckTopology.HasSheafCompose.isSheaf (J := X.smallEtaleTopology)
        (F := forget AddCommGrpCat.{u + 1}) F.obj F.property)
  refine (hs _ hf).isSeparatedFor.ext fun Z g hg => ?_
  obtain ⟨_, a, _, ⟨w⟩, rfl⟩ := hg
  change F.obj.map (a ≫ etaleProdFst W (V w)).op t = F.obj.map (a ≫ etaleProdFst W (V w)).op 0
  rw [op_comp, F.obj.map_comp, AddCommGrpCat.comp_apply, AddCommGrpCat.comp_apply, ht w, map_zero,
    map_zero]
  exact (map_zero _).symm

/-! ### The support of a sheaf -/

/-- The sheaf `F` is zero on the open set `U`. -/
def IsZeroOn (U : X.Opens) : Prop :=
  ∀ W : X.Etale, etaleRange W ⊆ (U : Set X) → Subsingleton (F.obj.obj (op W))

/-- The largest open set on which `F` is zero. -/
def vanishingOpen : X.Opens := sSup {U | IsZeroOn F U}

/-- `F` is zero on `vanishingOpen F`. -/
theorem isZeroOn_vanishingOpen : IsZeroOn F (vanishingOpen F) := by
  intro W hW
  have hcov : ∀ w : W.left, ∃ U : X.Opens, IsZeroOn F U ∧ (W.hom : W.left ⟶ X) w ∈ U := fun w => by
    obtain ⟨U, hU, hw⟩ := TopologicalSpace.Opens.mem_sSup.1 (hW ⟨w, rfl⟩)
    exact ⟨U, hU, hw⟩
  choose U hU hw using hcov
  have hV : ∀ w, (W.hom : W.left ⟶ X) w ∈ etaleRange (opensEtale (U w)) := fun w => by
    change _ ∈ Set.range (U w).ι
    rw [Opens.range_ι]
    exact hw w
  have h0 : ∀ t : F.obj.obj (op W), t = 0 := fun t =>
    eq_zero_of_cover F W (fun w => opensEtale (U w)) hV t fun w =>
      (hU w _ ((nonempty_hom_opensEtale_iff (U w) _).1 ⟨etaleProdSnd W _⟩)).elim _ _
  exact ⟨fun a b => (h0 a).trans (h0 b).symm⟩

/-- `F` is zero on `U` if and only if `U` lies in `vanishingOpen F`. -/
theorem isZeroOn_iff (U : X.Opens) : IsZeroOn F U ↔ U ≤ vanishingOpen F :=
  ⟨fun h => le_sSup h, fun h W hW => isZeroOn_vanishingOpen F W (hW.trans h)⟩

/-- VIII.6.6: the support of an abelian sheaf: the complement of the largest open set on which it is
zero. -/
def support : Set X := (vanishingOpen F : Set X)ᶜ

/-- The support is closed. -/
theorem isClosed_support : IsClosed (support F) := (vanishingOpen F).isOpen.isClosed_compl

/-- VIII.6.6: `F` has only the zero section over `W` and over every étale `W`-scheme, if and only if
the image of `W` does not meet the support of `F`. -/
theorem subsingleton_sections_iff (W : X.Etale) :
    (∀ (W' : X.Etale), Nonempty (W' ⟶ W) → Subsingleton (F.obj.obj (op W'))) ↔
      Disjoint (etaleRange W) (support F) := by
  rw [support, Set.disjoint_compl_right_iff_subset]
  constructor
  · intro h
    let U : X.Opens := ⟨etaleRange W, (W.hom : W.left ⟶ X).isOpenMap.isOpen_range⟩
    refine (isZeroOn_iff F U).1 fun W' hW' => ?_
    have h0 : ∀ t : F.obj.obj (op W'), t = 0 := fun t =>
      eq_zero_of_cover F W' (fun _ => W) (fun w => hW' ⟨w, rfl⟩) t fun _ =>
        (h _ ⟨etaleProdSnd W' W⟩).elim _ _
    exact ⟨fun a b => (h0 a).trans (h0 b).symm⟩
  · rintro h W' ⟨a⟩
    exact isZeroOn_vanishingOpen F W' ((etaleRange_subset a).trans h)

/-! ### The support of a section -/

variable {F} (s : F.obj.obj (op (Scheme.Etale.mk (𝟙 X))))

/-- The map from an étale `X`-scheme to `X`. -/
noncomputable def toBase (W : X.Etale) : W ⟶ Scheme.Etale.mk (𝟙 X) :=
  MorphismProperty.Over.homMk (W.hom : W.left ⟶ X) (Category.comp_id _)

theorem toBase_comp {W W' : X.Etale} (a : W' ⟶ W) : a ≫ toBase W = toBase W' := by
  refine MorphismProperty.Over.Hom.ext ?_
  exact MorphismProperty.Over.w a

/-- The section `s` is zero on the open set `U`. -/
def IsSectionZeroOn (U : X.Opens) : Prop :=
  ∀ W : X.Etale, etaleRange W ⊆ (U : Set X) → F.obj.map (toBase W).op s = 0

/-- The largest open set on which `s` is zero. -/
def sectionVanishingOpen : X.Opens := sSup {U | IsSectionZeroOn s U}

/-- `s` is zero on `sectionVanishingOpen s`. -/
theorem isSectionZeroOn_sectionVanishingOpen : IsSectionZeroOn s (sectionVanishingOpen s) := by
  intro W hW
  have hcov : ∀ w : W.left, ∃ U : X.Opens, IsSectionZeroOn s U ∧ (W.hom : W.left ⟶ X) w ∈ U :=
    fun w => by
      obtain ⟨U, hU, hw⟩ := TopologicalSpace.Opens.mem_sSup.1 (hW ⟨w, rfl⟩)
      exact ⟨U, hU, hw⟩
  choose U hU hw using hcov
  have hV : ∀ w, (W.hom : W.left ⟶ X) w ∈ etaleRange (opensEtale (U w)) := fun w => by
    change _ ∈ Set.range (U w).ι
    rw [Opens.range_ι]
    exact hw w
  refine eq_zero_of_cover F W (fun w => opensEtale (U w)) hV _ fun w => ?_
  rw [← AddCommGrpCat.comp_apply, ← F.obj.map_comp, ← op_comp, toBase_comp]
  exact hU w _ ((nonempty_hom_opensEtale_iff (U w) _).1 ⟨etaleProdSnd W _⟩)

/-- VIII.6.6: the support of a section: the complement of the largest open set on which it is zero. -/
def sectionSupport : Set X := (sectionVanishingOpen s : Set X)ᶜ

/-- The support of a section is closed. -/
theorem isClosed_sectionSupport : IsClosed (sectionSupport s) :=
  (sectionVanishingOpen s).isOpen.isClosed_compl

/-- VIII.6.6: the section `s` is zero over `W` if and only if the image of `W` does not meet the
support of `s`. -/
theorem map_eq_zero_iff (W : X.Etale) :
    F.obj.map (toBase W).op s = 0 ↔ Disjoint (etaleRange W) (sectionSupport s) := by
  rw [sectionSupport, Set.disjoint_compl_right_iff_subset]
  constructor
  · intro h
    let U : X.Opens := ⟨etaleRange W, (W.hom : W.left ⟶ X).isOpenMap.isOpen_range⟩
    refine (show U ≤ sectionVanishingOpen s from le_sSup fun W' hW' => ?_)
    refine eq_zero_of_cover F W' (fun _ => W) (fun w => hW' ⟨w, rfl⟩) _ fun _ => ?_
    rw [← AddCommGrpCat.comp_apply, ← F.obj.map_comp, ← op_comp, toBase_comp,
      ← toBase_comp (etaleProdSnd W' W), op_comp, F.obj.map_comp, AddCommGrpCat.comp_apply, h,
      map_zero]
  · intro h
    exact isSectionZeroOn_sectionVanishingOpen s W h

end SGA.SGA4.ExposeVIII
