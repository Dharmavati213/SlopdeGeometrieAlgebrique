/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Etale.CohomologicalDimension
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.MethodeDeLa.FiniteEtaleTrace
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FiniteLocallyConstant.SplitSections
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ClosedPointDirectSumCohomology
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.CohomologicalDimension.FieldExtensionTorsionBound
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.LocalAcyclicity.SpecializationMap

/-!
# The trace of a finite étale surjective morphism is onto

Let `g : Y ⟶ S` be finite, étale and surjective, and `G` an abelian sheaf on the small étale site of `S`. Stacks defines
the trace `g_* g⁻¹ G ⟶ G` (`Stacks.EtaleCohomology.finiteEtaleTrace`) and proves that the unit followed by the trace is
multiplication by the degree. Here we prove that the trace is an epimorphism. Over an object `U` over which `g` is split,
`U ×_S Y` is the disjoint union of the sheets; a section `t` of `G` over `U` is the trace of the section that is `t` on
one sheet and `0` on the others.

Consequence: cohomology in the top degree goes up along `g`, so `cd_ℓ S ≤ cd_ℓ Y` when `cd_ℓ S` is finite. For a finite
separable extension of fields `K'/K` this gives `cd_ℓ K' = cd_ℓ K` (Serre's theorem on open subgroups, in the case
where `cd_ℓ K` is finite).

* `AlgebraicGeometry.exists_splitTrace_eq`: over a split object with at least one sheet, the trace is onto.
* `AlgebraicGeometry.epi_finiteEtaleTrace`: the trace of a finite étale surjective morphism is an epimorphism.
* `AlgebraicGeometry.nontrivial_sheafH_etaleRestriction`: if `d` bounds the cohomology of the sheaves on `S` killed by
  `N`, `G` is killed by `N` and `H^d(S, G) ≠ 0`, then `H^d(Y, g⁻¹ G) ≠ 0`.
* `AlgebraicGeometry.etaleCohomologicalDimensionAt_le_of_surjective`: `cd_ℓ S ≤ cd_ℓ Y` when `cd_ℓ S` is finite.
* `AlgebraicGeometry.etaleCohomologicalDimensionAt_spec_eq_of_isSeparable`: `cd_ℓ K' = cd_ℓ K` for a finite separable
  extension `K'/K`, when `cd_ℓ K` is finite.
* `AlgebraicGeometry.nontrivial_sheafH_zero_constantSheaf`: a nonzero constant sheaf on a nonempty scheme has `H⁰ ≠ 0`.

The inverse image is Stacks' `etaleRestriction g`, whose sections over `V` are those of `G` over `V ×_S Y`; it is
isomorphic to Mathlib's inverse image (`Adjunction.leftAdjointUniq`).
-/

universe u

open CategoryTheory Limits Opposite

namespace AlgebraicGeometry

open Stacks.EtaleCohomology

variable {S Y : Scheme.{u}} (g : Y ⟶ S) [Etale g]

/-- **Over a split object, the trace is onto.** Let `U` be an object of the small étale site of `S` over which `g` has
sheet data with at least one sheet `i₀`. Every section `t` of `G` over `U` is the trace of a section over `U ×_S Y`:
the section that is `t` on the sheet `i₀` and `0` on the other sheets. -/
theorem exists_splitTrace_eq (G : Sheaf S.smallEtaleTopology AddCommGrpCat.{u + 1}) (U : S.Etale)
    (h : Stacks.Etale.IsSplitOver g U.hom) (i₀ : h.I) (t : ToType (G.obj.obj (op U))) :
    ∃ s, splitTrace g G U h rfl s = t := by
  classical
  let σ : h.I → (U ⟶ baseChangeCompose g U) := sheetSection g U h rfl
  let x : h.I → ToType (G.obj.obj (op U)) := fun i ↦ if i = i₀ then t else 0
  -- the sheet sections cover `U ×_S Y`
  have hab : IsPullback (pullback.snd U.hom g) (pullback.fst U.hom g) g U.hom :=
    (IsPullback.of_hasPullback U.hom g).flip
  have hσ : ∀ i, (σ i).left = h.sectionOfIsPullback hab i := fun i ↦ by
    refine hab.hom_ext ?_ ?_
    · rw [Stacks.Etale.IsSplitOver.sectionOfIsPullback_comp_fst]
      exact sheetSection_left_snd g U h rfl i
    · rw [Stacks.Etale.IsSplitOver.sectionOfIsPullback_comp_snd]
      exact sheetSection_left_fst g U h rfl i
  have hcov : Sieve.ofArrows _ σ ∈ S.smallEtaleTopology (baseChangeCompose g U) := by
    rw [Scheme.ofArrows_mem_smallEtaleTopology_iff]
    refine Set.eq_univ_of_forall fun w ↦ ?_
    obtain ⟨i, hi⟩ := h.exists_mem_range_sectionOfIsPullback hab w
    exact Set.mem_iUnion.2 ⟨i, by rw [hσ i]; exact hi⟩
  -- the family `x` is compatible: two distinct sheets only meet over the empty scheme
  have hx : Presieve.Arrows.Compatible (G.obj ⋙ forget AddCommGrpCat.{u + 1}) σ x := by
    intro i j Z gi gj hij
    have hg : gi = gj := by
      have e := congrArg (· ≫ baseChangeComposeπ g U) hij
      simpa only [Category.assoc, σ, sheetSection_π, Category.comp_id] using e
    subst hg
    by_cases hij' : i = j
    · subst hij'
      rfl
    · have hZ : IsEmpty Z.left := by
        refine h.isEmpty_of_sheet_eq gi.left hij' ?_
        have key : ∀ k, (gi ≫ sheetSection g U h rfl k).left ≫ pullback.snd U.hom g =
            gi.left ≫ h.sheet k := fun k ↦
          (Category.assoc gi.left (sheetSection g U h rfl k).left (pullback.snd U.hom g)).trans
            (congrArg (gi.left ≫ ·) (sheetSection_left_snd g U h rfl k))
        exact (key i).symm.trans ((congrArg (fun f ↦ f.left ≫ pullback.snd U.hom g) hij).trans (key j))
      exact smallEtale_section_eq_of_isEmpty G hZ _ _
  have hG : Presieve.IsSheaf S.smallEtaleTopology (G.obj ⋙ forget AddCommGrpCat.{u + 1}) :=
    (isSheaf_iff_isSheaf_of_type _ _).mp
      ((sheafCompose S.smallEtaleTopology (forget AddCommGrpCat.{u + 1})).obj G).property
  have hsf : (Presieve.ofArrows _ σ).IsSheafFor (G.obj ⋙ forget AddCommGrpCat.{u + 1}) :=
    (Presieve.isSheafFor_iff_generate _).2 (hG _ hcov)
  obtain ⟨s, hs, -⟩ := (Presieve.isSheafFor_arrows_iff _ σ).1 hsf x hx
  refine ⟨s, ?_⟩
  have : Finite h.I := h.finite_I
  let : Fintype h.I := Fintype.ofFinite _
  rw [splitTrace_apply]
  calc ∑ i, G.obj.map (sheetSection g U h rfl i).op s = ∑ i, x i :=
        Finset.sum_congr rfl fun i _ ↦ hs i
    _ = t := by simp [x]

/-- **The trace of a finite étale surjective morphism is onto.** For `g : Y ⟶ S` finite, étale and surjective, the trace
`g_* g⁻¹ G ⟶ G` of Stacks (`Stacks.EtaleCohomology.finiteEtaleTrace`) is an epimorphism of sheaves. -/
theorem epi_finiteEtaleTrace [IsFinite g] [Surjective g]
    (G : Sheaf S.smallEtaleTopology AddCommGrpCat.{u + 1}) : Epi (finiteEtaleTrace g G) := by
  have : Sheaf.IsLocallySurjective (finiteEtaleTrace g G) := by
    refine ⟨fun {U} t ↦ ?_⟩
    refine S.smallEtaleTopology.superset_covering ?_
      (Functor.IsCoverDense.is_cover (G := ObjectProperty.ι (IsSplitObject g)) U)
    rintro V f ⟨hf⟩
    obtain ⟨⟨W, ⟨hW⟩⟩, lift, map, fac⟩ := hf
    rw [← fac]
    refine (Presheaf.imageSieve _ t).downward_closed ?_ lift
    by_cases hne : Nonempty W.left
    · obtain ⟨w⟩ := hne
      obtain ⟨z, -⟩ := (inferInstance : Surjective (pullback.fst W.hom g)).surj w
      obtain ⟨i₀, -⟩ := hW.exists_mem_range_sectionOfIsPullback
        (IsPullback.of_hasPullback W.hom g).flip z
      obtain ⟨s, hs⟩ := exists_splitTrace_eq g G W hW i₀ (G.obj.map map.op t)
      exact ⟨s, (finiteEtaleTrace_app g G W hW).symm ▸ hs⟩
    · exact ⟨0, smallEtale_section_eq_of_isEmpty G (not_nonempty_iff.mp hne) _ _⟩
  exact Sheaf.epi_of_isLocallySurjective _

/-- **Cohomology in the top degree goes up along a finite étale surjective morphism.** Let `g : Y ⟶ S` be finite, étale
and surjective, and `d` a bound for the cohomology of the sheaves on `S` killed by `N`. Let `G` be a sheaf on `S`
killed by `N` with `H^d(S, G) ≠ 0`. Then `H^d(Y, g⁻¹ G) ≠ 0`.

Proof: the trace `g_* g⁻¹ G ⟶ G` is onto, its kernel is killed by `N`, so its `H^{d+1}` is `0` and
`H^d(S, g_* g⁻¹ G) ⟶ H^d(S, G)` is onto. Finally `H^d(S, g_* g⁻¹ G) = H^d(Y, g⁻¹ G)`, because `g_*` is exact. -/
theorem nontrivial_sheafH_etaleRestriction [IsFinite g] [Surjective g] {N d : ℕ}
    (hS : Scheme.IsTorsionVanishingBound S N d) (G : Sheaf S.smallEtaleTopology AddCommGrpCat.{u + 1})
    (hG : ∀ (T : S.Etale) (x : G.obj.obj (op T)), N • x = 0) (hne : Nontrivial (Sheaf.H.{u + 1} G d)) :
    Nontrivial (Sheaf.H.{u + 1} ((etaleRestriction.{u, 0} g).obj G) d) := by
  let T := finiteEtaleTrace g G
  have : Epi T := epi_finiteEtaleTrace g G
  let Sc := ShortComplex.kernelSequence T
  have hSc : Sc.ShortExact :=
    { exact := ShortComplex.kernelSequence_exact T
      mono_f := inferInstanceAs (Mono (kernel.ι T))
      epi_g := inferInstanceAs (Epi T) }
  -- the kernel of the trace is killed by `N`
  have hK : ∀ (V : S.Etale) (x : (kernel T).obj.obj (op V)), N • x = 0 := by
    intro V x
    have hmono : Mono ((kernel.ι T).hom.app (op V)) := by
      have : Mono (kernel.ι T).hom := (Sheaf.Hom.mono_iff_presheaf_mono _ _ _).1 inferInstance
      exact (NatTrans.mono_iff_mono_app _).1 this (op V)
    apply (AddCommGrpCat.mono_iff_injective _).1 hmono
    rw [map_nsmul, map_zero]
    exact hG _ _
  obtain ⟨y, hy⟩ := exists_ne (0 : Sheaf.H.{u + 1} G d)
  have hK' : Subsingleton (Sheaf.H.{u + 1} (kernel T) (d + 1)) :=
    hS (kernel T) hK (d + 1) (by exact_mod_cast Nat.lt_succ_self d)
  obtain ⟨x, hx⟩ := Abelian.Ext.covariant_sequence_exact₃ _ hSc y rfl
    (Subsingleton.elim (α := Sheaf.H.{u + 1} (kernel T) (d + 1)) _ _)
  have hP : Nontrivial (Sheaf.H.{u + 1} ((smallEtalePushforwardAb g).obj ((etaleRestriction.{u, 0} g).obj G)) d) := by
    refine ⟨x, 0, fun h0 ↦ hy ?_⟩
    rw [← hx, show x = 0 from h0]
    exact Abelian.Ext.zero_comp _ _ _ _ _
  exact (sheafHSmallEtalePushforwardAddEquiv g _ d).toEquiv.nontrivial_congr.2 hP

/-- **`cd_ℓ` goes up along a finite étale surjective morphism.** For `g : Y ⟶ S` finite, étale and surjective, if
`cd_ℓ S = n` is finite then `cd_ℓ S ≤ cd_ℓ Y`. (If `cd_ℓ S` is infinite this can fail: `cd_2 ℝ = ∞`, `cd_2 ℂ = 0`.) -/
theorem etaleCohomologicalDimensionAt_le_of_surjective [IsFinite g] [Surjective g] {ℓ n : ℕ}
    (hS : Scheme.etaleCohomologicalDimensionAt ℓ S = n) :
    Scheme.etaleCohomologicalDimensionAt ℓ S ≤ Scheme.etaleCohomologicalDimensionAt ℓ Y := by
  rw [hS]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact bot_le
  by_contra hlt
  push Not at hlt
  have hY : Scheme.etaleCohomologicalDimensionAt ℓ Y ≤ ((n - 1 : ℕ) : ℕ∞) := by
    have := ENat.le_sub_one_of_lt hlt
    rwa [show ((n : ℕ∞) - 1) = ((n - 1 : ℕ) : ℕ∞) by norm_cast] at this
  have hle : Scheme.etaleCohomologicalDimensionAt ℓ S ≤ ((n - 1 : ℕ) : ℕ∞) := by
    rw [Scheme.etaleCohomologicalDimensionAt_le_iff]
    intro k G hG p hp
    have hp' : n ≤ p := by
      have : ((n - 1 : ℕ) : WithBot ℕ∞) < (p : WithBot ℕ∞) := hp
      have : n - 1 < p := by exact_mod_cast this
      lia
    have hb := Scheme.isTorsionVanishingBound_etaleCohomologicalDimensionAt (ℓ := ℓ) (X := S) k
    rw [hS] at hb
    rcases hp'.lt_or_eq with hlt' | rfl
    · exact hb G hG p (by exact_mod_cast hlt')
    · rw [← not_nontrivial_iff_subsingleton]
      intro hne
      have hR := nontrivial_sheafH_etaleRestriction g hb G hG hne
      have hbY := (Scheme.etaleCohomologicalDimensionAt_le_iff _).1 hY k
      exact not_subsingleton_iff_nontrivial.2 hR
        (hbY _ (fun T x ↦ hG _ x) n (by exact_mod_cast Nat.sub_one_lt_of_lt hn))
  rw [hS] at hle
  have : n ≤ n - 1 := by exact_mod_cast hle
  lia

/-- **`cd_ℓ` of a finite separable extension** (Serre's theorem on open subgroups, in the field case; it is case a) of
the proof of SGA 4 X 2.1, and SGA 2 XIV.3.2 uses it). Let `K'/K` be finite separable. If `cd_ℓ K = n` is finite, then
`cd_ℓ K' = n`.
`≤` is Stacks (`isTorsionVanishingBound_spec_of_isAlgebraic`); `≥` is `etaleCohomologicalDimensionAt_le_of_surjective`.
No condition on `ℓ` is needed. -/
theorem etaleCohomologicalDimensionAt_spec_eq_of_isSeparable (K K' : Type u) [Field K] [Field K'] [Algebra K K']
    [FiniteDimensional K K'] [Algebra.IsSeparable K K'] {ℓ n : ℕ}
    (hK : Scheme.etaleCohomologicalDimensionAt ℓ (Spec (.of K)) = n) :
    Scheme.etaleCohomologicalDimensionAt ℓ (Spec (.of K')) = n := by
  let g : Spec (.of K') ⟶ Spec (.of K) := Spec.map (CommRingCat.ofHom (algebraMap K K'))
  have : IsFinite g := (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr inferInstance)
  have : Algebra.FormallyEtale K K' := Algebra.FormallyEtale.of_isSeparable K K'
  have : Algebra.FinitePresentation K K' := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  have : Algebra.Etale K K' := {}
  have : Etale g := (HasRingHomProperty.Spec_iff (P := @Etale)).mpr (RingHom.etale_algebraMap.mpr inferInstance)
  have : Surjective g := ⟨fun _ ↦ ⟨Nonempty.some inferInstance, Subsingleton.elim _ _⟩⟩
  refine le_antisymm ?_ (hK ▸ etaleCohomologicalDimensionAt_le_of_surjective g hK)
  rw [Scheme.etaleCohomologicalDimensionAt_le_iff]
  intro k
  have h := Scheme.isTorsionVanishingBound_etaleCohomologicalDimensionAt (ℓ := ℓ) (X := Spec (.of K)) k
  rw [hK] at h
  exact Scheme.isTorsionVanishingBound_spec_of_isAlgebraic K K' h

/-- **A nonzero constant sheaf has a nonzero `H⁰`** on a nonempty scheme: a nonzero `m ∈ M` gives a nonzero global
section. (If its image were `0`, the sieve where `m` and `0` agree would cover; but that sieve is empty.) -/
theorem nontrivial_sheafH_zero_constantSheaf {X : Scheme.{u}} [Nonempty X] (M : Type (u + 1)) [AddCommGroup M]
    [Nontrivial M] :
    Nontrivial (Sheaf.H.{u + 1}
      ((constantSheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}).obj (AddCommGrpCat.of M)) 0) := by
  let T : X.Etale := Scheme.Etale.mk (𝟙 X)
  refine (Sheaf.H.equiv₀ _ (Stacks.EtaleCohomology.isTerminalEtaleMkId X)).toEquiv.nontrivial_congr.2 ?_
  obtain ⟨m, hm⟩ := exists_ne (0 : M)
  let P : X.Etaleᵒᵖ ⥤ AddCommGrpCat.{u + 1} := (Functor.const X.Etaleᵒᵖ).obj (AddCommGrpCat.of M)
  have : Presheaf.IsLocallyInjective X.smallEtaleTopology (toSheafify X.smallEtaleTopology P) :=
    Presheaf.isLocallyInjective_toSheafify'.{u + 1, u} X.smallEtaleTopology _
  refine ⟨(toSheafify X.smallEtaleTopology P).app (op T) m,
    (toSheafify X.smallEtaleTopology P).app (op T) 0, fun h ↦ ?_⟩
  have hS := Presheaf.equalizerSieve_mem X.smallEtaleTopology (toSheafify X.smallEtaleTopology P) m 0 h
  have hbot : (⊥ : Sieve T) ∈ X.smallEtaleTopology T := by
    convert hS using 1
    ext V g
    simp only [Sieve.bot_apply, Presheaf.equalizerSieve_apply, false_iff]
    exact hm
  obtain ⟨𝒰, _, p, hle⟩ := (Scheme.mem_smallGrothendieckTopology _ _).mp hbot
  obtain ⟨i, -⟩ := ((Scheme.presieve₀_mem_precoverage_iff _).mp 𝒰.mem₀).1
    (Classical.arbitrary X : T.left)
  exact hle _ _ (by use i)

end AlgebraicGeometry
