/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Limits.PropertiesLimitSeparated
import SGA.SGA1.ExposeIX.GenericSpecialization
import SGA.SGA1.ExposeIX.GeometricallyTrivialConstructible

/-!
# SGA 1, IX.6.12: the locus of geometrically trivial fibres, without "separated"

Let `S` be noetherian, `f : X ⟶ S` proper with geometrically connected fibres, and `p : X' ⟶ X` étale of finite
type. Remark IX.6.12 says that the set of the points `s ∈ S` such that `X'_s` is a geometrically trivial
covering of `X_s` is constructible. `GeometricallyTrivialConstructible` proves this if `X'` is separated over
`X`. Here `X'` need not be separated:

* `isConstructible_setOf_isGeometricallyTrivialAt_of_etale`: the set is constructible;
* `forall_isGeometricallyTrivialAt_of_forall_isClosed_of_etale`: if `S` is a Jacobson scheme, the closed points
  are enough.

Proof. The diagonal `U` of `X' ×_X X'` is open, because `X'` is étale over `X`. Take an irreducible closed
subset `T` of `S`, with generic point `η`. If the diagonal of the fibre over `η` is not closed, the same is true
for the fibres over a nonempty open subset of `T` (`exists_opens_forall_specializes`), and these fibres are not
coverings. If it is closed, then `X'` is separated over a nonempty open subset of `T`, and we use
the known case.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry MorphismProperty Topology

namespace SGA.SGA1.ExposeIX

local notation "FEt" => (SGA.SGA1.ExposeV.finiteEtaleHom : MorphismProperty Scheme)
local notation "pb" => MorphismProperty.Over.pullback FEt ⊤

section Topology

/-- In a noetherian sober space, let `U` be open and `D` closed. A point in the closure of `U ∩ D` is a specialization of
a point of `U ∩ D`. -/
lemma exists_specializes_of_mem_closure_inter {Z : Type*} [TopologicalSpace Z]
    [TopologicalSpace.NoetherianSpace Z] [QuasiSober Z] {U D : Set Z} (hU : IsOpen U)
    (hD : IsClosed D) {b : Z} (hb : b ∈ closure (U ∩ D)) : ∃ u ∈ U ∩ D, u ⤳ b := by
  obtain ⟨C, hCf, hCc, hCi, hC⟩ :=
    TopologicalSpace.NoetherianSpace.exists_finite_set_isClosed_irreducible
      (isClosed_closure (s := U ∩ D))
  -- the components which meet `U`
  let C' : Set (Set Z) := {t ∈ C | (t ∩ U).Nonempty}
  have hC'f : C'.Finite := hCf.subset fun t ht ↦ ht.1
  have hsub : U ∩ D ⊆ ⋃₀ C' := fun x hx ↦ by
    have hx' : x ∈ ⋃₀ C := hC ▸ subset_closure hx
    obtain ⟨t, ht, hxt⟩ := hx'
    exact ⟨t, ⟨ht, x, hxt, hx.1⟩, hxt⟩
  have hclosed : IsClosed (⋃₀ C') := hC'f.isClosed_sUnion fun t ht ↦ hCc t ht.1
  obtain ⟨t, ⟨htC, htU⟩, hbt⟩ := closure_minimal hsub hclosed hb
  have hgen : IsGenericPoint (hCi t htC).genericPoint t := by
    have := (hCi t htC).isGenericPoint_genericPoint_closure
    rwa [(hCc t htC).closure_eq] at this
  have htD : t ⊆ D := by
    have h₁ : t ⊆ ⋃₀ C := Set.subset_sUnion_of_mem htC
    rw [← hC] at h₁
    exact h₁.trans (closure_minimal Set.inter_subset_right hD)
  exact ⟨_, ⟨(hgen.mem_open_set_iff hU).2 htU, htD hgen.mem⟩, hgen.specializes hbt⟩

end Topology

section At

/-- In a cartesian square, the image of the first projection is the inverse image of the image of the map on
the other side. -/
lemma range_fst_of_isPullback {P A B C : Scheme.{u}} {a : P ⟶ A} {b : P ⟶ B} {c : A ⟶ C} {d : B ⟶ C}
    (h : IsPullback a b c d) : Set.range a = c ⁻¹' Set.range d := by
  rw [← Scheme.Pullback.range_fst, ← h.isoPullback_hom_fst, Scheme.Hom.comp_base, TopCat.coe_comp,
    Set.range_comp, Set.range_eq_univ.2 h.isoPullback.hom.surjective, Set.image_univ]

variable {X' X S : Scheme.{u}} (f : X ⟶ S) (p : X' ⟶ X)

/-- IX.6.12: the condition at a point of `S` does not change if we restrict to a subscheme of `S`. -/
theorem isGeometricallyTrivialAt_pullback_iff {W : Scheme.{u}} (i : W ⟶ S) [IsPreimmersion i] (w : W) :
    IsGeometricallyTrivialAt (pullback.snd f i) (pullback.snd p (pullback.fst f i)) w ↔
      IsGeometricallyTrivialAt f p (i w) := by
  let fW := pullback.snd f i
  let P := pullback.snd p (pullback.fst f i)
  have hsq : IsPullback (pullback.fst f i) fW f i := IsPullback.of_hasPullback f i
  let φ := fiberBaseChange hsq w
  have : IsIso φ := isIso_fiberBaseChange hsq w
  have hφι : φ ≫ f.fiberι (i w) = fW.fiberι w ≫ pullback.fst f i := fiberBaseChange_fiberι hsq w
  have hφ : φ ≫ f.fiberToSpecResidueField (i w) =
      fW.fiberToSpecResidueField w ≫ Spec.map (i.residueFieldMap w) :=
    (isPullback_fiberToSpecResidueField_of_isPullback hsq w).w
  -- the fibre of the base change is the fibre
  have h₁ : IsPullback ((P ≫ fW).fiberι w ≫ pullback.fst p (pullback.fst f i)) (fiberMap P fW w) p
      (φ ≫ f.fiberι (i w)) := by
    rw [hφι]
    exact ((isPullback_fiberι_fiberMap fW P w).flip.paste_vert
      (IsPullback.of_hasPullback p (pullback.fst f i)).flip).flip
  have h₂ : IsPullback ((p ≫ f).fiberι (i w)) (fiberMap p f (i w)) p (f.fiberι (i w)) :=
    isPullback_fiberι_fiberMap f p (i w)
  let ψ : (P ≫ fW).fiber w ⟶ (p ≫ f).fiber (i w) :=
    h₂.lift ((P ≫ fW).fiberι w ≫ pullback.fst p (pullback.fst f i)) (fiberMap P fW w ≫ φ)
      (h₁.w.trans (Category.assoc _ _ _).symm)
  have hψ₁ : ψ ≫ (p ≫ f).fiberι (i w) = (P ≫ fW).fiberι w ≫ pullback.fst p (pullback.fst f i) :=
    h₂.lift_fst _ _ _
  have hψ₂ : ψ ≫ fiberMap p f (i w) = fiberMap P fW w ≫ φ := h₂.lift_snd _ _ _
  have h₃ : IsPullback ψ (fiberMap P fW w) (fiberMap p f (i w)) φ :=
    (IsPullback.of_bot (h₁₁ := fiberMap P fW w) (by
      rw [hψ₁]
      exact h₁.flip) hψ₂.symm h₂.flip).flip
  have : IsIso ψ := h₃.isIso_fst_of_isIso
  constructor
  · rintro ⟨hZ, h⟩
    have hfib : FEt (fiberMap p f (i w)) := by
      have e : fiberMap p f (i w) = inv ψ ≫ fiberMap P fW w ≫ φ := by
        rw [← hψ₂, IsIso.inv_hom_id_assoc]
      rw [e]
      exact MorphismProperty.comp_mem _ _ _ (MorphismProperty.of_isIso _ _)
        (MorphismProperty.comp_mem _ _ _ hZ (MorphismProperty.of_isIso _ _))
    refine ⟨hfib, ?_⟩
    have h₄ : IsPullback (inv ψ) (fiberMap p f (i w)) (fiberMap P fW w) (inv φ) :=
      IsPullback.of_horiz_isIso ⟨by
        rw [IsIso.eq_comp_inv, Category.assoc, ← hψ₂, IsIso.inv_hom_id_assoc]⟩
    refine isGeometricallyTrivial_of_isPullback (φ := inv φ)
      (ε := inv (Spec.map (i.residueFieldMap w))) ?_ h
      (Ŷ := MorphismProperty.Over.mk ⊤ (fiberMap p f (i w)) hfib) h₄
    rw [IsIso.inv_comp_eq, ← Category.assoc, hφ, Category.assoc, IsIso.hom_inv_id,
      Category.comp_id]
  · rintro ⟨hfib, h⟩
    have hZ : FEt (fiberMap P fW w) := MorphismProperty.of_isPullback h₃ hfib
    exact ⟨hZ, isGeometricallyTrivial_of_isPullback hφ h
      (Ŷ := MorphismProperty.Over.mk ⊤ (fiberMap P fW w) hZ) h₃⟩

/-- The structure morphism of `X' ×_X X'` over `S`. -/
noncomputable abbrev squareToBase : pullback p p ⟶ S := pullback.fst p p ≫ p ≫ f

variable {f p}

set_option backward.isDefEq.respectTransparency false in
/-- If the fibre `X'_s` is an étale covering of `X_s`, then a specialization, in the fibre over `s`, of a point
of the diagonal of `X' ×_X X'` lies in the diagonal. -/
lemma IsGeometricallyTrivialAt.mem_range_diagonal {s : S} (h : IsGeometricallyTrivialAt f p s)
    {v w : ↥(pullback p p)} (hvw : v ⤳ w) (hv : squareToBase f p v = s)
    (hw : squareToBase f p w = s) (hvU : v ∈ Set.range (pullback.diagonal p)) :
    w ∈ Set.range (pullback.diagonal p) := by
  obtain ⟨⟨hfin, -⟩, -⟩ := h
  have : IsFinite (fiberMap p f s) := hfin
  have hsq := isPullback_fiberι_fiberMap f p s
  let m := pullback.map (fiberMap p f s) (fiberMap p f s) p p ((p ≫ f).fiberι s) ((p ≫ f).fiberι s)
    (f.fiberι s) hsq.w.symm hsq.w.symm
  have hm : IsPullback m (pullback.fst _ _ ≫ fiberMap p f s) (pullback.fst p p ≫ p) (f.fiberι s) :=
    hsq.pullback_map_fst hsq
  have hd : IsPullback ((p ≫ f).fiberι s) (pullback.diagonal (fiberMap p f s)) (pullback.diagonal p) m :=
    hsq.diagonal
  have hmr (x : ↥(pullback p p)) (hx : squareToBase f p x = s) : x ∈ Set.range m := by
    have : (pullback.fst p p ≫ p) x ∈ Set.range (f.fiberι s) := by
      rw [Scheme.Hom.range_fiberι]
      exact hx
    rw [range_fst_of_isPullback hm]
    exact this
  have : IsPreimmersion m := MorphismProperty.of_isPullback hm.flip inferInstance
  obtain ⟨v', rfl⟩ := hmr v hv
  obtain ⟨w', rfl⟩ := hmr w hw
  have hvw' : v' ⤳ w' := m.isEmbedding.isInducing.specializes_iff.1 hvw
  have hrange : Set.range (pullback.diagonal (fiberMap p f s)) =
      m ⁻¹' Set.range (pullback.diagonal p) := range_fst_of_isPullback hd.flip
  have hclosed : IsClosed (Set.range (pullback.diagonal (fiberMap p f s))) :=
    (pullback.diagonal (fiberMap p f s)).isClosedEmbedding.isClosed_range
  rw [hrange] at hclosed
  exact hvw'.mem_closed hclosed hvU

end At

section Constructible

variable {X' X S : Scheme.{u}} (f : X ⟶ S) (p : X' ⟶ X) [IsNoetherian S] [IsProper f]
  [GeometricallyConnected f] [Etale p] [QuasiCompact p]

omit [GeometricallyConnected f] in
set_option backward.isDefEq.respectTransparency false in
/-- Let `T ⊆ S` be closed and irreducible, with generic point `η`. If the diagonal of `X' ×_X X'` is closed under
specialization in the fibre over `η`, then `X'` is separated over `X` above a nonempty open subset of `T`. -/
lemma exists_isOpen_forall_isSeparated {T : Set S} (hT : IsClosed T) {η : S} (hη : IsGenericPoint η T)
    (h : ∀ v w : ↥(pullback p p), v ⤳ w → squareToBase f p v = η → squareToBase f p w = η →
      v ∈ Set.range (pullback.diagonal p) → w ∈ Set.range (pullback.diagonal p)) :
    ∃ V : Set S, IsOpen V ∧ η ∈ V ∧ ∀ (W : Scheme.{u}) (i : W ⟶ S), Set.range i ⊆ V ∩ T →
      IsSeparated (pullback.snd p (pullback.fst f i)) := by
  have := isNoetherian_of_isProper f
  let q := squareToBase f p
  have hX' : IsLocallyNoetherian X' := LocallyOfFiniteType.isLocallyNoetherian p
  have : IsLocallyNoetherian (pullback p p) :=
    LocallyOfFiniteType.isLocallyNoetherian (pullback.fst p p)
  have : CompactSpace X' := QuasiCompact.compactSpace_of_compactSpace p
  have : CompactSpace ↥(pullback p p) := QuasiCompact.compactSpace_of_compactSpace (pullback.fst p p)
  have : IsNoetherian (pullback p p) := { }
  have : LocallyOfFinitePresentation f := inferInstance
  have : LocallyOfFinitePresentation q := inferInstance
  have : QuasiCompact q := inferInstance
  let U : Set ↥(pullback p p) := Set.range (pullback.diagonal p)
  have hU : IsOpen U := (pullback.diagonal p).isOpenEmbedding.isOpen_range
  let D : Set ↥(pullback p p) := q ⁻¹' T
  have hD : IsClosed D := hT.preimage q.continuous
  let B : Set ↥(pullback p p) := closure (U ∩ D) ∩ Uᶜ
  have hB : IsConstructible B :=
    (IsConstructible.of_isClosed_of_noetherianSpace isClosed_closure).inter
      (IsConstructible.of_isOpen_of_noetherianSpace hU).compl
  have hηB : η ∈ (q '' B)ᶜ := by
    rintro ⟨b, ⟨hb, hbU⟩, hbη⟩
    obtain ⟨u, ⟨huU, huD⟩, hub⟩ := exists_specializes_of_mem_closure_inter hU hD hb
    have h₁ : q u ⤳ η := hbη ▸ hub.map q.continuous
    have h₂ : η ⤳ q u := hη.specializes huD
    exact hbU (h u b hub (h₁.antisymm h₂).eq hbη huU)
  obtain ⟨V, hV, hηV, hVT⟩ := (q.isConstructible_image hB).compl.exists_isOpen_of_isGenericPoint hT hη hηB
  refine ⟨V, hV, hηV, fun W i hi ↦ ?_⟩
  let P := pullback.snd p (pullback.fst f i)
  have hsq : IsPullback (pullback.fst p (pullback.fst f i)) P p (pullback.fst f i) :=
    IsPullback.of_hasPullback _ _
  let m := pullback.map P P p p (pullback.fst p (pullback.fst f i)) (pullback.fst p (pullback.fst f i))
    (pullback.fst f i) hsq.w.symm hsq.w.symm
  have hd : IsPullback (pullback.fst p (pullback.fst f i)) (pullback.diagonal P) (pullback.diagonal p) m :=
    hsq.diagonal
  have hmq : m ≫ q = (pullback.fst P P ≫ P ≫ pullback.snd f i) ≫ i := by
    have e : m ≫ pullback.fst p p = pullback.fst P P ≫ pullback.fst p (pullback.fst f i) :=
      pullback.lift_fst _ _ _
    simp only [q, squareToBase]
    rw [reassoc_of% e, reassoc_of% hsq.w, pullback.condition, Category.assoc, Category.assoc]
  have hrange : Set.range (pullback.diagonal P) = m ⁻¹' U := range_fst_of_isPullback hd.flip
  have hclosed : IsClosed (Set.range (pullback.diagonal P)) := by
    have e : m ⁻¹' U = m ⁻¹' closure (U ∩ D) := by
      ext x
      have hx : q (m x) ∈ V ∩ T := by
        apply hi
        rw [← Scheme.Hom.comp_apply, hmq]
        exact ⟨(pullback.fst P P ≫ P ≫ pullback.snd f i) x, rfl⟩
      constructor
      · intro hxU
        exact subset_closure ⟨hxU, hx.2⟩
      · intro hxc
        by_contra hxU
        exact hVT hx ⟨m x, ⟨hxc, hxU⟩, rfl⟩
    rw [hrange, e]
    exact isClosed_closure.preimage m.continuous
  have hemb : Topology.IsEmbedding (pullback.diagonal P) := (pullback.diagonal P).isEmbedding
  exact ⟨IsClosedImmersion.of_isPreimmersion _ hclosed⟩

/-- **IX.6.12** (remark): let `f : X ⟶ S` be proper with geometrically connected fibres, `S`
noetherian, and `X'` étale and quasi-compact over `X`. The set of the points `s ∈ S` such
that `X'_s` is a geometrically trivial covering of `X_s` is constructible.

As in SGA, `X'` need not be separated over `X`. -/
theorem isConstructible_setOf_isGeometricallyTrivialAt_of_etale :
    IsConstructible {s | IsGeometricallyTrivialAt f p s} := by
  have := isNoetherian_of_isProper f
  -- on a nonempty open subset of each irreducible closed subset, the condition is the condition at `η`
  have key (Z : Set S) (hZ : IsClosed Z) (hZi : IsIrreducible Z) :
      ∃ U : Set S, IsOpen U ∧ hZi.genericPoint ∈ U ∧ ∀ s ∈ U ∩ Z,
        (IsGeometricallyTrivialAt f p s ↔ IsGeometricallyTrivialAt f p hZi.genericPoint) := by
    have hgen : IsGenericPoint hZi.genericPoint Z := by
      have := hZi.isGenericPoint_genericPoint_closure
      rwa [hZ.closure_eq] at this
    by_cases hsep : ∀ v w : ↥(pullback p p), v ⤳ w → squareToBase f p v = hZi.genericPoint →
        squareToBase f p w = hZi.genericPoint → v ∈ Set.range (pullback.diagonal p) →
          w ∈ Set.range (pullback.diagonal p)
    · -- the fibre over the generic point is separated
      obtain ⟨V, hV, hηV, hVs⟩ := exists_isOpen_forall_isSeparated f p hZ hgen hsep
      let I := Scheme.IdealSheafData.vanishingIdeal (X := S) ⟨Z, hZ⟩
      let O : I.subscheme.Opens := I.subschemeι ⁻¹ᵁ ⟨V, hV⟩
      let i : (O : Scheme.{u}) ⟶ S := O.ι ≫ I.subschemeι
      have hrange : Set.range i = V ∩ Z := by
        have h1 : Set.range I.subschemeι = Z := by
          rw [Scheme.IdealSheafData.range_subschemeι,
            Scheme.IdealSheafData.coe_support_vanishingIdeal]
          rfl
        ext s
        constructor
        · rintro ⟨w, rfl⟩
          exact ⟨w.2, h1 ▸ ⟨O.ι w, rfl⟩⟩
        · rintro ⟨hsU, hsZ⟩
          rw [← h1] at hsZ
          obtain ⟨w, rfl⟩ := hsZ
          exact ⟨⟨w, hsU⟩, rfl⟩
      have : IsLocallyNoetherian I.subscheme :=
        LocallyOfFiniteType.isLocallyNoetherian I.subschemeι
      have : TopologicalSpace.NoetherianSpace O.toScheme :=
        i.isEmbedding.isInducing.noetherianSpace
      have : IsNoetherian O.toScheme := { }
      have : IsSeparated (pullback.snd p (pullback.fst f i)) := hVs _ i hrange.le
      have hcon := isConstructible_setOf_isGeometricallyTrivialAt (pullback.snd f i)
        (pullback.snd p (pullback.fst f i))
      obtain ⟨w₀, hw₀⟩ : hZi.genericPoint ∈ Set.range i := hrange ▸ ⟨hηV, hgen.mem⟩
      have hw₀gen : IsGenericPoint w₀ Set.univ := by
        rw [isGenericPoint_iff_specializes]
        intro y
        refine ⟨fun _ ↦ trivial, fun _ ↦ i.isEmbedding.isInducing.specializes_iff.1 ?_⟩
        rw [hw₀]
        have hy : i y ∈ V ∩ Z := hrange ▸ ⟨y, rfl⟩
        exact hgen.specializes hy.2
      -- a neighbourhood of the generic point where the condition does not change
      obtain ⟨N, hN, hwN, hNc⟩ : ∃ N : Set O.toScheme, IsOpen N ∧ w₀ ∈ N ∧ ∀ w ∈ N,
          (IsGeometricallyTrivialAt (pullback.snd f i) (pullback.snd p (pullback.fst f i)) w ↔
            IsGeometricallyTrivialAt (pullback.snd f i) (pullback.snd p (pullback.fst f i)) w₀) := by
        by_cases hw : IsGeometricallyTrivialAt (pullback.snd f i)
            (pullback.snd p (pullback.fst f i)) w₀
        · obtain ⟨N, hN, hwN, hNE⟩ := hcon.exists_isOpen_of_isGenericPoint isClosed_univ hw₀gen hw
          exact ⟨N, hN, hwN, fun w hwN' ↦ ⟨fun _ ↦ hw, fun _ ↦ hNE ⟨hwN', trivial⟩⟩⟩
        · obtain ⟨N, hN, hwN, hNE⟩ := hcon.compl.exists_isOpen_of_isGenericPoint isClosed_univ hw₀gen hw
          exact ⟨N, hN, hwN, fun w hwN' ↦ ⟨fun h ↦ absurd h (hNE ⟨hwN', trivial⟩),
            fun h ↦ absurd h hw⟩⟩
      obtain ⟨V', hV', hVN⟩ := i.isEmbedding.isOpen_iff.mp hN
      refine ⟨V ∩ V', hV.inter hV', ⟨hηV, ?_⟩, fun s hs ↦ ?_⟩
      · have : w₀ ∈ i ⁻¹' V' := hVN ▸ hwN
        rw [← hw₀]
        exact this
      · obtain ⟨w, rfl⟩ : s ∈ Set.range i := hrange ▸ ⟨hs.1.1, hs.2⟩
        have hw : w ∈ N := hVN ▸ hs.1.2
        rw [← hw₀, ← isGeometricallyTrivialAt_pullback_iff, ← isGeometricallyTrivialAt_pullback_iff]
        exact hNc w hw
    · -- the fibre over the generic point is not separated
      push Not at hsep
      obtain ⟨v, w, hvw, hv, hw, hvU, hwU⟩ := hsep
      have : LocallyOfFiniteType (squareToBase f p) := inferInstance
      obtain ⟨V, hηV, hVs⟩ := exists_opens_forall_specializes (squareToBase f p)
        (pullback.diagonal p).opensRange hvw (hv.trans hw.symm) hvU hwU
      rw [hw] at hηV hVs
      have hnot (s : S) (hs : s ∈ (V : Set S) ∩ Z) : ¬ IsGeometricallyTrivialAt f p s := by
        intro hst
        obtain ⟨v', w', hvw', hv', hw', hv'U, hw'U⟩ := hVs s hs.1 (hgen.specializes hs.2)
        exact hw'U (hst.mem_range_diagonal hvw' hv' hw' hv'U)
      exact ⟨V, V.isOpen, hηV, fun s hs ↦ ⟨fun h ↦ absurd h (hnot s hs),
        fun h ↦ absurd h (hnot _ ⟨hηV, hgen.mem⟩)⟩⟩
  refine IsConstructible.of_noetherianSpace_of_genericPoint (fun Z hZ hZi hη ↦ ?_)
    fun Z hZ hZi hη ↦ ?_
  all_goals
    obtain ⟨U, hU, hηU, h⟩ := key Z hZ hZi
    have hηZ : hZi.genericPoint ∈ Z := by
      have := hZi.isGenericPoint_genericPoint_closure.mem
      rwa [hZ.closure_eq] at this
  · exact ⟨U, hU, ⟨_, hηU, hηZ⟩, fun s hs ↦ (h s hs).2 hη⟩
  · exact ⟨U, hU, ⟨_, hηU, hηZ⟩, fun s hs hst ↦ hη ((h s hs).1 hst)⟩

/-- **IX.6.12** (remark), for a Jacobson base: if `S` is moreover a Jacobson scheme (for example of
finite type over a field), the condition of IX.6.7 that the coverings `X'_s` of `X_s` are
geometrically trivial need only be checked at the closed points of `S`. As in SGA, `X'` need not be separated over
`X`. -/
theorem forall_isGeometricallyTrivialAt_of_forall_isClosed_of_etale [JacobsonSpace S]
    (h : ∀ s : S, IsClosed ({s} : Set S) → IsGeometricallyTrivialAt f p s) (s : S) :
    IsGeometricallyTrivialAt f p s := by
  by_contra hs
  obtain ⟨U, hU, hsU, hUZ⟩ := (isConstructible_setOf_isGeometricallyTrivialAt_of_etale f p).compl
    |>.exists_isOpen_of_isGenericPoint isClosed_closure (isGenericPoint_closure (x := s)) hs
  obtain ⟨x, hx, hxc⟩ := nonempty_inter_closedPoints (Z := U ∩ closure {s})
    ⟨s, hsU, subset_closure rfl⟩ (hU.isLocallyClosed.inter isClosed_closure.isLocallyClosed)
  exact hUZ hx (h x hxc)

end Constructible

end SGA.SGA1.ExposeIX
