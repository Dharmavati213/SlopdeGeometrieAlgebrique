/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.Topology.JacobsonSpace
import SGA.Foundations.ConstructibleNoetherian
import SGA.Foundations.Etale.GabberFiniteCover
import SGA.SGA1.ExposeIX.GeometricallyTrivialLocus
import SGA.SGA1.ExposeIX.LocalProperDescentNoetherian

/-!
# SGA 1, IX.6.12: the locus of geometrically trivial fibres is constructible

Remark IX.6.12: under the conditions of IX.6.7, with `S` noetherian, the set of the `s ∈ S` such
that `X'_s` is a geometrically trivial covering of `X_s` is constructible. Hence, if `S` is a
Jacobson scheme, the condition of IX.6.7 need only be checked at the closed points of `S`.
`GeometricallyTrivialLocus` treats the case where `X'` is proper over `X`; here `X'` is étale and
separated over `X`, not necessarily proper.

* `IsGeometricallyTrivialAt f p s`: `X'_s ⟶ X_s` is an étale covering and is geometrically trivial.
* `isConstructible_setOf_isGeometricallyTrivialAt`: the set of these `s` is constructible.
* `forall_isGeometricallyTrivialAt_of_forall_isClosed`: for `S` Jacobson, the closed points suffice.

Proof. Let `n(x)` be the number of geometric points of `X'` over `x ∈ X`. The level sets of `n` are
constructible and finite in number. So the set `S_m` of the `s` with `n = m` on the whole fibre
`X_s` is constructible (Chevalley). On a subscheme of `S` contained in `S_m`, `X'` is finite over
`X` (EGA IV 15.5.1), and the locus is open by the case already treated.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry MorphismProperty Topology

namespace SGA.SGA1.ExposeIX

local notation "FEt" => (SGA.SGA1.ExposeV.finiteEtaleHom : MorphismProperty Scheme)
local notation "pb" => MorphismProperty.Over.pullback FEt ⊤

section At

variable {X' X S : Scheme.{u}} (f : X ⟶ S) (p : X' ⟶ X)

/-- IX.6.12: the fibre `X'_s` is an étale covering of `X_s`, geometrically trivial in the sense of
IX.6.2. -/
def IsGeometricallyTrivialAt (s : S) : Prop :=
  ∃ h : FEt (fiberMap p f s), IsGeometricallyTrivial (f.fiberToSpecResidueField s)
    (MorphismProperty.Over.mk ⊤ (fiberMap p f s) h)

variable {f p} {W : Scheme.{u}} {i : W ⟶ S}

/-- The condition at `w ∈ W` for the base change to a subscheme `W` of `S` on which `X'` becomes an
étale covering is the condition at the image of `w` in `S`. -/
lemma isGeometricallyTrivial_iff_isGeometricallyTrivialAt [IsPreimmersion i]
    (Y : MorphismProperty.Over FEt ⊤ (pullback f i)) {g : Y.left ⟶ X'}
    (hY : IsPullback g Y.hom p (pullback.fst f i)) (w : W) :
    IsGeometricallyTrivial ((pullback.snd f i).fiberToSpecResidueField w)
      ((pb ((pullback.snd f i).fiberι w)).obj Y) ↔ IsGeometricallyTrivialAt f p (i w) := by
  let fW := pullback.snd f i
  have hsq : IsPullback (pullback.fst f i) fW f i := IsPullback.of_hasPullback f i
  let φ := fiberBaseChange hsq w
  have : IsIso φ := isIso_fiberBaseChange hsq w
  let Z := (pb (fW.fiberι w)).obj Y
  have hφι : φ ≫ f.fiberι (i w) = fW.fiberι w ≫ pullback.fst f i := fiberBaseChange_fiberι hsq w
  have hφ : φ ≫ f.fiberToSpecResidueField (i w) =
      fW.fiberToSpecResidueField w ≫ Spec.map (i.residueFieldMap w) :=
    (isPullback_fiberToSpecResidueField_of_isPullback hsq w).w
  -- the fibre of `Y` is the base change of the fibre of `X'`
  have h₁ : IsPullback (pullback.fst Y.hom (fW.fiberι w) ≫ g) Z.hom p
      (φ ≫ f.fiberι (i w)) := by
    rw [hφι]
    exact ((IsPullback.of_hasPullback Y.hom (fW.fiberι w)).flip.paste_vert hY.flip).flip
  have h₂ : IsPullback ((p ≫ f).fiberι (i w)) (fiberMap p f (i w)) p (f.fiberι (i w)) :=
    isPullback_fiberι_fiberMap f p (i w)
  let ψ : Z.left ⟶ (p ≫ f).fiber (i w) := h₂.lift (pullback.fst Y.hom (fW.fiberι w) ≫ g)
    (Z.hom ≫ φ) (h₁.w.trans (Category.assoc _ _ _).symm)
  have hψ₁ : ψ ≫ (p ≫ f).fiberι (i w) = pullback.fst Y.hom (fW.fiberι w) ≫ g := h₂.lift_fst _ _ _
  have hψ₂ : ψ ≫ fiberMap p f (i w) = Z.hom ≫ φ := h₂.lift_snd _ _ _
  have h₃ : IsPullback ψ Z.hom (fiberMap p f (i w)) φ :=
    (IsPullback.of_bot (h₁₁ := Z.hom) (by
      rw [hψ₁]
      exact h₁.flip) hψ₂.symm h₂.flip).flip
  have : IsIso ψ := h₃.isIso_fst_of_isIso
  have hZ : FEt Z.hom := Z.prop
  constructor
  · intro h
    have hfib : FEt (fiberMap p f (i w)) := by
      have e : fiberMap p f (i w) = inv ψ ≫ Z.hom ≫ φ := by
        rw [← hψ₂, IsIso.inv_hom_id_assoc]
      rw [e]
      exact MorphismProperty.comp_mem _ _ _ (MorphismProperty.of_isIso _ _)
        (MorphismProperty.comp_mem _ _ _ hZ (MorphismProperty.of_isIso _ _))
    refine ⟨hfib, ?_⟩
    have h₄ : IsPullback (inv ψ) (fiberMap p f (i w)) Z.hom (inv φ) :=
      IsPullback.of_horiz_isIso ⟨by
        rw [IsIso.eq_comp_inv, Category.assoc, ← hψ₂, IsIso.inv_hom_id_assoc]⟩
    refine isGeometricallyTrivial_of_isPullback (φ := inv φ)
      (ε := inv (Spec.map (i.residueFieldMap w))) ?_ h
      (Ŷ := MorphismProperty.Over.mk ⊤ (fiberMap p f (i w)) hfib) h₄
    rw [IsIso.inv_comp_eq, ← Category.assoc, hφ, Category.assoc, IsIso.hom_inv_id,
      Category.comp_id]
  · rintro ⟨hfib, h⟩
    exact isGeometricallyTrivial_of_isPullback hφ h h₃

end At

section Constructible

variable {X' X S : Scheme.{u}} (f : X ⟶ S) (p : X' ⟶ X) [IsNoetherian S] [IsProper f]
  [GeometricallyConnected f] [Etale p] [IsSeparated p] [QuasiCompact p]

omit [GeometricallyConnected f] in
include f in
lemma isNoetherian_of_isProper : IsNoetherian X := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  exact { }

omit [AlgebraicGeometry.IsNoetherian S] [IsProper f] [IsSeparated p] in
/-- The number of geometric points is constant on a fibre that is an étale covering. -/
lemma exists_forall_geometricFiberCard_eq (s : S) (h : FEt (fiberMap p f s)) :
    ∃ m, ∀ x, f x = s → p.geometricFiberCard x = m := by
  have : IsFinite (fiberMap p f s) := h.1
  have : Etale (fiberMap p f s) := h.2
  have hc : IsLocallyConstant (fiberMap p f s).geometricFiberCard :=
    (fiberMap p f s).isLocallyConstant_geometricFiberCard
  obtain ⟨z₀⟩ : Nonempty (f.fiber s) := inferInstance
  refine ⟨(fiberMap p f s).geometricFiberCard z₀, fun x hx ↦ ?_⟩
  obtain ⟨z, rfl⟩ : x ∈ Set.range (f.fiberι s) := by
    rw [Scheme.Hom.range_fiberι]
    exact hx
  rw [← p.geometricFiberCard_of_isPullback p.finite_preimage_singleton
    (isPullback_fiberι_fiberMap f p s) z]
  exact hc.apply_eq_of_isPreconnected isPreconnected_univ trivial trivial

/-- The set of the `s ∈ S` such that all the points of `X_s` have `m` geometric points above
them. -/
def levelSet (m : ℕ) : Set S := {s | ∀ x, f x = s → p.geometricFiberCard x = m}

omit [GeometricallyConnected f] in
lemma isConstructible_levelSet (m : ℕ) : IsConstructible (levelSet f p m) := by
  have := isNoetherian_of_isProper f
  have hopen (k : ℕ) : IsOpen {x | k ≤ p.geometricFiberCard x} :=
    Scheme.Hom.isOpen_setOf_le_geometricFiberCard k p p.finite_preimage_singleton
  have hE : IsConstructible {x | p.geometricFiberCard x ≠ m} := by
    have : {x | p.geometricFiberCard x ≠ m} =
        ({x | m ≤ p.geometricFiberCard x} \ {x | m + 1 ≤ p.geometricFiberCard x})ᶜ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_sdiff, not_and, not_not]
      omega
    rw [this]
    exact ((IsConstructible.of_isOpen_of_noetherianSpace (hopen m)).sdiff
      (IsConstructible.of_isOpen_of_noetherianSpace (hopen (m + 1)))).compl
  have : levelSet f p m = (f '' {x | p.geometricFiberCard x ≠ m})ᶜ := by
    ext s
    simp only [levelSet, Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_image, not_exists, not_and]
    exact ⟨fun h x hx hxs ↦ hx (h x hxs), fun h x hxs ↦ by_contra fun hx ↦ h x hx hxs⟩
  rw [this]
  exact (f.isConstructible_image hE).compl

omit [AlgebraicGeometry.IsNoetherian S] in
set_option backward.isDefEq.respectTransparency false in
/-- On a subscheme of `S` contained in a level set, the locus is open. -/
lemma isOpen_preimage_of_range_subset {W : Scheme.{u}} (i : W ⟶ S) [IsPreimmersion i]
    [IsLocallyNoetherian W] (m : ℕ) (hi : Set.range i ⊆ levelSet f p m) :
    IsOpen {w : W | IsGeometricallyTrivialAt f p (i w)} := by
  let fst := pullback.fst f i
  let P := pullback.snd p fst
  have hP : FEt P := by
    refine ⟨P.isFinite_of_geometricFiberCard_eq m fun x ↦ ?_, inferInstance⟩
    rw [p.geometricFiberCard_of_isPullback p.finite_preimage_singleton
      (IsPullback.of_hasPullback p fst) x]
    refine hi ⟨pullback.snd f i x, rfl⟩ _ ?_
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, pullback.condition]
  let Y : MorphismProperty.Over FEt ⊤ (pullback f i) := MorphismProperty.Over.mk ⊤ P hP
  have := isOpen_setOf_isGeometricallyTrivial (pullback.snd f i) Y
  convert this using 1
  ext w
  exact (isGeometricallyTrivial_iff_isGeometricallyTrivialAt Y
    (IsPullback.of_hasPullback p fst) w).symm

/-- **IX.6.12** (remark): let `f : X ⟶ S` be proper with geometrically connected fibres, `S`
noetherian, and `X'` étale, separated and quasi-compact over `X`. The set of the points `s ∈ S` such
that `X'_s` is a geometrically trivial covering of `X_s` is constructible.

Difference with SGA: SGA assumes `X'` étale of finite presentation over `X`; here `X'` is also
assumed separated over `X`. -/
theorem isConstructible_setOf_isGeometricallyTrivialAt :
    IsConstructible {s | IsGeometricallyTrivialAt f p s} := by
  have := isNoetherian_of_isProper f
  -- a locally closed piece of an irreducible closed set on which the locus is open
  have key (Z : Set S) (hZ : IsClosed Z) (hZi : IsIrreducible Z) (m : ℕ)
      (hη : hZi.genericPoint ∈ levelSet f p m) :
      ∃ U : Set S, IsOpen U ∧ hZi.genericPoint ∈ U ∧ ∃ V : Set S, IsOpen V ∧
        ∀ s ∈ U ∩ Z, (s ∈ V ↔ IsGeometricallyTrivialAt f p s) := by
    have hgen : IsGenericPoint hZi.genericPoint Z := by
      have := hZi.isGenericPoint_genericPoint_closure
      rwa [hZ.closure_eq] at this
    obtain ⟨U, hU, hηU, hUZ⟩ :=
      (isConstructible_levelSet f p m).exists_isOpen_of_isGenericPoint hZ hgen hη
    let I := Scheme.IdealSheafData.vanishingIdeal (X := S) ⟨Z, hZ⟩
    let O : I.subscheme.Opens := I.subschemeι ⁻¹ᵁ ⟨U, hU⟩
    let i : (O : Scheme.{u}) ⟶ S := O.ι ≫ I.subschemeι
    have hrange : Set.range i = U ∩ Z := by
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
    have : IsLocallyNoetherian I.subscheme := LocallyOfFiniteType.isLocallyNoetherian I.subschemeι
    have hopen := isOpen_preimage_of_range_subset f p i m (hrange ▸ hUZ)
    obtain ⟨V, hV, hVW⟩ := i.isEmbedding.isOpen_iff.mp hopen
    refine ⟨U, hU, hηU, V, hV, fun s hs ↦ ?_⟩
    rw [← hrange] at hs
    obtain ⟨w, rfl⟩ := hs
    exact (Set.ext_iff.mp hVW w)
  refine IsConstructible.of_noetherianSpace_of_genericPoint (fun Z hZ hZi hη ↦ ?_)
    fun Z hZ hZi hη ↦ ?_
  all_goals
    have hηZ : hZi.genericPoint ∈ Z := by
      have := hZi.isGenericPoint_genericPoint_closure.mem
      rwa [hZ.closure_eq] at this
  · obtain ⟨hfib, -⟩ := id hη
    obtain ⟨m, hm⟩ := exists_forall_geometricFiberCard_eq f p _ hfib
    obtain ⟨U, hU, hηU, V, hV, h⟩ := key Z hZ hZi m hm
    exact ⟨U ∩ V, hU.inter hV, ⟨_, ⟨hηU, (h _ ⟨hηU, hηZ⟩).mpr hη⟩, hηZ⟩,
      fun s hs ↦ (h s ⟨hs.1.1, hs.2⟩).mp hs.1.2⟩
  · by_cases hl : ∃ m, hZi.genericPoint ∈ levelSet f p m
    · obtain ⟨m, hm⟩ := hl
      obtain ⟨U, hU, hηU, V, hV, h⟩ := key Z hZ hZi m hm
      refine ⟨U, hU, ⟨_, hηU, hηZ⟩, fun s hs hsT ↦ hη ?_⟩
      have hsV : s ∈ V := (h s hs).mpr hsT
      have hηV : hZi.genericPoint ∈ V := by
        have hgen : IsGenericPoint hZi.genericPoint Z := by
          have := hZi.isGenericPoint_genericPoint_closure
          rwa [hZ.closure_eq] at this
        exact (hgen.mem_open_set_iff hV).mpr ⟨s, hs.2, hsV⟩
      exact (h _ ⟨hηU, hηZ⟩).mp hηV
    · -- the generic fibre is in no level set, and the level sets are finite in number
      obtain ⟨d, hd⟩ := p.exists_forall_geometricFiberCard_le p.finite_preimage_singleton
      let L : Set S := ⋃ m : Fin (d + 1), levelSet f p m
      have hL : IsConstructible L := IsConstructible.iUnion fun m ↦ isConstructible_levelSet f p m
      have hηL : hZi.genericPoint ∈ Lᶜ := fun h ↦ by
        obtain ⟨m, hm⟩ := Set.mem_iUnion.mp h
        exact hl ⟨m, hm⟩
      have hgen : IsGenericPoint hZi.genericPoint Z := by
        have := hZi.isGenericPoint_genericPoint_closure
        rwa [hZ.closure_eq] at this
      obtain ⟨U, hU, hηU, hUZ⟩ := hL.compl.exists_isOpen_of_isGenericPoint hZ hgen hηL
      refine ⟨U, hU, ⟨_, hηU, hηZ⟩, fun s hs hsT ↦ hUZ hs ?_⟩
      obtain ⟨hfib, -⟩ := hsT
      obtain ⟨m, hm⟩ := exists_forall_geometricFiberCard_eq f p s hfib
      obtain ⟨z⟩ : Nonempty (f.fiber s) := inferInstance
      have hz : f (f.fiberι s z) = s := by
        have : f.fiberι s z ∈ f ⁻¹' {s} := by
          rw [← f.range_fiberι]
          exact ⟨z, rfl⟩
        exact this
      have hmd : m ≤ d := (hm _ hz) ▸ hd _
      exact Set.mem_iUnion.mpr ⟨⟨m, Nat.lt_succ_of_le hmd⟩, hm⟩

/-- **IX.6.12** (remark), for a Jacobson base: if `S` is moreover a Jacobson scheme (for example of
finite type over a field), the condition of IX.6.7 that the coverings `X'_s` of `X_s` are
geometrically trivial need only be checked at the closed points of `S`. -/
theorem forall_isGeometricallyTrivialAt_of_forall_isClosed [JacobsonSpace S]
    (h : ∀ s : S, IsClosed ({s} : Set S) → IsGeometricallyTrivialAt f p s) (s : S) :
    IsGeometricallyTrivialAt f p s := by
  by_contra hs
  obtain ⟨U, hU, hsU, hUZ⟩ := (isConstructible_setOf_isGeometricallyTrivialAt f p).compl
    |>.exists_isOpen_of_isGenericPoint isClosed_closure (isGenericPoint_closure (x := s)) hs
  obtain ⟨x, hx, hxc⟩ := nonempty_inter_closedPoints (Z := U ∩ closure {s})
    ⟨s, hsU, subset_closure rfl⟩ (hU.isLocallyClosed.inter isClosed_closure.isLocallyClosed)
  exact hUZ hx (h x hxc)

end Constructible

end SGA.SGA1.ExposeIX

