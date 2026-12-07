/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.TameTorsorsNbhdFromBase

/-!
# SGA 4 IX 2.4 (i), (ii): constructibility of a sheaf of sets is local

The repository's `IsConstructibleSheaf F` asks for one finite partition of the whole scheme `X` into constructible
locally closed parts, on each of which `F` is locally constant with finite values. SGA's definition (IX 2.3) asks for
such a partition of each affine open set. Here:

* `isConstructibleSheaf_of_isCompact_cover`: if `X` is quasi-separated and covered by finitely many quasi-compact open
  sets `U k`, and `F` is constructible on each `U k`, then `F` is constructible. This is SGA's proof of 2.4 (i): keep the
  parts of `U k` outside `U 0 ∪ … ∪ U (k - 1)`.
* `isConstructibleSheaf_of_iSup_eq_top` (IX 2.4 (ii)): the same for any open covering of a quasi-compact quasi-separated
  `X`.
* `isConstructibleSheaf_iff_forall_affineOpens` (IX 2.3, 2.4 (i)): on a quasi-compact quasi-separated scheme, SGA's
  definition agrees with `IsConstructibleSheaf`.
* `isConstructibleSheaf_etalePullback_ι_of_forall_affineOpens`: on any scheme, a sheaf which is constructible in SGA's
  sense is constructible on each quasi-compact quasi-separated open set.

For Stacks' notion (`IsConstructibleEtaleSetSheaf`, sheaves with values in `Type (u + 1)`, SGA's definition on any
scheme), IX 2.4 (ii) is `isConstructible_iff_forall_openCover` in `ConstructibleSetsFunctoriality`. This file gives it for
the repository's `IsConstructibleSheaf` (values in `Type u`), which is the notion used in SGA 1 XIII and in XIV.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry
open AlgebraicGeometry.Scheme (etalePullback etalePullbackComp IsConstructibleSheaf IsLocallyConstantFiniteSheaf)
open SGA.SGA1.ExposeXIII (isConstructibleSheaf_etalePullback)

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA4.ExposeIX

variable {X : Scheme.{u}}

/-- A finite partition indexed by any finite type, instead of `Fin n`, is enough for `IsConstructibleSheaf`. -/
lemma isConstructibleSheaf_of_finite_partition {ι : Type} [Finite ι] {Z : ι → Scheme.{u}} (i : ∀ a, Z a ⟶ X)
    (hi : ∀ a, IsImmersion (i a)) (hc : ∀ a, Topology.IsConstructible (Set.range (i a)))
    (hd : Pairwise fun a b ↦ Disjoint (Set.range (i a)) (Set.range (i b)))
    (hcov : (⋃ a, Set.range (i a)) = Set.univ) {F : Sheaf X.smallEtaleTopology (Type u)}
    (hF : ∀ a, IsLocallyConstantFiniteSheaf ((etalePullback (i a)).obj F)) : IsConstructibleSheaf F := by
  obtain ⟨N, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  refine ⟨N, fun b ↦ Z (e.symm b), fun b ↦ i (e.symm b), fun b ↦ hi _, fun b ↦ hc _,
    fun b b' h ↦ hd (e.symm.injective.ne h), ?_, fun b ↦ hF _⟩
  rw [← hcov]
  exact e.symm.surjective.iUnion_comp (fun a ↦ Set.range (i a))

/-- Cut an immersion `i : Z ⟶ X` down to the part of its image outside an open set `W`: there is a closed subscheme
`t : T ⟶ Z` such that the image of `T` in `X` is `i(Z) \ W`. -/
lemma exists_isClosedImmersion_range_comp_eq_diff {Z : Scheme.{u}} (i : Z ⟶ X) (W : X.Opens) :
    ∃ (T : Scheme.{u}) (t : T ⟶ Z), IsClosedImmersion t ∧ Set.range (t ≫ i) = Set.range i \ W := by
  let C : TopologicalSpace.Closeds Z := ⟨((i ⁻¹ᵁ W : Z.Opens) : Set Z)ᶜ, (i ⁻¹ᵁ W).2.isClosed_compl⟩
  let J := Scheme.IdealSheafData.vanishingIdeal C
  refine ⟨J.subscheme, J.subschemeι, inferInstance, ?_⟩
  have hr : Set.range J.subschemeι = ((i ⁻¹ᵁ W : Z.Opens) : Set Z)ᶜ := by
    rw [Scheme.IdealSheafData.range_subschemeι, Scheme.IdealSheafData.coe_support_vanishingIdeal]
    rfl
  rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp, hr]
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨⟨z, rfl⟩, hz⟩
  · rintro ⟨⟨z, rfl⟩, hz⟩
    exact ⟨z, hz, rfl⟩

/-- IX.2.4 (i), the gluing step: let `X` be quasi-separated and covered by finitely many quasi-compact open sets `U k`.
If the restriction of a sheaf of sets `F` to each `U k` is constructible, then `F` is constructible.

SGA states it for an affine covering of a quasi-compact quasi-separated `X`; here the open sets need only be
quasi-compact. -/
theorem isConstructibleSheaf_of_isCompact_cover [QuasiSeparatedSpace X] {m : ℕ} (U : Fin m → X.Opens)
    (hU : ∀ k, IsCompact (U k : Set X)) (hcov : ⋃ k, (U k : Set X) = Set.univ)
    {F : Sheaf X.smallEtaleTopology (Type u)}
    (hF : ∀ k, IsConstructibleSheaf ((etalePullback (U k).ι).obj F)) : IsConstructibleSheaf F := by
  choose n Z i hi hc hd hcov' hlc using hF
  -- `W k` is the union of the open sets before `U k`.
  let W (k : Fin m) : Set X := ⋃ (l : Fin m) (_ : l < k), (U l : Set X)
  have hWo (k : Fin m) : IsOpen (W k) := isOpen_biUnion fun l _ ↦ (U l).2
  have hWc (k : Fin m) : IsCompact (W k) :=
    Set.Finite.isCompact_biUnion (s := {l : Fin m | l < k}) (Set.toFinite _) fun l _ ↦ hU l
  have hmem (k : Fin m) (y : U k) : (U k).ι y ∈ (U k : Set X) := by
    rw [← Scheme.Opens.range_ι]
    exact ⟨y, rfl⟩
  choose T t ht hr using fun (a : Σ k, Fin (n k)) ↦
    exists_isClosedImmersion_range_comp_eq_diff (i a.1 a.2 ≫ (U a.1).ι) ⟨W a.1, hWo a.1⟩
  let p (a : Σ k, Fin (n k)) : T a ⟶ X := t a ≫ i a.1 a.2 ≫ (U a.1).ι
  have hrange (a : Σ k, Fin (n k)) : Set.range (p a) = (U a.1).ι '' Set.range (i a.1 a.2) \ W a.1 := by
    change Set.range (t a ≫ i a.1 a.2 ≫ (U a.1).ι) = _
    rw [hr a, Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp]
    rfl
  refine isConstructibleSheaf_of_finite_partition p (fun a ↦ ?_) (fun a ↦ ?_) ?_ ?_ (fun a ↦ ?_)
  · have := hi a.1 a.2
    have := ht a
    dsimp only [p]
    infer_instance
  · rw [hrange]
    have hUrc : IsRetrocompact (Set.range (U a.1).ι) := by
      rw [Scheme.Opens.range_ι]
      exact (hU a.1).isRetrocompact (U a.1).2
    exact ((hc a.1 a.2).image_of_isOpenEmbedding (U a.1).ι.isOpenEmbedding hUrc).sdiff
      ((hWc a.1).isConstructible (hWo a.1))
  · rintro ⟨k, j⟩ ⟨k', j'⟩ hne
    refine Set.disjoint_left.2 fun x hx hx' ↦ hne ?_
    rw [hrange] at hx hx'
    obtain ⟨⟨y, hy, rfl⟩, hxW⟩ := hx
    obtain ⟨⟨y', hy', hyy⟩, hxW'⟩ := hx'
    have hkk : k = k' := by
      rcases lt_trichotomy k k' with h | h | h
      · exact (hxW' (Set.mem_iUnion₂.2 ⟨k, h, hmem k y⟩)).elim
      · exact h
      · exact (hxW (Set.mem_iUnion₂.2 ⟨k', h, hyy ▸ hmem k' y'⟩)).elim
    subst hkk
    have hyy' : y' = y := (U k).ι.isOpenEmbedding.injective hyy
    subst hyy'
    have hjj : j = j' := by
      by_contra h
      exact Set.disjoint_left.1 (hd k h) hy hy'
    subst hjj
    rfl
  · refine Set.eq_univ_of_forall fun x ↦ ?_
    have hx : ∃ k, x ∈ (U k : Set X) := Set.mem_iUnion.1 (hcov ▸ Set.mem_univ x)
    obtain ⟨k, hk, hmin⟩ := WellFounded.has_min wellFounded_lt {k | x ∈ (U k : Set X)} hx
    have hxk : x ∈ Set.range (U k).ι := by rwa [Scheme.Opens.range_ι]
    obtain ⟨y, rfl⟩ := hxk
    have hy : y ∈ ⋃ j, Set.range (i k j) := (hcov' k).symm ▸ Set.mem_univ y
    obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hy
    refine Set.mem_iUnion.2 ⟨⟨k, j⟩, ?_⟩
    rw [hrange]
    refine ⟨⟨y, hj, rfl⟩, fun hW ↦ ?_⟩
    obtain ⟨l, hl, hxl⟩ := Set.mem_iUnion₂.1 hW
    exact hmin l hxl hl
  · exact ((hlc a.1 a.2).etalePullback (t a)).of_iso
      ((etalePullback (t a)).mapIso ((etalePullbackComp (i a.1 a.2) (U a.1).ι).app F) ≪≫
        (etalePullbackComp (t a) (i a.1 a.2 ≫ (U a.1).ι)).app F)

/-- IX.2.4 (ii): let `X` be quasi-compact and quasi-separated, and `(U k)` an open covering of `X`. If the restriction
of a sheaf of sets `F` to each `U k` is constructible, then `F` is constructible.

SGA's `X` is any scheme, with SGA's definition of constructible (on each affine open set); see
`isConstructibleSheaf_iff_forall_affineOpens` for the comparison of the two definitions. -/
theorem isConstructibleSheaf_of_iSup_eq_top [CompactSpace X] [QuasiSeparatedSpace X] {ι : Type*} (U : ι → X.Opens)
    (hU : iSup U = ⊤) {F : Sheaf X.smallEtaleTopology (Type u)}
    (hF : ∀ k, IsConstructibleSheaf ((etalePullback (U k).ι).obj F)) : IsConstructibleSheaf F := by
  have hV (x : X) : ∃ V : X.Opens, IsAffineOpen V ∧ x ∈ V ∧
      IsConstructibleSheaf ((etalePullback V.ι).obj F) := by
    have hx : x ∈ iSup U := hU.symm ▸ TopologicalSpace.Opens.mem_top x
    obtain ⟨k, hk⟩ := TopologicalSpace.Opens.mem_iSup.1 hx
    obtain ⟨V, hV, hxV, hVU⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.1 X.isBasis_affineOpens hk
    change X.Opens at V
    refine ⟨V, hV, hxV, ?_⟩
    exact (isConstructibleSheaf_etalePullback (X.homOfLE hVU) (hF k)).of_iso
      ((etalePullbackComp (X.homOfLE hVU) (U k).ι).app F ≪≫ eqToIso (by rw [Scheme.homOfLE_ι]))
  choose V hVa hxV hVF using hV
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun x ↦ (V x : Set X)) (fun x ↦ (V x).2)
    (fun x _ ↦ Set.mem_iUnion.2 ⟨x, hxV x⟩)
  refine isConstructibleSheaf_of_isCompact_cover (fun a : Fin s.card ↦ V (s.equivFin.symm a))
    (fun a ↦ (hVa _).isCompact) ?_ (fun a ↦ hVF _)
  refine Set.eq_univ_of_forall fun x ↦ ?_
  obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.1 (hs (Set.mem_univ x))
  exact Set.mem_iUnion.2 ⟨s.equivFin ⟨y, hy⟩, by simpa using hxy⟩

/-- IX.2.3 and IX.2.4 (i): on a quasi-compact quasi-separated scheme `X`, SGA's definition of a constructible sheaf of
sets (constructible on each affine open set) agrees with the repository's `IsConstructibleSheaf` (one finite partition of
the whole of `X`). -/
theorem isConstructibleSheaf_iff_forall_affineOpens [CompactSpace X] [QuasiSeparatedSpace X]
    {F : Sheaf X.smallEtaleTopology (Type u)} :
    IsConstructibleSheaf F ↔ ∀ U : X.affineOpens, IsConstructibleSheaf ((etalePullback U.1.ι).obj F) :=
  ⟨fun h _ ↦ isConstructibleSheaf_etalePullback _ h,
    fun h ↦ isConstructibleSheaf_of_iSup_eq_top (fun U : X.affineOpens ↦ U.1) (iSup_affineOpens_eq_top X) h⟩

/-- IX.2.4 (ii), any scheme `X`: if `F` is constructible on each affine open set of `X` (SGA's definition IX 2.3), then
`F` is constructible on each quasi-compact quasi-separated open set `W` of `X`. -/
theorem isConstructibleSheaf_etalePullback_ι_of_forall_affineOpens {W : X.Opens} [CompactSpace W]
    [QuasiSeparatedSpace W] {F : Sheaf X.smallEtaleTopology (Type u)}
    (hF : ∀ U : X.affineOpens, IsConstructibleSheaf ((etalePullback U.1.ι).obj F)) :
    IsConstructibleSheaf ((etalePullback W.ι).obj F) := by
  refine isConstructibleSheaf_of_iSup_eq_top (fun U : W.toScheme.affineOpens ↦ U.1)
    (iSup_affineOpens_eq_top W.toScheme) fun U ↦ ?_
  have hU : IsAffineOpen (W.ι ''ᵁ U.1) := U.2.image_of_isOpenImmersion W.ι
  exact (isConstructibleSheaf_etalePullback (W.ι.isoImage U.1).hom (hF ⟨_, hU⟩)).of_iso
    ((etalePullbackComp _ _).app F ≪≫ eqToIso (by rw [Scheme.Hom.isoImage_hom_ι]) ≪≫
      ((etalePullbackComp U.1.ι W.ι).app F).symm)

end SGA.SGA4.ExposeIX
