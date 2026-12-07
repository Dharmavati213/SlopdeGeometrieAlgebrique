/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeVIII.MorphismDescent
import SGA.SGA3.ExposeIX.Definitions

/-!
# SGA 3, Exposé IX, 2.1 and 2.2

Let `G` be a group of multiplicative type over `S`.

* 2.1 a)–e): flatness, affineness, finiteness, integrality, smoothness of `G`, read on its types.
* 2.2: if `G` is of finite type and `n ≠ 0`, the kernel of `x ↦ x ^ n` is a finite group of multiplicative type.
* `IsMultiplicativeType.hom_of_forall_diagonalizable`: a property of morphisms which is local for the fpqc topology
  on the target holds for `G ⟶ S` if it holds for the diagonalizable groups `G_T` over the `S`-schemes `T`.
-/

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open MonObj SGA.SGA3.ExposeVIII

namespace SGA.SGA3.ExposeIX

variable {S : Scheme.{u}} {G H : Grp (Over S)}

section General

/-- The base change of a group scheme, as a cartesian square. -/
lemma isPullback_baseChange (G : Grp (Over S)) {T : Scheme.{u}} (f : T ⟶ S) :
    IsPullback (pullback.fst G.X.hom f) ((GroupScheme.baseChange f).obj G).X.hom G.X.hom f :=
  IsPullback.of_hasPullback _ _

lemma hom_iff_of_iso (P : MorphismProperty Scheme.{u}) [P.RespectsIso] (e : G ≅ H) :
    P G.X.hom ↔ P H.X.hom := by
  have h : ((Grp.forget _).mapIso e).hom.left ≫ H.X.hom = G.X.hom := Over.w _
  rw [← h]
  exact (MorphismProperty.cancel_left_of_respectsIso P ((Over.forget S).mapIso
    ((Grp.forget _).mapIso e)).hom H.X.hom)

lemma IsSplitBy.hom_iff (P : MorphismProperty Scheme.{u}) [P.RespectsIso] {M : Type u} [CommGroup M]
    (h : IsSplitBy G M) : P G.X.hom ↔ P (diagonalizableGroup S M).hom := by
  obtain ⟨e⟩ := h
  exact hom_iff_of_iso P e

variable {P : MorphismProperty Scheme.{u}}

/-- Let `P` be a property of morphisms which is local on the target for the fpqc topology. A morphism `u` of
`S`-schemes has the property `P` if it has it locally on `S` for the fpqc topology. -/
theorem of_fpqc_local [IsZariskiLocalAtTarget P]
    [P.DescendsAlong (@Surjective ⊓ @Flat ⊓ @QuasiCompact)] {X Y : Over S} (u : X ⟶ Y)
    (h : ∀ s : S, ∃ (U : S.Opens) (S' : Scheme.{u}) (f : S' ⟶ U), s ∈ U ∧ Flat f ∧ Surjective f ∧
      QuasiCompact f ∧ P ((Over.pullback (f ≫ U.ι)).map u).left) : P u.left := by
  choose U S' f hs h1 h2 h3 hP using h
  refine (IsZariskiLocalAtTarget.iff_of_iSup_eq_top (P := P) (fun s ↦ Y.hom ⁻¹ᵁ U s)
    (top_unique fun y _ ↦ TopologicalSpace.Opens.mem_iSup.mpr ⟨Y.hom y, hs _⟩)).mpr fun s ↦ ?_
  have hY : IsPullback (pullback.fst Y.hom (f s ≫ (U s).ι)) (pullback.snd Y.hom (f s ≫ (U s).ι))
      Y.hom (f s ≫ (U s).ι) := .of_hasPullback _ _
  have hq := hY.of_right' (isPullback_morphismRestrict Y.hom (U s)).flip
  set q := (isPullback_morphismRestrict Y.hom (U s)).flip.lift (pullback.fst Y.hom (f s ≫ (U s).ι))
    (pullback.snd Y.hom (f s ≫ (U s).ι) ≫ f s) (by rw [hY.w, Category.assoc]) with hqdef
  have hqι : q ≫ (Y.hom ⁻¹ᵁ U s).ι = pullback.fst Y.hom (f s ≫ (U s).ι) :=
    (isPullback_morphismRestrict Y.hom (U s)).flip.lift_fst _ _ _
  have hu := isPullback_pullback_map_left (f s ≫ (U s).ι) u
  rw [← hqι] at hu
  have hu' := hu.of_right' (isPullback_morphismRestrict u.left (Y.hom ⁻¹ᵁ U s)).flip
  refine MorphismProperty.of_isPullback_of_descendsAlong (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact)
    hu'.flip ⟨⟨?_, ?_⟩, ?_⟩ (hP s)
  · exact MorphismProperty.of_isPullback (P := @Surjective) hq.flip (h2 s)
  · exact MorphismProperty.of_isPullback (P := @Flat) hq.flip (h1 s)
  · exact MorphismProperty.of_isPullback (P := @QuasiCompact) hq.flip (h3 s)

/-- A property of morphisms which is local for the fpqc topology on the target holds for `G ⟶ S` if it holds for
the diagonalizable groups `G_T` over the nonempty `S`-schemes `T`. -/
theorem IsMultiplicativeType.hom_of_forall_diagonalizable [IsZariskiLocalAtTarget P]
    [P.DescendsAlong (@Surjective ⊓ @Flat ⊓ @QuasiCompact)] (h : IsMultiplicativeType G)
    (hP : ∀ (T : Scheme.{u}) (f : T ⟶ S) (M : Type u) [CommGroup M] [Nonempty T],
      IsSplitBy ((GroupScheme.baseChange f).obj G) M → P (diagonalizableGroup T M).hom) :
    P G.X.hom := by
  have key : P (toUnit G.X).left := of_fpqc_local (toUnit G.X) fun s ↦ by
    obtain ⟨U, S', f, hs, h1, h2, h3, M, _, hM⟩ := h s
    have : Nonempty S' := by
      obtain ⟨y, -⟩ := f.surjective ⟨s, hs⟩
      exact ⟨y⟩
    refine ⟨U, S', f, hs, h1, h2, h3, ?_⟩
    have h4 := (IsSplitBy.hom_iff P hM).mpr (hP S' (f ≫ U.ι) M hM)
    have h5 : IsIso ((Over.pullback (f ≫ U.ι)).obj (𝟙_ (Over S))).hom :=
      inferInstanceAs (IsIso (pullback.snd (𝟙 S) (f ≫ U.ι)))
    have h6 : ((Over.pullback (f ≫ U.ι)).map (toUnit G.X)).left ≫
        ((Over.pullback (f ≫ U.ι)).obj (𝟙_ (Over S))).hom =
          ((GroupScheme.baseChange (f ≫ U.ι)).obj G).X.hom := Over.w _
    rw [← h6] at h4
    exact (P.cancel_right_of_respectsIso _ _).mp h4
  exact key

/-- If `P` is stable under base change and holds for `G ⟶ S`, it holds for the group `D_T(M)`, as soon as
`G_T` is isomorphic to it. -/
lemma IsSplitBy.of_hom [P.IsStableUnderBaseChange] {T : Scheme.{u}} {f : T ⟶ S} {M : Type u}
    [CommGroup M] (h : IsSplitBy ((GroupScheme.baseChange f).obj G) M) (hG : P G.X.hom) :
    P (diagonalizableGroup T M).hom :=
  (h.hom_iff P).mp (MorphismProperty.of_isPullback (isPullback_baseChange G f) hG)

/-- If `P` is stable under base change and holds for `G ⟶ S`, it holds for the group `D_k(M)` over some field
`k`, if `G` is of type `M` at some point. -/
lemma HasType.exists_of_hom [P.IsStableUnderBaseChange] {s : S} {M : Type u} [CommGroup M]
    (h : HasType G s M) (hG : P G.X.hom) : ∃ (k : Type u) (_ : Field k) (x : Spec (.of k) ⟶ S),
      s ∈ Set.range x ∧ P (diagonalizableGroup (Spec (.of k)) M).hom := by
  obtain ⟨k, _, x, hx, hM⟩ := h
  exact ⟨k, _, x, hx, hM.of_hom hG⟩

/-- A property of morphisms, local for the fpqc topology on the target and stable under base change, whose truth
for `D_T(M)` (with `T` nonempty) depends only on `M`, can be read on the types of `G`. -/
theorem IsMultiplicativeType.hom_iff_forall_hasType [IsZariskiLocalAtTarget P]
    [P.DescendsAlong (@Surjective ⊓ @Flat ⊓ @QuasiCompact)] [P.IsStableUnderBaseChange]
    (h : IsMultiplicativeType G) {Q : ∀ (M : Type u) [CommGroup M], Prop}
    (hQ : ∀ (T : Scheme.{u}) [Nonempty T] (M : Type u) [CommGroup M],
      P (diagonalizableGroup T M).hom ↔ Q M) :
    P G.X.hom ↔ ∀ (s : S) (M : Type u) [CommGroup M], HasType G s M → Q M := by
  refine ⟨fun hG s M _ hM ↦ ?_, fun hG ↦ h.hom_of_forall_diagonalizable fun T f M _ _ hM ↦ ?_⟩
  · obtain ⟨k, _, x, ⟨a, -⟩, hk⟩ := hM.exists_of_hom hG
    have : Nonempty (Spec (.of k)) := ⟨a⟩
    exact (hQ _ M).mp hk
  · exact (hQ T M).mpr (hG _ M (hM.hasType (Classical.arbitrary T)))

end General

set_option backward.isDefEq.respectTransparency.types false

section Proposition21

variable (h : IsMultiplicativeType G)

include h

/-- IX.2.1 a): a group of multiplicative type is flat over the base. -/
theorem IsMultiplicativeType.flat : Flat G.X.hom :=
  h.hom_of_forall_diagonalizable fun _ _ _ _ _ _ ↦ inferInstance

/-- IX.2.1 a): a group of multiplicative type is surjective over the base. -/
theorem IsMultiplicativeType.surjective : Surjective G.X.hom :=
  h.hom_of_forall_diagonalizable fun _ _ _ _ _ _ ↦ inferInstance

/-- IX.2.1 a): a group of multiplicative type is affine over the base. -/
theorem IsMultiplicativeType.isAffineHom : IsAffineHom G.X.hom :=
  h.hom_of_forall_diagonalizable fun _ _ _ _ _ _ ↦ inferInstance

/-- IX.2.1 b): `G` is locally of finite type over `S` iff all its types are finitely generated groups. (`G` is
affine over `S`, so "of finite type" is the same.) -/
theorem IsMultiplicativeType.locallyOfFiniteType_iff : LocallyOfFiniteType G.X.hom ↔
    ∀ (s : S) (M : Type u) [CommGroup M], HasType G s M → Group.FG M :=
  h.hom_iff_forall_hasType fun T _ M _ ↦ locallyOfFiniteType_diagonalizableGroup_iff T M

/-- IX.2.1 b): `G` is locally of finite presentation over `S` iff all its types are finitely generated groups.
(`G` is affine over `S`, so "of finite presentation" is the same.) -/
theorem IsMultiplicativeType.locallyOfFinitePresentation_iff : LocallyOfFinitePresentation G.X.hom ↔
    ∀ (s : S) (M : Type u) [CommGroup M], HasType G s M → Group.FG M :=
  h.hom_iff_forall_hasType fun T _ M _ ↦ locallyOfFinitePresentation_diagonalizableGroup_iff T M

/-- IX.2.1 b): for groups of multiplicative type, "of finite type" implies "of finite presentation". -/
theorem IsMultiplicativeType.locallyOfFinitePresentation [LocallyOfFiniteType G.X.hom] :
    LocallyOfFinitePresentation G.X.hom :=
  h.locallyOfFinitePresentation_iff.mpr (h.locallyOfFiniteType_iff.mp inferInstance)

/-- IX.2.1 c): `G` is finite over `S` iff all its types are finite groups. -/
theorem IsMultiplicativeType.isFinite_iff : IsFinite G.X.hom ↔
    ∀ (s : S) (M : Type u) [CommGroup M], HasType G s M → Finite M :=
  h.hom_iff_forall_hasType fun T _ M _ ↦ isFinite_diagonalizableGroup_iff T M

/-- IX.2.1 c'): `G` is integral over `S` iff all its types are torsion groups. -/
theorem IsMultiplicativeType.isIntegralHom_iff : IsIntegralHom G.X.hom ↔
    ∀ (s : S) (M : Type u) [CommGroup M], HasType G s M → IsMulTorsion M :=
  h.hom_iff_forall_hasType fun T _ M _ ↦ isIntegralHom_diagonalizableGroup_iff T M

/-- IX.2.1 d): `G` is the unit group iff all its types are trivial. -/
theorem IsMultiplicativeType.isIso_iff : IsIso G.X.hom ↔
    ∀ (s : S) (M : Type u) [CommGroup M], HasType G s M → Subsingleton M :=
  h.hom_iff_forall_hasType (P := MorphismProperty.isomorphisms Scheme.{u})
    fun T _ M _ ↦ isIso_diagonalizableGroup_iff T M

/-- IX.2.1 e): `G` is smooth over `S` iff its type at every `s` is a finitely generated group whose torsion
subgroup has order prime to the characteristic of the residue field of `s`. -/
theorem IsMultiplicativeType.smooth_iff : Smooth G.X.hom ↔
    ∀ (s : S) (M : Type u) [CommGroup M], HasType G s M → Group.FG M ∧
      (Nat.card (CommGroup.torsion M) : S.residueField s) ≠ 0 := by
  refine ⟨fun hG s M _ hM ↦ ?_,
    fun hG ↦ h.hom_of_forall_diagonalizable (P := @Smooth) fun T f M _ _ hM ↦ ?_⟩
  · obtain ⟨k, _, x, ⟨a, rfl⟩, hk⟩ := hM.exists_of_hom hG
    have : Nonempty (Spec (.of k)) := ⟨a⟩
    obtain ⟨h1, h2⟩ := (smooth_diagonalizableGroup_iff _ M).mp hk
    refine ⟨h1, fun h0 ↦ h2 a ?_⟩
    have := congrArg (x.residueFieldMap a).hom h0
    rwa [map_natCast, map_zero] at this
  · refine (smooth_diagonalizableGroup_iff T M).mpr
      ⟨(hG _ M (hM.hasType (Classical.arbitrary T))).1, fun t h0 ↦ (hG _ M (hM.hasType t)).2 ?_⟩
    refine (f.residueFieldMap t).hom.injective ?_
    rwa [map_natCast, map_zero]

end Proposition21

/-- The base change of the map `x ↦ x ^ n` of `G` is the map `x ↦ x ^ n` of the base change. -/
lemma pullback_map_pow {T : Scheme.{u}} (f : T ⟶ S) (n : ℕ) :
    (Over.pullback f).map ((𝟙 G.X) ^ n) = (𝟙 ((GroupScheme.baseChange f).obj G).X) ^ n := by
  have h := map_pow (Functor.homMonoidHom (X := G.X) (M := G.X) (Over.pullback f)) (𝟙 G.X) n
  rw [Functor.homMonoidHom_apply, Functor.homMonoidHom_apply, CategoryTheory.Functor.map_id] at h
  exact h

end SGA.SGA3.ExposeIX
