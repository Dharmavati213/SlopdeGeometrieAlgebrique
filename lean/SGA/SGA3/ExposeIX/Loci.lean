/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeIX.Kernels
import SGA.SGA3.ExposeVIII.Exactness

/-!
# SGA 3, Exposé IX, 2.9: where a homomorphism is a monomorphism, faithfully flat, or an isomorphism

Let `u : G ⟶ H` be a homomorphism of groups of multiplicative type, with `H` of finite type. The points `s ∈ S` such that
the homomorphism `u_s` of the fibres is a monomorphism (resp. faithfully flat, resp. an isomorphism) form an open and
closed subset of `S`, and the restriction of `u` to this subset is a monomorphism (resp. faithfully flat, resp. an
isomorphism).

SGA assumes that both groups are of finite type. Only `H` has to be.
-/

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open MonObj SGA.SGA3.ExposeVIII GroupScheme

namespace SGA.SGA3.ExposeIX

variable {S : Scheme.{u}} {G H K : Grp (Over S)}

section Diagonalizable

variable {M N : Type u} [CommGroup M] [CommGroup N]

lemma mono_diagonalizableMap_iff [Nonempty S] (v : N →* M) :
    Mono (diagonalizableMap S v).left ↔ Function.Surjective v := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · refine ExposeVIII.surjective_of_mono (S := S) fun T χ χ' hχ ↦ ?_
    refine (diagonalizableGroupPoints T.unop).symm.injective ?_
    have : Mono ((Over.forget S).map (diagonalizableMap S v)) := h
    have : Mono (diagonalizableMap S v) := (Over.forget S).mono_of_mono_map this
    rw [← cancel_mono (diagonalizableMap S v)]
    refine (diagonalizableGroupPoints T.unop).injective ?_
    refine (diagonalizableGroupPoints_diagonalizableMap v _).trans (Eq.trans ?_
      (diagonalizableGroupPoints_diagonalizableMap v _).symm)
    refine (congrArg (fun χ ↦ MonoidHom.comp χ v) (MulEquiv.apply_symm_apply (diagonalizableGroupPoints T.unop)
      (show M →* Γ(T.unop.left, ⊤)ˣ from χ))).trans (Eq.trans ?_ (congrArg (fun χ ↦ MonoidHom.comp χ v)
        (MulEquiv.apply_symm_apply (diagonalizableGroupPoints T.unop)
          (show M →* Γ(T.unop.left, ⊤)ˣ from χ'))).symm)
    exact hχ
  · have := isClosedImmersion_diagonalizableMap S h
    infer_instance

lemma isIso_diagonalizableMap_iff [Nonempty S] (v : N →* M) :
    IsIso (diagonalizableMap S v).left ↔ Function.Bijective v := by
  refine ⟨fun h ↦ ⟨?_, (mono_diagonalizableMap_iff (S := S) v).mp inferInstance⟩, fun h ↦ ?_⟩
  · exact injective_iff_flat_surjective_diagonalizableMap (S := S).mpr ⟨inferInstance, inferInstance⟩
  · let e : N ≃* M := MulEquiv.ofBijective v h
    have h1 {A : Type u} [CommGroup A] : diagonalizableMap S (MonoidHom.id A) = 𝟙 _ := by
      refine (Category.id_comp _).symm.trans ((diagonalizableGroupPoints _).injective ?_)
      rw [diagonalizableGroupPoints_diagonalizableMap, MonoidHom.comp_id]
    have h2 : e.toMonoidHom = v := rfl
    have : IsIso (diagonalizableMap S v) := ⟨diagonalizableMap S e.symm.toMonoidHom, by
      rw [← diagonalizableMap_comp, ← h2, ← h1]
      congr 1
      ext x
      exact e.apply_symm_apply x, by
      rw [← diagonalizableMap_comp, ← h2, ← h1]
      congr 1
      ext x
      exact e.symm_apply_apply x⟩
    exact inferInstanceAs (IsIso ((Over.forget S).map (diagonalizableMap S v)))

end Diagonalizable

section Locus

/-- The homomorphism `u_s` of the fibres at `s` of a homomorphism `u`. -/
noncomputable abbrev fibreMap (u : G ⟶ H) (s : S) :
    (GroupScheme.baseChange (S.fromSpecResidueField s)).obj G ⟶
      (GroupScheme.baseChange (S.fromSpecResidueField s)).obj H :=
  (GroupScheme.baseChange (S.fromSpecResidueField s)).map u

variable {P : MorphismProperty Scheme.{u}}

/-- Transitivity of base change, for a property of a homomorphism. -/
lemma baseChange_comp_iff [P.RespectsIso] (u : G ⟶ H) {T T' : Scheme.{u}} (f : T ⟶ S) (g : T' ⟶ T) {k : T' ⟶ S}
    (hk : g ≫ f = k) : P ((GroupScheme.baseChange k).map u).hom.hom.left ↔
      P ((GroupScheme.baseChange g).map ((GroupScheme.baseChange f).map u)).hom.hom.left := by
  subst hk
  refine hom_left_iff_of_iso P (baseChangeComp f g G) (baseChangeComp f g H) ?_
  rw [← Category.assoc, Iso.eq_comp_inv]
  exact baseChangeComp_naturality f g u

lemma baseChange_left [P.IsStableUnderBaseChange] (u : G ⟶ H) {T : Scheme.{u}} (f : T ⟶ S)
    (h : P u.hom.hom.left) : P ((GroupScheme.baseChange f).map u).hom.hom.left :=
  MorphismProperty.of_isPullback (isPullback_pullback_map_left f u.hom.hom) h

/-- A property which is local for the fpqc topology can be checked after a faithfully flat quasi-compact base change. -/
lemma baseChange_left_iff [P.IsStableUnderBaseChange] [P.DescendsAlong (@Surjective ⊓ @Flat ⊓ @QuasiCompact)]
    (u : G ⟶ H) {T : Scheme.{u}} (f : T ⟶ S) [Flat f] [Surjective f] [QuasiCompact f] :
    P ((GroupScheme.baseChange f).map u).hom.hom.left ↔ P u.hom.hom.left := by
  refine ⟨fun h ↦ ?_, baseChange_left u f⟩
  have hH : IsPullback (pullback.fst H.X.hom f) (pullback.snd H.X.hom f) H.X.hom f := .of_hasPullback _ _
  refine MorphismProperty.of_isPullback_of_descendsAlong (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact)
    (isPullback_pullback_map_left f u.hom.hom).flip ⟨⟨?_, ?_⟩, ?_⟩ h
  · exact MorphismProperty.of_isPullback (P := @Surjective) hH.flip ‹_›
  · exact MorphismProperty.of_isPullback (P := @Flat) hH.flip ‹_›
  · exact MorphismProperty.of_isPullback (P := @QuasiCompact) hH.flip ‹_›

/-- The property of the fibre at `f t` can be read at `t`. -/
lemma fibreMap_iff [P.IsStableUnderBaseChange] [P.DescendsAlong (@Surjective ⊓ @Flat ⊓ @QuasiCompact)]
    (u : G ⟶ H) {T : Scheme.{u}} (f : T ⟶ S) (t : T) :
    P (fibreMap u (f t)).hom.hom.left ↔
      P (fibreMap ((GroupScheme.baseChange f).map u) t).hom.hom.left := by
  have e1 := baseChange_comp_iff (P := P) u f (T.fromSpecResidueField t)
    (k := Spec.map (f.residueFieldMap t) ≫ S.fromSpecResidueField (f t))
    (Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField _ _).symm
  have e2 := baseChange_comp_iff (P := P) u (S.fromSpecResidueField (f t)) (Spec.map (f.residueFieldMap t)) rfl
  have : Surjective (Spec.map (f.residueFieldMap t)) :=
    ⟨fun x ↦ ⟨IsLocalRing.closedPoint (T.residueField t), Subsingleton.elim (α := PrimeSpectrum _) _ _⟩⟩
  have : Flat (Spec.map (f.residueFieldMap t)) :=
    Flat.SpecMap_iff.mpr (RingHom.Flat.of_isField (Field.toIsField _) _)
  exact (baseChange_left_iff _ (Spec.map (f.residueFieldMap t))).symm.trans (e2.symm.trans e1)

variable [IsZariskiLocalAtTarget P] [P.DescendsAlong (@Surjective ⊓ @Flat ⊓ @QuasiCompact)] [P.IsStableUnderBaseChange]
  {Q : ∀ {M N : Type u} [CommGroup M] [CommGroup N], (N →* M) → Prop}

/-- Let `P` be a property of morphisms, local on the target for the fpqc topology and stable under base change, whose truth
for `D_T(v)` (with `T` nonempty) depends only on `v`. The points `s` such that `u_s` has the property `P` form an open and
closed subset. -/
theorem isClopen_fibreMap (hQ : ∀ (T : Scheme.{u}) [Nonempty T] {M N : Type u} [CommGroup M] [CommGroup N] (v : N →* M),
      P (diagonalizableMap T v).left ↔ Q v)
    (hG : IsMultiplicativeType G) (hH : IsMultiplicativeType H) [LocallyOfFiniteType H.X.hom] (u : G ⟶ H) :
    IsClopen {s : S | P (fibreMap u s).hom.hom.left} := by
  set Z : Set S := {s : S | P (fibreMap u s).hom.hom.left} with hZ
  have key (s : S) : ∃ U : S.Opens, s ∈ U ∧ IsClopen (U.ι ⁻¹' Z) := by
    obtain ⟨U, S', f, M, N, _, _, hs, h1, h2, h3, hM, hN⟩ := hG.exists_common_splitting hH s
    have : Nonempty S' := by
      obtain ⟨y, -⟩ := f.surjective ⟨s, hs⟩
      exact ⟨y⟩
    have := hN.fg
    refine ⟨U, hs, ?_⟩
    have hloc (x : S') : ∃ (V : S'.Opens) (v : N →* M), x ∈ V ∧ ∀ y ∈ V, (f ≫ U.ι) y ∈ Z ↔ Q v := by
      obtain ⟨V, hx, v, hv⟩ := exists_local_form_of_isSplitBy hM hN
        ((GroupScheme.baseChange (f ≫ U.ι)).map u) x
      refine ⟨V, v, hx, fun y hy ↦ ?_⟩
      obtain ⟨e, e', he⟩ := hv _ (S'.fromSpecResidueField y) (by
        rw [Scheme.range_fromSpecResidueField]
        exact Set.singleton_subset_iff.mpr hy)
      have : Nonempty (Spec (S'.residueField y)) := ⟨IsLocalRing.closedPoint (S'.residueField y)⟩
      exact (fibreMap_iff (P := P) u (f ≫ U.ι) y).trans ((hom_left_iff_of_iso P e e' he).trans (hQ _ v))
    have hpre : IsClopen ((f ≫ U.ι) ⁻¹' Z) := by
      refine ⟨⟨isOpen_iff_forall_mem_open.mpr fun x hx ↦ ?_⟩, isOpen_iff_forall_mem_open.mpr fun x hx ↦ ?_⟩
      · obtain ⟨V, v, hxV, hV⟩ := hloc x
        exact ⟨V, fun y hy hyP ↦ hx ((hV x hxV).mpr ((hV y hy).mp hyP)), V.isOpen, hxV⟩
      · obtain ⟨V, v, hxV, hV⟩ := hloc x
        exact ⟨V, fun y hy ↦ (hV y hy).mpr ((hV x hxV).mp hx), V.isOpen, hxV⟩
    have hq := Flat.isQuotientMap_of_surjective f
    exact ⟨hq.isClosed_preimage.mp hpre.1, hq.isOpen_preimage.mp hpre.2⟩
  refine ⟨⟨isOpen_iff_forall_mem_open.mpr fun s hs ↦ ?_⟩, isOpen_iff_forall_mem_open.mpr fun s hs ↦ ?_⟩
  · obtain ⟨U, hsU, hU⟩ := key s
    refine ⟨U.ι '' (U.ι ⁻¹' Z)ᶜ, ?_, U.ι.isOpenEmbedding.isOpenMap _ hU.1.isOpen_compl, ⟨⟨s, hsU⟩, hs, rfl⟩⟩
    rintro _ ⟨t, ht, rfl⟩
    exact ht
  · obtain ⟨U, hsU, hU⟩ := key s
    refine ⟨U.ι '' (U.ι ⁻¹' Z), ?_, U.ι.isOpenEmbedding.isOpenMap _ hU.2, ⟨⟨s, hsU⟩, hs, rfl⟩⟩
    rintro _ ⟨t, ht, rfl⟩
    exact ht

/-- Let `P` be as in `isClopen_fibreMap`. If all `u_s` have the property `P`, so does `u`. -/
theorem left_of_forall_fibreMap (hQ : ∀ (T : Scheme.{u}) [Nonempty T] {M N : Type u} [CommGroup M] [CommGroup N]
      (v : N →* M), P (diagonalizableMap T v).left ↔ Q v)
    (hG : IsMultiplicativeType G) (hH : IsMultiplicativeType H) [LocallyOfFiniteType H.X.hom] (u : G ⟶ H)
    (h : ∀ s : S, P (fibreMap u s).hom.hom.left) : P u.hom.hom.left := by
  refine hG.hom_left_of_forall hH u fun T f M N _ _ v e e' _ _ he ↦ ?_
  let t : T := Classical.arbitrary T
  have h1 := (fibreMap_iff (P := P) u f t).mp (h (f t))
  rw [he] at h1
  have : Nonempty (Spec (T.residueField t)) := ⟨IsLocalRing.closedPoint (T.residueField t)⟩
  have h2 : P ((GroupScheme.baseChange (T.fromSpecResidueField t)).map (Grp.ofHom (diagonalizableMap T v))).hom.hom.left := by
    refine (hom_left_iff_of_iso P ((GroupScheme.baseChange (T.fromSpecResidueField t)).mapIso e)
      ((GroupScheme.baseChange (T.fromSpecResidueField t)).mapIso e') ?_).mp h1
    simp only [Functor.map_comp, Functor.mapIso_hom, Functor.mapIso_inv]
  rw [baseChange_map_diagonalizableMap] at h2
  exact (hQ T v).mpr ((hQ _ v).mp ((hom_left_iff_of_iso P (baseChangeDiagonalizableGroupIso _)
    (baseChangeDiagonalizableGroupIso _) rfl).mp h2))

/-- Let `P` be as in `isClopen_fibreMap`. The restriction of `u` to the subset where the `u_s` have the property `P` has the
property `P`. -/
theorem left_of_forall_mem (hQ : ∀ (T : Scheme.{u}) [Nonempty T] {M N : Type u} [CommGroup M] [CommGroup N]
      (v : N →* M), P (diagonalizableMap T v).left ↔ Q v)
    (hG : IsMultiplicativeType G) (hH : IsMultiplicativeType H) [LocallyOfFiniteType H.X.hom] (u : G ⟶ H)
    {T : Scheme.{u}} (f : T ⟶ S) (h : ∀ t : T, P (fibreMap u (f t)).hom.hom.left) :
    P ((GroupScheme.baseChange f).map u).hom.hom.left := by
  have : LocallyOfFiniteType ((GroupScheme.baseChange f).obj H).X.hom :=
    MorphismProperty.of_isPullback (isPullback_baseChange H f) ‹_›
  exact left_of_forall_fibreMap hQ (hG.baseChange f) (hH.baseChange f) _
    fun t ↦ (fibreMap_iff (P := P) u f t).mp (h t)

end Locus

set_option backward.isDefEq.respectTransparency.types false

section Proposition29

variable (hG : IsMultiplicativeType G) (hH : IsMultiplicativeType H) [LocallyOfFiniteType H.X.hom] (u : G ⟶ H)
include hG hH

/-- IX.2.9, first case: the points `s` such that `u_s` is a monomorphism form an open and closed subset. (Only `H` has to
be of finite type.) -/
theorem isClopen_mono : IsClopen {s : S | Mono (fibreMap u s).hom.hom.left} :=
  isClopen_fibreMap (P := MorphismProperty.monomorphisms Scheme.{u})
    (fun _ _ _ _ _ _ v ↦ mono_diagonalizableMap_iff v) hG hH u

/-- IX.2.9, first case: over a scheme `T` whose image lies in the subset where `u_s` is a monomorphism, `u_T` is a
monomorphism. -/
theorem mono_of_forall_mono {T : Scheme.{u}} (f : T ⟶ S) (h : ∀ t : T, Mono (fibreMap u (f t)).hom.hom.left) :
    Mono ((GroupScheme.baseChange f).map u).hom.hom.left :=
  left_of_forall_mem (P := MorphismProperty.monomorphisms Scheme.{u})
    (fun _ _ _ _ _ _ v ↦ mono_diagonalizableMap_iff v) hG hH u f h

/-- IX.2.9, second case: the points `s` such that `u_s` is faithfully flat form an open and closed subset. -/
theorem isClopen_flat_surjective :
    IsClopen {s : S | Flat (fibreMap u s).hom.hom.left ∧ Surjective (fibreMap u s).hom.hom.left} :=
  isClopen_fibreMap (P := (@Flat ⊓ @Surjective : MorphismProperty Scheme.{u}))
    (fun _ _ _ _ _ _ _ ↦ injective_iff_flat_surjective_diagonalizableMap.symm) hG hH u

/-- IX.2.9, second case: over a scheme `T` whose image lies in the subset where `u_s` is faithfully flat, `u_T` is
faithfully flat. -/
theorem flat_surjective_of_forall {T : Scheme.{u}} (f : T ⟶ S)
    (h : ∀ t : T, Flat (fibreMap u (f t)).hom.hom.left ∧ Surjective (fibreMap u (f t)).hom.hom.left) :
    Flat ((GroupScheme.baseChange f).map u).hom.hom.left ∧
      Surjective ((GroupScheme.baseChange f).map u).hom.hom.left :=
  left_of_forall_mem (P := (@Flat ⊓ @Surjective : MorphismProperty Scheme.{u}))
    (fun _ _ _ _ _ _ _ ↦ injective_iff_flat_surjective_diagonalizableMap.symm) hG hH u f h

/-- IX.2.9, third case: the points `s` such that `u_s` is an isomorphism form an open and closed subset. -/
theorem isClopen_isIso : IsClopen {s : S | IsIso (fibreMap u s).hom.hom.left} :=
  isClopen_fibreMap (P := MorphismProperty.isomorphisms Scheme.{u})
    (fun _ _ _ _ _ _ v ↦ isIso_diagonalizableMap_iff v) hG hH u

/-- IX.2.9, third case: over a scheme `T` whose image lies in the subset where `u_s` is an isomorphism, `u_T` is an
isomorphism. -/
theorem isIso_of_forall_isIso {T : Scheme.{u}} (f : T ⟶ S)
    (h : ∀ t : T, IsIso (fibreMap u (f t)).hom.hom.left) :
    IsIso ((GroupScheme.baseChange f).map u).hom.hom.left :=
  left_of_forall_mem (P := MorphismProperty.isomorphisms Scheme.{u})
    (fun _ _ _ _ _ _ v ↦ isIso_diagonalizableMap_iff v) hG hH u f h

omit hG hH [LocallyOfFiniteType H.X.hom] in
/-- IX.2.5, for a group `H` of multiplicative type and of finite type: a monomorphism `G ⟶ H` of groups of multiplicative
type is a closed immersion. -/
theorem isClosedImmersion_of_mono_of_isMultiplicativeType (hG : IsMultiplicativeType G)
    (hH : IsMultiplicativeType H) [LocallyOfFiniteType H.X.hom] (u : G ⟶ H) [hu : Mono u.hom.hom.left] :
    IsClosedImmersion u.hom.hom.left := by
  refine hG.hom_left_of_forall hH u fun T f M N _ _ v e e' _ _ he ↦ ?_
  have h1 := baseChange_left (P := MorphismProperty.monomorphisms Scheme.{u}) u f hu
  have h2 := (hom_left_iff_of_iso (MorphismProperty.monomorphisms Scheme.{u}) e e' he).mp h1
  exact isClosedImmersion_diagonalizableMap T ((mono_diagonalizableMap_iff v).mp h2)

end Proposition29

end SGA.SGA3.ExposeIX
