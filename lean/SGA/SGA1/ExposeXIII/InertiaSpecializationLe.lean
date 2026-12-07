/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.InertiaSpecialization
import SGA.SGA1.ExposeXIII.TameKummerConverse

/-!
# SGA 1, Exposé XIII, 2.11: an inertia group maps into an inertia group

Let `X' ⟶ X` be a morphism, for instance the inclusion of a geometric fibre, and `U` an open part of `X`. Let `x'` be a geometric point of `X'`, and `x` a geometric point of `X`,
such that the image of `x'` in `X` is a generization of the point of `x`. Then each inertia group of `π₁(U')` at `x'` maps into an inertia group of `π₁(U)` at `x`
(`exists_isInertiaSubgroupAt_map_le`).

SGA 2.11 says that the image is an inertia group. This is not true in general, if several branches of the divisor `D` meet at the point of `x`, and not all of them pass through
the image of `x'`. For instance, let `S` be the spectrum of an algebraically closed field, `X` the projective plane and `D` the union of three lines in general position. So
`U = 𝔾ₘ × 𝔾ₘ`, and `π₁^tame(U)` is the product of two copies of `∏ ℤ_ℓ`, for the primes `ℓ` different from the characteristic. The inertia group at a point where two lines meet is the whole group. The inertia group at
the generic point of one of these lines is one of the two factors. The specialization map is the identity. SGA's proof uses 5.6, which gives one factor for each branch: so it
is correct if the same number of branches pass through both points. This is the case in 2.12, where the branches do not meet.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry IsLocalRing

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA1.ExposeXIII

open SGA.SGA1.ExposeV LoopInertia

variable {X X' : Scheme.{u}} (e : X' ⟶ X) {U : X.Opens} {Ω₁ Ω₂ : Type u} [Field Ω₁] [IsAlgClosed Ω₁] [Field Ω₂] [IsSepClosed Ω₂]

omit [IsSepClosed Ω₂] in
/-- A geometric point of `X`, whose point is a generization of the point of `a`, lifts to the strict localization at `a`. -/
lemma exists_lift_strictLocalization_of_specializes (x : Spec (.of Ω₁) ⟶ X) (a : Spec (.of Ω₂) ⟶ X) (h : x.imagePoint ⤳ a.imagePoint) :
    ∃ z : Spec (.of Ω₁) ⟶ Spec a.strictLocalization, z ≫ a.fromSpecStrictLocalization = x := by
  let w := a.fromSpecStrictLocalization
  have hw : w (closedPoint a.strictLocalization) = a.imagePoint := a.fromSpecStrictLocalization_closedPoint
  have h' : x.imagePoint ⤳ w (closedPoint a.strictLocalization) := hw ▸ h
  obtain ⟨p, -, hp⟩ := Flat.generalizingMap w h'
  obtain ⟨q, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := w) (g := x) p (closedPoint Ω₁) (hp.trans (x.apply_eq_imagePoint (closedPoint Ω₁)).symm)
  let κ := geometricPointAt (pullback w x) q
  obtain ⟨z, hz⟩ := exists_factor_point_of_weaklyEtale w (κ ≫ pullback.fst w x) (κ ≫ pullback.snd w x) x (by
    rw [Category.assoc, Category.assoc, pullback.condition])
  refine ⟨z, ?_⟩
  -- the map between the spectra of the two fields is an epimorphism
  have hs : Surjective (κ ≫ pullback.snd w x) := ⟨fun y ↦ ⟨closedPoint _, Subsingleton.elim (α := ↥(Spec (.of Ω₁))) _ _⟩⟩
  have hf : Flat (κ ≫ pullback.snd w x) := inferInstance
  have hepi : Epi (κ ≫ pullback.snd w x) := Flat.epi_of_flat_of_surjective _
  rw [← cancel_epi (κ ≫ pullback.snd w x), ← Category.assoc, ← hz, Category.assoc, Category.assoc, pullback.condition]

/-- **XIII 2.11, inclusion**: let `e : X' ⟶ X` be a morphism (in SGA: the inclusion of a geometric fibre in a scheme over a strictly local base), `U` an open part of `X`, and `U'`
its inverse image. Let `x'` be a geometric point of `X'`, whose image is a generization of the point of a geometric point `a` of `X`. Each inertia group of `π₁(U')` at `x'` maps
into an inertia group of `π₁(U)` at `a`. SGA says that the image is an inertia group; this is not true in general (see the beginning of this file). -/
theorem exists_isInertiaSubgroupAt_map_le (x' : Spec (.of Ω₁) ⟶ X') (a : Spec (.of Ω₂) ⟶ X) (hs : (x' ≫ e).imagePoint ⤳ a.imagePoint) {Ω : Type u} [Field Ω]
    [IsSepClosed Ω] {ξ' : Spec (.of Ω) ⟶ (e ⁻¹ᵁ U : Scheme.{u})} {H' : Subgroup (etaleFundamentalGroup Ω ξ')} (hH' : IsInertiaSubgroupAt (e ⁻¹ᵁ U) x' ξ' H') :
    ∃ H, IsInertiaSubgroupAt U a (ξ' ≫ e ∣_ U) H ∧ H'.map (etaleFundamentalGroup.map Ω (e ∣_ U) ξ') ≤ H := by
  obtain ⟨z, hz⟩ := exists_lift_strictLocalization_of_specializes (x' ≫ e) a hs
  obtain ⟨h, hh⟩ := exists_hom_strictLocalization e x' a z hz
  -- the map of punctured strict localizations
  let g : pullback (e ⁻¹ᵁ U).ι x'.fromSpecStrictLocalization ⟶ pullback U.ι a.fromSpecStrictLocalization :=
    pullback.lift (pullback.fst _ _ ≫ e ∣_ U) (pullback.snd _ _ ≫ h) (by
      rw [Category.assoc, Category.assoc, hh, morphismRestrict_ι, pullback.condition_assoc])
  have hg₁ : g ≫ pullback.fst U.ι a.fromSpecStrictLocalization = pullback.fst _ _ ≫ e ∣_ U := pullback.lift_fst _ _ _
  obtain ⟨Ω', i₁, i₂, η, γ, rfl⟩ := hH'
  obtain ⟨γ', hγ'⟩ := exists_map_range_map_comp (pullback.fst (e ⁻¹ᵁ U).ι x'.fromSpecStrictLocalization) (e ∣_ U) η ξ' γ
  rw [hγ']
  clear hγ'
  revert γ'
  rw [← hg₁]
  intro γ'
  obtain ⟨γ'', hγ''⟩ := exists_map_range_map_comp g (pullback.fst U.ι a.fromSpecStrictLocalization) η (η ≫ g) (Iso.refl _)
  refine ⟨_, ⟨Ω', i₁, i₂, η ≫ g, γ''.symm ≪≫ γ', rfl⟩, ?_⟩
  have h₁ : ((etaleFundamentalGroup.map Ω' g η).range.map (etaleFundamentalGroup.continuousMulEquivOfPath Ω' Ω' (Iso.refl _)).toMonoidHom).map
      (etaleFundamentalGroup.map Ω' (pullback.fst U.ι a.fromSpecStrictLocalization) (η ≫ g)) ≤
      (etaleFundamentalGroup.map Ω' (pullback.fst U.ι a.fromSpecStrictLocalization) (η ≫ g)).range := Subgroup.map_le_range _ _
  rw [hγ''] at h₁
  have h₂ := Subgroup.map_mono (f := (etaleFundamentalGroup.continuousMulEquivOfPath Ω' Ω (γ''.symm ≪≫ γ')).toMonoidHom) h₁
  rw [map_continuousMulEquivOfPath_trans, Iso.self_symm_id_assoc] at h₂
  exact h₂

end SGA.SGA1.ExposeXIII
