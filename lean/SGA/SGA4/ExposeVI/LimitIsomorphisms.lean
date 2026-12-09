/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA4.ExposeVI.LimitSite


/-!
# SGA 4, Exposé VI, 8.3.11: isomorphisms in the limit of a fibred category

Let `p : C ⥤ I` be a fibred category over a cofiltered category, with a cleavage `K`, and
`Q : C ⥤ L` its inductive limit (the localization at the cartesian arrows, 6.3).

* 8.3.11: if `m : X' ⟶ X` is an arrow of a fibre `C_j` and `Q(m)` is an isomorphism, then there is
  `ℓ : j' ⟶ j` such that `ℓ^*(m)` is an isomorphism (`exists_isIso_pullback_map`).

SGA's proof first finds `ℓ` and `q` with `ℓ^*(m) q = id` and `Q(q)` an isomorphism, then applies
this to `q`. The first step is `exists_section_pullback_map`: write the inverse of `Q(m)` as a
fraction `Q(q₁) Q(s₁)⁻¹` with `s₁` cartesian (6.5), make `m q₁ = s₁` true after composing with a
cartesian arrow, and lift along the transports of `K`.
-/

universe v₁ u₁ v₂ u₂ v₃ u₃

open CategoryTheory Functor SGA.SGA1.ExposeVI

namespace SGA.SGA4.ExposeVI

variable {I : Type u₁} {C : Type u₂} [Category.{v₁} I] [Category.{v₂} C] {p : C ⥤ I}
  [p.IsFibered] [IsCofiltered I] {L : Type u₃} [Category.{v₃} L] (Q : C ⥤ L)
  [Q.IsLocalization (cartesianArrows p)] (K : Cleavage p)

/-- VI.8.3.11, first step: if `Q(m)` is an isomorphism, then `ℓ^*(m)` has a section for some
`ℓ : i ⟶ j`. -/
theorem exists_section_pullback_map {j : I} {X' X : Fiber p j} (m : X' ⟶ X)
    (hm : IsIso (Q.map m.val)) : ∃ (i : I) (ℓ : i ⟶ j)
      (σ : (K.pullback ℓ).obj X ⟶ (K.pullback ℓ).obj X'), σ ≫ (K.pullback ℓ).map m = 𝟙 _ := by
  rcases X with ⟨X, rfl⟩
  obtain ⟨φ, hφ⟩ := Localization.exists_rightFraction Q (cartesianArrows p) (inv (Q.map m.val))
  have := Localization.inverts Q (cartesianArrows p) _ φ.hs
  have h1 : Q.map (φ.f ≫ m.val) = Q.map φ.s := by
    rw [MorphismProperty.RightFraction.map] at hφ
    rw [Q.map_comp, ← cancel_epi (inv (Q.map φ.s)), ← Category.assoc, ← hφ]
    simp
  obtain ⟨Z, t, ht, htm⟩ := (MorphismProperty.map_eq_iff_precomp Q (cartesianArrows p) _ _).1 h1
  let s' := t ≫ φ.s
  have hs' : cartesianArrows p s' := (cartesianArrows p).comp_mem _ _ ht φ.hs
  let q' := t ≫ φ.f
  have hq : q' ≫ m.val = s' := by
    simp only [q', s', Category.assoc]
    exact htm
  let ℓ := p.map s'
  have : p.IsCartesian ℓ s' := hs'
  have : p.IsHomLift ℓ q' := by
    refine IsHomLift.of_fac' p ℓ q' rfl X'.2 ?_
    have hm' : p.map m.val = eqToHom X'.2 := by
      have : p.IsHomLift (𝟙 (p.obj X)) m.val := m.2
      have := IsHomLift.fac' p (𝟙 (p.obj X)) m.val
      simpa using this
    simp only [ℓ, ← hq, p.map_comp, hm', eqToHom_refl, Category.id_comp, Category.assoc,
      eqToHom_trans, Category.comp_id]
  have : p.IsCartesian ℓ (K.transport ℓ ⟨X, rfl⟩) := K.transport_isCartesian ℓ _
  have : p.IsCartesian ℓ (K.transport ℓ X') := K.transport_isCartesian ℓ _
  let u := IsCartesian.map p ℓ s' (K.transport ℓ ⟨X, rfl⟩)
  refine ⟨p.obj Z, ℓ, ⟨IsCartesian.map p ℓ (K.transport ℓ X') (u ≫ q'), inferInstance⟩, ?_⟩
  apply Subtype.ext
  apply IsCartesian.ext p ℓ (K.transport ℓ ⟨X, rfl⟩)
  simp only [fiber_comp_val, fiber_id_val, Category.assoc, Category.id_comp]
  erw [K.transport_naturality ℓ m]
  rw [IsCartesian.fac_assoc, Category.assoc, hq, IsCartesian.fac]

/-- **VI.8.3.11**: if `m` is an arrow of the fibre over `j` whose image in the inductive limit is an
isomorphism, then `ℓ^*(m)` is an isomorphism for some `ℓ : i ⟶ j`. -/
theorem exists_isIso_pullback_map {j : I} {X' X : Fiber p j} (m : X' ⟶ X)
    (hm : IsIso (Q.map m.val)) : ∃ (i : I) (ℓ : i ⟶ j), IsIso ((K.pullback ℓ).map m) := by
  obtain ⟨i₁, ℓ₁, σ, hσ⟩ := exists_section_pullback_map Q K m hm
  -- `Q(ℓ₁^* m)` is an isomorphism, hence so is `Q(σ)`
  have hm₁ : IsIso (Q.map ((K.pullback ℓ₁).map m).val) := by
    have h2 := congrArg Q.map (K.transport_naturality ℓ₁ m)
    rw [Q.map_comp, Q.map_comp] at h2
    have : IsIso (Q.map (K.transport ℓ₁ X)) :=
      Localization.inverts Q _ _ (cartesianArrows_transport K ℓ₁ X)
    have : IsIso (Q.map (K.transport ℓ₁ X')) :=
      Localization.inverts Q _ _ (cartesianArrows_transport K ℓ₁ X')
    have e : Q.map ((K.pullback ℓ₁).map m).val =
        Q.map (K.transport ℓ₁ X') ≫ Q.map m.val ≫ inv (Q.map (K.transport ℓ₁ X)) := by
      rw [← Category.assoc, ← h2]
      simp
    rw [e]
    infer_instance
  have hσQ : IsIso (Q.map σ.val) := by
    have h : Q.map σ.val ≫ Q.map ((K.pullback ℓ₁).map m).val = 𝟙 _ := by
      rw [← Q.map_comp, ← fiber_comp_val, hσ, fiber_id_val, Q.map_id]
    rw [(cancel_mono _).1 (h.trans (IsIso.inv_hom_id _).symm)]
    infer_instance
  obtain ⟨i₂, ℓ₂, τ, hτ⟩ := exists_section_pullback_map Q K σ hσQ
  -- `ℓ₂^* σ` is then inverse to `ℓ₂^* ℓ₁^* m`
  have h₁ : (K.pullback ℓ₂).map σ ≫ (K.pullback ℓ₂).map ((K.pullback ℓ₁).map m) = 𝟙 _ := by
    rw [← (K.pullback ℓ₂).map_comp, hσ, (K.pullback ℓ₂).map_id]
  have hg : (K.pullback ℓ₂).map ((K.pullback ℓ₁).map m) = τ := by
    calc _ = (τ ≫ (K.pullback ℓ₂).map σ) ≫ (K.pullback ℓ₂).map ((K.pullback ℓ₁).map m) := by
          rw [hτ, Category.id_comp]
      _ = τ := by rw [Category.assoc, h₁, Category.comp_id]
  have hiso : IsIso ((K.pullback ℓ₁ ⋙ K.pullback ℓ₂).map m) :=
    ⟨(K.pullback ℓ₂).map σ, by rw [CategoryTheory.Functor.comp_map, hg, hτ]; rfl, h₁⟩
  exact ⟨i₂, ℓ₂ ≫ ℓ₁, (NatIso.isIso_map_iff (K.comparisonNatIso ℓ₁ ℓ₂) m).1 hiso⟩

end SGA.SGA4.ExposeVI
