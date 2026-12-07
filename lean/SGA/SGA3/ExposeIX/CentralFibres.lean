/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeIX.Monomorphisms

/-!
# SGA 3, Exposé IX, 5.6 b): homomorphisms which are central on the fibres

* `hom_ext_of_forall_pow`: two `S`-morphisms `f, g : P ⟶ X`, with `P` locally noetherian, are equal if they agree on the spectra of the rings
  `𝒪_{P,p} / 𝔪 ^ n`, for all points `p` and all `n`.
* `isCentralHom_of_forall_fibre`: 5.6 b). Let `S` be locally noetherian, `u : H ⟶ G` a homomorphism with `H` of multiplicative type and of finite
  type, and `G` locally of finite type. If all `u_s` are central, then `u` is central.
-/

set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open MonObj SGA.SGA3.ExposeVIII SGA.SGA3.ExposeX GroupScheme IsLocalRing

namespace SGA.SGA3.ExposeIX

section Points

variable {S : Scheme.{u}} {P X : Over S}

/-- The spectrum of `𝒪_{P,p} / 𝔪 ^ n`, with its map to `P`. -/
noncomputable def infPoint (P : Scheme.{u}) (p : P) (n : ℕ) : Spec (.of (P.presheaf.stalk p ⧸ maximalIdeal (P.presheaf.stalk p) ^ n)) ⟶ P :=
  Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (maximalIdeal (P.presheaf.stalk p) ^ n))) ≫ P.fromSpecStalk p

/-- Two `S`-morphisms from a locally noetherian scheme are equal if they agree on all infinitesimal neighbourhoods of points. -/
theorem hom_ext_of_forall_pow [IsLocallyNoetherian P.left] (f g : P ⟶ X)
    (h : ∀ (p : P.left) (n : ℕ), infPoint P.left p n ≫ f.left = infPoint P.left p n ≫ g.left) : f = g := by
  -- the subscheme where `f` and `g` agree
  let d : P.left ⟶ pullback X.hom X.hom := pullback.lift f.left g.left ((Over.w f).trans (Over.w g).symm)
  let E := pullback d (pullback.diagonal X.hom)
  let i : E ⟶ P.left := pullback.fst d (pullback.diagonal X.hom)
  have hi : IsImmersion i := MorphismProperty.pullback_fst (P := @IsImmersion) _ _ inferInstance
  have hlfp : LocallyOfFinitePresentation i := locallyOfFinitePresentation_of_noetherian i
  have hE {T : Scheme.{u}} (t : T ⟶ P.left) (ht : t ≫ f.left = t ≫ g.left) : ∃ l : T ⟶ E, l ≫ i = t := by
    refine ⟨pullback.lift t (t ≫ f.left) (pullback.hom_ext ?_ ?_), pullback.lift_fst _ _ _⟩
    · rw [Category.assoc, Category.assoc, pullback.diagonal_fst, Category.comp_id]
      exact congrArg (t ≫ ·) (pullback.lift_fst _ _ _)
    · rw [Category.assoc, Category.assoc, pullback.diagonal_snd, Category.comp_id, ht]
      exact congrArg (t ≫ ·) (pullback.lift_snd _ _ _)
  have hEq {T : Scheme.{u}} (t : T ⟶ P.left) (l : T ⟶ E) (hl : l ≫ i = t) : t ≫ f.left = t ≫ g.left := by
    have h1 : i ≫ d = pullback.snd d (pullback.diagonal X.hom) ≫ pullback.diagonal X.hom := pullback.condition
    have h2 : i ≫ f.left = pullback.snd d (pullback.diagonal X.hom) := by
      have := congrArg (· ≫ pullback.fst X.hom X.hom) h1
      simp only [Category.assoc, pullback.diagonal_fst, Category.comp_id] at this
      exact (congrArg (i ≫ ·) (pullback.lift_fst _ _ _)).symm.trans this
    have h3 : i ≫ g.left = pullback.snd d (pullback.diagonal X.hom) := by
      have := congrArg (· ≫ pullback.snd X.hom X.hom) h1
      simp only [Category.assoc, pullback.diagonal_snd, Category.comp_id] at this
      exact (congrArg (i ≫ ·) (pullback.lift_snd _ _ _)).symm.trans this
    rw [← hl, Category.assoc, Category.assoc, h2, h3]
  -- near every point, `f` and `g` agree
  have hloc (p : P.left) : ∃ U : P.left.Opens, p ∈ U ∧ U.ι ≫ f.left = U.ι ≫ g.left := by
    have : IsNoetherianRing (P.left.presheaf.stalk p) := inferInstance
    let j := P.left.fromSpecStalk p
    have hj : IsImmersion (pullback.snd i j) := MorphismProperty.pullback_snd (P := @IsImmersion) _ _ hi
    have hiso : IsIso (pullback.snd i j) := isIso_of_forall_pow (B := P.left.presheaf.stalk p) _ (maximalIdeal (P.left.presheaf.stalk p))
      (IsLocalRing.maximalIdeal_le_jacobson _) fun n ↦ by
        obtain ⟨l, hl⟩ := hE _ (h p n)
        exact ⟨pullback.lift l _ hl, pullback.lift_snd _ _ _⟩
    obtain ⟨U, l', hp, -, hl'⟩ := Scheme.exists_lift_preimage (𝟙 P.left) i p
      (pullback.snd (𝟙 P.left) (P.left.fromSpecStalk p) ≫ inv (pullback.snd i j) ≫ pullback.fst i j) (by
        have h1 : inv (pullback.snd i j) ≫ pullback.fst i j ≫ i = j := by rw [pullback.condition, IsIso.inv_hom_id_assoc]
        rw [Category.assoc, Category.assoc, h1, ← pullback.condition, Category.comp_id])
    exact ⟨_, hp, hEq _ l' hl'⟩
  choose U hU hUfg using hloc
  refine Over.OverMorphism.ext ((Scheme.openCoverOfIsOpenCover P.left U
    (TopologicalSpace.IsOpenCover.mk (top_unique fun z _ ↦ TopologicalSpace.Opens.mem_iSup.mpr ⟨z, hU z⟩))).hom_ext _ _ fun p ↦ ?_)
  exact hUfg p

end Points

section Central

variable {S : Scheme.{u}} {H G : Grp (Over S)} {u : H ⟶ G}

/-- Centrality over the spectra of `𝒪_{S,s} / 𝔪 ^ n`, for every `n` (IX 3.9). -/
lemma centralOver_infPoint (hH : IsMultiplicativeType H) (s : S) (hu : CentralOver u (fibreOver s)) (n : ℕ) :
    CentralOver u (Over.mk (infPoint S s n)) := by
  let R := S.presheaf.stalk s
  let f : Spec (.of R) ⟶ S := S.fromSpecStalk s
  let R' := R ⧸ maximalIdeal R ^ n
  let J' : Ideal R' := (maximalIdeal R).map (Ideal.Quotient.mk (maximalIdeal R ^ n))
  have hJ' : IsNilpotent J' := ⟨n, by
    rw [← Ideal.map_pow, Ideal.map_quotient_self]
    rfl⟩
  let g : Spec (.of R') ⟶ S := infPoint S s n
  -- points over `R' / J'` are points over the fibre
  let j : R ⧸ maximalIdeal R →+* R' ⧸ J' := Ideal.quotientMap J' (Ideal.Quotient.mk (maximalIdeal R ^ n)) Ideal.le_comap_map
  let c : (Over.map g).obj (closedOver J') ⟶ fibreOver s := Over.homMk (Spec.map (CommRingCat.ofHom j)) (by
    change Spec.map (CommRingCat.ofHom j) ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (maximalIdeal R))) ≫ f =
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J')) ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (maximalIdeal R ^ n))) ≫ f
    rw [← Category.assoc, ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp]
    congr 2)
  have h1 : CentralOver ((GroupScheme.baseChange g).map u) (closedOver J') := (hu.of_hom c).baseChange g
  have h2 : IsCentralHom ((GroupScheme.baseChange g).map u) := isCentralHom_of_closed (hH.baseChange g) _ hJ' fun T t x y ↦ h1 t x y
  intro T t x y
  have h3 := h2 (leftPoints H t x) (leftPoints G t y)
  refine (leftPoints G t).injective ?_
  rw [map_mul, map_mul, ← leftPoints_comp_map]
  exact h3

/-- IX.5.6 b), over a locally noetherian base: let `u : H ⟶ G` be a homomorphism, with `H` of multiplicative type and of finite type and `G`
locally of finite type. If all `u_s` are central, then `u` is central. (SGA: any base, `G` of finite presentation.) -/
theorem isCentralHom_of_forall_fibre [IsLocallyNoetherian S] [LocallyOfFiniteType H.X.hom] [LocallyOfFiniteType G.X.hom]
    (hH : IsMultiplicativeType H) (hu : ∀ s : S, CentralOver u (fibreOver s)) : IsCentralHom u := by
  let P : Over S := H.X ⊗ G.X
  let h₀ : P ⟶ H.X := fst H.X G.X
  let g₀ : P ⟶ G.X := snd H.X G.X
  have hP : IsLocallyNoetherian P.left := by
    have h1 : IsLocallyNoetherian H.X.left := LocallyOfFiniteType.isLocallyNoetherian H.X.hom
    have h2 : LocallyOfFiniteType (fst H.X G.X).left := inferInstanceAs (LocallyOfFiniteType (pullback.fst H.X.hom G.X.hom))
    exact LocallyOfFiniteType.isLocallyNoetherian (fst H.X G.X).left
  have key : g₀ * (h₀ ≫ u.hom.hom) = (h₀ ≫ u.hom.hom) * g₀ := hom_ext_of_forall_pow _ _ fun p n ↦ by
    let s : S := P.hom p
    let T : Over S := Over.mk (infPoint P.left p n ≫ P.hom)
    let a : T ⟶ P := Over.homMk (infPoint P.left p n) rfl
    -- `T` is a scheme over the spectrum of `𝒪_{S,s} / 𝔪 ^ n`
    let φ : S.presheaf.stalk s ⟶ P.left.presheaf.stalk p := P.hom.stalkMap p
    have hφ : maximalIdeal (S.presheaf.stalk s) ^ n ≤ (maximalIdeal (P.left.presheaf.stalk p) ^ n).comap φ.hom := by
      rw [← Ideal.map_le_iff_le_comap, Ideal.map_pow]
      refine Ideal.pow_right_mono ?_ n
      have : IsLocalHom φ.hom := inferInstanceAs (IsLocalHom (P.hom.stalkMap p).hom)
      exact IsLocalRing.map_maximalIdeal_le φ.hom
    let t : T ⟶ Over.mk (infPoint S s n) := Over.homMk (Spec.map (CommRingCat.ofHom (Ideal.quotientMap _ φ.hom hφ))) (by
      change Spec.map _ ≫ Spec.map _ ≫ S.fromSpecStalk s = (Spec.map _ ≫ P.left.fromSpecStalk p) ≫ P.hom
      rw [Category.assoc, ← Scheme.SpecMap_stalkMap_fromSpecStalk, ← Category.assoc, ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp]
      congr 2)
    have h1 := centralOver_infPoint hH s (hu s) n t (a ≫ h₀) (a ≫ g₀)
    have h2 : a ≫ (g₀ * (h₀ ≫ u.hom.hom)) = a ≫ ((h₀ ≫ u.hom.hom) * g₀) := by
      rw [MonObj.comp_mul, MonObj.comp_mul, ← Category.assoc]
      exact h1
    exact congr(($h2).left)
  intro T x y
  have h1 := congrArg (lift x y ≫ ·) key
  simp only [MonObj.comp_mul, ← Category.assoc] at h1
  have e1 : lift x y ≫ g₀ = y := lift_snd _ _
  have e2 : lift x y ≫ h₀ = x := lift_fst _ _
  rw [e1, e2] at h1
  exact h1

end Central

end SGA.SGA3.ExposeIX
