/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeIX.AlgebraizationIsotrivial
import SGA.SGA3.ExposeX.SeparablyClosed

/-!
# SGA 3, Exposé X, 3.2 and 4.6 in part: complete local rings

* `bijective_res_of_isUniversalHomeomorph`: X 2.1, for sections over any scheme `T`.
* `isDiagonalizable_of_isAdicComplete`: over a complete noetherian local ring whose residue field is separably closed, every group of
  multiplicative type and of finite type is diagonalizable.

The proof of the second statement: `H` is diagonalizable over the residue field (X 1.4). The isomorphism with `D(M)` lifts uniquely modulo
the powers of the maximal ideal (X 2.1). It comes from a homomorphism `D(M) ⟶ H` (IX 7.1), which is an isomorphism, because it is one
over the closed point (IX 2.9).
-/

set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open MonObj SGA.SGA3.ExposeVIII SGA.SGA3.ExposeIX GroupScheme

namespace SGA.SGA3.ExposeX

section Homeomorphism

variable {S : Scheme.{u}} {H G : Grp (Over S)} {T₀ T : Over S} (g : T₀ ⟶ T)

lemma res_res {T T' T'' : Over S} (f : T' ⟶ T) (g : T'' ⟶ T') (φ : HomSections H G T) : (φ.res f).res g = φ.res (g ≫ f) :=
  HomSections.ext_app fun Z k x ↦ by rw [HomSections.res_app, HomSections.res_app, HomSections.res_app, Category.assoc]

lemma isHomeomorph_pullback_fst (hg : IsUniversalHomeomorph g.left) {T' : Over S} (f : T' ⟶ T) :
    IsHomeomorph (pullback.fst f g).left := by
  have hsq : IsPullback (pullback.fst f g).left (pullback.snd f g).left f.left g.left :=
    (IsPullback.of_hasPullback f g).map (Over.forget S)
  have h1 : (pullback.fst f g).left = hsq.isoPullback.hom ≫ pullback.fst f.left g.left := hsq.isoPullback_hom_fst.symm
  rw [h1]
  exact (hg f.left).comp hsq.isoPullback.hom.homeomorph.isHomeomorph

/-- X.2.1, for sections over a scheme `T`: let `g : T₀ ⟶ T` be a universal homeomorphism. Every homomorphism over `T₀` between groups of
multiplicative type comes from exactly one homomorphism over `T`. -/
theorem bijective_res_of_isUniversalHomeomorph (hg : IsUniversalHomeomorph g.left) (hH : IsMultiplicativeType H)
    (hG : IsMultiplicativeType G) : Function.Bijective (HomSections.res (H := H) (G := G) g) := by
  have hR := splitSieve_mem hH hG T
  have hloc {T' : Over S} (f : T' ⟶ T) (hT : IsSplitOver H G T') :
      Function.Bijective (HomSections.res (H := H) (G := G) (pullback.fst f g)) := by
    obtain ⟨M, N, _, _, hM, hN⟩ := hT
    exact bijective_res_of_isHomeomorph _ hM hN (isHomeomorph_pullback_fst g hg f)
  refine ⟨fun φ ψ h ↦ HomSections.ext_of_sieve _ hR fun T' f hf ↦ (hloc f hf).1 ?_, fun φ₀ ↦ ?_⟩
  · rw [res_res, res_res, pullback.condition, ← res_res, ← res_res, h]
  · let φ {T' : Over S} (f : T' ⟶ T) (hT : IsSplitOver H G T') : HomSections H G T' :=
      ((hloc f hT).2 (φ₀.res (pullback.snd f g))).choose
    have hφ {T' : Over S} (f : T' ⟶ T) (hT : IsSplitOver H G T') :
        (φ f hT).res (pullback.fst f g) = φ₀.res (pullback.snd f g) :=
      ((hloc f hT).2 (φ₀.res (pullback.snd f g))).choose_spec
    obtain ⟨ψ, hψ⟩ := HomSections.exists_glue (splitSieve H G T) hR (fun T' f hf ↦ φ f hf) fun T' T'' f hf k ↦ by
      have hf' : IsSplitOver H G T' := hf
      refine (hloc (k ≫ f) (hf'.of_hom k)).1 ?_
      rw [res_res, hφ (k ≫ f) (hf'.of_hom k)]
      let c : pullback (k ≫ f) g ⟶ pullback f g := pullback.lift (pullback.fst _ _ ≫ k) (pullback.snd _ _) (by
        rw [Category.assoc, pullback.condition])
      have e1 : pullback.fst (k ≫ f) g ≫ k = c ≫ pullback.fst f g := (pullback.lift_fst _ _ _).symm
      have e2 : c ≫ pullback.snd f g = pullback.snd (k ≫ f) g := pullback.lift_snd _ _ _
      rw [e1, ← res_res, hφ f hf', res_res, e2]
    refine ⟨ψ, HomSections.ext_of_sieve _ (splitSieve_mem hH hG T₀) fun T' f hf ↦ ?_⟩
    have hf' : IsSplitOver H G T' := hf
    rw [res_res, hψ (f ≫ g) (show IsSplitOver H G T' from hf)]
    let c : T' ⟶ pullback (f ≫ g) g := pullback.lift (𝟙 T') f (Category.id_comp _)
    have e1 : c ≫ pullback.fst (f ≫ g) g = 𝟙 T' := pullback.lift_fst _ _ _
    have e2 : c ≫ pullback.snd (f ≫ g) g = f := pullback.lift_snd _ _ _
    have h1 := congrArg (HomSections.res c) (hφ (f ≫ g) hf')
    rw [res_res, res_res, e1, e2] at h1
    rw [← h1]
    exact HomSections.ext_app fun Z k x ↦ by rw [HomSections.res_app, Category.comp_id]

end Homeomorphism

section Complete

variable {R : Type u} [CommRing R]

/-- The inclusion of `Spec (R / I)` in `Spec (R / J)`, for `J ≤ I`. -/
noncomputable def closedIncl {I J : Ideal R} (h : J ≤ I) : closedOver I ⟶ closedOver J :=
  Over.homMk (Spec.map (CommRingCat.ofHom (Ideal.Quotient.factor h))) (by
    change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    rfl)

/-- The schemes `Spec (R / I)` and `Spec (R / I ^ n)` have the same points. -/
lemma isUniversalHomeomorph_closedIncl {I : Ideal R} {n : ℕ} (hle : I ^ n ≤ I) :
    IsUniversalHomeomorph (closedIncl hle).left := by
  let φ : R ⧸ I ^ n →+* R ⧸ I := Ideal.Quotient.factor hle
  have hφ : Function.Surjective φ := Ideal.Quotient.factor_surjective hle
  have h1 : IsClosedImmersion (closedIncl hle).left := IsClosedImmersion.spec_of_surjective (CommRingCat.ofHom φ) hφ
  have h2 : Surjective (closedIncl hle).left := by
    refine ⟨fun p ↦ ?_⟩
    have h3 : (p : PrimeSpectrum (R ⧸ I ^ n)) ∈ Set.range (PrimeSpectrum.comap φ) := by
      rw [range_comap_of_surjective _ φ hφ]
      intro x hx
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
      have hr : r ∈ I := by
        have h4 : Ideal.Quotient.mk I r = 0 := hx
        exact Ideal.Quotient.eq_zero_iff_mem.mp h4
      refine (p : PrimeSpectrum (R ⧸ I ^ n)).2.mem_of_pow_mem n ?_
      rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.pow_mem_pow hr n)]
      exact zero_mem _
    exact h3
  exact isUniversalHomeomorph_of_isClosedImmersion _

section Family

variable {D H : Grp (Over (Spec (.of R)))} {I : Ideal R} (φ : ∀ n : ℕ, HomSections D H (closedOver (I ^ (n + 1))))

/-- A family indexed by `n + 1`, as a family indexed by all `n`. -/
noncomputable def shiftFamily (n : ℕ) : HomSections D H (closedOver (I ^ n)) :=
  (φ n).res (closedIncl (Ideal.pow_le_pow_right n.le_succ))

lemma shiftFamily_app {n : ℕ} {T : Over (Spec (.of R))} (t : T ⟶ closedOver (I ^ n)) (x : T ⟶ D.X) :
    (shiftFamily φ n).app t x = (φ n).app (t ≫ closedIncl (Ideal.pow_le_pow_right n.le_succ)) x := rfl

lemma isCompatibleFamily_shiftFamily
    (h : ∀ n, (φ (n + 1)).res (closedIncl (Ideal.pow_le_pow_right (n + 1).le_succ)) = φ n) :
    IsCompatibleFamily (shiftFamily φ) := fun n ↦ HomSections.ext_app fun Z t x ↦ by
  rw [HomSections.res_app, shiftFamily_app, shiftFamily_app, ← h n, HomSections.res_app]
  exact congrArg (fun t' ↦ (φ (n + 1)).app t' x) (closedOver_hom_ext _ _)

end Family

variable [IsNoetherianRing R] {I : Ideal R} [IsAdicComplete I R]

/-- Let `R` be noetherian and complete for the topology of `I`. A homomorphism over `Spec (R / I)`, between groups of multiplicative type with
an isotrivial source, comes from a homomorphism over `Spec R`. -/
theorem exists_hom_of_closed {D H : Grp (Over (Spec (.of R)))} (hD : IsIsotrivial D) (hH : IsMultiplicativeType H)
    (u₀ : HomSections D H (closedOver I)) : ∃ u : D ⟶ H, ∀ ⦃T : Over (Spec (.of R))⦄ (t : T ⟶ closedOver I)
      (x : T ⟶ D.X), x ≫ u.hom.hom = u₀.app t x := by
  have hDm : IsMultiplicativeType D := hD.isLocallyIsotrivial.isQuasiIsotrivial.isMultiplicativeType
  have := hH.isAffineHom
  have hle (n : ℕ) : I ^ (n + 1) ≤ I := Ideal.pow_le_self n.succ_ne_zero
  have hbij (n : ℕ) := bijective_res_of_isUniversalHomeomorph (H := D) (G := H) (closedIncl (hle n))
    (isUniversalHomeomorph_closedIncl (hle n)) hDm hH
  choose φ hφ using fun n ↦ (hbij n).2 u₀
  have hcomp (n : ℕ) : (φ (n + 1)).res (closedIncl (Ideal.pow_le_pow_right (n + 1).le_succ)) = φ n := (hbij n).1 (by
    rw [res_res, hφ, closedOver_hom_ext (closedIncl (hle n) ≫ closedIncl (Ideal.pow_le_pow_right (n + 1).le_succ)) (closedIncl (hle (n + 1))),
      hφ])
  obtain ⟨u, hu⟩ := exists_hom_of_formal hD (shiftFamily φ) (isCompatibleFamily_shiftFamily φ hcomp)
  refine ⟨u, fun T t x ↦ ?_⟩
  rw [hu 1 (t ≫ closedIncl (pow_one I).le) x, shiftFamily_app, ← hφ 1, HomSections.res_app]
  exact congrArg (fun t' ↦ (φ 1).app t' x) (closedOver_hom_ext _ _)

end Complete

section OfHom

variable {S : Scheme.{u}} {D H : Grp (Over S)}

/-- A homomorphism whose values over `T` are those of `u₀ : D_T ⟶ H_T` induces `u₀`. -/
lemma baseChange_map_eq_of_app {T : Over S} (u : D ⟶ H)
    (u₀ : (GroupScheme.baseChange T.hom).obj D ⟶ (GroupScheme.baseChange T.hom).obj H)
    (h : ∀ ⦃Z : Over S⦄ (t : Z ⟶ T) (x : Z ⟶ D.X), x ≫ u.hom.hom = (sectionsOfHom u₀).app t x) :
    (GroupScheme.baseChange T.hom).map u = u₀ := by
  let ψ : HomSections D H (𝟙_ (Over S)) := HomSections.mk' (fun _ _ x ↦ x ≫ u.hom.hom) (fun _ _ x y ↦ MonObj.mul_comp _ _ _)
    (fun _ _ _ _ _ ↦ Category.assoc _ _ _)
  have h1 : homOfSections ψ = u := by
    refine Grp.hom_ext _ _ ?_
    have := comp_homOfSections ψ (𝟙 D.X)
    rw [Category.id_comp] at this
    exact this.trans (Category.id_comp u.hom.hom)
  rw [← h1]
  exact baseChange_map_homOfSections ψ u₀ (HomSections.ext_app fun Z t x ↦ h t x)

end OfHom

section Local

open IsLocalRing

variable {R : Type u} [CommRing R] [IsLocalRing R]

/-- A point of `Spec R` over the closed point has its image in every open subset which contains the closed point: a clopen subset of the
spectrum of a local ring which contains the closed point is everything. -/
lemma eq_univ_of_isClopen {Z : Set (Spec (.of R))} (hZ : IsClopen Z) (h : (closedPoint R : Spec (.of R)) ∈ Z) : Z = Set.univ :=
  Set.eq_univ_of_forall fun x ↦ (specializes_closedPoint x).mem_open hZ.2 h

/-- A homomorphism between groups of multiplicative type over a local ring which is an isomorphism over the residue field is an
isomorphism. -/
theorem isIso_of_closedPoint {D H : Grp (Over (Spec (.of R)))} (hD : IsMultiplicativeType D) (hH : IsMultiplicativeType H)
    [LocallyOfFiniteType H.X.hom] (u : D ⟶ H)
    (h : IsIso ((GroupScheme.baseChange (specBase R (R ⧸ maximalIdeal R))).map u).hom.hom.left) : IsIso u := by
  let f : Spec (.of (R ⧸ maximalIdeal R)) ⟶ Spec (.of R) := specBase R (R ⧸ maximalIdeal R)
  let : Field (R ⧸ maximalIdeal R) := Ideal.Quotient.field _
  let t : Spec (.of (R ⧸ maximalIdeal R)) := closedPoint (R ⧸ maximalIdeal R)
  have ht : f t = (closedPoint R : Spec (.of R)) := by
    have hloc : IsLocalHom (Ideal.Quotient.mk (maximalIdeal R)) :=
      .of_surjective _ Ideal.Quotient.mk_surjective
    exact comap_closedPoint (Ideal.Quotient.mk (maximalIdeal R))
  have h1 : IsIso (fibreMap ((GroupScheme.baseChange f).map u) t).hom.hom.left :=
    baseChange_left (P := MorphismProperty.isomorphisms Scheme.{u}) _ _ h
  have h2 : IsIso (fibreMap u (f t)).hom.hom.left := (fibreMap_iff (P := MorphismProperty.isomorphisms Scheme.{u}) u f t).mpr h1
  rw [ht] at h2
  have h3 := eq_univ_of_isClopen (isClopen_isIso hD hH u) h2
  have h4 := isIso_of_forall_isIso hD hH u (𝟙 (Spec (.of R))) fun t ↦ h3.ge (Set.mem_univ _)
  have h5 : IsIso u.hom.hom.left := (baseChange_left_iff (P := MorphismProperty.isomorphisms Scheme.{u}) u (𝟙 _)).mp h4
  have h6 : IsIso ((Over.forget _).map u.hom.hom) := h5
  have h7 : IsIso u.hom.hom := isIso_of_reflects_iso u.hom.hom (Over.forget _)
  exact inferInstanceAs (IsIso (Grp.mkIso' (asIso u.hom.hom)).hom)

/-- X.4.6 (i) and 3.2, for a complete noetherian local ring with separably closed residue field: every group of multiplicative type and of
finite type is diagonalizable. (In SGA, X 4.6 (i) is the statement "isotrivial" for any henselian local ring.) -/
theorem isDiagonalizable_of_isAdicComplete [IsNoetherianRing R] [IsAdicComplete (maximalIdeal R) R] [IsSepClosed (ResidueField R)]
    {H : Grp (Over (Spec (.of R)))} (hH : IsMultiplicativeType H) [LocallyOfFiniteType H.X.hom] : IsDiagonalizable H := by
  let f : Spec (.of (R ⧸ maximalIdeal R)) ⟶ Spec (.of R) := specBase R (R ⧸ maximalIdeal R)
  obtain ⟨M, _, ⟨e⟩⟩ : IsDiagonalizable ((GroupScheme.baseChange f).obj H) :=
    isDiagonalizable_of_isSepClosed (k := ResidueField R) (hH.baseChange f)
  let D : Grp (Over (Spec (.of R))) := Grp.mk (diagonalizableGroup (Spec (.of R)) M)
  have hD : IsMultiplicativeType D := isMultiplicativeType_diagonalizableGroup _ M
  let e₀ : (GroupScheme.baseChange f).obj D ≅ (GroupScheme.baseChange f).obj H := baseChangeDiagonalizableGroupIso f ≪≫ e.symm
  obtain ⟨u, hu⟩ := exists_hom_of_closed (I := maximalIdeal R) (isIsotrivial_of_isDiagonalizable ⟨M, _, ⟨Iso.refl D⟩⟩) hH
    (sectionsOfHom (T := closedOver (maximalIdeal R)) e₀.hom)
  have hmap : (GroupScheme.baseChange f).map u = e₀.hom :=
    baseChange_map_eq_of_app (T := closedOver (maximalIdeal R)) u e₀.hom fun Z t x ↦ hu t x
  have hiso : IsIso u := isIso_of_closedPoint hD hH u (by
    rw [hmap]
    exact inferInstanceAs (IsIso ((Over.forget _).map ((Grp.forget _).mapIso e₀).hom)))
  exact ⟨M, _, ⟨(asIso u).symm⟩⟩

end Local

end SGA.SGA3.ExposeX
