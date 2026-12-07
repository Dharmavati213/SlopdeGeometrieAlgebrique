/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeX.CompleteLocal

/-!
# SGA 3, Exposé IX, 7.3: lifting homomorphisms to a smooth affine group over a complete ring

* `exists_hom_of_smooth_of_complete`: 7.3, existence. Let `R` be noetherian and complete for the topology of `I`, `H` isotrivial, and `G` smooth
  and affine. Every homomorphism `H ⟶ G` over `Spec (R / I)` comes from a homomorphism over `Spec R`.

7.3 also says that two such homomorphisms are conjugate. This is not done here.
-/

set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open MonObj SGA.SGA3.ExposeVIII SGA.SGA3.ExposeX GroupScheme

namespace SGA.SGA3.ExposeIX

/-- A sequence of successive liftings. -/
lemma exists_seq_of_lift {X : ℕ → Type*} (r : ∀ n, X (n + 1) → X n) (hr : ∀ n, Function.Surjective (r n)) (a : X 0) :
    ∃ φ : ∀ n, X n, φ 0 = a ∧ ∀ n, r n (φ (n + 1)) = φ n := by
  choose L hL using hr
  exact ⟨fun n ↦ Nat.rec a (fun n x ↦ L n x) n, rfl, fun n ↦ hL n _⟩

section Push

variable {S S' : Scheme.{u}} {H G : Grp (Over S)} (q : S' ⟶ S) {T : Over S'} {T₀ : Over S}

/-- A homomorphism over `T₀`, seen over a scheme `T` over `S'` which maps to `T₀`. -/
noncomputable def pushSections (d : (Over.map q).obj T ⟶ T₀) (φ : HomSections H G T₀) :
    HomSections ((GroupScheme.baseChange q).obj H) ((GroupScheme.baseChange q).obj G) T :=
  HomSections.mk' (H := (GroupScheme.baseChange q).obj H) (G := (GroupScheme.baseChange q).obj G)
    (fun Z t x ↦ (GroupScheme.pointsMulEquiv q G.X Z).symm (φ.app ((Over.map q).map t ≫ d) (GroupScheme.pointsMulEquiv q H.X Z x)))
    (fun Z t x y ↦ by
      refine (congrArg (GroupScheme.pointsMulEquiv q G.X Z).symm ((congrArg _ (map_mul (GroupScheme.pointsMulEquiv q H.X Z) x y)).trans
        (HomSections.app_mul _ _ _ _))).trans ?_
      exact map_mul (GroupScheme.pointsMulEquiv q G.X Z).symm _ _)
    (fun Z Z' t h x ↦ by
      refine (GroupScheme.pointsMulEquiv q G.X Z').injective ?_
      refine (MulEquiv.apply_symm_apply _ _).trans ?_
      refine Eq.trans ?_ (GroupScheme.pointsMulEquiv_comp q G.X h _).symm
      rw [MulEquiv.apply_symm_apply, ← HomSections.app_comp, ← Category.assoc, ← Functor.map_comp]
      exact congrArg _ (GroupScheme.pointsMulEquiv_comp q H.X h x))

/-- If the base change of `u` to `T` is the homomorphism defined by `φ`, the values of `u` over `T` are those of `φ`. -/
lemma comp_eq_app_of_baseChange {S : Scheme.{u}} {H G : Grp (Over S)} {T : Over S} {u : H ⟶ G} {φ : HomSections H G T}
    (h : (GroupScheme.baseChange T.hom).map u = homOfSectionsOver φ) {Z : Over S} (t : Z ⟶ T) (x : Z ⟶ H.X) : x ≫ u.hom.hom = φ.app t x := by
  have h1 := leftPoints_comp_map u t x
  rw [h] at h1
  have h2 := congrArg (GroupScheme.pointsMulEquiv T.hom G.X (overLeft t)) h1
  have h3 := (comp_homOfSectionsOver φ (leftPoints H t x)).symm.trans h2
  have h4 : GroupScheme.pointsMulEquiv T.hom H.X (overLeft t) (leftPoints H t x) = (overLeftIso t).hom ≫ x := MulEquiv.apply_symm_apply _ _
  have h5 : GroupScheme.pointsMulEquiv T.hom G.X (overLeft t) (leftPoints G t (x ≫ u.hom.hom)) = (overLeftIso t).hom ≫ x ≫ u.hom.hom :=
    MulEquiv.apply_symm_apply _ _
  have h6 : (mapHom (overLeft t) : (Over.map T.hom).obj (overLeft t) ⟶ T) = (overLeftIso t).hom ≫ t :=
    Over.OverMorphism.ext (Category.id_comp _).symm
  rw [h4, h5, h6, φ.app_comp] at h3
  exact ((cancel_epi _).mp h3).symm

end Push

section Step

variable {R : Type u} [CommRing R] {I : Ideal R} {H G : Grp (Over (Spec (.of R)))}

/-- One step of the lifting: a homomorphism over `Spec (R / I ^ n)`, with `n ≥ 1`, lifts to `Spec (R / I ^ (n + 1))`. -/
lemma exists_lift_step (hH : IsMultiplicativeType H) [Smooth G.X.hom] (n : ℕ) (hn : n ≠ 0) (φ : HomSections H G (closedOver (I ^ n))) :
    ∃ φ' : HomSections H G (closedOver (I ^ (n + 1))), φ'.res (closedIncl (Ideal.pow_le_pow_right n.le_succ)) = φ := by
  let R₁ := R ⧸ I ^ (n + 1)
  let q : Spec (.of R₁) ⟶ Spec (.of R) := specBase R R₁
  let J : Ideal R₁ := (I ^ n).map (Ideal.Quotient.mk (I ^ (n + 1)))
  have hJ : IsNilpotent J := ⟨2, by
    rw [← Ideal.map_pow, ← pow_mul]
    change _ = (⊥ : Ideal R₁)
    rw [eq_bot_iff]
    have hle : I ^ (n * 2) ≤ I ^ (n + 1) := Ideal.pow_le_pow_right (by omega)
    exact (Ideal.map_mono hle).trans (Ideal.map_quotient_self _).le⟩
  -- points over `R₁ / J` are points over `R / I ^ n`
  let j : R ⧸ I ^ n →+* R₁ ⧸ J := Ideal.quotientMap J (Ideal.Quotient.mk (I ^ (n + 1))) Ideal.le_comap_map
  let d : (Over.map q).obj (closedOver J) ⟶ closedOver (I ^ n) := Over.homMk (Spec.map (CommRingCat.ofHom j)) (by
    change Spec.map _ ≫ Spec.map _ = Spec.map _ ≫ Spec.map _
    rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
    congr 2)
  have hG₁ : Smooth ((GroupScheme.baseChange q).obj G).X.hom := inferInstanceAs (Smooth (pullback.snd G.X.hom q))
  let φ₁ := pushSections q d φ
  obtain ⟨u₁, hu₁⟩ := exists_hom_of_smooth (hH.baseChange q) hJ (homOfSectionsOver (T := closedOver J) φ₁)
  refine ⟨sectionsOfHom (T := closedOver (I ^ (n + 1))) u₁, HomSections.ext_app fun Z t x ↦ ?_⟩
  let a : Z ⟶ closedOver (I ^ (n + 1)) := t ≫ closedIncl (Ideal.pow_le_pow_right n.le_succ)
  change (leftPoints G a).symm (leftPoints H a x ≫ u₁.hom.hom) = φ.app t x
  -- `Z` is a scheme over `Spec (R₁ / J)`
  let i : R₁ ⧸ J →+* R ⧸ I ^ n := Ideal.Quotient.lift J (Ideal.Quotient.factor (Ideal.pow_le_pow_right n.le_succ)) fun r hr ↦ by
    have hle : J ≤ RingHom.ker (Ideal.Quotient.factor (S := I ^ (n + 1)) (T := I ^ n) (Ideal.pow_le_pow_right n.le_succ)) := by
      rw [Ideal.map_le_iff_le_comap]
      intro y hy
      change Ideal.Quotient.mk (I ^ n) y = 0
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hy
    exact hle hr
  let t₁ : overLeft a ⟶ closedOver J := Over.homMk (t.left ≫ Spec.map (CommRingCat.ofHom i)) (by
    change (t.left ≫ Spec.map _) ≫ Spec.map _ = t.left ≫ Spec.map _
    rw [Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    rfl)
  have h1 := comp_eq_app_of_baseChange (T := closedOver J) hu₁ t₁ (leftPoints H a x)
  refine (leftPoints G a).injective ?_
  refine (MulEquiv.apply_symm_apply (leftPoints G a) _).trans (h1.trans ?_)
  have h2 : GroupScheme.pointsMulEquiv q H.X (overLeft a) (leftPoints H a x) = (overLeftIso a).hom ≫ x := MulEquiv.apply_symm_apply _ _
  have h3 : (Over.map q).map t₁ ≫ d = (overLeftIso a).hom ≫ t := closedOver_hom_ext _ _
  change (GroupScheme.pointsMulEquiv q G.X (overLeft a)).symm (φ.app ((Over.map q).map t₁ ≫ d)
    (GroupScheme.pointsMulEquiv q H.X (overLeft a) (leftPoints H a x))) = _
  rw [h2, h3, HomSections.app_comp]
  rfl

/-- The values of a sequence of successive liftings over `Spec (R / I)`. -/
lemma app_eq_of_seq {u₀ : HomSections H G (closedOver I)} {φ : ∀ n : ℕ, HomSections H G (closedOver (I ^ (n + 1)))}
    (h0 : ∀ ⦃T : Over (Spec (.of R))⦄ (t : T ⟶ closedOver I) (t' : T ⟶ closedOver (I ^ (0 + 1))) (x : T ⟶ H.X), (φ 0).app t' x = u₀.app t x)
    (hφ : ∀ n, (φ (n + 1)).res (closedIncl (Ideal.pow_le_pow_right (n + 1).le_succ)) = φ n) (n : ℕ) ⦃T : Over (Spec (.of R))⦄
    (t : T ⟶ closedOver I) (t' : T ⟶ closedOver (I ^ (n + 1))) (x : T ⟶ H.X) : (φ n).app t' x = u₀.app t x := by
  induction n with
  | zero => exact h0 t t' x
  | succ n ih =>
    let t'' : T ⟶ closedOver (I ^ (n + 1)) := t ≫ closedIncl (Ideal.pow_le_self n.succ_ne_zero)
    rw [← ih t'', ← hφ n, HomSections.res_app]
    exact congrArg (fun a ↦ (φ (n + 1)).app a x) (closedOver_hom_ext _ _)

/-- IX.7.3, existence: let `R` be noetherian and complete for the topology of `I`, `H` an isotrivial group of multiplicative type and `G` a smooth
affine group over `Spec R`. Every homomorphism `u₀ : H ⟶ G` over `Spec (R / I)` comes from a homomorphism `u : H ⟶ G`. (SGA also proves
that two such `u` are conjugate.) -/
theorem exists_hom_of_smooth_of_complete [IsNoetherianRing R] [IsAdicComplete I R] (hH : IsIsotrivial H) [IsAffineHom G.X.hom]
    [Smooth G.X.hom] (u₀ : HomSections H G (closedOver I)) : ∃ u : H ⟶ G, ∀ ⦃T : Over (Spec (.of R))⦄ (t : T ⟶ closedOver I)
      (x : T ⟶ H.X), x ≫ u.hom.hom = u₀.app t x := by
  have hHm : IsMultiplicativeType H := hH.isLocallyIsotrivial.isQuasiIsotrivial.isMultiplicativeType
  -- successive liftings
  obtain ⟨φ, hφ0, hφ⟩ := exists_seq_of_lift (X := fun n ↦ HomSections H G (closedOver (I ^ (n + 1))))
    (fun n φ ↦ φ.res (closedIncl (Ideal.pow_le_pow_right (n + 1).le_succ)))
    (fun n φ ↦ exists_lift_step hHm (n + 1) n.succ_ne_zero φ) (u₀.res (closedIncl (pow_one I).ge))
  obtain ⟨u, hu⟩ := exists_hom_of_formal hH (shiftFamily φ) (isCompatibleFamily_shiftFamily φ hφ)
  have hval := app_eq_of_seq (u₀ := u₀) (φ := φ) (fun T t t' x ↦ by
    rw [hφ0, HomSections.res_app]
    exact congrArg (fun a ↦ u₀.app a x) (closedOver_hom_ext _ _)) hφ
  refine ⟨u, fun T t x ↦ ?_⟩
  rw [hu 2 (t ≫ closedIncl (Ideal.pow_le_self two_ne_zero)) x, shiftFamily_app]
  exact hval 2 t _ x

end Step

end SGA.SGA3.ExposeIX
