/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import SGA.Foundations.Henselization
import SGA.Foundations.StrictLocalization
import StacksFrontier.RingTheory.Smooth.Reduced

/-!
# SGA 1, Exposé XIII, 5.5: the geometric generic fibre of a strict localization is reduced

Let `p : X ⟶ S` be smooth near `x`, `s = p(x)`, `R₀ = 𝒪_{S,s}` and `A = 𝒪^{sh}_{X,x̄}`. For every
reduced `R₀`-algebra `L` which is flat over `R₀` (e.g. a field over `Frac R₀`), `A ⊗_{R₀} L` is
reduced (cf. EGA IV 18.8): `𝒪_{X,x} ⊗_{R₀} L` is a localization of `Γ(W) ⊗_{Γ(U)} L`, smooth over
`L` (Stacks 033B, `Algebra.isReduced_of_smooth`); the local rings of the étale neighbourhoods stay
reduced after `⊗_{R₀} L`; and `⊗_{R₀} L` commutes with the colimit defining `A`, by the
equational criterion of flatness for `L`. This is used in XIII.5.5 over a base which is not a
field: the local rings of the geometric generic fibre `Spec A ×_S Spec \overline{Frac R₀}` must be
domains.

* `isReduced_tensorProduct_of_isLocalization_of_smooth`;
* `isReduced_etaleNbhd_stalk_tensorProduct`;
* `isReduced_strictHenselization_tensorProduct`;
* `isReduced_stalk_tensorProduct_of_smooth`;
* `isReduced_strictLocalization_tensorProduct`.
-/

universe u

open CategoryTheory AlgebraicGeometry IsLocalRing
open scoped TensorProduct

namespace SGA.SGA1.ExposeXIII

section Ring

/-- If `A ⊗_k L` is reduced, so is `B ⊗_k L` for a localization `B` of `A` (over any base ring
`k`). -/
lemma isReduced_tensorProduct_of_isLocalization' {k A : Type u} [CommRing k] [CommRing A]
    [Algebra k A] (L : Type u) [CommRing L] [Algebra k L] (M : Submonoid A) (B : Type u)
    [CommRing B] [Algebra A B] [Algebra k B] [IsScalarTower k A B] [IsLocalization M B]
    [IsReduced (A ⊗[k] L)] : IsReduced (B ⊗[k] L) := by
  let := (Algebra.TensorProduct.map (IsScalarTower.toAlgHom k A B) (AlgHom.id k L)).toAlgebra
  have : IsScalarTower A (A ⊗[k] L) (B ⊗[k] L) := .of_algebraMap_eq fun a ↦ by
    simp [RingHom.algebraMap_toAlgebra, Algebra.TensorProduct.algebraMap_apply]
  have := IsLocalization.tensorProduct_tensorProduct k L M B (by
    ext; simp [RingHom.algebraMap_toAlgebra])
  exact isReduced_localizationPreserves (Algebra.algebraMapSubmonoid (A ⊗[k] L) M)
    (B ⊗[k] L) ‹_›

/-- Let `A₀ → B₀` be smooth, `R₀` a localization of `A₀`, `O` a localization of `B₀` which is an
`R₀`-algebra compatibly, and `L` a reduced `R₀`-algebra. Then `O ⊗_{R₀} L` is reduced: it is
`O ⊗_{A₀} L`, a localization of `B₀ ⊗_{A₀} L`, which is smooth over `L`. -/
theorem isReduced_tensorProduct_of_isLocalization_of_smooth {A₀ B₀ R₀ O L : Type u} [CommRing A₀]
    [CommRing B₀] [CommRing R₀] [CommRing O] [CommRing L] [IsReduced L] [Algebra A₀ B₀]
    [Algebra.Smooth A₀ B₀] [Algebra A₀ R₀] (P : Submonoid A₀) [IsLocalization P R₀]
    [Algebra B₀ O] (M : Submonoid B₀) [IsLocalization M O] [Algebra A₀ O] [IsScalarTower A₀ B₀ O]
    [Algebra R₀ O] [IsScalarTower A₀ R₀ O] [Algebra R₀ L] : IsReduced (O ⊗[R₀] L) := by
  let _ : Algebra A₀ L := ((algebraMap R₀ L).comp (algebraMap A₀ R₀)).toAlgebra
  have : IsScalarTower A₀ R₀ L := .of_algebraMap_eq fun _ ↦ rfl
  have : IsReduced (L ⊗[A₀] B₀) := Algebra.isReduced_of_smooth L (L ⊗[A₀] B₀)
  have : IsReduced (B₀ ⊗[A₀] L) :=
    isReduced_of_injective (Algebra.TensorProduct.comm A₀ B₀ L).toAlgHom
      (AlgEquiv.injective _)
  have : IsReduced (O ⊗[A₀] L) := isReduced_tensorProduct_of_isLocalization' L M O
  have : TensorProduct.CompatibleSMul A₀ R₀ O L :=
    IsLocalization.tensorProduct_compatibleSMul P R₀ O L
  exact isReduced_of_injective
    (Algebra.TensorProduct.equivOfCompatibleSMul A₀ R₀ A₀ O L).toAlgHom (AlgEquiv.injective _)

end Ring

section Henselization

open IsLocalRing

variable {R₀ : Type u} [CommRing R₀] {R : Type u} [CommRing R] [Algebra R₀ R] {K : Type u}
  [Field K] [Algebra R K]

/-- The `R₀`-algebra structure on the ring of a standard étale neighbourhood, through `R`. -/
noncomputable abbrev etaleNbhdRingAlgebra (R₀ : Type u) [CommRing R₀] [Algebra R₀ R]
    (N : EtaleNbhd R K) : Algebra R₀ N.pair.Ring :=
  ((algebraMap R N.pair.Ring).comp (algebraMap R₀ R)).toAlgebra

-- low priority, so that it is not used for `R₀ = R` instead of the given `R`-algebra structure
attribute [local instance 10] etaleNbhdRingAlgebra

lemma etaleNbhd_isScalarTower_ring (N : EtaleNbhd R K) : IsScalarTower R₀ R N.pair.Ring :=
  .of_algebraMap_eq fun _ ↦ rfl

attribute [local instance] etaleNbhd_isScalarTower_ring

lemma etaleNbhd_isScalarTower_stalk (N : EtaleNbhd R K) : IsScalarTower R₀ R N.Stalk :=
  .of_algebraMap_eq fun c ↦ by
    rw [IsScalarTower.algebraMap_apply R₀ N.pair.Ring N.Stalk,
      IsScalarTower.algebraMap_apply R₀ R N.pair.Ring, ← IsScalarTower.algebraMap_apply]

attribute [local instance] etaleNbhd_isScalarTower_stalk

/-- The local ring of a pointed standard étale neighbourhood of `R` stays reduced after `⊗_{R₀} L`
when `R` does: it is a localization of an étale `R ⊗_{R₀} L`-algebra. -/
theorem isReduced_etaleNbhd_stalk_tensorProduct (N : EtaleNbhd R K) (L : Type u) [CommRing L]
    [Algebra R₀ L] [IsReduced (R ⊗[R₀] L)] : IsReduced (N.Stalk ⊗[R₀] L) := by
  have : IsReduced ((R ⊗[R₀] L) ⊗[R] N.pair.Ring) :=
    Algebra.isReduced_of_smooth (R ⊗[R₀] L) ((R ⊗[R₀] L) ⊗[R] N.pair.Ring)
  have : IsReduced (N.pair.Ring ⊗[R] (R ⊗[R₀] L)) :=
    isReduced_of_injective (Algebra.TensorProduct.comm R N.pair.Ring (R ⊗[R₀] L)).toAlgHom
      (AlgEquiv.injective _)
  have : IsReduced (N.pair.Ring ⊗[R₀] L) :=
    isReduced_of_injective
      (Algebra.TensorProduct.cancelBaseChange R₀ R R N.pair.Ring L).symm.toAlgHom
      (AlgEquiv.injective _)
  exact isReduced_tensorProduct_of_isLocalization' L N.prime.primeCompl N.Stalk

/-- The strict henselization `StrictHenselization R K` stays reduced after `⊗_{R₀} L`, for `L`
flat over `R₀`, as soon as the local rings of the étale neighbourhoods do: base change commutes
with the colimit (equational criterion of flatness for `L`). -/
theorem isReduced_strictHenselization_tensorProduct [Algebra R₀ (StrictHenselization R K)]
    [IsScalarTower R₀ R (StrictHenselization R K)] (L : Type u) [CommRing L] [Algebra R₀ L]
    [Module.Flat R₀ L] (h : ∀ N : EtaleNbhd R K, IsReduced (N.Stalk ⊗[R₀] L)) :
    IsReduced (StrictHenselization R K ⊗[R₀] L) := by
  classical
  let SH := StrictHenselization R K
  let ofk (N : EtaleNbhd R K) : N.Stalk →ₐ[R₀] SH := (StrictHenselization.of N).restrictScalars R₀
  let tr {N N' : EtaleNbhd R K} (h : N ≤ N') : N.Stalk →ₐ[R₀] N'.Stalk :=
    (EtaleNbhd.transition N N' h).restrictScalars R₀
  let Φ (N : EtaleNbhd R K) : N.Stalk ⊗[R₀] L →ₐ[R₀] SH ⊗[R₀] L :=
    Algebra.TensorProduct.map (ofk N) (AlgHom.id R₀ L)
  let Ψ {N N' : EtaleNbhd R K} (h : N ≤ N') : N.Stalk ⊗[R₀] L →ₐ[R₀] N'.Stalk ⊗[R₀] L :=
    Algebra.TensorProduct.map (tr h) (AlgHom.id R₀ L)
  have hΦΨ {N N' : EtaleNbhd R K} (h : N ≤ N') (w : N.Stalk ⊗[R₀] L) :
      Φ N' (Ψ h w) = Φ N w := by
    rw [← AlgHom.comp_apply]
    congr 1
    refine Algebra.TensorProduct.ext' fun x l ↦ ?_
    simp [Φ, Ψ, ofk, tr]
  -- every element comes from a neighbourhood
  have hsurj (z : SH ⊗[R₀] L) : ∃ (N : EtaleNbhd R K) (w : N.Stalk ⊗[R₀] L), Φ N w = z := by
    induction z using TensorProduct.induction_on with
    | zero => exact ⟨EtaleNbhd.trivial, 0, map_zero _⟩
    | tmul s l =>
      obtain ⟨N, x, rfl⟩ := StrictHenselization.exists_of s
      exact ⟨N, x ⊗ₜ l, rfl⟩
    | add x y hx hy =>
      obtain ⟨N₁, w₁, rfl⟩ := hx
      obtain ⟨N₂, w₂, rfl⟩ := hy
      obtain ⟨N, h₁, h₂⟩ := exists_ge_ge N₁ N₂
      exact ⟨N, Ψ h₁ w₁ + Ψ h₂ w₂, by rw [map_add, hΦΨ, hΦΨ]⟩
  -- an element killed in the colimit is killed in some neighbourhood
  have hker {N : EtaleNbhd R K} (w : N.Stalk ⊗[R₀] L) (hw : Φ N w = 0) :
      ∃ (N' : EtaleNbhd R K) (h : N ≤ N'), Ψ h w = 0 := by
    obtain ⟨T, rfl⟩ := TensorProduct.exists_finset w
    have hw' : ∑ i : T, ofk N (i : N.Stalk × L).1 ⊗ₜ[R₀] (i : N.Stalk × L).2 = 0 := by
      rw [← hw, map_sum, ← Finset.sum_coe_sort T]
      simp [Φ]
    have hinj : Function.Injective (LinearMap.rTensor L
        (Submodule.span R₀ (Set.range fun i : T ↦ ofk N (i : N.Stalk × L).1)).subtype) :=
      Module.Flat.rTensor_preserves_injective_linearMap _ (Submodule.injective_subtype _)
    obtain ⟨k, a, y, hay, ham⟩ :=
      TensorProduct.vanishesTrivially_of_sum_tmul_eq_zero_of_rTensor_injective R₀ hinj hw'
    -- each relation `∑ᵢ aᵢⱼ xᵢ = 0` holds in some neighbourhood
    have hrel (j : Fin k) : ∃ (N' : EtaleNbhd R K) (h : N ≤ N'),
        tr h (∑ i : T, a i j • (i : N.Stalk × L).1) = 0 := by
      have : ofk N (∑ i : T, a i j • (i : N.Stalk × L).1) = 0 := by
        rw [map_sum]
        simpa only [map_smul] using ham j
      exact StrictHenselization.of_eq_zero_iff _ |>.mp this
    choose Nf hNf hzero using hrel
    obtain ⟨M, hM⟩ := (insert N (Finset.univ.image Nf)).exists_le
    have hNM : N ≤ M := hM N (Finset.mem_insert_self _ _)
    refine ⟨M, hNM, ?_⟩
    have hrelM (j : Fin k) : ∑ i : T, a i j • tr hNM (i : N.Stalk × L).1 = 0 := by
      have hle : Nf j ≤ M := hM _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _
        (Finset.mem_univ j)))
      have e := hzero j
      have : tr hNM (∑ i : T, a i j • (i : N.Stalk × L).1) = 0 := by
        change EtaleNbhd.transition N M hNM _ = 0
        rw [← DirectedSystem.map_map' (f := EtaleNbhd.transition (R := R) (K := K)) (hNf j) hle]
        change EtaleNbhd.transition (Nf j) M hle (tr (hNf j) _) = 0
        rw [e, map_zero]
      rw [map_sum] at this
      simpa only [map_smul] using this
    have := TensorProduct.sum_tmul_eq_zero_of_vanishesTrivially R₀
      (m := fun i : T ↦ tr hNM (i : N.Stalk × L).1) (n := fun i : T ↦ (i : N.Stalk × L).2)
      ⟨k, a, y, hay, hrelM⟩
    rw [map_sum, ← Finset.sum_coe_sort]
    exact this
  -- `SH ⊗_{R₀} L` is reduced
  refine ⟨fun z ⟨m, hm⟩ ↦ ?_⟩
  obtain ⟨N, w, rfl⟩ := hsurj z
  obtain ⟨N', h', hw⟩ := hker (w ^ m) (by rw [map_pow, hm])
  have := h N'
  have h0 : Ψ h' w = 0 := IsReduced.eq_zero _ ⟨m, by rw [← map_pow, hw]⟩
  rw [← hΦΨ h', h0, map_zero]

end Henselization

section Scheme

set_option backward.isDefEq.respectTransparency false in
/-- If `p : X ⟶ S` is smooth near `x`, then `𝒪_{X,x} ⊗_{𝒪_{S,s}} L` is reduced for every reduced
`𝒪_{S,s}`-algebra `L` (`s = p(x)`): for affine opens `x ∈ W ⊆ p⁻¹ U`, `Γ(U) → Γ(W)` is smooth,
and `𝒪_{X,x}`, `𝒪_{S,s}` are localizations of `Γ(W)`, `Γ(U)`
(`isReduced_tensorProduct_of_isLocalization_of_smooth`). -/
theorem isReduced_stalk_tensorProduct_of_smooth {X S : Scheme.{u}} (p : X ⟶ S) {x : X}
    {V : X.Opens} (hxV : x ∈ V) [Smooth (V.ι ≫ p)] (L : Type u) [CommRing L] [IsReduced L]
    [Algebra (S.presheaf.stalk (p x)) L] :
    letI := (p.stalkMap x).hom.toAlgebra
    IsReduced (X.presheaf.stalk x ⊗[S.presheaf.stalk (p x)] L) := by
  -- affine neighbourhoods `p x ∈ U` and `x ∈ W ⊆ V ∩ p⁻¹ U`
  obtain ⟨U, hU, hxU⟩ : ∃ U : S.Opens, IsAffineOpen U ∧ p x ∈ U := by
    obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
      S.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (p x)) isOpen_univ
    exact ⟨U, hU, hxU⟩
  obtain ⟨W, hW, hxW, hWV⟩ : ∃ W : X.Opens, IsAffineOpen W ∧ x ∈ W ∧ W ≤ V ⊓ p ⁻¹ᵁ U := by
    obtain ⟨_, ⟨W, hW, rfl⟩, hxW, hWV⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
      (show x ∈ V ⊓ p ⁻¹ᵁ U from ⟨hxV, hxU⟩) (V ⊓ p ⁻¹ᵁ U).2
    exact ⟨W, hW, hxW, hWV⟩
  have hWU : W ≤ p ⁻¹ᵁ U := hWV.trans inf_le_right
  have : Smooth (W.ι ≫ p) := by
    rw [← X.homOfLE_ι (hWV.trans inf_le_left), Category.assoc]
    infer_instance
  -- `Γ(U) → Γ(W)` is smooth
  have hsm : (p.appLE U W hWU).hom.Smooth := by
    have : IsAffine (W : Scheme.{u}) := hW
    have e₂ : (⊤ : (W : Scheme.{u}).Opens) ≤ W.ι ⁻¹ᵁ W := fun y _ ↦ y.2
    have h := HasRingHomProperty.appLE @Smooth (W.ι ≫ p) inferInstance ⟨U, hU⟩
      ⟨⊤, isAffineOpen_top _⟩ (fun y _ ↦ hWU y.2)
    rw [← Scheme.Hom.appLE_comp_appLE W.ι p U W ⊤ hWU e₂, CommRingCat.hom_comp] at h
    exact (RingHom.Smooth.respectsIso.cancel_right_isIso _ _).mp h
  -- the localizations
  let _ : Algebra Γ(S, U) Γ(X, W) := (p.appLE U W hWU).hom.toAlgebra
  have : Algebra.Smooth Γ(S, U) Γ(X, W) := hsm
  let _ : Algebra Γ(S, U) (S.presheaf.stalk (p x)) := S.presheaf.algebra_section_stalk ⟨p x, hxU⟩
  have := hU.isLocalization_stalk ⟨p x, hxU⟩
  let _ : Algebra Γ(X, W) (X.presheaf.stalk x) := X.presheaf.algebra_section_stalk ⟨x, hxW⟩
  have := hW.isLocalization_stalk ⟨x, hxW⟩
  let _ : Algebra (S.presheaf.stalk (p x)) (X.presheaf.stalk x) := (p.stalkMap x).hom.toAlgebra
  let _ : Algebra Γ(S, U) (X.presheaf.stalk x) :=
    ((algebraMap Γ(X, W) (X.presheaf.stalk x)).comp (algebraMap Γ(S, U) Γ(X, W))).toAlgebra
  have : IsScalarTower Γ(S, U) Γ(X, W) (X.presheaf.stalk x) := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower Γ(S, U) (S.presheaf.stalk (p x)) (X.presheaf.stalk x) :=
    .of_algebraMap_eq fun a ↦ by
      change X.presheaf.germ W x hxW (p.appLE U W hWU a) =
        p.stalkMap x (S.presheaf.germ U (p x) hxU a)
      rw [Scheme.Hom.germ_stalkMap_apply, Scheme.Hom.appLE, CommRingCat.comp_apply,
        TopCat.Presheaf.germ_res_apply]
  exact isReduced_tensorProduct_of_isLocalization_of_smooth (A₀ := Γ(S, U)) (B₀ := Γ(X, W))
    (hU.primeIdealOf ⟨p x, hxU⟩).asIdeal.primeCompl (hW.primeIdealOf ⟨x, hxW⟩).asIdeal.primeCompl

end Scheme

section Main

set_option backward.isDefEq.respectTransparency false in
/-- Let `p : X ⟶ S` be smooth near the image `x` of a geometric point `ξ`, `R₀ = 𝒪_{S,p(x)}` and
`A = 𝒪^{sh}_{X,x̄}`, an `R₀`-algebra through `𝒪_{S,p(x)} → 𝒪_{X,x} → A`. Then `A ⊗_{R₀} L` is
reduced for every reduced `R₀`-algebra `L` which is flat over `R₀`. -/
theorem isReduced_strictLocalization_tensorProduct {X S : Scheme.{u}} (p : X ⟶ S)
    {Ω : Type u} [Field Ω] (ξ : Spec (.of Ω) ⟶ X) {V : X.Opens} (hxV : ξ.imagePoint ∈ V)
    [Smooth (V.ι ≫ p)] (L : Type u) [CommRing L] [IsReduced L]
    [Algebra (S.presheaf.stalk (p ξ.imagePoint)) L]
    [Module.Flat (S.presheaf.stalk (p ξ.imagePoint)) L] :
    letI := (p.stalkMap ξ.imagePoint ≫ ξ.toStrictLocalization).hom.toAlgebra
    IsReduced (ξ.strictLocalization ⊗[S.presheaf.stalk (p ξ.imagePoint)] L) := by
  let _ : Algebra (S.presheaf.stalk (p ξ.imagePoint)) (X.presheaf.stalk ξ.imagePoint) :=
    (p.stalkMap ξ.imagePoint).hom.toAlgebra
  have : IsReduced (X.presheaf.stalk ξ.imagePoint ⊗[S.presheaf.stalk (p ξ.imagePoint)] L) :=
    isReduced_stalk_tensorProduct_of_smooth p hxV L
  let _ := ξ.stalkAlgebra
  let _ : Algebra (S.presheaf.stalk (p ξ.imagePoint))
      (StrictHenselization (X.presheaf.stalk ξ.imagePoint) Ω) :=
    (p.stalkMap ξ.imagePoint ≫ ξ.toStrictLocalization).hom.toAlgebra
  have : IsScalarTower (S.presheaf.stalk (p ξ.imagePoint)) (X.presheaf.stalk ξ.imagePoint)
      (StrictHenselization (X.presheaf.stalk ξ.imagePoint) Ω) := .of_algebraMap_eq fun _ ↦ rfl
  exact isReduced_strictHenselization_tensorProduct L fun N ↦
    isReduced_etaleNbhd_stalk_tensorProduct N L

/-- The geometric generic fibre of `Spec 𝒪^{sh}_{X,x̄} ⟶ Spec 𝒪_{S,s}` is reduced, for `p : X ⟶ S`
smooth near `x` and `𝒪_{S,s}` a domain (`s = p(x)`): `A ⊗_{R₀} \overline{Frac R₀}` is reduced
(`isReduced_strictLocalization_tensorProduct`). -/
theorem isReduced_strictLocalization_tensorProduct_algebraicClosure {X S : Scheme.{u}}
    (p : X ⟶ S) {Ω : Type u} [Field Ω] (ξ : Spec (.of Ω) ⟶ X) {V : X.Opens}
    (hxV : ξ.imagePoint ∈ V) [Smooth (V.ι ≫ p)] [IsDomain (S.presheaf.stalk (p ξ.imagePoint))] :
    letI := (p.stalkMap ξ.imagePoint ≫ ξ.toStrictLocalization).hom.toAlgebra
    IsReduced (ξ.strictLocalization ⊗[S.presheaf.stalk (p ξ.imagePoint)]
      AlgebraicClosure (FractionRing (S.presheaf.stalk (p ξ.imagePoint)))) := by
  have : Module.Flat (S.presheaf.stalk (p ξ.imagePoint))
      (AlgebraicClosure (FractionRing (S.presheaf.stalk (p ξ.imagePoint)))) :=
    Module.Flat.trans _ (FractionRing (S.presheaf.stalk (p ξ.imagePoint))) _
  exact isReduced_strictLocalization_tensorProduct p ξ hxV _

end Main

end SGA.SGA1.ExposeXIII
