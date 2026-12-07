/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Topology.SheafCohomologyOpen

/-!
# The Leray argument with two rows, without spectral sequences

Let `f : Z → S` be continuous and `F` an abelian sheaf on `Z`.

* `TopCat.SheafH.LocallyZero f F n`: classes of degree `n` on `f⁻¹ V` vanish locally on `V` (that is,
  `Rⁿ f_* F = 0`).
* `TopCat.SheafH.pushforwardCohomologyMap_bijective`: if this holds for all `n > 0`, then
  `Hⁿ(S, f_* F) = Hⁿ(Z, F)`.
* `TopCat.SheafH.firstImage`: the sheaf `R¹ f_* F`, as a cokernel.
* `TopCat.SheafH.exists_kill`: suppose `Rⁿ f_* F = 0` for `n ≥ 2`. Then a class `ξ` of degree `q + 1 ≥ 2` on `Z`
  has an image `η ∈ H^q(S, R¹ f_* F)`; if a local homeomorphism `S₁ → S` kills `η`, there is a class `θ` in
  `H^{q+1}(S₁, f_* F)`; if `S₂ → S₁` kills `θ`, then `Z ×_S S₂ → Z` kills `ξ`.
-/

open CategoryTheory CategoryTheory.Limits TopologicalSpace Abelian Opposite
open Stacks.Cohomology.AbelianColimit (sheafPullback)
open TopCat.SheafCohomology Topology

universe u

namespace TopCat.SheafH

variable {Z S : TopCat.{u}}

/-- Classes of degree `n` on `f⁻¹ V` vanish locally on `V`: `Rⁿ f_* F = 0`. -/
def LocallyZero (f : Z ⟶ S) (F : AbSh Z) (n : ℕ) : Prop :=
  ∀ (V : Opens S) (x : Ext.{u} (freeOpen ((Opens.map f).obj V)) F n), ∀ s ∈ V,
    ∃ (V' : Opens S) (h : V' ≤ V), s ∈ V' ∧
      (Ext.mk₀ (freeOpenMap ((Opens.map f).monotone h))).comp x (zero_add n) = 0

theorem freeOpenMap_comp {W'' W' W : Opens Z} (h' : W'' ≤ W') (h : W' ≤ W) :
    freeOpenMap h' ≫ freeOpenMap h = freeOpenMap (h'.trans h) := by
  apply (freeOpenHomEquiv W'' _).injective
  rw [freeOpenHomEquiv_freeOpenMap_comp, freeOpenHomEquiv_apply, freeOpenHomEquiv_apply,
    freeOpenMap_sec, freeOpenMap_sec, ← ConcreteCategory.comp_apply, ← Functor.map_comp]
  rfl

theorem locallyZero_of_injective (f : Z ⟶ S) (J : AbSh Z) [Injective J] (n : ℕ) (hn : 0 < n) :
    LocallyZero f J n := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  intro V x s hs
  refine ⟨V, le_rfl, hs, ?_⟩
  rw [Ext.eq_zero_of_injective x, Ext.comp_zero]

theorem LocallyZero.X₃ {f : Z ⟶ S} {T : ShortComplex (AbSh Z)} (hT : T.ShortExact) {n : ℕ}
    (h₁ : LocallyZero f T.X₁ (n + 1)) (h₂ : LocallyZero f T.X₂ n) : LocallyZero f T.X₃ n := by
  intro V x s hs
  obtain ⟨V', h, hs', hx⟩ := h₁ V (x.comp hT.extClass rfl) s hs
  rw [← Ext.comp_assoc (h₁₂ := zero_add n) (h₂₃ := rfl) (h := by omega)] at hx
  obtain ⟨y, hy⟩ := Ext.covariant_sequence_exact₃ _ hT _ rfl hx
  obtain ⟨V'', h', hs'', hy'⟩ := h₂ V' y s hs'
  refine ⟨V'', h'.trans h, hs'', ?_⟩
  rw [← freeOpenMap_comp ((Opens.map f).monotone h') ((Opens.map f).monotone h),
    ← Ext.mk₀_comp_mk₀_assoc, ← hy, ← Ext.comp_assoc_of_third_deg_zero, hy', Ext.zero_comp]

/-- If `R¹ f_* T₁ = 0`, the direct images of a short exact sequence `T` form a short exact sequence. -/
theorem shortExact_map_pushforward' (f : Z ⟶ S) {T : ShortComplex (AbSh Z)} (hT : T.ShortExact)
    (h₁ : LocallyZero f T.X₁ 1) : (T.map (sheafPushforward f)).ShortExact := by
  have hmono : Mono ((sheafPushforward f).map T.f) := by
    have := hT.mono_f
    infer_instance
  have hex : (T.map (sheafPushforward f)).Exact :=
    hT.exact.map_of_mono_of_preservesKernel _ hT.mono_f inferInstance
  have hepi : Epi ((sheafPushforward f).map T.g) := by
    refine (TopCat.Sheaf.isLocallySurjective_iff_epi (C := AddCommGrpCat.{u})
      ((sheafPushforward f).map T.g)).1 ?_
    refine (TopCat.Presheaf.isLocallySurjective_iff _).2 fun V t s hs => ?_
    let W := (Opens.map f).obj V
    let φ : freeOpen W ⟶ T.X₃ := (freeOpenHomEquiv W _).symm t
    obtain ⟨V', h, hs', hx⟩ := h₁ V ((Ext.mk₀ φ).comp hT.extClass (zero_add 1)) s hs
    rw [Ext.mk₀_comp_mk₀_assoc] at hx
    obtain ⟨y, hy⟩ := Ext.covariant_sequence_exact₃ _ hT _ (zero_add 1) hx
    obtain ⟨ψ, rfl⟩ := (Ext.mk₀_bijective _ _).2 y
    rw [Ext.mk₀_comp_mk₀] at hy
    have hy' := (Ext.mk₀_bijective _ _).1 hy
    refine ⟨V', h, ⟨freeOpenHomEquiv ((Opens.map f).obj V') T.X₂ ψ, ?_⟩, hs'⟩
    have h2 := congrArg (freeOpenHomEquiv _ _) hy'
    rw [freeOpenHomEquiv_comp, freeOpenHomEquiv_freeOpenMap_comp] at h2
    refine h2.trans (congrArg _ ?_)
    exact (freeOpenHomEquiv W _).apply_symm_apply t
  exact ShortComplex.ShortExact.mk' hex hmono hepi

/-- If `Rⁿ f_* G = 0` for all `n > 0`, then `Hⁿ(S, f_* G) = Hⁿ(Z, G)`. -/
theorem pushforwardCohomologyMap_bijective (f : Z ⟶ S) (n : ℕ) (G : AbSh Z)
    (hG : ∀ m, 0 < m → LocallyZero f G m) :
    Function.Bijective (pushforwardCohomologyMap f G n) :=
  CategoryTheory.Abelian.Ext.bijective_of_dimension_shifting (sheafPushforward f)
    (fun G => ∀ m, 0 < m → LocallyZero f G m) _ _ (pushforwardCohomologyMap f)
    (fun φ m x => pushforwardCohomologyMap_map f φ m x)
    (fun hS hS' _ x => pushforwardCohomologyMap_comp_extClass f hS hS' x)
    (pushforwardCohomologyMap_zero_bijective f)
    (fun J _ m hm => locallyZero_of_injective f J m hm)
    (fun J _ => Adjunction.map_injective (pullbackAdjunction f) J inferInstance)
    (fun hS h₁ h₂ m hm => LocallyZero.X₃ hS (h₁ (m + 1) m.succ_pos) (h₂ m hm))
    (fun hS h₁ => shortExact_map_pushforward' f hS (h₁ 1 one_pos)) n G hG

/-! ### The first direct image -/

section FirstImage

variable (f : Z ⟶ S) {T : ShortComplex (AbSh Z)}

/-- The sheaf `f_* T₂ / f_* T₁`. -/
noncomputable abbrev imageQuotient (T : ShortComplex (AbSh Z)) : AbSh S :=
  cokernel ((sheafPushforward f).map T.f)

/-- The map `f_* T₂ / f_* T₁ → f_* T₃`. -/
noncomputable abbrev imageQuotientMap (T : ShortComplex (AbSh Z)) :
    imageQuotient f T ⟶ (sheafPushforward f).obj T.X₃ :=
  cokernel.desc _ ((sheafPushforward f).map T.g) (T.map (sheafPushforward f)).zero

/-- The sheaf `R¹ f_* T₁`, as the cokernel of `f_* T₂ → f_* T₃` (for `T₂` injective). -/
noncomputable abbrev firstImage (T : ShortComplex (AbSh Z)) : AbSh S :=
  cokernel (imageQuotientMap f T)

variable (hT : T.ShortExact)
include hT

theorem mono_map_pushforward : Mono ((sheafPushforward f).map T.f) := by
  have := hT.mono_f
  infer_instance

theorem mono_imageQuotientMap : Mono (imageQuotientMap f T) := by
  have hex : (T.map (sheafPushforward f)).Exact :=
    hT.exact.map_of_mono_of_preservesKernel _ hT.mono_f inferInstance
  exact hex.mono_cokernelDesc

theorem shortExact_imageQuotient :
    (ShortComplex.mk _ _ (cokernel.condition ((sheafPushforward f).map T.f))).ShortExact :=
  have := mono_map_pushforward f hT
  { exact := ShortComplex.exact_cokernel _ }

theorem shortExact_firstImage :
    (ShortComplex.mk _ _ (cokernel.condition (imageQuotientMap f T))).ShortExact :=
  have := mono_imageQuotientMap f hT
  { exact := ShortComplex.exact_cokernel _ }

end FirstImage

theorem cohomologyPullback_comp_extClass {X Y : TopCat.{u}} (p : X ⟶ Y) {T : ShortComplex (AbSh Y)}
    (hT : T.ShortExact) (n : ℕ) (x : CategoryTheory.Sheaf.H.{u} T.X₃ n) :
    cohomologyPullback p T.X₁ (n + 1) (Ext.comp x hT.extClass rfl) =
      Ext.comp (cohomologyPullback p T.X₃ n x) (hT.map_of_exact (sheafPullback p)).extClass rfl := by
  rw [cohomologyPullback_apply, cohomologyPullback_apply, Ext.mapExactFunctor_comp,
    Ext.mapExactFunctor_extClass, Ext.comp_assoc]
  omega

theorem exists_map_eq_cohomologyPullback {X Y : TopCat.{u}} (p : X ⟶ Y) {T : ShortComplex (AbSh Y)}
    (hT : T.ShortExact) (q : ℕ) (x : CategoryTheory.Sheaf.H.{u} T.X₂ q)
    (hx : cohomologyPullback p _ q (CategoryTheory.Sheaf.H.map T.g q x) = 0) :
    ∃ κ : CategoryTheory.Sheaf.H.{u} ((sheafPullback p).obj T.X₁) q,
      CategoryTheory.Sheaf.H.map ((sheafPullback p).map T.f) q κ = cohomologyPullback p _ q x := by
  rw [cohomologyPullback_map] at hx
  exact Ext.covariant_sequence_exact₂ _ (hT.map_of_exact (sheafPullback p)) _ hx

theorem cohomologyPullback_eq_zero_of_comp_extClass {X Y : TopCat.{u}} (p : X ⟶ Y)
    {T : ShortComplex (AbSh Y)} (hT : T.ShortExact) (q : ℕ) (κ : CategoryTheory.Sheaf.H.{u} T.X₃ q)
    (hz : Subsingleton (CategoryTheory.Sheaf.H.{u} ((sheafPullback p).obj T.X₂) q))
    (hκ : cohomologyPullback p _ (q + 1) (Ext.comp κ hT.extClass rfl) = 0) :
    cohomologyPullback p _ q κ = 0 := by
  rw [cohomologyPullback_comp_extClass] at hκ
  obtain ⟨y, hy⟩ := Ext.covariant_sequence_exact₃ _ (hT.map_of_exact (sheafPullback p)) _ rfl hκ
  have hy0 : y = 0 := hz.elim _ _
  rw [← hy, hy0, Ext.zero_comp]

theorem cohomologyPullback_comp_eq_zero_iff {X Y W : TopCat.{u}} (p : X ⟶ Y) (v : W ⟶ X) (F : AbSh Y)
    (q : ℕ) (x : CategoryTheory.Sheaf.H.{u} F q) :
    cohomologyPullback (v ≫ p) F q x = 0 ↔ cohomologyPullback v _ q (cohomologyPullback p F q x) = 0 := by
  rw [cohomologyPullback_comp]
  exact map_eq_zero_iff _ (sheafH_map_bijective ((pullbackCompIso p v).inv.app F) q).1

/-- The Leray argument with two rows. -/
theorem exists_kill (f : Z ⟶ S) {T : ShortComplex (AbSh Z)} (hT : T.ShortExact) [Injective T.X₂]
    (h2 : ∀ n, 2 ≤ n → LocallyZero f T.X₁ n) (q : ℕ) (hq : 0 < q)
    (ξ : CategoryTheory.Sheaf.H.{u} T.X₁ (q + 1)) :
    ∃ η : CategoryTheory.Sheaf.H.{u} (firstImage f T) q,
      ∀ (S₁ : TopCat.{u}) (p₁ : S₁ ⟶ S), IsLocalHomeomorph p₁ → cohomologyPullback p₁ _ q η = 0 →
      ∃ θ : CategoryTheory.Sheaf.H.{u} ((sheafPullback p₁).obj ((sheafPushforward f).obj T.X₁)) (q + 1),
        ∀ (S₂ : TopCat.{u}) (p₂ : S₂ ⟶ S₁), IsLocalHomeomorph p₂ →
          cohomologyPullback p₂ _ (q + 1) θ = 0 →
        ∀ (Z' : TopCat.{u}) (h : Z' ⟶ Z) (f' : Z' ⟶ S₂), f' ≫ p₂ ≫ p₁ = h ≫ f →
          cohomologyPullback h _ (q + 1) ξ = 0 := by
  obtain ⟨ζ, hζ⟩ := Ext.covariant_sequence_exact₁ _ hT ξ (Ext.eq_zero_of_injective _) rfl
  have hQ : ∀ m, 0 < m → LocallyZero f T.X₃ m := fun m hm =>
    LocallyZero.X₃ hT (h2 (m + 1) (by omega)) (locallyZero_of_injective f _ m hm)
  obtain ⟨ζ₀, hζ₀⟩ := (pushforwardCohomologyMap_bijective f q T.X₃ hQ).2 ζ
  have hb := shortExact_firstImage f hT
  have ha := shortExact_imageQuotient f hT
  refine ⟨CategoryTheory.Sheaf.H.map (cokernel.π (imageQuotientMap f T)) q ζ₀, fun S₁ p₁ hp₁ hη => ?_⟩
  obtain ⟨κ, hκ⟩ := exists_map_eq_cohomologyPullback p₁ hb q ζ₀ hη
  have ha₁ := ha.map_of_exact (sheafPullback p₁)
  refine ⟨Ext.comp κ ha₁.extClass rfl, fun S₂ p₂ hp₂ hθ Z' h f' hf' => ?_⟩
  have hinj : Injective ((sheafPushforward f).obj T.X₂) :=
    Adjunction.map_injective (pullbackAdjunction f) T.X₂ inferInstance
  have hz : Subsingleton (CategoryTheory.Sheaf.H.{u}
      ((sheafPullback p₂).obj ((sheafPullback p₁).obj ((sheafPushforward f).obj T.X₂))) q) := by
    have h1 := subsingleton_H_pullback (p₂ ≫ p₁) (hp₁.comp hp₂) ((sheafPushforward f).obj T.X₂) q hq
    exact (Equiv.ofBijective _ (sheafH_map_bijective
      ((pullbackCompIso p₁ p₂).hom.app ((sheafPushforward f).obj T.X₂)) q)).symm.subsingleton
  have h1 : cohomologyPullback p₂ _ q κ = 0 :=
    cohomologyPullback_eq_zero_of_comp_extClass p₂ ha₁ q κ hz hθ
  have h3 : cohomologyPullback p₂ _ q (cohomologyPullback p₁ _ q ζ₀) = 0 := by
    rw [← hκ, cohomologyPullback_map, h1, map_zero]
  have h4 : cohomologyPullback (h ≫ f) _ q ζ₀ = 0 := by
    rw [← hf', cohomologyPullback_comp_eq_zero_iff,
      (cohomologyPullback_comp_eq_zero_iff p₁ p₂ _ q ζ₀).2 h3, map_zero]
  rw [cohomologyPullback_comp_eq_zero_iff] at h4
  have h5 : cohomologyPullback h _ q ζ = 0 := by
    rw [← hζ₀, pushforwardCohomologyMap_apply, cohomologyPullback_map]
    exact (congrArg _ h4).trans (map_zero _)
  rw [← hζ, cohomologyPullback_comp_extClass, h5, Ext.zero_comp]

end TopCat.SheafH
