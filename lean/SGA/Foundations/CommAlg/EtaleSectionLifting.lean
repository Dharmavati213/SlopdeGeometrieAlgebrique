/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.RingTheory.AdicCompletion.RingHom
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.Localization.Away.Basic

/-!
# Lifting sections of an algebra that is étale outside a set of depth two

Let `E` be a `B`-algebra that becomes étale when `a` or `b` is inverted. Let `R → Q` be a surjective map of `B`-algebras with a
nilpotent kernel. Suppose that `a, b` is a regular sequence on `R`, in the strong form that `b` is regular on `R` too, and that `a` is
regular on `Q`. Then every `B`-algebra map `E → Q` lifts to `R`, in one way
(`Algebra.existsUnique_algHom_lift_of_regular`).

The idea: over the open set where `a` or `b` is invertible there is exactly one lift, since `E` is étale there. A section of `R` over this
open set is an element of `R`, since the rest has depth two.

With a limit: let `C` be complete for the topology of a regular element `t`, and let `a, b` be a regular sequence on `C/t`. Then
`E → C/t` lifts to `E → C` (`Algebra.exists_algHom_lift_of_isAdicComplete`).
-/

namespace Algebra

variable {B E : Type*} [CommRing B] [CommRing E] [Algebra B E] (a b : B)

/-- Two maps from `E` to a ring where `a` is invertible are equal if they agree modulo a nilpotent ideal, when `E` is unramified
where `a` is invertible. -/
theorem algHom_eq_of_isUnit {T : Type*} [CommRing T] [Algebra B T] (ha : IsUnit (algebraMap B T a))
    [FormallyUnramified B (Localization.Away (algebraMap B E a))] (J : Ideal T) (hJ : IsNilpotent J)
    (f f' : E →ₐ[B] T) (h : ∀ e, f e - f' e ∈ J) : f = f' := by
  have hu : ∀ (g : E →ₐ[B] T) (y : Submonoid.powers (algebraMap B E a)), IsUnit (g y) := by
    rintro g ⟨_, n, rfl⟩
    simpa using ha.pow n
  let F : ∀ g : E →ₐ[B] T, Localization.Away (algebraMap B E a) →ₐ[B] T := fun g =>
    IsLocalization.liftAlgHom (M := Submonoid.powers (algebraMap B E a)) (f := g) (hu g)
  have hF : ∀ (g : E →ₐ[B] T) (e : E), F g (algebraMap E _ e) = g e := fun g e =>
    IsLocalization.lift_eq _ e
  have key : (Ideal.Quotient.mkₐ B J).comp (F f) = (Ideal.Quotient.mkₐ B J).comp (F f') := by
    refine IsLocalization.algHom_ext (Submonoid.powers (algebraMap B E a)) ?_
    ext e
    change Ideal.Quotient.mk J (F f (algebraMap E _ e)) = Ideal.Quotient.mk J (F f' (algebraMap E _ e))
    rw [hF, hF]
    exact Ideal.Quotient.eq.2 (h e)
  have := FormallyUnramified.lift_unique J hJ (F f) (F f') key
  ext e
  rw [← hF f, ← hF f', this]

/-- A map from `E` to `T/J` lifts to `T` if `a` is invertible in `T`, the ideal `J` is nilpotent and `E` is smooth where `a` is
invertible. -/
theorem exists_algHom_lift_of_isUnit {T : Type*} [CommRing T] [Algebra B T] (ha : IsUnit (algebraMap B T a))
    [FormallySmooth B (Localization.Away (algebraMap B E a))] (J : Ideal T) (hJ : IsNilpotent J)
    (σ : E →ₐ[B] T ⧸ J) : ∃ f : E →ₐ[B] T, ∀ e, Ideal.Quotient.mk J (f e) = σ e := by
  have hu : ∀ y : Submonoid.powers (algebraMap B E a), IsUnit (σ y) := by
    rintro ⟨_, n, rfl⟩
    have h1 : IsUnit (algebraMap B (T ⧸ J) a) := by
      rw [IsScalarTower.algebraMap_apply B T (T ⧸ J)]
      exact ha.map _
    simpa using h1.pow n
  let F : Localization.Away (algebraMap B E a) →ₐ[B] T ⧸ J :=
    IsLocalization.liftAlgHom (M := Submonoid.powers (algebraMap B E a)) (f := σ) hu
  have hF : ∀ e : E, F (algebraMap E _ e) = σ e := fun e => IsLocalization.lift_eq _ e
  let G := FormallySmooth.lift J hJ F
  refine ⟨G.comp (IsScalarTower.toAlgHom B E _), fun e => ?_⟩
  change Ideal.Quotient.mk J (G (algebraMap E _ e)) = σ e
  rw [FormallySmooth.mk_lift, hF]

section

variable {R Q : Type*} [CommRing R] [CommRing Q] [Algebra B R] [Algebra B Q] (π : R →ₐ[B] Q)

/-- The image of the kernel in a localization of `R`. -/
theorem isNilpotent_map_ker (hn : IsNilpotent (RingHom.ker π)) (T : Type*) [CommRing T] [Algebra R T] :
    IsNilpotent ((RingHom.ker π).map (algebraMap R T)) := by
  obtain ⟨n, hn⟩ := hn
  exact ⟨n, by rw [← Ideal.map_pow, hn, Ideal.zero_eq_bot, Ideal.map_bot, Ideal.zero_eq_bot]⟩

/-- Over a ring where `a` is invertible there is a lift. -/
theorem exists_algHom_lift_localized (hπ : Function.Surjective π) (hn : IsNilpotent (RingHom.ker π))
    [FormallySmooth B (Localization.Away (algebraMap B E a))] (σ : E →ₐ[B] Q) (T : Type*) [CommRing T] [Algebra R T]
    [Algebra B T] [IsScalarTower B R T] (ha : IsUnit (algebraMap B T a)) :
    ∃ g : E →ₐ[B] T, ∀ (e : E) (r : R), π r = σ e →
      g e - algebraMap R T r ∈ (RingHom.ker π).map (algebraMap R T) := by
  let J := (RingHom.ker π).map (algebraMap R T)
  -- The map `Q → T/J`.
  let q : Q →ₐ[B] T ⧸ J :=
    (Ideal.Quotient.liftₐ (RingHom.ker π) ((Ideal.Quotient.mkₐ B J).comp (IsScalarTower.toAlgHom B R T))
      fun r hr => Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_map_of_mem _ hr)).comp
      (Ideal.quotientKerAlgEquivOfSurjective hπ).symm.toAlgHom
  have hq : ∀ r, q (π r) = Ideal.Quotient.mk J (algebraMap R T r) := by
    intro r
    have e : (Ideal.quotientKerAlgEquivOfSurjective hπ).symm (π r) = Ideal.Quotient.mk (RingHom.ker π) r := by
      rw [AlgEquiv.symm_apply_eq]
      rfl
    refine (congrArg (Ideal.Quotient.liftₐ (RingHom.ker π) ((Ideal.Quotient.mkₐ B J).comp
      (IsScalarTower.toAlgHom B R T)) fun r hr => Ideal.Quotient.eq_zero_iff_mem.2
        (Ideal.mem_map_of_mem _ hr)) e).trans ?_
    rfl
  obtain ⟨g, hg⟩ := exists_algHom_lift_of_isUnit a ha J (isNilpotent_map_ker π hn T) (q.comp σ)
  refine ⟨g, fun e r hr => ?_⟩
  have h1 : Ideal.Quotient.mk J (g e) = Ideal.Quotient.mk J (algebraMap R T r) := by
    rw [hg, ← hq, hr]
    rfl
  exact Ideal.Quotient.eq.1 h1

variable {a b}

theorem dvd_of_mul_pow {r : R} {x : R} (h : ∀ x y : R, algebraMap B R b * x = algebraMap B R a * y → algebraMap B R a ∣ x)
    (hr : ∀ x : R, algebraMap B R a * x = 0 → x = 0) (i : ℕ) (hx : algebraMap B R b * x = algebraMap B R a ^ i * r) :
    algebraMap B R a ^ i ∣ x := by
  induction i generalizing x r with
  | zero => simp
  | succ i ih =>
    obtain ⟨z, rfl⟩ := h x (algebraMap B R a ^ i * r) (by rw [hx]; ring)
    have h1 : algebraMap B R b * z = algebraMap B R a ^ i * r := by
      rw [← sub_eq_zero]
      refine hr _ ?_
      linear_combination hx
    rw [pow_succ']
    exact mul_dvd_mul_left _ (ih h1)

theorem dvd_of_pow_mul_pow {r : R} {x : R}
    (h : ∀ x y : R, algebraMap B R b * x = algebraMap B R a * y → algebraMap B R a ∣ x)
    (hr : ∀ x : R, algebraMap B R a * x = 0 → x = 0) (i j : ℕ)
    (hx : algebraMap B R b ^ j * x = algebraMap B R a ^ i * r) : algebraMap B R a ^ i ∣ x := by
  induction j generalizing x with
  | zero => exact ⟨r, by simpa using hx⟩
  | succ j ih =>
    obtain ⟨z, hz⟩ := ih (x := algebraMap B R b * x) (by rw [← hx]; ring)
    exact dvd_of_mul_pow h hr i hz

/-- Let `E` be a `B`-algebra that becomes étale when `a` or `b` is inverted. Let `π : R → Q` be a surjective map of `B`-algebras
with nilpotent kernel. Suppose that `a` and `b` are regular on `R`, that `b` is regular on `R/a`, and that `a` is regular on `Q`.
Then every `E → Q` lifts to `R`, in one way. -/
theorem existsUnique_algHom_lift_of_regular (hπ : Function.Surjective π) (hn : IsNilpotent (RingHom.ker π))
    [FormallyEtale B (Localization.Away (algebraMap B E a))]
    [FormallyEtale B (Localization.Away (algebraMap B E b))]
    (ha : ∀ x : R, algebraMap B R a * x = 0 → x = 0) (hb : ∀ x : R, algebraMap B R b * x = 0 → x = 0)
    (hab : ∀ x y : R, algebraMap B R b * x = algebraMap B R a * y → algebraMap B R a ∣ x)
    (haQ : ∀ x : Q, algebraMap B Q a * x = 0 → x = 0) (σ : E →ₐ[B] Q) : ∃! f : E →ₐ[B] R, π.comp f = σ := by
  have hpow : ∀ (n : ℕ) (x : R), algebraMap B R a ^ n * x = 0 → x = 0 := by
    intro n
    induction n with
    | zero => intro x h; simpa using h
    | succ n ih => intro x h; exact ih x (ha _ (by rw [← h]; ring))
  have hpowb : ∀ (n : ℕ) (x : R), algebraMap B R b ^ n * x = 0 → x = 0 := by
    intro n
    induction n with
    | zero => intro x h; simpa using h
    | succ n ih => intro x h; exact ih x (hb _ (by rw [← h]; ring))
  have hpowQ : ∀ (n : ℕ) (x : Q), algebraMap B Q a ^ n * x = 0 → x = 0 := by
    intro n
    induction n with
    | zero => intro x h; simpa using h
    | succ n ih => intro x h; exact ih x (haQ _ (by rw [← h]; ring))
  let Ra := Localization.Away (algebraMap B R a)
  let Rb := Localization.Away (algebraMap B R b)
  let Rab := Localization.Away (algebraMap B R a * algebraMap B R b)
  have hua : IsUnit (algebraMap B Ra a) := by
    rw [IsScalarTower.algebraMap_apply B R Ra]
    exact IsLocalization.Away.algebraMap_isUnit _
  have hub : IsUnit (algebraMap B Rb b) := by
    rw [IsScalarTower.algebraMap_apply B R Rb]
    exact IsLocalization.Away.algebraMap_isUnit _
  have huab : IsUnit (algebraMap R Rab (algebraMap B R a) * algebraMap R Rab (algebraMap B R b)) := by
    have h := IsLocalization.Away.algebraMap_isUnit (S := Rab) (algebraMap B R a * algebraMap B R b)
    exact map_mul (algebraMap R Rab) _ _ ▸ h
  have huab' := IsUnit.mul_iff.1 huab
  have hinj : Function.Injective (algebraMap R Ra) := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨⟨_, n, rfl⟩, hn⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers (algebraMap B R a)) Ra x).1 hx
    exact hpow n x hn
  -- the lifts where `a` or `b` is invertible
  obtain ⟨ga, hga⟩ := exists_algHom_lift_localized a π hπ hn σ Ra hua
  obtain ⟨gb, hgb⟩ := exists_algHom_lift_localized b π hπ hn σ Rb hub
  -- they agree where both are invertible
  let κa : Ra →ₐ[R] Rab := IsLocalization.liftAlgHom (M := Submonoid.powers (algebraMap B R a))
    (f := Algebra.ofId R Rab) (by
      rintro ⟨_, n, rfl⟩
      have := huab'.1.pow n
      rw [← map_pow] at this
      exact this)
  let κb : Rb →ₐ[R] Rab := IsLocalization.liftAlgHom (M := Submonoid.powers (algebraMap B R b))
    (f := Algebra.ofId R Rab) (by
      rintro ⟨_, n, rfl⟩
      have := huab'.2.pow n
      rw [← map_pow] at this
      exact this)
  have hmem : ∀ {T : Type _} [CommRing T] [Algebra R T] (κ : T →ₐ[R] Rab) (x : T),
      x ∈ (RingHom.ker π).map (algebraMap R T) → κ x ∈ (RingHom.ker π).map (algebraMap R Rab) := by
    intro T _ _ κ x hx
    have h1 := Ideal.mem_map_of_mem κ.toRingHom hx
    rw [Ideal.map_map] at h1
    have h2 : (κ.toRingHom).comp (algebraMap R T) = algebraMap R Rab := by
      ext r
      exact κ.commutes r
    rwa [h2] at h1
  have hagree : (κa.restrictScalars B).comp ga = (κb.restrictScalars B).comp gb := by
    have hu : IsUnit (algebraMap B Rab a) := by
      rw [IsScalarTower.algebraMap_apply B R Rab]
      exact huab'.1
    refine algHom_eq_of_isUnit a hu _ (isNilpotent_map_ker π hn Rab) _ _ fun e => ?_
    obtain ⟨r, hr⟩ := hπ (σ e)
    have h1 := hmem κa _ (hga e r hr)
    have h2 := hmem κb _ (hgb e r hr)
    rw [map_sub, AlgHom.commutes] at h1 h2
    have h3 := Ideal.sub_mem _ h1 h2
    simpa using h3
  -- so the lift where `a` is invertible comes from `R`
  have hrange : ∀ e, ga e ∈ (IsScalarTower.toAlgHom B R Ra).range := by
    intro e
    obtain ⟨i, r, hr⟩ := IsLocalization.Away.surj (algebraMap B R a) (ga e)
    obtain ⟨j, s, hs⟩ := IsLocalization.Away.surj (algebraMap B R b) (gb e)
    have h1 : κa (ga e) = κb (gb e) := AlgHom.congr_fun hagree e
    have h2 : algebraMap R Rab (algebraMap B R b ^ j * r) = algebraMap R Rab (algebraMap B R a ^ i * s) := by
      have e1 := congrArg κa hr
      have e2 := congrArg κb hs
      rw [map_mul, AlgHom.commutes, map_pow, AlgHom.commutes] at e1 e2
      rw [map_mul, map_mul, ← e1, ← e2, h1, map_pow, map_pow]
      ring
    obtain ⟨⟨_, N, rfl⟩, hN⟩ := (IsLocalization.eq_iff_exists
      (Submonoid.powers (algebraMap B R a * algebraMap B R b)) Rab).1 h2
    have h3 : algebraMap B R b ^ j * r = algebraMap B R a ^ i * s := by
      rw [← sub_eq_zero]
      refine hpowb N _ (hpow N _ ?_)
      change (algebraMap B R a * algebraMap B R b) ^ N * _ = (algebraMap B R a * algebraMap B R b) ^ N * _ at hN
      rw [mul_pow] at hN
      linear_combination hN
    obtain ⟨z, rfl⟩ := dvd_of_pow_mul_pow hab ha i j h3
    refine ⟨z, ?_⟩
    have hui : IsUnit (algebraMap R Ra (algebraMap B R a) ^ i) :=
      (IsLocalization.Away.algebraMap_isUnit (algebraMap B R a)).pow i
    refine (hui.mul_left_inj).1 ?_
    rw [hr, map_mul, map_pow, mul_comm]
    rfl
  let ιe := AlgEquiv.ofInjective (IsScalarTower.toAlgHom B R Ra) hinj
  let f : E →ₐ[B] R := ιe.symm.toAlgHom.comp (ga.codRestrict (IsScalarTower.toAlgHom B R Ra).range hrange)
  have hf : ∀ e, algebraMap R Ra (f e) = ga e := fun e =>
    congrArg Subtype.val (ιe.apply_symm_apply ⟨ga e, hrange e⟩)
  refine ⟨f, ?_, ?_⟩
  · ext e
    obtain ⟨r, hr⟩ := hπ (σ e)
    have h1 := hga e r hr
    rw [← hf, ← map_sub, IsLocalization.algebraMap_mem_map_algebraMap_iff (Submonoid.powers (algebraMap B R a))] at h1
    obtain ⟨_, ⟨n, rfl⟩, h2⟩ := h1
    have h3 : algebraMap B Q a ^ n * π (f e - r) = 0 := by
      have : π (algebraMap B R a ^ n * (f e - r)) = 0 := h2
      rwa [map_mul, map_pow, AlgHom.commutes] at this
    have h4 := hpowQ n _ h3
    rw [map_sub, sub_eq_zero] at h4
    exact h4.trans hr
  · intro f' hf'
    ext e
    refine hinj ?_
    rw [hf]
    have h1 : (IsScalarTower.toAlgHom B R Ra).comp f' = ga := by
      refine algHom_eq_of_isUnit a hua _ (isNilpotent_map_ker π hn Ra) _ _ fun e => ?_
      have := hga e (f' e) (AlgHom.congr_fun hf' e)
      rw [← neg_sub]
      exact Ideal.neg_mem_iff _ |>.2 this
    exact AlgHom.congr_fun h1 e

end

/-! ### The limit -/

section

variable {C : Type*} [CommRing C] [Algebra B C] (t : C)

/-- If `t` is regular and `a` is regular modulo `t`, then `a` is regular modulo `tⁿ`. -/
theorem dvd_pow_of_mul_dvd_pow {C : Type*} [CommRing C] {t c : C} (ht : ∀ x, t * x = 0 → x = 0)
    (hc : ∀ x, t ∣ c * x → t ∣ x) (n : ℕ) {x : C} (h : t ^ n ∣ c * x) : t ^ n ∣ x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    obtain ⟨z, rfl⟩ := hc x ((dvd_pow_self t n.succ_ne_zero).trans h)
    obtain ⟨y, hy⟩ := h
    have h1 : c * z = t ^ n * y := by
      rw [← sub_eq_zero]
      refine ht _ ?_
      linear_combination hy
    rw [pow_succ']
    exact mul_dvd_mul_left _ (ih ⟨y, h1⟩)

variable {a b t}

/-- Let `C` be complete for the topology of the powers of a regular element `t`. Let `E` be a `B`-algebra that becomes étale when `a`
or `b` is inverted. Suppose that `a` and `b` are regular on `C/t`, and `b` is regular on `C/(t, a)`. Then every map of `B`-algebras
`E → C/t` lifts to `E → C`. -/
theorem exists_algHom_lift_of_isAdicComplete [IsAdicComplete (Ideal.span {t}) C]
    [FormallyEtale B (Localization.Away (algebraMap B E a))]
    [FormallyEtale B (Localization.Away (algebraMap B E b))]
    (ht : ∀ x : C, t * x = 0 → x = 0) (ha : ∀ x : C, t ∣ algebraMap B C a * x → t ∣ x)
    (hb : ∀ x : C, t ∣ algebraMap B C b * x → t ∣ x)
    (hab : ∀ x y : C, t ∣ algebraMap B C b * x - algebraMap B C a * y → ∃ z, t ∣ x - algebraMap B C a * z)
    (σ : E →ₐ[B] C ⧸ Ideal.span {t}) :
    ∃ f : E →ₐ[B] C, (Ideal.Quotient.mkₐ B (Ideal.span {t})).comp f = σ := by
  let I := Ideal.span {t}
  have hI : ∀ (n : ℕ) (x : C), x ∈ I ^ n ↔ t ^ n ∣ x := fun n x => by
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  -- `b` is regular modulo `(tⁿ, a)`
  have hta : ∀ x y : C, t * x = algebraMap B C a * y → ∃ z, x = algebraMap B C a * z := by
    intro x y h
    obtain ⟨z, rfl⟩ := ha y ⟨x, h.symm⟩
    refine ⟨z, ?_⟩
    rw [← sub_eq_zero]
    refine ht _ ?_
    linear_combination h
  have hab' : ∀ (n : ℕ) (x y : C), t ^ n ∣ algebraMap B C b * x - algebraMap B C a * y →
      ∃ z, t ^ n ∣ x - algebraMap B C a * z := by
    intro n
    induction n with
    | zero => intro x y _; exact ⟨0, by simp⟩
    | succ n ih =>
      intro x y h
      obtain ⟨z, u, hu⟩ := hab x y ((dvd_pow_self t n.succ_ne_zero).trans h)
      obtain ⟨w, hw⟩ := h
      -- `x = a z + t u`, so `t b u` is `t^{n+1} w` modulo `a`
      obtain ⟨v, hv⟩ := hta (algebraMap B C b * u - t ^ n * w) (y - algebraMap B C b * z) (by
        linear_combination hw - algebraMap B C b * hu)
      obtain ⟨z', hz'⟩ := ih u v ⟨w, by linear_combination hv⟩
      refine ⟨z + t * z', ?_⟩
      obtain ⟨s, hs⟩ := hz'
      exact ⟨s, by linear_combination hu + t * hs⟩
  -- the lifts modulo `tⁿ`
  have hIle : ∀ n, I ^ (n + 1) ≤ I := fun n => Ideal.pow_le_self n.succ_ne_zero
  let π : ∀ n, C ⧸ I ^ (n + 1) →ₐ[B] C ⧸ I := fun n => Ideal.Quotient.factorₐ B (hIle n)
  have hπ : ∀ n, Function.Surjective (π n) := fun n => Ideal.Quotient.factor_surjective (hIle n)
  have hker : ∀ n, IsNilpotent (RingHom.ker (π n)) := by
    intro n
    refine ⟨n + 1, ?_⟩
    have h1 : RingHom.ker (π n) = I.map (Ideal.Quotient.mk (I ^ (n + 1))) := by
      ext x
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
      rw [RingHom.mem_ker]
      change Ideal.Quotient.mk I x = 0 ↔ _
      rw [Ideal.Quotient.eq_zero_iff_mem]
      constructor
      · exact fun h => Ideal.mem_map_of_mem _ h
      · intro h
        rw [Ideal.mem_quotient_iff_mem (hIle n)] at h
        exact h
    rw [h1, ← Ideal.map_pow, Ideal.map_quotient_self, Ideal.zero_eq_bot]
  have hreg : ∀ (n : ℕ) (c : B), (∀ x : C, t ∣ algebraMap B C c * x → t ∣ x) →
      ∀ x : C ⧸ I ^ n, algebraMap B (C ⧸ I ^ n) c * x = 0 → x = 0 := by
    intro n c hc x hx
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    have h1 : Ideal.Quotient.mk (I ^ n) (algebraMap B C c * x) = 0 := by
      rw [map_mul]
      exact hx
    rw [Ideal.Quotient.eq_zero_iff_mem, hI] at h1 ⊢
    exact dvd_pow_of_mul_dvd_pow ht hc n h1
  have hreg' : ∀ (n : ℕ) (x y : C ⧸ I ^ n), algebraMap B (C ⧸ I ^ n) b * x = algebraMap B (C ⧸ I ^ n) a * y →
      algebraMap B (C ⧸ I ^ n) a ∣ x := by
    intro n x y hxy
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    have h1 : Ideal.Quotient.mk (I ^ n) (algebraMap B C b * x) = Ideal.Quotient.mk (I ^ n) (algebraMap B C a * y) := by
      rw [map_mul, map_mul]
      exact hxy
    rw [Ideal.Quotient.eq, hI] at h1
    obtain ⟨z, hz⟩ := hab' n x y h1
    refine ⟨Ideal.Quotient.mk _ z, ?_⟩
    have h2 : Ideal.Quotient.mk (I ^ n) x = Ideal.Quotient.mk (I ^ n) (algebraMap B C a * z) :=
      Ideal.Quotient.eq.2 ((hI n _).2 hz)
    rw [h2, map_mul]
    rfl
  have hregI : ∀ x : C ⧸ I, algebraMap B (C ⧸ I) a * x = 0 → x = 0 := by
    intro x hx
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    have h1 : Ideal.Quotient.mk I (algebraMap B C a * x) = 0 := by
      rw [map_mul]
      exact hx
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at h1 ⊢
    exact ha x h1
  have hex : ∀ n, ∃! f : E →ₐ[B] C ⧸ I ^ (n + 1), (π n).comp f = σ := fun n =>
    existsUnique_algHom_lift_of_regular (π n) (hπ n) (hker n) (hreg _ a ha) (hreg _ b hb) (hreg' _) hregI σ
  let g : ∀ n, E →ₐ[B] C ⧸ I ^ (n + 1) := fun n => (hex n).choose
  have hg : ∀ n, (π n).comp (g n) = σ := fun n => (hex n).choose_spec.1
  have hcomp : ∀ {m n : ℕ} (h : m ≤ n),
      (Ideal.Quotient.factorₐ B (Ideal.pow_le_pow_right (I := I) (Nat.succ_le_succ h))).comp (g n) = g m := by
    intro m n h
    refine (hex m).choose_spec.2 _ ?_
    rw [← hg n]
    ext e
    change π m (Ideal.Quotient.factorₐ B (Ideal.pow_le_pow_right (I := I) (Nat.succ_le_succ h)) (g n e)) = π n (g n e)
    obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (g n e)
    rw [← hx]
    rfl
  -- the maps modulo all powers
  let h : ∀ n, E →ₐ[B] C ⧸ I ^ n := fun n =>
    (Ideal.Quotient.factorₐ B (Ideal.pow_le_pow_right (I := I) n.le_succ)).comp (g n)
  have hh : ∀ {m n : ℕ} (hle : m ≤ n),
      (Ideal.Quotient.factorₐ B (Ideal.pow_le_pow_right hle)).comp (h n) = h m := by
    intro m n hle
    have h1 := hcomp hle
    ext e
    change Ideal.Quotient.factorₐ B (Ideal.pow_le_pow_right hle) (Ideal.Quotient.factorₐ B
      (Ideal.pow_le_pow_right (I := I) n.le_succ) (g n e)) =
      Ideal.Quotient.factorₐ B (Ideal.pow_le_pow_right (I := I) m.le_succ) (g m e)
    rw [← h1]
    obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (g n e)
    rw [AlgHom.comp_apply, ← hx]
    rfl
  have hcompl : IsAdicComplete I C := inferInstance
  refine ⟨IsAdicComplete.liftAlgHom I h hh, ?_⟩
  ext e
  have h1 := IsAdicComplete.mk_liftAlgHom I h hh 1 e
  have h2 : g 0 e = Ideal.Quotient.factorₐ B (Ideal.pow_le_pow_right (I := I) (Nat.le_refl 1)) (h 1 e) := by
    have h3 := AlgHom.congr_fun (hcomp (Nat.zero_le 1)) e
    refine h3.symm.trans ?_
    obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (g 1 e)
    rw [AlgHom.comp_apply]
    change _ = Ideal.Quotient.factorₐ B (Ideal.pow_le_pow_right (I := I) (Nat.le_refl 1))
      (Ideal.Quotient.factorₐ B (Ideal.pow_le_pow_right (I := I) (Nat.le_succ 1)) (g 1 e))
    rw [← hx]
    rfl
  have h3 := AlgHom.congr_fun (hg 0) e
  refine Eq.trans ?_ h3
  change Ideal.Quotient.mk I (IsAdicComplete.liftAlgHom I h hh e) = π 0 (g 0 e)
  rw [h2, ← h1]
  rfl

end

end Algebra
