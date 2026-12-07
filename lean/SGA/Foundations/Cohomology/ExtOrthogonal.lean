/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
import Mathlib.Algebra.Homology.ShortComplex.Exact
import Mathlib.CategoryTheory.Abelian.Exact
import Mathlib.CategoryTheory.Adjunction.Basic

/-!
# Objects with no extensions by the objects of a class

* `Ext.exists_epi_comp_eq_zero`: a class in `Ext^q(X, M)`, `q ≥ 1`, dies on some `Y → X` that is an
  epimorphism.
* `Ext.subsingleton_of_class`: let `P` be a class of objects such that every object is a quotient of
  an object of the class, and the kernel of an epimorphism between objects of the class is in the
  class. If `Ext^1(X, M) = 0` for all `X` in the class, then `Ext^q(X, M) = 0` for all `q ≥ 1`.
* `Ext.subsingleton_one_of_adjunction`: let `L` be left adjoint to `R`, and let `G` be injective. If
  `L` sends every monomorphism with cokernel `X` to a monomorphism, then `Ext^1(X, R(G)) = 0`.
-/

universe w v u v' u'

namespace CategoryTheory.Abelian.Ext

open CategoryTheory Limits

variable {A : Type u} [Category.{v} A] [Abelian A] [HasExt.{w} A]

section

variable [EnoughInjectives A]

/-- The short exact sequence `0 → M → I → I/M → 0` with `I` injective. -/
noncomputable abbrev injectiveSequence (M : A) : ShortComplex A :=
  ShortComplex.mk (Injective.ι M) (cokernel.π (Injective.ι M)) (cokernel.condition _)

omit [HasExt.{w} A] in
theorem shortExact_injectiveSequence (M : A) : (injectiveSequence M).ShortExact where
  exact := ShortComplex.exact_cokernel (Injective.ι M)

/-- A class in `Ext^{q+1}(X, M)` comes from a class in `Ext^q(X, I/M)`. -/
theorem exists_comp_extClass_injectiveSequence {X M : A} {q : ℕ} (x : Ext.{w} X M (q + 1)) :
    ∃ y : Ext.{w} X (cokernel (Injective.ι M)) q,
      y.comp (shortExact_injectiveSequence M).extClass rfl = x :=
  covariant_sequence_exact₁ X (shortExact_injectiveSequence M) x
    (Ext.eq_zero_of_injective _) rfl

/-- A class in `Ext^q(X, M)`, `q ≥ 1`, dies on some epimorphism `Y → X`. -/
theorem exists_epi_comp_eq_zero (q : ℕ) : ∀ {X M : A} (x : Ext.{w} X M (q + 1)),
    ∃ (Y : A) (p : Y ⟶ X), Epi p ∧ (mk₀ p).comp x (zero_add _) = 0 := by
  induction q with
  | zero =>
    intro X M x
    obtain ⟨y, rfl⟩ := exists_comp_extClass_injectiveSequence x
    obtain ⟨g, rfl⟩ := (mk₀_bijective X _).2 y
    refine ⟨pullback (cokernel.π (Injective.ι M)) g, pullback.snd _ _, inferInstance, ?_⟩
    have h : (mk₀ (cokernel.π (Injective.ι M))).comp
        (shortExact_injectiveSequence M).extClass (zero_add 1) = 0 :=
      (shortExact_injectiveSequence M).comp_extClass
    rw [← Ext.comp_assoc_of_second_deg_zero, mk₀_comp_mk₀, ← pullback.condition, ← mk₀_comp_mk₀,
      Ext.comp_assoc_of_second_deg_zero, h, Ext.comp_zero]
  | succ q ih =>
    intro X M x
    obtain ⟨y, rfl⟩ := exists_comp_extClass_injectiveSequence x
    obtain ⟨Y, p, hp, h⟩ := ih y
    refine ⟨Y, p, hp, ?_⟩
    rw [← Ext.comp_assoc (mk₀ p) y _ (zero_add (q + 1)) rfl (by omega), h, Ext.zero_comp]

/-- Let `P` be a class of objects such that every object is a quotient of an object of the class,
and the kernel of an epimorphism between objects of the class is in the class. If `Ext^1(X, M) = 0`
for all `X` in the class, then `Ext^q(X, M) = 0` for all `X` in the class and all `q ≥ 1`. -/
theorem subsingleton_of_class (P : ObjectProperty A)
    (hP : ∀ X : A, ∃ (Y : A) (p : Y ⟶ X), P Y ∧ Epi p)
    (hP' : ∀ S : ShortComplex A, S.ShortExact → P S.X₂ → P S.X₃ → P S.X₁) {M : A}
    (hM : ∀ X, P X → Subsingleton (Ext.{w} X M 1)) (q : ℕ) :
    ∀ X, P X → Subsingleton (Ext.{w} X M (q + 1)) := by
  induction q with
  | zero => exact hM
  | succ q ih =>
    intro X hX
    refine subsingleton_of_forall_eq 0 fun x ↦ ?_
    obtain ⟨Y', p', hp', h'⟩ := exists_epi_comp_eq_zero (q + 1) x
    obtain ⟨Y, t, hY, ht⟩ := hP Y'
    let p : Y ⟶ X := t ≫ p'
    have hp : Epi p := epi_comp t p'
    have hS : (ShortComplex.mk (kernel.ι p) p (kernel.condition p)).ShortExact :=
      { exact := ShortComplex.exact_kernel p }
    have h : (mk₀ p).comp x (zero_add _) = 0 := by
      rw [← mk₀_comp_mk₀, Ext.comp_assoc_of_second_deg_zero, h', Ext.comp_zero]
    obtain ⟨y, hy⟩ := contravariant_sequence_exact₃ hS M x h (n₀ := q + 1) (by omega)
    have := ih (kernel p) (hP' _ hS hY hX)
    rw [← hy, Subsingleton.elim y 0, Ext.comp_zero]

end

section

variable [EnoughInjectives A] {B : Type u'} [Category.{v'} B] {L : A ⥤ B} {R : B ⥤ A}

/-- Let `L` be left adjoint to `R`, and let `G` be injective. If `L` sends every monomorphism with
cokernel `X` to a monomorphism, then `Ext^1(X, R(G)) = 0`. -/
theorem subsingleton_one_of_adjunction (adj : L ⊣ R) (G : B) [Injective G] (X : A)
    (hX : ∀ S : ShortComplex A, S.ShortExact → S.X₃ = X → Mono (L.map S.f)) :
    Subsingleton (Ext.{w} X (R.obj G) 1) := by
  refine subsingleton_of_forall_eq 0 fun x ↦ ?_
  obtain ⟨y, rfl⟩ := exists_comp_extClass_injectiveSequence (q := 0) x
  obtain ⟨g, rfl⟩ := (mk₀_bijective X _).2 y
  -- the extension of `X` by `R(G)`
  let i := Injective.ι (R.obj G)
  let E := pullback (cokernel.π i) g
  let a : R.obj G ⟶ E := pullback.lift i 0 (by rw [cokernel.condition, Limits.zero_comp])
  let S : ShortComplex A := ShortComplex.mk a (pullback.snd _ _) (pullback.lift_snd _ _ _)
  have ha : a ≫ pullback.fst _ _ = i := pullback.lift_fst _ _ _
  have hmono : Mono a := by
    have : Mono (a ≫ pullback.fst (cokernel.π i) g) := by
      rw [ha]
      infer_instance
    exact mono_of_mono a (pullback.fst _ _)
  have hS : S.ShortExact :=
    { exact := by
        have key {T : A} (t : T ⟶ E) (ht : t ≫ pullback.snd (cokernel.π i) g = 0) :
            ∃ m : T ⟶ R.obj G, m ≫ a = t := by
          have h : (t ≫ pullback.fst _ _) ≫ cokernel.π i = 0 := by
            rw [Category.assoc, pullback.condition, ← Category.assoc, ht, Limits.zero_comp]
          refine ⟨(shortExact_injectiveSequence (R.obj G)).exact.lift (t ≫ pullback.fst _ _) h, ?_⟩
          refine pullback.hom_ext ?_ ?_
          · rw [Category.assoc, ha]
            exact (shortExact_injectiveSequence (R.obj G)).exact.lift_f _ _
          · rw [Category.assoc, pullback.lift_snd, Limits.comp_zero, ht]
        exact ShortComplex.exact_of_f_is_kernel _ (KernelFork.IsLimit.ofι _ _
          (fun {T} t ht ↦ (key t ht).choose) (fun {T} t ht ↦ (key t ht).choose_spec)
          fun {T} t ht m hm ↦ (cancel_mono a).1 (hm.trans (key t ht).choose_spec.symm)) }
  have hL : Mono (L.map a) := hX S hS rfl
  -- the map `L(R(G)) → G` extends to `L(E)`, and this gives a retraction `E → R(G)`
  let r : E ⟶ R.obj G := adj.homEquiv _ _ (Injective.factorThru (adj.counit.app G) (L.map a))
  have hr : a ≫ r = 𝟙 _ := by
    simp only [r]
    rw [← adj.homEquiv_naturality_left, Injective.comp_factorThru]
    simp [adj.homEquiv_unit]
  let s := ShortComplex.Splitting.ofExactOfRetraction S hS.exact r hr hS.epi_g
  have hg : g = (s.s ≫ pullback.fst _ _) ≫ cokernel.π i := by
    rw [Category.assoc, pullback.condition, ← Category.assoc]
    rw [show s.s ≫ pullback.snd (cokernel.π i) g = 𝟙 _ from s.s_g, Category.id_comp]
  have h : (mk₀ (cokernel.π i)).comp
      (shortExact_injectiveSequence (R.obj G)).extClass (zero_add 1) = 0 :=
    (shortExact_injectiveSequence (R.obj G)).comp_extClass
  rw [hg, ← mk₀_comp_mk₀, Ext.comp_assoc_of_second_deg_zero, h, Ext.comp_zero]

end

end CategoryTheory.Abelian.Ext
