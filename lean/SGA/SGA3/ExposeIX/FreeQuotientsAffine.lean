/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeIX.TrivialActions
import SGA.SGA3.ExposeVIII.FreeActions

/-!
# Free actions of diagonalizable groups on affine schemes (SGA 3, VIII 5.1)

Let `X = Spec B` be an affine scheme over `S = Spec R`, with a free action of `D_S(M)`.

* `exists_quotient_affine`: there is an affine scheme `Y` over `S` (the spectrum of the part of degree `0` of `B`) and a faithfully flat
  affine morphism `q : X ⟶ Y` which is the quotient of `X` by `D_S(M)`: the pair `D_S(M) × X ⇉ X` is the kernel pair of `q`.
-/

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open MonObj SGA.SGA3.ExposeVIII GroupScheme SGA.SGA3.ExposeX GradedTorsor

namespace SGA.SGA3.ExposeIX

/-- The action `act` is free. -/
def IsFreeAct {S : Scheme.{u}} {G : Grp (Over S)} {X : Over S} (act : G.X ⊗ X ⟶ X) : Prop :=
  ∀ ⦃T : Over S⦄ (g : T ⟶ G.X) (x : T ⟶ X), lift g x ≫ act = x → g = 1

lemma IsFreeAct.eq {S : Scheme.{u}} {G : Grp (Over S)} {X : Over S} {act : G.X ⊗ X ⟶ X} (hf : IsFreeAct act) (ha : IsAct act) {T : Over S}
    {g g' : T ⟶ G.X} {x : T ⟶ X} (h : lift g x ≫ act = lift g' x ≫ act) : g = g' := by
  have h1 : lift (g'⁻¹ * g) x ≫ act = x := by
    rw [← ha.mul, h, ha.mul, inv_mul_cancel, ha.one]
  exact (inv_mul_eq_one.mp (hf _ _ h1)).symm

variable {R B M : Type u} [CommRing R] [CommRing B] [Algebra R B] [CommGroup M]
  {act : (Grp.mk (diagonalizableGroup (Spec (.of R)) M)).X ⊗ specT R B ⟶ specT R B}

section Weights

variable {φ : B →ₐ[R] MonoidAlgebra B M} (hφ : IsCoaction φ)
  (hev : ∀ ⦃T : Over (Spec (.of R))⦄ (g : T ⟶ diagonalizableGroup (Spec (.of R)) M) (x : T ⟶ specT R B),
    pr (lift g x ≫ act) = (evalHom g x).comp (φ : B →+* MonoidAlgebra B M))

include hev in
/-- The action on functions of degree `m`. -/
lemma pr_act_of_mem {T : Over (Spec (.of R))} (g : T ⟶ diagonalizableGroup (Spec (.of R)) M) (x : T ⟶ specT R B) {i : Additive M} {b : B}
    (hb : b ∈ coactionWeight φ i) : pr (lift g x ≫ act) b = pr x b * diagonalizableGroupPoints T g i.toMul := by
  rw [hev, RingHom.comp_apply]
  change evalHom g x (φ b) = _
  rw [mem_coactionWeight.mp hb, evalHom_single]

include hφ in
/-- Two ring homomorphisms which agree on the functions of every degree are equal. -/
lemma ringHom_ext_weight {C : Type*} [CommRing C] {θ θ' : B →+* C} (h : ∀ i, ∀ b ∈ coactionWeight φ i, θ b = θ' b) : θ = θ' := by
  refine RingHom.ext fun b ↦ ?_
  conv_lhs => rw [← hφ.counit b]
  conv_rhs => rw [← hφ.counit b]
  rw [Finsupp.sum, map_sum, map_sum]
  exact Finset.sum_congr rfl fun m _ ↦ h _ _ (hφ.coeff_mem b m)

include hφ hev in
/-- A free action is free in the sense of graded algebras. -/
lemma isFreeAction_of_isFreeAct (hf : IsFreeAct act) : IsFreeAction (coactionWeight φ) := by
  intro T _ _ x χ hχ
  let χ' : M →* Tˣ := MonoidHom.toHomUnits χ
  have hχ' (m : M) : ((χ' m : Tˣ) : T) = χ m := rfl
  have h1 : lift (charPt χ') (algPt x) ≫ act = algPt x := by
    refine pr_injective (ringHom_ext_weight hφ fun i b hb ↦ ?_)
    rw [pr_act_of_mem hev _ _ hb, charPt_apply, pr_algPt]
    change specΓ R T (x b) * specΓ R T (χ i.toMul) = specΓ R T (x b)
    rw [← map_mul]
    congr 1
    exact hχ i b hb
  have h2 := hf _ _ h1
  refine MonoidHom.ext fun m ↦ specΓ_injective (R := R) T ?_
  have h3 := charPt_apply (R := R) χ' m
  have h4 : diagonalizableGroupPoints (specT R T) (charPt χ') m = 1 := by
    have : (charPt χ' : specT R T ⟶ diagonalizableGroup (Spec (.of R)) M) = 1 := h2
    rw [this, map_one]
    rfl
  change specΓ R T ((χ' m : Tˣ) : T) = specΓ R T 1
  rw [← h3, h4, map_one]
  rfl

end Weights

set_option backward.isDefEq.respectTransparency.types false in
/-- VIII.5.1 over an affine base: let `D_S(M)` act freely on an affine scheme `X = Spec B` over `S = Spec R`. There is an affine scheme `Y`
over `S` and an affine faithfully flat morphism `q : X ⟶ Y` whose kernel pair is `D_S(M) × X ⇉ X`, `(g, x) ↦ g x, x`. -/
theorem exists_quotient_affine (hact : IsAct act) (hf : IsFreeAct act) : ∃ (B₀ : Type u) (_ : CommRing B₀) (_ : Algebra R B₀)
    (q : specT R B ⟶ specT R B₀), Flat q.left ∧ Surjective q.left ∧ IsAffineHom q.left ∧ IsPullback act (snd _ _) q q := by
  classical
  obtain ⟨φ, hφ, hev⟩ := exists_coaction hact
  let _ : GradedAlgebra (coactionWeight φ) := hφ.gradedAlgebra
  have hfree := isFreeAction_of_isFreeAct hφ hev hf
  have hone := GradedTorsor.isFreeAction_iff.mp hfree
  have hff := (ExposeVIII.torsor_of_isFreeAction hfree).1
  let B₀ := SetLike.GradeZero.subalgebra (coactionWeight φ)
  let v : B₀ →ₐ[R] B := B₀.val
  let q : specT R B ⟶ specT R B₀ := Over.homMk (Spec.map (CommRingCat.ofHom (v : B₀ →+* B))) (by
    change Spec.map (CommRingCat.ofHom (v : B₀ →+* B)) ≫ Spec.map (CommRingCat.ofHom (algebraMap R B₀)) = Spec.map _
    rw [← Spec.map_comp]
    rfl)
  have hq {T : Over (Spec (.of R))} (x : T ⟶ specT R B) (b : B₀) : pr (x ≫ q) b = pr x (b : B) :=
    congr($(Scheme.Hom.toRingHom_comp_specMap x.left (CommRingCat.ofHom (v : B₀ →+* B))) b)
  have hmem (b : B₀) : (b : B) ∈ coactionWeight φ 0 := b.2
  -- equality of the images in `Y`
  have hqx {T : Over (Spec (.of R))} {x x' : T ⟶ specT R B} : x ≫ q = x' ≫ q ↔ ∀ b ∈ coactionWeight φ 0, pr x b = pr x' b := by
    constructor
    · intro h b hb
      have h1 := hq x ⟨b, hb⟩
      rw [h, hq x' ⟨b, hb⟩] at h1
      exact h1.symm
    · intro h
      exact pr_injective (RingHom.ext fun b ↦ by rw [hq, hq]; exact h b (hmem b))
  have hw : act ≫ q = snd _ _ ≫ q := by
    refine hqx.mpr fun b hb ↦ ?_
    have h1 := pr_act_of_mem hev (fst _ _) (snd _ _) hb
    have h2 : lift (fst _ _) (snd _ _) ≫ act = act := by rw [lift_fst_snd, Category.id_comp]
    rw [h2] at h1
    refine h1.trans ?_
    have e (c : M →* Γ(((Grp.mk (diagonalizableGroup (Spec (.of R)) M)).X ⊗ specT R B).left, ⊤)ˣ) :
        ((c (Additive.toMul (0 : Additive M)) : _ˣ) : Γ(((Grp.mk (diagonalizableGroup (Spec (.of R)) M)).X ⊗ specT R B).left, ⊤)) = 1 := by
      have : c (Additive.toMul (0 : Additive M)) = 1 := map_one c
      rw [this]
      rfl
    exact (congrArg (_ * ·) (e _)).trans (_root_.mul_one _)
  -- the lifting property
  have hlift {T : Over (Spec (.of R))} (x x' : T ⟶ specT R B) (h : x ≫ q = x' ≫ q) :
      ∃ g : T ⟶ diagonalizableGroup (Spec (.of R)) M, lift g x' ≫ act = x := by
    have h0 := hqx.mp h
    have hmul {i j : Additive M} {a b : B} (ha : a ∈ coactionWeight φ i) (hb : b ∈ coactionWeight φ j) : a * b ∈ coactionWeight φ (i + j) :=
      SetLike.mul_mem_graded ha hb
    choose s f f' hff' using fun i ↦ mem_mul_iff_exists (hone i)
    let χ (i : Additive M) : Γ(T.left, ⊤) := ∑ k ∈ s i, pr x (f i k : B) * pr x' (f' i k : B)
    have hχ {i : Additive M} {b : B} (hb : b ∈ coactionWeight φ i) : pr x b = pr x' b * χ i := by
      have h1 (k : ℕ) : pr x' b * (pr x (f i k : B) * pr x' (f' i k : B)) = pr x ((f i k : B) * (f' i k : B) * b) := by
        have h2 : (f' i k : B) * b ∈ coactionWeight φ 0 := by
          have := hmul (f' i k).2 hb
          rwa [neg_add_cancel] at this
        rw [_root_.mul_assoc (f i k : B), map_mul (pr x), h0 _ h2, map_mul (pr x')]
        ring
      rw [Finset.mul_sum, Finset.sum_congr rfl fun k _ ↦ h1 k, ← map_sum, ← Finset.sum_mul, hff' i, _root_.one_mul]
    have huniq {i : Additive M} {c : Γ(T.left, ⊤)} (hc : ∀ b ∈ coactionWeight φ i, pr x b = pr x' b * c) : c = χ i := by
      have h1 : ∑ k ∈ s i, pr x' ((f i k : B) * (f' i k : B)) = 1 := by rw [← map_sum, hff' i, map_one]
      have h2 : c = ∑ k ∈ s i, pr x' ((f i k : B) * (f' i k : B)) * c := by rw [← Finset.sum_mul, h1, _root_.one_mul]
      rw [h2]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hc _ (f i k).2, map_mul]
      ring
    have hχ0 : χ 0 = 1 := (huniq fun b hb ↦ by rw [_root_.mul_one]; exact h0 b hb).symm
    have hχadd (i j : Additive M) : χ (i + j) = χ i * χ j := by
      refine (huniq fun b hb ↦ ?_).symm
      have h1 : b = ∑ k ∈ s j, b * (f' j k : B) * (f j k : B) := by
        have : ∑ k ∈ s j, (b * (f' j k : B)) * (f j k : B) = b * ∑ k ∈ s j, (f j k : B) * (f' j k : B) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ ↦ by ring
        rw [this, hff' j, _root_.mul_one]
      have h2 (k : ℕ) : pr x (b * (f' j k : B) * (f j k : B)) = pr x' (b * (f' j k : B) * (f j k : B)) * (χ i * χ j) := by
        have h3 : b * (f' j k : B) ∈ coactionWeight φ i := by
          have := hmul hb (f' j k).2
          rwa [add_neg_cancel_right] at this
        rw [map_mul (pr x) (b * (f' j k : B)) (f j k : B), hχ h3, hχ (f j k).2, map_mul (pr x') (b * (f' j k : B)) (f j k : B)]
        ring
      conv_lhs => rw [h1, map_sum, Finset.sum_congr rfl fun k _ ↦ h2 k, ← Finset.sum_mul, ← map_sum, ← h1]
    let ψ : M →* Γ(T.left, ⊤) :=
      { toFun := fun m ↦ χ (Additive.ofMul m)
        map_one' := hχ0
        map_mul' := fun m n ↦ hχadd (Additive.ofMul m) (Additive.ofMul n) }
    let g : T ⟶ diagonalizableGroup (Spec (.of R)) M := (diagonalizableGroupPoints T).symm (MonoidHom.toHomUnits ψ)
    refine ⟨g, pr_injective (ringHom_ext_weight hφ fun i b hb ↦ ?_)⟩
    rw [pr_act_of_mem hev g x' hb, hχ hb]
    congr 1
    have : diagonalizableGroupPoints T g = MonoidHom.toHomUnits ψ := MulEquiv.apply_symm_apply _ _
    rw [this]
    rfl
  refine ⟨B₀, inferInstance, inferInstance, q, ?_, ?_, ?_, ?_⟩
  · exact Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr (inferInstanceAs (Module.Flat B₀ B)))
  · exact ⟨PrimeSpectrum.comap_surjective_of_faithfullyFlat (A := B₀) (B := B)⟩
  · exact inferInstanceAs (IsAffineHom (Spec.map _))
  · refine IsPullback.of_isLimit' ⟨hw⟩ (PullbackCone.IsLimit.mk _ (fun s ↦ lift (hlift s.fst s.snd s.condition).choose s.snd)
      (fun s ↦ (hlift s.fst s.snd s.condition).choose_spec) (fun s ↦ lift_snd _ _) fun s m h₁ h₂ ↦ ?_)
    have hm : m = lift (m ≫ fst _ _) s.snd := by
      rw [← h₂]
      ext1 <;> simp
    have h3 : lift (m ≫ fst _ _) s.snd ≫ act = s.fst := by rw [← hm, h₁]
    rw [hm]
    congr 1
    exact hf.eq hact (h3.trans (hlift s.fst s.snd s.condition).choose_spec.symm)

end SGA.SGA3.ExposeIX
