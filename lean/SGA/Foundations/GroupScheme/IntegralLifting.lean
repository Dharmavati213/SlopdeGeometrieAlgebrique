/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic.Group
import Mathlib.Tactic.LinearCombination

/-!
# Averaging infinitesimal points of a group functor

Let `F` be a functor from commutative `R`-algebras to groups. Suppose that `F` sends fibre products of rings
`C₁ ×_{C₀} C₂`, with `C₁ → C₀` surjective, to fibre products of groups (`GroupPoints.IsGluing`). The functor of points of any
group scheme has this property. Let `𝔞` be an ideal of `R`. Write `K(C)` for the kernel of `F(C) → F(C / 𝔞 C)`.

Let `γ : C → D` be a homomorphism of `R`-algebras in which `𝔞 ^ 2` is zero, and let `I : D → C` be a map which is linear over
`C` and has `I 1 = 1`. Then `I` defines a homomorphism of groups `K(D) → K(C)`:

* a point `x ∈ K(D)` comes from a point of the ring `E = D ×_{D / 𝔞 D} (C / 𝔞 C)`;
* the restriction of `I` to `E` is a homomorphism of *rings* `E → C`, since `𝔞 ^ 2 = 0`.

We write `∫ x` for its image (`GroupPoints.avg`). It is compatible with everything: see `avg_mul`, `avg_map`, `avg_conj`,
`map_avg`.

With an invariant integral this gives the statements of SGA 3 IX 3.2 and 3.6, in terms of points:

* `exists_conj_of_avg`: two homomorphisms which are equal modulo `𝔞` are conjugate.
* `exists_hom_of_avg`: a map which is a homomorphism modulo `𝔞` can be changed into a homomorphism.

## References

* SGA 3, Exposé III, 2.1; Exposé IX, 3.2 and 3.6.
-/

universe u

open CategoryTheory

namespace GroupPoints

variable {R : Type u} [CommRing R] (F : CommAlgCat.{u} R ⥤ GrpCat.{u})

/-- The group of points with values in an algebra. -/
abbrev Pt (C : Type u) [CommRing C] [Algebra R C] : Type u := F.obj (CommAlgCat.of R C)

variable {C D C₀ C₁ C₂ : Type u} [CommRing C] [Algebra R C] [CommRing D] [Algebra R D] [CommRing C₀] [Algebra R C₀]
  [CommRing C₁] [Algebra R C₁] [CommRing C₂] [Algebra R C₂]

/-- The map on points defined by a homomorphism of algebras. -/
def pt (φ : C →ₐ[R] D) : Pt F C →* Pt F D := (F.map (CommAlgCat.ofHom φ)).hom

@[simp]
lemma pt_id (x : Pt F C) : pt F (AlgHom.id R C) x = x := by
  have h : CommAlgCat.ofHom (AlgHom.id R C) = 𝟙 _ := rfl
  rw [pt, h, CategoryTheory.Functor.map_id]
  rfl

lemma pt_pt (φ : C →ₐ[R] D) (ψ : D →ₐ[R] C₀) (x : Pt F C) : pt F ψ (pt F φ x) = pt F (ψ.comp φ) x := by
  have h : CommAlgCat.ofHom (ψ.comp φ) = CommAlgCat.ofHom φ ≫ CommAlgCat.ofHom ψ := rfl
  rw [pt, pt, pt, h, Functor.map_comp]
  rfl

/-- The fibre product of two homomorphisms of algebras. -/
def fibre (f₁ : C₁ →ₐ[R] C₀) (f₂ : C₂ →ₐ[R] C₀) : Subalgebra R (C₁ × C₂) :=
  AlgHom.equalizer (f₁.comp (AlgHom.fst R C₁ C₂)) (f₂.comp (AlgHom.snd R C₁ C₂))

section Fibre

variable (f₁ : C₁ →ₐ[R] C₀) (f₂ : C₂ →ₐ[R] C₀)

lemma mem_fibre {z : C₁ × C₂} : z ∈ fibre f₁ f₂ ↔ f₁ z.1 = f₂ z.2 := Iff.rfl

/-- The first projection of a fibre product. -/
def fibreFst : fibre f₁ f₂ →ₐ[R] C₁ := (AlgHom.fst R C₁ C₂).comp (fibre f₁ f₂).val

/-- The second projection of a fibre product. -/
def fibreSnd : fibre f₁ f₂ →ₐ[R] C₂ := (AlgHom.snd R C₁ C₂).comp (fibre f₁ f₂).val

variable {f₁ f₂} in
/-- The homomorphism to a fibre product defined by its two components. -/
def fibreLift (g₁ : D →ₐ[R] C₁) (g₂ : D →ₐ[R] C₂) (h : f₁.comp g₁ = f₂.comp g₂) : D →ₐ[R] fibre f₁ f₂ :=
  (g₁.prod g₂).codRestrict _ fun d ↦ congr($h d)

lemma fibreFst_comp_fibreLift (g₁ : D →ₐ[R] C₁) (g₂ : D →ₐ[R] C₂) (h : f₁.comp g₁ = f₂.comp g₂) :
    (fibreFst f₁ f₂).comp (fibreLift g₁ g₂ h) = g₁ := rfl

lemma fibreSnd_comp_fibreLift (g₁ : D →ₐ[R] C₁) (g₂ : D →ₐ[R] C₂) (h : f₁.comp g₁ = f₂.comp g₂) :
    (fibreSnd f₁ f₂).comp (fibreLift g₁ g₂ h) = g₂ := rfl

end Fibre

/-- The functor `F` sends fibre products of rings, with one of the two maps surjective, to fibre products. -/
def IsGluing : Prop :=
  ∀ ⦃C₀ C₁ C₂ : Type u⦄ [CommRing C₀] [Algebra R C₀] [CommRing C₁] [Algebra R C₁] [CommRing C₂] [Algebra R C₂]
    (f₁ : C₁ →ₐ[R] C₀) (f₂ : C₂ →ₐ[R] C₀), Function.Surjective f₁ →
    (∀ x y : Pt F (fibre f₁ f₂), pt F (fibreFst f₁ f₂) x = pt F (fibreFst f₁ f₂) y →
      pt F (fibreSnd f₁ f₂) x = pt F (fibreSnd f₁ f₂) y → x = y) ∧
    ∀ (x₁ : Pt F C₁) (x₂ : Pt F C₂), pt F f₁ x₁ = pt F f₂ x₂ →
      ∃ x : Pt F (fibre f₁ f₂), pt F (fibreFst f₁ f₂) x = x₁ ∧ pt F (fibreSnd f₁ f₂) x = x₂

variable (𝔞 : Ideal R)

/-- The ideal `𝔞 C` of an algebra `C`. -/
abbrev extIdeal (C : Type u) [CommRing C] [Algebra R C] : Ideal C := 𝔞.map (algebraMap R C)

/-- The reduction map `C → C / 𝔞 C`. -/
abbrev red (C : Type u) [CommRing C] [Algebra R C] : C →ₐ[R] C ⧸ extIdeal 𝔞 C := Ideal.Quotient.mkₐ R _

/-- A homomorphism of algebras, modulo `𝔞`. -/
def redMap (φ : C →ₐ[R] D) : (C ⧸ extIdeal 𝔞 C) →ₐ[R] D ⧸ extIdeal 𝔞 D :=
  Ideal.quotientMapₐ _ φ (Ideal.map_le_iff_le_comap.mpr fun a ha ↦ by
    change φ (algebraMap R C a) ∈ extIdeal 𝔞 D
    rw [φ.commutes]
    exact Ideal.mem_map_of_mem _ ha)

@[simp]
lemma redMap_comp_red (φ : C →ₐ[R] D) : (redMap 𝔞 φ).comp (red 𝔞 C) = (red 𝔞 D).comp φ := rfl

/-- The points which are trivial modulo `𝔞`. -/
def infKer (C : Type u) [CommRing C] [Algebra R C] : Subgroup (Pt F C) := (pt F (red 𝔞 C)).ker

variable {F 𝔞}

lemma mem_infKer {x : Pt F C} : x ∈ infKer F 𝔞 C ↔ pt F (red 𝔞 C) x = 1 := MonoidHom.mem_ker

lemma pt_mem_infKer (φ : C →ₐ[R] D) {x : Pt F C} (hx : x ∈ infKer F 𝔞 C) : pt F φ x ∈ infKer F 𝔞 D := by
  rw [mem_infKer] at hx ⊢
  rw [pt_pt, ← redMap_comp_red, ← pt_pt, hx, map_one]

lemma conj_mem_infKer {x : Pt F C} (hx : x ∈ infKer F 𝔞 C) (g : Pt F C) : g * x * g⁻¹ ∈ infKer F 𝔞 C :=
  (MonoidHom.normal_ker _).conj_mem x hx g

/-- A map `I : D → C` is an average for `γ : C → D` if it is linear over `C` and `I 1 = 1`. -/
structure IsAverage (γ : C →ₐ[R] D) (I : D →ₗ[R] C) : Prop where
  apply_one : I 1 = 1
  apply_mul (c : C) (d : D) : I (γ c * d) = c * I d

namespace IsAverage

variable {γ : C →ₐ[R] D} {I : D →ₗ[R] C} (h : IsAverage γ I)
include h

lemma apply_gamma (c : C) : I (γ c) = c := by
  have := h.apply_mul c 1
  rwa [mul_one, h.apply_one, mul_one] at this

omit h in
lemma apply_mem (d : D) (hd : d ∈ extIdeal 𝔞 D) : I d ∈ extIdeal 𝔞 C := by
  have h1 : d ∈ 𝔞 • (⊤ : Submodule R D) := by
    rw [Ideal.smul_top_eq_map]
    exact hd
  have h2 : I d ∈ 𝔞 • (⊤ : Submodule R C) := by
    have h3 := Submodule.mem_map_of_mem (f := I) h1
    rw [Submodule.map_smul''] at h3
    exact Submodule.smul_mono le_rfl le_top h3
  rw [Ideal.smul_top_eq_map] at h2
  exact h2

omit h in
lemma mul_eq_zero_of_mem (hC : ∀ a ∈ 𝔞, ∀ b ∈ 𝔞, algebraMap R C (a * b) = 0) {x y : C} (hx : x ∈ extIdeal 𝔞 C)
    (hy : y ∈ extIdeal 𝔞 C) : x * y = 0 := by
  have : x * y ∈ extIdeal 𝔞 C * extIdeal 𝔞 C := Ideal.mul_mem_mul hx hy
  have h0 : extIdeal 𝔞 C * extIdeal 𝔞 C = ⊥ := by
    rw [← Ideal.map_mul, eq_bot_iff, Ideal.map_le_iff_le_comap, Ideal.mul_le]
    exact fun a ha b hb ↦ hC a ha b hb
  rwa [h0, Ideal.mem_bot] at this

/-- The ring `E = D ×_{D / 𝔞 D} (C / 𝔞 C)`. -/
abbrev avgRing (𝔞 : Ideal R) (γ : C →ₐ[R] D) : Subalgebra R (D × (C ⧸ extIdeal 𝔞 C)) :=
  fibre (red 𝔞 D) (redMap 𝔞 γ)

omit h in
/-- The elements of `E` are sums of an element of `C` and an element of `𝔞 D`. -/
lemma exists_eq_add (z : avgRing 𝔞 γ) : ∃ (c : C), red 𝔞 C c = z.1.2 ∧ z.1.1 - γ c ∈ extIdeal 𝔞 D := by
  obtain ⟨c, hc⟩ := Ideal.Quotient.mk_surjective z.1.2
  refine ⟨c, hc, ?_⟩
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]
  refine ((mem_fibre _ _).mp z.2).trans ?_
  rw [← hc]
  rfl

variable (hC : ∀ a ∈ 𝔞, ∀ b ∈ 𝔞, algebraMap R C (a * b) = 0) (hD : ∀ a ∈ 𝔞, ∀ b ∈ 𝔞, algebraMap R D (a * b) = 0)

/-- The restriction of `I` to the ring `E` is a homomorphism of algebras. -/
def avgHom : avgRing 𝔞 γ →ₐ[R] C :=
  AlgHom.ofLinearMap (I ∘ₗ LinearMap.fst R D (C ⧸ extIdeal 𝔞 C) ∘ₗ (avgRing 𝔞 γ).val.toLinearMap) h.apply_one
    fun z w ↦ by
      obtain ⟨c, -, hc⟩ := exists_eq_add z
      obtain ⟨c', -, hc'⟩ := exists_eq_add w
      change I (z.1.1 * w.1.1) = I z.1.1 * I w.1.1
      set n := z.1.1 - γ c with hn
      set n' := w.1.1 - γ c' with hn'
      have e : z.1.1 = γ c + n := by rw [hn]; ring
      have e' : w.1.1 = γ c' + n' := by rw [hn']; ring
      have h1 : (γ c + n) * (γ c' + n') = γ (c * c') + γ c * n' + γ c' * n := by
        have := mul_eq_zero_of_mem hD hc hc'
        rw [map_mul]
        linear_combination this
      have h2 := mul_eq_zero_of_mem hC (apply_mem (I := I) n hc) (apply_mem (I := I) n' hc')
      rw [e, e', h1, map_add, map_add, map_add, map_add, h.apply_gamma, h.apply_gamma, h.apply_gamma, h.apply_mul,
        h.apply_mul]
      linear_combination -h2

lemma avgHom_apply (z : avgRing 𝔞 γ) : h.avgHom hC hD z = I z.1.1 := rfl

/-- The map `C → E`. -/
def toAvgRing (𝔞 : Ideal R) (γ : C →ₐ[R] D) : C →ₐ[R] avgRing 𝔞 γ := fibreLift γ (red 𝔞 C) (redMap_comp_red 𝔞 γ).symm

lemma avgHom_comp_toAvgRing : (h.avgHom hC hD).comp (toAvgRing 𝔞 γ) = AlgHom.id R C :=
  AlgHom.ext fun c ↦ h.apply_gamma c

/-- Modulo `𝔞`, the map `E → C` is the projection. -/
lemma red_comp_avgHom : (red 𝔞 C).comp (h.avgHom hC hD) = fibreSnd _ _ := by
  refine AlgHom.ext fun z ↦ ?_
  obtain ⟨c, hc, hn⟩ := exists_eq_add z
  change red 𝔞 C (I z.1.1) = z.1.2
  have e : z.1.1 = γ c + (z.1.1 - γ c) := by ring
  rw [e, map_add, map_add, h.apply_gamma, hc]
  have : red 𝔞 C (I (z.1.1 - γ c)) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (apply_mem _ hn)
  rw [this, add_zero]

variable (hF : IsGluing F)
include hF

omit h in
/-- A point which is trivial modulo `𝔞` comes from a point of `E`. -/
lemma exists_avgPoint (x : infKer F 𝔞 D) : ∃ z : Pt F (avgRing 𝔞 γ), pt F (fibreFst _ _) z = x.1 ∧
    pt F (fibreSnd _ _) z = 1 := by
  refine (hF (red 𝔞 D) (redMap 𝔞 γ) Ideal.Quotient.mk_surjective).2 x.1 1 ?_
  rw [mem_infKer.mp x.2, map_one]

omit h in
/-- The point of `E` defined by a point which is trivial modulo `𝔞`. -/
noncomputable def avgPoint (γ : C →ₐ[R] D) (x : infKer F 𝔞 D) : Pt F (avgRing 𝔞 γ) :=
  (exists_avgPoint (γ := γ) hF x).choose

omit h in
lemma pt_fst_avgPoint (x : infKer F 𝔞 D) : pt F (fibreFst _ _) (avgPoint hF γ x) = x.1 :=
  (exists_avgPoint (γ := γ) hF x).choose_spec.1

omit h in
lemma pt_snd_avgPoint (x : infKer F 𝔞 D) : pt F (fibreSnd _ _) (avgPoint hF γ x) = 1 :=
  (exists_avgPoint (γ := γ) hF x).choose_spec.2

omit h in
lemma eq_avgPoint (x : infKer F 𝔞 D) (z : Pt F (avgRing 𝔞 γ)) (h₁ : pt F (fibreFst _ _) z = x.1)
    (h₂ : pt F (fibreSnd _ _) z = 1) : z = avgPoint hF γ x := by
  refine (hF (red 𝔞 D) (redMap 𝔞 γ) Ideal.Quotient.mk_surjective).1 _ _ ?_ ?_
  · rw [h₁, pt_fst_avgPoint]
  · rw [h₂, pt_snd_avgPoint]

/-- The average `∫ x` of a point which is trivial modulo `𝔞`. -/
noncomputable def avg (x : infKer F 𝔞 D) : Pt F C := pt F (h.avgHom hC hD) (avgPoint hF γ x)

lemma avg_mem (x : infKer F 𝔞 D) : h.avg hC hD hF x ∈ infKer F 𝔞 C := by
  rw [mem_infKer, avg, pt_pt, red_comp_avgHom, pt_snd_avgPoint]

lemma avg_mul (x y : infKer F 𝔞 D) : h.avg hC hD hF (x * y) = h.avg hC hD hF x * h.avg hC hD hF y := by
  rw [avg, avg, avg, ← map_mul]
  congr 1
  refine (eq_avgPoint hF _ _ ?_ ?_).symm
  · rw [map_mul, pt_fst_avgPoint, pt_fst_avgPoint]
    rfl
  · rw [map_mul, pt_snd_avgPoint, pt_snd_avgPoint, mul_one]

/-- The average of a point which comes from `C` is this point. -/
lemma avg_map (y : infKer F 𝔞 C) : h.avg hC hD hF ⟨pt F γ y.1, pt_mem_infKer γ y.2⟩ = y.1 := by
  have e : pt F (toAvgRing 𝔞 γ) y.1 = avgPoint hF γ ⟨pt F γ y.1, pt_mem_infKer γ y.2⟩ := by
    refine eq_avgPoint hF _ _ ?_ ?_
    · rw [pt_pt]
      rfl
    · rw [pt_pt]
      exact mem_infKer.mp y.2
  rw [avg, ← e, pt_pt, avgHom_comp_toAvgRing, pt_id]

/-- The average commutes with conjugation by the points with values in `C`. -/
lemma avg_conj (x : infKer F 𝔞 D) (g : Pt F C) :
    h.avg hC hD hF ⟨pt F γ g * x.1 * (pt F γ g)⁻¹, conj_mem_infKer x.2 _⟩ = g * h.avg hC hD hF x * g⁻¹ := by
  have e : pt F (toAvgRing 𝔞 γ) g * avgPoint hF γ x * (pt F (toAvgRing 𝔞 γ) g)⁻¹ =
      avgPoint hF γ ⟨pt F γ g * x.1 * (pt F γ g)⁻¹, conj_mem_infKer x.2 _⟩ := by
    refine eq_avgPoint hF _ _ ?_ ?_
    · rw [map_mul, map_mul, map_inv, pt_fst_avgPoint, pt_pt]
      rfl
    · rw [map_mul, map_mul, map_inv, pt_snd_avgPoint, mul_one, mul_inv_cancel]
  have e' : pt F (h.avgHom hC hD) (pt F (toAvgRing 𝔞 γ) g) = g := by
    rw [pt_pt, avgHom_comp_toAvgRing, pt_id]
  rw [avg, ← e, map_mul, map_mul, map_inv, e', avg]

omit h in
/-- The average is compatible with homomorphisms of algebras which are compatible with the maps `I`. -/
lemma map_avg {C' D' : Type u} [CommRing C'] [Algebra R C'] [CommRing D'] [Algebra R D'] {γ' : C' →ₐ[R] D'}
    {I' : D' →ₗ[R] C'} (h : IsAverage γ I) (h' : IsAverage γ' I')
    (hC' : ∀ a ∈ 𝔞, ∀ b ∈ 𝔞, algebraMap R C' (a * b) = 0) (hD' : ∀ a ∈ 𝔞, ∀ b ∈ 𝔞, algebraMap R D' (a * b) = 0)
    (φ : C →ₐ[R] C') (σ : D →ₐ[R] D') (hσ : σ.comp γ = γ'.comp φ) (hI : ∀ d, I' (σ d) = φ (I d)) (x : infKer F 𝔞 D) :
    pt F φ (h.avg hC hD hF x) = h'.avg hC' hD' hF ⟨pt F σ x.1, pt_mem_infKer σ x.2⟩ := by
  have hw : (red 𝔞 D').comp (σ.comp (fibreFst (red 𝔞 D) (redMap 𝔞 γ))) =
      (redMap 𝔞 γ').comp ((redMap 𝔞 φ).comp (fibreSnd (red 𝔞 D) (redMap 𝔞 γ))) := by
    refine AlgHom.ext fun z ↦ ?_
    have hz : red 𝔞 D z.1.1 = redMap 𝔞 γ z.1.2 := z.2
    obtain ⟨c, hc⟩ := Ideal.Quotient.mk_surjective z.1.2
    change red 𝔞 D' (σ z.1.1) = redMap 𝔞 γ' (redMap 𝔞 φ z.1.2)
    have e1 : red 𝔞 D' (σ z.1.1) = redMap 𝔞 σ (red 𝔞 D z.1.1) := rfl
    rw [e1, hz, ← hc]
    change red 𝔞 D' (σ (γ c)) = red 𝔞 D' (γ' (φ c))
    rw [show σ (γ c) = γ' (φ c) from congr($hσ c)]
  let τ : avgRing 𝔞 γ →ₐ[R] avgRing 𝔞 γ' := fibreLift (σ.comp (fibreFst _ _)) ((redMap 𝔞 φ).comp (fibreSnd _ _)) hw
  have e : pt F τ (avgPoint hF γ x) = avgPoint hF γ' ⟨pt F σ x.1, pt_mem_infKer σ x.2⟩ := by
    refine eq_avgPoint hF _ _ ?_ ?_
    · rw [pt_pt, fibreFst_comp_fibreLift, ← pt_pt, pt_fst_avgPoint]
    · rw [pt_pt, fibreSnd_comp_fibreLift, ← pt_pt, pt_snd_avgPoint, map_one]
  rw [avg, avg, ← e, pt_pt, pt_pt]
  congr 2
  exact AlgHom.ext fun z ↦ (hI z.1.1).symm

end IsAverage

section Lifting

open IsAverage

variable {D₂ D₃ : Type u} [CommRing D₂] [Algebra R D₂] [CommRing D₃] [Algebra R D₃]
  {γ : C →ₐ[R] D} {i₁ i₂ δ : D →ₐ[R] D₂} {I : D →ₗ[R] C} {I₂ : D₂ →ₗ[R] D}

/-- Two homomorphisms `u`, `v` which are equal modulo `𝔞` are conjugate. Here `C` is the base ring, `D` is the ring of functions
on a group `H`, `D₂` that of `H × H`, `δ` is given by the multiplication, `I` and `I₂` are the averages over `H` and over the
second factor of `H × H`. (SGA 3 IX 3.2, in terms of points.) -/
theorem exists_conj_of_avg (hF : IsGluing F) (hI : IsAverage γ I) (hI₂ : IsAverage i₁ I₂)
    (hδ : δ.comp γ = i₁.comp γ) (hi : i₂.comp γ = i₁.comp γ) (hIδ : ∀ d, I₂ (δ d) = γ (I d))
    (hIi : ∀ d, I₂ (i₂ d) = γ (I d)) (hC : ∀ a ∈ 𝔞, ∀ b ∈ 𝔞, algebraMap R C (a * b) = 0)
    {u v : Pt F D} (hu : pt F δ u = pt F i₁ u * pt F i₂ u) (hv : pt F δ v = pt F i₁ v * pt F i₂ v)
    (huv : pt F (red 𝔞 D) u = pt F (red 𝔞 D) v) :
    ∃ g ∈ infKer F 𝔞 C, v = pt F γ g * u * (pt F γ g)⁻¹ := by
  have hD : ∀ a ∈ 𝔞, ∀ b ∈ 𝔞, algebraMap R D (a * b) = 0 := fun a ha b hb ↦ by
    rw [← γ.commutes, hC a ha b hb, map_zero]
  have hD₂ : ∀ a ∈ 𝔞, ∀ b ∈ 𝔞, algebraMap R D₂ (a * b) = 0 := fun a ha b hb ↦ by
    rw [← i₁.commutes, hD a ha b hb, map_zero]
  let c : infKer F 𝔞 D := ⟨v * u⁻¹, by rw [mem_infKer, map_mul, map_inv, huv, mul_inv_cancel]⟩
  let g := hI.avg hC hD hF c
  -- the cocycle relation
  have hc : pt F δ c.1 = pt F i₁ c.1 * (pt F i₁ u * pt F i₂ c.1 * (pt F i₁ u)⁻¹) := by
    change pt F δ (v * u⁻¹) = pt F i₁ (v * u⁻¹) * (pt F i₁ u * pt F i₂ (v * u⁻¹) * (pt F i₁ u)⁻¹)
    simp only [map_mul, map_inv, hu, hv]
    group
  have e₁ := map_avg hC hD hF hI hI₂ hD hD₂ γ δ hδ hIδ c
  have e₂ := map_avg hC hD hF hI hI₂ hD hD₂ γ i₂ hi hIi c
  have e₃ : hI₂.avg hD hD₂ hF ⟨pt F δ c.1, pt_mem_infKer δ c.2⟩ =
      c.1 * (u * hI₂.avg hD hD₂ hF ⟨pt F i₂ c.1, pt_mem_infKer i₂ c.2⟩ * u⁻¹) :=
    (congrArg (hI₂.avg hD hD₂ hF) (Subtype.ext hc)).trans ((hI₂.avg_mul hD hD₂ hF
      ⟨pt F i₁ c.1, pt_mem_infKer i₁ c.2⟩ ⟨pt F i₁ u * pt F i₂ c.1 * (pt F i₁ u)⁻¹,
        conj_mem_infKer (pt_mem_infKer i₂ c.2) _⟩).trans
      (congrArg₂ (· * ·) (hI₂.avg_map hD hD₂ hF c) (hI₂.avg_conj hD hD₂ hF ⟨pt F i₂ c.1, pt_mem_infKer i₂ c.2⟩ u)))
  rw [← e₁, ← e₂] at e₃
  refine ⟨g, hI.avg_mem hC hD hF c, ?_⟩
  have e₄ : pt F γ g = v * u⁻¹ * (u * pt F γ g * u⁻¹) := e₃
  calc v = (v * u⁻¹ * (u * pt F γ g * u⁻¹)) * u * (pt F γ g)⁻¹ := by group
    _ = pt F γ g * u * (pt F γ g)⁻¹ := by rw [← e₄]

variable {p₁₂ q₁₂ p₂₃ q₂₃ : D₂ →ₐ[R] D₃} {I₃ : D₃ →ₗ[R] D₂}

/-- A point `w` which is a homomorphism modulo `𝔞` is congruent modulo `𝔞` to a homomorphism. The notation is that of
`exists_conj_of_avg`; moreover `D₃` is the ring of functions on `H × H × H`, the maps `p₁₂`, `p₂₃` are given by the projections
`(x, y)`, `(y, z)` and `q₁₂`, `q₂₃` by `(x y, z)` and `(x, y z)`, and `I₃` is the average over the third factor. (SGA 3 IX 3.6,
in terms of points.) -/
theorem exists_hom_of_avg (hF : IsGluing F) (hI₂ : IsAverage i₁ I₂) (hI₃ : IsAverage p₁₂ I₃)
    (h₁ : q₁₂.comp i₁ = p₁₂.comp δ) (h₂ : q₁₂.comp i₂ = p₂₃.comp i₂) (h₃ : q₂₃.comp i₁ = p₁₂.comp i₁)
    (h₄ : q₂₃.comp i₂ = p₂₃.comp δ) (h₅ : p₂₃.comp i₁ = p₁₂.comp i₂) (h₆ : q₁₂.comp δ = q₂₃.comp δ)
    (hq : ∀ z, I₃ (q₁₂ z) = δ (I₂ z)) (hp : ∀ z, I₃ (p₂₃ z) = i₂ (I₂ z)) (hq' : ∀ z, I₃ (q₂₃ z) = i₁ (I₂ z))
    (hD : ∀ a ∈ 𝔞, ∀ b ∈ 𝔞, algebraMap R D (a * b) = 0) {w : Pt F D}
    (hw : pt F (red 𝔞 D₂) (pt F δ w) = pt F (red 𝔞 D₂) (pt F i₁ w * pt F i₂ w)) :
    ∃ u : Pt F D, pt F (red 𝔞 D) u = pt F (red 𝔞 D) w ∧ pt F δ u = pt F i₁ u * pt F i₂ u := by
  have hD₂ : ∀ a ∈ 𝔞, ∀ b ∈ 𝔞, algebraMap R D₂ (a * b) = 0 := fun a ha b hb ↦ by
    rw [← i₁.commutes, hD a ha b hb, map_zero]
  have hD₃ : ∀ a ∈ 𝔞, ∀ b ∈ 𝔞, algebraMap R D₃ (a * b) = 0 := fun a ha b hb ↦ by
    rw [← p₁₂.commutes, hD₂ a ha b hb, map_zero]
  let d : infKer F 𝔞 D₂ := ⟨pt F i₁ w * pt F i₂ w * (pt F δ w)⁻¹, by
    rw [mem_infKer, map_mul, map_inv, hw, mul_inv_cancel]⟩
  have hd : d.1 = pt F i₁ w * pt F i₂ w * (pt F δ w)⁻¹ := rfl
  let e := hI₂.avg hD hD₂ hF d
  have he : e ∈ infKer F 𝔞 D := hI₂.avg_mem hD hD₂ hF d
  -- the cocycle relation
  have hc : pt F p₁₂ d.1 * pt F q₁₂ d.1 =
      (pt F p₁₂ (pt F i₁ w) * pt F p₂₃ d.1 * (pt F p₁₂ (pt F i₁ w))⁻¹) * pt F q₂₃ d.1 := by
    rw [hd]
    simp only [map_mul, map_inv, pt_pt, h₁, h₂, h₃, h₄, h₅, h₆]
    group
  have a₁ := map_avg hD hD₂ hF hI₂ hI₃ hD₂ hD₃ δ q₁₂ h₁ hq d
  have a₂ := map_avg hD hD₂ hF hI₂ hI₃ hD₂ hD₃ i₂ p₂₃ h₅ hp d
  have a₃ := map_avg hD hD₂ hF hI₂ hI₃ hD₂ hD₃ i₁ q₂₃ h₃ hq' d
  have key : d.1 * pt F δ e = (pt F i₁ w * pt F i₂ e * (pt F i₁ w)⁻¹) * pt F i₁ e := by
    change d.1 * pt F δ (hI₂.avg hD hD₂ hF d) = (pt F i₁ w * pt F i₂ (hI₂.avg hD hD₂ hF d) * (pt F i₁ w)⁻¹) *
      pt F i₁ (hI₂.avg hD hD₂ hF d)
    rw [a₁, a₂, a₃]
    have b₁ : d.1 * hI₃.avg hD₂ hD₃ hF ⟨pt F q₁₂ d.1, pt_mem_infKer q₁₂ d.2⟩ =
        hI₃.avg hD₂ hD₃ hF (⟨pt F p₁₂ d.1, pt_mem_infKer p₁₂ d.2⟩ * ⟨pt F q₁₂ d.1, pt_mem_infKer q₁₂ d.2⟩) :=
      ((hI₃.avg_mul hD₂ hD₃ hF _ _).trans (congrArg (· * _) (hI₃.avg_map hD₂ hD₃ hF d))).symm
    have b₂ : (pt F i₁ w * hI₃.avg hD₂ hD₃ hF ⟨pt F p₂₃ d.1, pt_mem_infKer p₂₃ d.2⟩ * (pt F i₁ w)⁻¹) *
        hI₃.avg hD₂ hD₃ hF ⟨pt F q₂₃ d.1, pt_mem_infKer q₂₃ d.2⟩ =
          hI₃.avg hD₂ hD₃ hF (⟨pt F p₁₂ (pt F i₁ w) * pt F p₂₃ d.1 * (pt F p₁₂ (pt F i₁ w))⁻¹,
            conj_mem_infKer (pt_mem_infKer p₂₃ d.2) _⟩ * ⟨pt F q₂₃ d.1, pt_mem_infKer q₂₃ d.2⟩) :=
      ((hI₃.avg_mul hD₂ hD₃ hF _ _).trans (congrArg (· * _)
        (hI₃.avg_conj hD₂ hD₃ hF ⟨pt F p₂₃ d.1, pt_mem_infKer p₂₃ d.2⟩ (pt F i₁ w)))).symm
    rw [b₁, b₂]
    exact congrArg (hI₃.avg hD₂ hD₃ hF) (Subtype.ext hc)
  refine ⟨e⁻¹ * w, ?_, ?_⟩
  · rw [map_mul, map_inv, mem_infKer.mp he, inv_one, one_mul]
  · have hd' : pt F δ w = d.1⁻¹ * (pt F i₁ w * pt F i₂ w) := by
      rw [hd]
      group
    have hd'' : d.1 = (pt F i₁ w * pt F i₂ e * (pt F i₁ w)⁻¹) * pt F i₁ e * (pt F δ e)⁻¹ := eq_mul_inv_of_mul_eq key
    simp only [map_mul, map_inv]
    rw [hd', hd'']
    group

end Lifting

end GroupPoints
