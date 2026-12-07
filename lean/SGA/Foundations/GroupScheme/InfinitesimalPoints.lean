/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.Algebra.TrivSqZeroExt.Basic
import SGA.Foundations.GroupScheme.IntegralLifting

/-!
# Infinitesimal points and Lie algebras

Let `F` be a functor from commutative `R`-algebras to groups which sends fibre products of rings (with one surjective map) to fibre
products (`GroupPoints.IsGluing`), for example the functor of points of a group scheme.

* `lieKer F D N`: for an algebra `D` and a `D`-module `N`, the kernel of `F(D ⊕ N) → F(D)`, where `N` has square zero in `D ⊕ N`. This
  is the Lie algebra of `F` with values in `N`. It is commutative (`lieKer_comm`).
* `SqZeroMap π N`: for a homomorphism `π : C → D`, an additive map `κ : N → C` with `κ(π(c) n) = c κ(n)` and `κ(n) κ(n') = 0`.
* `SqZeroMap.pt`: the homomorphism `lieKer F D N → F(C)` which it defines. It is compatible with conjugation (`conj_point`) and with
  homomorphisms of algebras (`pt_point`).
* `SqZeroMap.point_bijective`: if `κ` is injective and its image is the kernel of a surjection `ψ : C → C'`, this is an isomorphism of
  `lieKer F D N` with the kernel of `F(C) → F(C')`.

So the points of `F` with values in `C` which are trivial modulo an ideal `K` depend only on `K` as a module over `C / I`, if `I K = 0`
and `K ⊆ I`.

## References

* SGA 3, Exposé III, 0.7 bis, 0.9, 0.10.
-/

universe u

open CategoryTheory

namespace GroupPoints

variable {R : Type u} [CommRing R] {F : CommAlgCat.{u} R ⥤ GrpCat.{u}}

section Glue

variable {C₀ C₁ C₂ : Type u} [CommRing C₀] [Algebra R C₀] [CommRing C₁] [Algebra R C₁] [CommRing C₂] [Algebra R C₂]
  (hF : IsGluing F) {f₁ : C₁ →ₐ[R] C₀} {f₂ : C₂ →ₐ[R] C₀} (hf : Function.Surjective f₁)

include hF hf in
lemma fibre_ext {x y : Pt F (fibre f₁ f₂)} (h₁ : pt F (fibreFst f₁ f₂) x = pt F (fibreFst f₁ f₂) y)
    (h₂ : pt F (fibreSnd f₁ f₂) x = pt F (fibreSnd f₁ f₂) y) : x = y :=
  (hF f₁ f₂ hf).1 x y h₁ h₂

/-- The point with values in a fibre product of rings defined by its two components. -/
noncomputable def glue (x₁ : Pt F C₁) (x₂ : Pt F C₂) (h : pt F f₁ x₁ = pt F f₂ x₂) : Pt F (fibre f₁ f₂) :=
  ((hF f₁ f₂ hf).2 x₁ x₂ h).choose

@[simp] lemma fst_glue (x₁ : Pt F C₁) (x₂ : Pt F C₂) (h : pt F f₁ x₁ = pt F f₂ x₂) :
    pt F (fibreFst f₁ f₂) (glue hF hf x₁ x₂ h) = x₁ := ((hF f₁ f₂ hf).2 x₁ x₂ h).choose_spec.1

@[simp] lemma snd_glue (x₁ : Pt F C₁) (x₂ : Pt F C₂) (h : pt F f₁ x₁ = pt F f₂ x₂) :
    pt F (fibreSnd f₁ f₂) (glue hF hf x₁ x₂ h) = x₂ := ((hF f₁ f₂ hf).2 x₁ x₂ h).choose_spec.2

lemma eq_glue (z : Pt F (fibre f₁ f₂)) {x₁ : Pt F C₁} {x₂ : Pt F C₂} (h : pt F f₁ x₁ = pt F f₂ x₂)
    (h₁ : pt F (fibreFst f₁ f₂) z = x₁) (h₂ : pt F (fibreSnd f₁ f₂) z = x₂) : z = glue hF hf x₁ x₂ h :=
  fibre_ext hF hf (h₁.trans (fst_glue hF hf _ _ h).symm) (h₂.trans (snd_glue hF hf _ _ h).symm)

end Glue

section Lie

variable (R) (D : Type u) [CommRing D] [Algebra R D] (N : Type u) [AddCommGroup N] [Module D N] [Module Dᵐᵒᵖ N]
  [IsCentralScalar D N] [Module R N] [IsScalarTower R D N]

/-- The ring `D ⊕ N`, where `N` has square zero. -/
abbrev Tsz : Type u := TrivSqZeroExt D N

instance : Algebra R (Tsz D N) :=
  haveI : IsScalarTower R Dᵐᵒᵖ N := ⟨fun r d n ↦ by
    rw [← MulOpposite.op_unop d, ← MulOpposite.op_smul, op_smul_eq_smul, op_smul_eq_smul, smul_assoc]⟩
  TrivSqZeroExt.algebra' R D N

/-- The projection `D ⊕ N → D`. -/
def tszFst : Tsz D N →ₐ[R] D :=
  { TrivSqZeroExt.fstHom D D N with commutes' _ := rfl }

/-- The inclusion `D → D ⊕ N`. -/
def tszInl : D →ₐ[R] Tsz D N :=
  { TrivSqZeroExt.inlHom D N with commutes' _ := rfl }

variable {D N}

@[simp] lemma tszFst_apply (x : Tsz D N) : tszFst R D N x = x.fst := rfl

@[simp] lemma tszInl_apply (d : D) : tszInl R D N d = TrivSqZeroExt.inl d := rfl

lemma tszFst_surjective : Function.Surjective (tszFst R D N) := fun d ↦ ⟨TrivSqZeroExt.inl d, rfl⟩

lemma tszFst_comp_tszInl : (tszFst R D N).comp (tszInl R D N) = AlgHom.id R D := rfl

variable {R}

variable {D' : Type u} [CommRing D'] [Algebra R D'] {N' : Type u} [AddCommGroup N'] [Module D' N'] [Module D'ᵐᵒᵖ N']
  [IsCentralScalar D' N'] [Module R N'] [IsScalarTower R D' N']

/-- The homomorphism `D ⊕ N → D' ⊕ N'` defined by a homomorphism `D → D'` and a compatible map of modules. -/
def tszMap (φ : D →ₐ[R] D') (ν : N →+ N') (h : ∀ d n, ν (d • n) = φ d • ν n) : Tsz D N →ₐ[R] Tsz D' N' where
  toFun x := TrivSqZeroExt.inl (φ x.fst) + TrivSqZeroExt.inr (ν x.snd)
  map_one' := by ext <;> simp
  map_zero' := by ext <;> simp
  map_add' x y := by ext <;> simp [add_comm]
  map_mul' x y := by ext <;> simp [h]
  commutes' r := by
    refine TrivSqZeroExt.ext ?_ ?_
    · change φ (algebraMap R D r) + 0 = algebraMap R D' r
      rw [add_zero, φ.commutes]
    · change 0 + ν 0 = 0
      rw [map_zero, add_zero]

@[simp] lemma fst_tszMap (φ : D →ₐ[R] D') (ν : N →+ N') (h : ∀ d n, ν (d • n) = φ d • ν n) (x : Tsz D N) :
    (tszMap φ ν h x).fst = φ x.fst := add_zero _

@[simp] lemma snd_tszMap (φ : D →ₐ[R] D') (ν : N →+ N') (h : ∀ d n, ν (d • n) = φ d • ν n) (x : Tsz D N) :
    (tszMap φ ν h x).snd = ν x.snd := zero_add _

lemma tszFst_comp_tszMap (φ : D →ₐ[R] D') (ν : N →+ N') (h : ∀ d n, ν (d • n) = φ d • ν n) :
    (tszFst R D' N').comp (tszMap φ ν h) = φ.comp (tszFst R D N) := AlgHom.ext fun x ↦ fst_tszMap φ ν h x

lemma tszMap_comp_tszInl (φ : D →ₐ[R] D') (ν : N →+ N') (h : ∀ d n, ν (d • n) = φ d • ν n) :
    (tszMap φ ν h).comp (tszInl R D N) = (tszInl R D' N').comp φ :=
  AlgHom.ext fun _ ↦ TrivSqZeroExt.ext (fst_tszMap φ ν h _) ((snd_tszMap φ ν h _).trans (map_zero ν))

variable (F) (D) (N) in
/-- The Lie algebra of `F` with values in a module `N` over `D`: the kernel of `F(D ⊕ N) → F(D)`. -/
def lieKer : Subgroup (Pt F (Tsz D N)) := (pt F (tszFst R D N)).ker

lemma mem_lieKer {x : Pt F (Tsz D N)} : x ∈ lieKer F D N ↔ pt F (tszFst R D N) x = 1 := MonoidHom.mem_ker

lemma tszMap_mem_lieKer (φ : D →ₐ[R] D') (ν : N →+ N') (h : ∀ d n, ν (d • n) = φ d • ν n) {x : Pt F (Tsz D N)}
    (hx : x ∈ lieKer F D N) : pt F (tszMap φ ν h) x ∈ lieKer F D' N' := by
  rw [mem_lieKer] at hx ⊢
  rw [pt_pt, tszFst_comp_tszMap, ← pt_pt, hx, map_one]

/-- `F(D)` acts on the Lie algebra by conjugation. -/
lemma conj_mem_lieKer (g : Pt F D) {x : Pt F (Tsz D N)} (hx : x ∈ lieKer F D N) :
    pt F (tszInl R D N) g * x * (pt F (tszInl R D N) g)⁻¹ ∈ lieKer F D N :=
  (MonoidHom.normal_ker _).conj_mem x hx _

/-- The sum `(D ⊕ N) ×_D (D ⊕ N) → D ⊕ N`. -/
def tszSum : fibre (tszFst R D N) (tszFst R D N) →ₐ[R] Tsz D N where
  toFun z := z.1.1 + TrivSqZeroExt.inr z.1.2.snd
  map_one' := by ext <;> simp
  map_zero' := by ext <;> simp
  map_add' x y := by ext <;> simp; abel
  map_mul' x y := by
    have hx : x.1.1.fst = x.1.2.fst := x.2
    have hy : y.1.1.fst = y.1.2.fst := y.2
    ext
    · simp
    · simp only [MulMemClass.coe_mul, Prod.fst_mul, Prod.snd_mul, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_mul,
        TrivSqZeroExt.snd_inr, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inr, add_zero, op_smul_eq_smul, smul_add, hx, hy]
      abel
  commutes' r := by
    refine TrivSqZeroExt.ext ?_ ?_
    · exact add_zero _
    · exact add_zero _

lemma inl_comp_fst_aux : (tszFst R D N).comp (AlgHom.id R _) =
    (tszFst R D N).comp ((tszInl R D N).comp (tszFst R D N)) := rfl

variable (R D N) in
/-- The first inclusion `D ⊕ N → (D ⊕ N) ×_D (D ⊕ N)`. -/
def tszLeft : Tsz D N →ₐ[R] fibre (tszFst R D N) (tszFst R D N) :=
  fibreLift (AlgHom.id R _) ((tszInl R D N).comp (tszFst R D N)) inl_comp_fst_aux

variable (R D N) in
/-- The second inclusion `D ⊕ N → (D ⊕ N) ×_D (D ⊕ N)`. -/
def tszRight : Tsz D N →ₐ[R] fibre (tszFst R D N) (tszFst R D N) :=
  fibreLift ((tszInl R D N).comp (tszFst R D N)) (AlgHom.id R _) inl_comp_fst_aux.symm

lemma tszSum_comp_tszLeft : (tszSum (R := R) (D := D) (N := N)).comp (tszLeft R D N) = AlgHom.id R _ :=
  AlgHom.ext fun _ ↦ TrivSqZeroExt.ext (add_zero _) (add_zero _)

lemma tszSum_comp_tszRight : (tszSum (R := R) (D := D) (N := N)).comp (tszRight R D N) = AlgHom.id R _ :=
  AlgHom.ext fun _ ↦ TrivSqZeroExt.ext (add_zero _) (zero_add _)

lemma pt_inl_fst_of_mem {x : Pt F (Tsz D N)} (hx : x ∈ lieKer F D N) :
    pt F ((tszInl R D N).comp (tszFst R D N)) x = 1 := by
  rw [← pt_pt, mem_lieKer.mp hx, map_one]

/-- The Lie algebra is a commutative group. -/
lemma lieKer_comm (hF : IsGluing F) {x y : Pt F (Tsz D N)} (hx : x ∈ lieKer F D N) (hy : y ∈ lieKer F D N) : x * y = y * x := by
  have key : pt F (tszLeft R D N) x * pt F (tszRight R D N) y = pt F (tszRight R D N) y * pt F (tszLeft R D N) x := by
    refine fibre_ext hF (tszFst_surjective R) ?_ ?_
    · rw [map_mul, map_mul, pt_pt, pt_pt, tszLeft, tszRight, fibreFst_comp_fibreLift, fibreFst_comp_fibreLift, pt_id,
        pt_inl_fst_of_mem hy, mul_one, one_mul]
    · rw [map_mul, map_mul, pt_pt, pt_pt, tszLeft, tszRight, fibreSnd_comp_fibreLift, fibreSnd_comp_fibreLift, pt_id,
        pt_inl_fst_of_mem hx, mul_one, one_mul]
  have h := congrArg (pt F tszSum) key
  rwa [map_mul, map_mul, pt_pt, pt_pt, tszSum_comp_tszLeft, tszSum_comp_tszRight, pt_id, pt_id] at h

end Lie

section SqZeroMap

variable {C D : Type u} [CommRing C] [Algebra R C] [CommRing D] [Algebra R D] {N : Type u} [AddCommGroup N] [Module D N]
  [Module Dᵐᵒᵖ N] [IsCentralScalar D N] [Module R N] [IsScalarTower R D N]

/-- An additive map `κ : N → C` with values in an ideal of square zero, linear over `C` for the structure of `C`-module on `N` defined
by a homomorphism `π : C → D`. -/
structure SqZeroMap (π : C →ₐ[R] D) (N : Type u) [AddCommGroup N] [Module D N] where
  /-- The map. -/
  κ : N →+ C
  smul (c : C) (n : N) : κ (π c • n) = c * κ n
  mul (n n' : N) : κ n * κ n' = 0

namespace SqZeroMap

variable {π : C →ₐ[R] D} (k : SqZeroMap π N)

/-- The homomorphism `(D ⊕ N) ×_D C → C`, `((d, n), c) ↦ c + κ(n)`. -/
def eval : fibre (tszFst R D N) π →ₐ[R] C where
  toFun z := z.1.2 + k.κ z.1.1.snd
  map_one' := by simp
  map_zero' := by simp
  map_add' x y := by
    simp only [AddMemClass.coe_add, Prod.snd_add, Prod.fst_add, TrivSqZeroExt.snd_add, map_add]
    abel
  map_mul' x y := by
    have hx : x.1.1.fst = π x.1.2 := x.2
    have hy : y.1.1.fst = π y.1.2 := y.2
    simp only [MulMemClass.coe_mul, Prod.snd_mul, Prod.fst_mul, TrivSqZeroExt.snd_mul, op_smul_eq_smul, map_add, hx, hy,
      k.smul]
    linear_combination -(k.mul x.1.1.snd y.1.1.snd)
  commutes' r := by
    change algebraMap R C r + k.κ 0 = _
    rw [map_zero, add_zero]

lemma eval_apply (z : fibre (tszFst R D N) π) : k.eval z = z.1.2 + k.κ z.1.1.snd := rfl

variable (hF : IsGluing F)

lemma aux {x : Pt F (Tsz D N)} (hx : x ∈ lieKer F D N) : pt F (tszFst R D N) x = pt F π 1 := by
  rw [mem_lieKer.mp hx, map_one]

/-- The point of `F` with values in `C` defined by a point of the Lie algebra. -/
noncomputable def point (x : lieKer F D N) : Pt F C := pt F k.eval (glue hF (tszFst_surjective R) x.1 1 (aux x.2))

lemma point_eq {x : Pt F (Tsz D N)} (hx : x ∈ lieKer F D N) (z : Pt F (fibre (tszFst R D N) π))
    (h₁ : pt F (fibreFst _ _) z = x) (h₂ : pt F (fibreSnd _ _) z = 1) : k.point hF ⟨x, hx⟩ = pt F k.eval z :=
  congrArg (pt F k.eval) (eq_glue hF (tszFst_surjective R) z (aux hx) h₁ h₂).symm

lemma point_mul (x y : lieKer F D N) : k.point hF (x * y) = k.point hF x * k.point hF y := by
  refine (k.point_eq hF (x * y).2 (glue hF (tszFst_surjective R) x.1 1 (aux x.2) *
    glue hF (tszFst_surjective R) y.1 1 (aux y.2)) ?_ ?_).trans (map_mul _ _ _)
  · rw [map_mul, fst_glue, fst_glue]
    rfl
  · rw [map_mul, snd_glue, snd_glue, mul_one]

/-- The map from the Lie algebra to the points of `F`, as a homomorphism. -/
noncomputable def pointHom : lieKer F D N →* Pt F C := MonoidHom.mk' (k.point hF) (k.point_mul hF)

/-- The points which come from the Lie algebra are trivial in every quotient of `C` in which the image of `κ` is zero. -/
lemma pt_point_eq_one {C' : Type u} [CommRing C'] [Algebra R C'] (ψ : C →ₐ[R] C') (hψ : ∀ n, ψ (k.κ n) = 0)
    (x : lieKer F D N) : pt F ψ (k.point hF x) = 1 := by
  have h : ψ.comp k.eval = ψ.comp (fibreSnd _ _) := AlgHom.ext fun z ↦ by
    change ψ (z.1.2 + k.κ z.1.1.snd) = ψ z.1.2
    rw [map_add, hψ, add_zero]
  rw [point, pt_pt, h, ← pt_pt, snd_glue, map_one]

/-- The homomorphism `C → (D ⊕ N) ×_D C`. -/
def sectionHom (π : C →ₐ[R] D) : C →ₐ[R] fibre (tszFst R D N) π :=
  fibreLift ((tszInl R D N).comp π) (AlgHom.id R C) (AlgHom.ext fun _ ↦ rfl)

lemma eval_comp_sectionHom : k.eval.comp (sectionHom π) = AlgHom.id R C := AlgHom.ext fun c ↦ by
  change c + k.κ 0 = c
  rw [map_zero, add_zero]

/-- The map is compatible with conjugation. -/
lemma conj_point (g : Pt F C) (x : lieKer F D N) : g * k.point hF x * g⁻¹ =
    k.point hF ⟨pt F (tszInl R D N) (pt F π g) * x.1 * (pt F (tszInl R D N) (pt F π g))⁻¹, conj_mem_lieKer _ x.2⟩ := by
  have hg : pt F k.eval (pt F (sectionHom (N := N) π) g) = g := by rw [pt_pt, eval_comp_sectionHom, pt_id]
  have h₁ : pt F (fibreFst (tszFst R D N) π) (pt F (sectionHom (N := N) π) g) = pt F (tszInl R D N) (pt F π g) := by
    rw [pt_pt, sectionHom, fibreFst_comp_fibreLift, ← pt_pt]
  have h₂ : pt F (fibreSnd (tszFst R D N) π) (pt F (sectionHom (N := N) π) g) = g := by
    rw [pt_pt, sectionHom, fibreSnd_comp_fibreLift, pt_id]
  let z : Pt F (fibre (tszFst R D N) π) :=
    pt F (sectionHom (N := N) π) g * glue hF (tszFst_surjective R) x.1 1 (aux x.2) * (pt F (sectionHom (N := N) π) g)⁻¹
  have hz : pt F k.eval z = g * k.point hF x * g⁻¹ := by
    rw [map_mul, map_mul, map_inv, hg]
    rfl
  refine hz.symm.trans (k.point_eq hF (conj_mem_lieKer _ x.2) z ?_ ?_).symm
  · rw [map_mul, map_mul, map_inv, fst_glue, h₁]
  · rw [map_mul, map_mul, map_inv, snd_glue, h₂, mul_one, mul_inv_cancel]

/-- The map is compatible with homomorphisms of algebras. -/
lemma pt_point {C' D' : Type u} [CommRing C'] [Algebra R C'] [CommRing D'] [Algebra R D'] {N' : Type u} [AddCommGroup N']
    [Module D' N'] [Module D'ᵐᵒᵖ N'] [IsCentralScalar D' N'] [Module R N'] [IsScalarTower R D' N'] {π' : C' →ₐ[R] D'}
    (k' : SqZeroMap π' N') (φ : C →ₐ[R] C') (φ₀ : D →ₐ[R] D') (hφ : φ₀.comp π = π'.comp φ) (ν : N →+ N')
    (hν : ∀ d n, ν (d • n) = φ₀ d • ν n) (hκ : ∀ n, φ (k.κ n) = k'.κ (ν n)) (x : lieKer F D N) :
    pt F φ (k.point hF x) = k'.point hF ⟨pt F (tszMap φ₀ ν hν) x.1, tszMap_mem_lieKer φ₀ ν hν x.2⟩ := by
  let σ : fibre (tszFst R D N) π →ₐ[R] fibre (tszFst R D' N') π' :=
    fibreLift ((tszMap φ₀ ν hν).comp (fibreFst _ _)) (φ.comp (fibreSnd _ _)) (AlgHom.ext fun z ↦ by
      have hz : z.1.1.fst = π z.1.2 := z.2
      change (tszMap φ₀ ν hν z.1.1).fst = π' (φ z.1.2)
      rw [fst_tszMap, hz]
      exact congr($hφ z.1.2))
  have hσ : k'.eval.comp σ = φ.comp k.eval := AlgHom.ext fun z ↦ by
    change φ z.1.2 + k'.κ (tszMap φ₀ ν hν z.1.1).snd = φ (z.1.2 + k.κ z.1.1.snd)
    rw [snd_tszMap, map_add, hκ]
  rw [k'.point_eq hF (tszMap_mem_lieKer φ₀ ν hν x.2) (pt F σ (glue hF (tszFst_surjective R) x.1 1 (aux x.2))), pt_pt, hσ,
    ← pt_pt]
  · rfl
  · rw [pt_pt, fibreFst_comp_fibreLift, ← pt_pt, fst_glue]
  · rw [pt_pt, fibreSnd_comp_fibreLift, ← pt_pt, snd_glue, map_one]

section Bijective

variable {C' : Type u} [CommRing C'] [Algebra R C'] {ψ : C →ₐ[R] C'} (hψ : Function.Surjective ψ)
  (hκ : Function.Injective k.κ) (hker : ∀ c, ψ c = 0 ↔ ∃ n, k.κ n = c)

include hker in
omit [Module Dᵐᵒᵖ N] [IsCentralScalar D N] [Module R N] [IsScalarTower R D N] in
lemma exists_κ_eq (z : fibre ψ ψ) : ∃ n, k.κ n = z.1.2 - z.1.1 := by
  refine (hker _).mp ?_
  have hz : ψ z.1.1 = ψ z.1.2 := z.2
  rw [map_sub, hz, sub_self]

/-- The element of `N` which is the difference of the two components of a point of `C ×_{C'} C`. -/
noncomputable def diffN (z : fibre ψ ψ) : N := (k.exists_κ_eq hker z).choose

omit [Module Dᵐᵒᵖ N] [IsCentralScalar D N] [Module R N] [IsScalarTower R D N] in
lemma κ_diffN (z : fibre ψ ψ) : k.κ (k.diffN hker z) = z.1.2 - z.1.1 := (k.exists_κ_eq hker z).choose_spec

/-- The homomorphism `C ×_{C'} C → D ⊕ N`, `(c, c') ↦ (π(c), κ⁻¹(c' - c))`. -/
noncomputable def toTsz : fibre ψ ψ →ₐ[R] Tsz D N where
  toFun z := TrivSqZeroExt.inl (π z.1.1) + TrivSqZeroExt.inr (k.diffN hker z)
  map_one' := TrivSqZeroExt.ext (by simp) (hκ (by simp [κ_diffN]))
  map_zero' := TrivSqZeroExt.ext (by simp) (hκ (by simp [κ_diffN]))
  map_add' x y := TrivSqZeroExt.ext (by simp) (hκ (by simp [κ_diffN]; ring))
  map_mul' x y := TrivSqZeroExt.ext (by simp) (hκ (by
    have h := k.mul (k.diffN hker x) (k.diffN hker y)
    simp only [κ_diffN] at h
    simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add, TrivSqZeroExt.snd_mul,
      TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero, op_smul_eq_smul, map_add, k.smul,
      κ_diffN, MulMemClass.coe_mul, Prod.fst_mul, Prod.snd_mul]
    linear_combination h))
  commutes' r := TrivSqZeroExt.ext (by
    change π (algebraMap R C r) + 0 = algebraMap R D r
    rw [add_zero, π.commutes]) (hκ (by
    change k.κ (0 + k.diffN hker _) = k.κ 0
    rw [zero_add, κ_diffN, map_zero]
    exact sub_self _))

lemma fst_toTsz (z : fibre ψ ψ) : (k.toTsz hκ hker z).fst = π z.1.1 := add_zero _

lemma κ_snd_toTsz (z : fibre ψ ψ) : k.κ (k.toTsz hκ hker z).snd = z.1.2 - z.1.1 :=
  (congrArg k.κ (zero_add _)).trans (k.κ_diffN hker z)

include hψ hκ hker in
/-- The map is an isomorphism of the Lie algebra with the kernel of `F(C) → F(C')`. -/
theorem point_bijective : Function.Injective (k.point hF) ∧ ∀ y : Pt F C, pt F ψ y = 1 ↔ ∃ x, k.point hF x = y := by
  -- the two maps between the two fibre products
  let ρ : fibre (tszFst R D N) π →ₐ[R] fibre ψ ψ := fibreLift (fibreSnd _ _) k.eval (AlgHom.ext fun z ↦ by
    change ψ z.1.2 = ψ (z.1.2 + k.κ z.1.1.snd)
    rw [map_add, (hker _).mpr ⟨_, rfl⟩, add_zero])
  let σ : fibre ψ ψ →ₐ[R] fibre (tszFst R D N) π := fibreLift (k.toTsz hκ hker) (fibreFst _ _) (AlgHom.ext fun z ↦
    k.fst_toTsz hκ hker z)
  have hρ : (k.toTsz hκ hker).comp ρ = fibreFst _ _ := AlgHom.ext fun z ↦ by
    have hz : z.1.1.fst = π z.1.2 := z.2
    refine TrivSqZeroExt.ext ((k.fst_toTsz hκ hker _).trans hz.symm) (hκ ((k.κ_snd_toTsz hκ hker _).trans ?_))
    exact add_sub_cancel_left _ _
  have hσ : k.eval.comp σ = fibreSnd _ _ := AlgHom.ext fun z ↦ by
    change z.1.1 + k.κ (k.toTsz hκ hker z).snd = z.1.2
    rw [κ_snd_toTsz, add_sub_cancel]
  have hψκ (n : N) : ψ (k.κ n) = 0 := (hker _).mpr ⟨n, rfl⟩
  constructor
  · intro x x' h
    have hg (x : lieKer F D N) : pt F (k.toTsz hκ hker) (glue hF hψ 1 (k.point hF x) (by
        rw [map_one, k.pt_point_eq_one hF ψ hψκ])) = x.1 := by
      rw [← eq_glue hF hψ (pt F ρ (glue hF (tszFst_surjective R) x.1 1 (aux x.2)))]
      · rw [pt_pt, hρ, fst_glue]
      · rw [pt_pt, fibreFst_comp_fibreLift, snd_glue]
      · rw [pt_pt, fibreSnd_comp_fibreLift]
        rfl
    refine Subtype.ext ((hg x).symm.trans (Eq.trans ?_ (hg x')))
    congr 2
  · intro y
    refine ⟨fun hy ↦ ?_, ?_⟩
    · let z : Pt F (fibre ψ ψ) := glue hF hψ 1 y (by rw [map_one, hy])
      have hx : pt F (k.toTsz hκ hker) z ∈ lieKer F D N := by
        rw [mem_lieKer, pt_pt]
        have h : (tszFst R D N).comp (k.toTsz hκ hker) = π.comp (fibreFst _ _) :=
          AlgHom.ext fun z ↦ k.fst_toTsz hκ hker z
        rw [h, ← pt_pt, fst_glue, map_one]
      refine ⟨⟨_, hx⟩, ?_⟩
      rw [k.point_eq hF hx (pt F σ z), pt_pt, hσ, snd_glue]
      · rw [pt_pt, fibreFst_comp_fibreLift]
      · rw [pt_pt, fibreSnd_comp_fibreLift, fst_glue]
    · rintro ⟨x, rfl⟩
      exact k.pt_point_eq_one hF ψ hψκ x

end Bijective

end SqZeroMap

end SqZeroMap

end GroupPoints
