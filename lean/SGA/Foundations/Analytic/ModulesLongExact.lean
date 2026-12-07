/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Analytic.ModulesCohomology
import SGA.Foundations.Analytic.CoherentCohomology
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences

/-!
# Functoriality and the long exact cohomology sequence of `𝒪_X`-modules on a locally ringed space

For a locally ringed space `X` (e.g. a complex analytic space), the cohomology of an `𝒪_X`-module
`M` over an open `U` is `Hⁿ(U, M) = M.toAbSheaf.H' n U = Extⁿ(ℤ_U, M)`, computed in abelian sheaves
(`SGA.Foundations.Cohomology.Basic`); it is a `Γ(X, 𝒪_X)`-module, and an `R`-module along a ring
map `φ : R → Γ(X, 𝒪_X)` (`LocallyRingedSpace.Modules.cohomologyModule`). This file ports to
`LocallyRingedSpace.Modules` the scheme-theoretic API of `SGA.Foundations.Cohomology.Modules`,
`CohomologyLemmas` and `LongExactSequence` (EGA 0_III 12.1; Hartshorne III.1.1A):

* `H'.map f n U : Hⁿ(U, M) →+ Hⁿ(U, N)` for `f : M ⟶ N`, with `H'.map_id`, `H'.map_comp`,
  `H'.map_add`, `H'.map_zero` and `H'.mapIso`;
* `H'.mapLinear φ f n U`: the same map, `R`-linear for `cohomologyModule φ` (multiplication by a
  global section commutes with morphisms of modules, `toAbFunctor_map_comp_smulHom`), and
  `H'.mapLinearEquiv`;
* for a short exact sequence `0 → M₁ → M₂ → M₃ → 0` of `𝒪_X`-modules, the connecting map
  `H'.δ hS n U : Hⁿ(U, M₃) →+ H^{n+1}(U, M₁)` (`R`-linear: `H'.δLinear`) and the exactness of
  `Hⁿ(U, M₁) → Hⁿ(U, M₂) → Hⁿ(U, M₃) → H^{n+1}(U, M₁) → H^{n+1}(U, M₂)`
  (`H'.exact_map_map`, `H'.exact_map_δ`, `H'.exact_δ_map`).

The underlying abelian sheaves of a short exact sequence of modules are short exact
(`LocallyRingedSpace.Modules.shortExact_map_toAbFunctor`), so this is the long exact `Ext`
sequence in the second variable.
-/

universe u

noncomputable section

open CategoryTheory Limits TopologicalSpace Opposite Abelian

namespace AlgebraicGeometry.LocallyRingedSpace.Modules

variable {X : LocallyRingedSpace.{u}} {M N K : X.Modules}

/-! ### Functoriality -/

/-- The map `Hⁿ(U, M) → Hⁿ(U, N)` induced by a morphism of `𝒪_X`-modules:
`CategoryTheory.Sheaf.H'.map` of the underlying morphism of abelian sheaves. -/
def H'.map (f : M ⟶ N) (n : ℕ) (U : Opens X) : M.toAbSheaf.H' n U →+ N.toAbSheaf.H' n U :=
  (CategoryTheory.Sheaf.H'.map ((toAbFunctor X).map f) n U).hom

lemma H'.map_apply (f : M ⟶ N) {n : ℕ} {U : Opens X} (x : M.toAbSheaf.H' n U) :
    H'.map f n U x = CategoryTheory.Sheaf.H'.map ((toAbFunctor X).map f) n U x :=
  rfl

lemma H'.map_comp_apply (f : M ⟶ N) (g : N ⟶ K) {n : ℕ} {U : Opens X}
    (x : M.toAbSheaf.H' n U) : H'.map (f ≫ g) n U x = H'.map g n U (H'.map f n U x) := by
  rw [H'.map_apply, H'.map_apply, H'.map_apply, Functor.map_comp]
  exact CategoryTheory.Sheaf.H'.map_comp_apply _ _ x

lemma H'.map_comp (f : M ⟶ N) (g : N ⟶ K) (n : ℕ) (U : Opens X) :
    H'.map (f ≫ g) n U = (H'.map g n U).comp (H'.map f n U) :=
  AddMonoidHom.ext fun x ↦ H'.map_comp_apply f g x

@[simp]
lemma H'.map_id_apply {n : ℕ} {U : Opens X} (x : M.toAbSheaf.H' n U) :
    H'.map (𝟙 M) n U x = x := by
  rw [H'.map_apply, CategoryTheory.Functor.map_id]
  exact CategoryTheory.Sheaf.H'.map_id_apply x

lemma H'.map_id (n : ℕ) (U : Opens X) : H'.map (𝟙 M) n U = AddMonoidHom.id _ :=
  AddMonoidHom.ext fun x ↦ H'.map_id_apply x

lemma H'.map_add (f g : M ⟶ N) (n : ℕ) (U : Opens X) :
    H'.map (f + g) n U = H'.map f n U + H'.map g n U :=
  AddMonoidHom.ext fun x ↦ by
    rw [H'.map_apply, Functor.map_add]
    exact CategoryTheory.Sheaf.H'.map_add_apply _ _ x

lemma H'.map_zero (n : ℕ) (U : Opens X) : H'.map (0 : M ⟶ N) n U = 0 :=
  AddMonoidHom.ext fun x ↦ by
    rw [H'.map_apply, Functor.map_zero]
    exact CategoryTheory.Sheaf.H'.map_zero_apply x

/-- Isomorphic modules have isomorphic cohomology. -/
def H'.mapIso (e : M ≅ N) (n : ℕ) (U : Opens X) : M.toAbSheaf.H' n U ≃+ N.toAbSheaf.H' n U :=
  AddEquiv.mk' (Equiv.mk (H'.map e.hom n U) (H'.map e.inv n U)
    (fun x ↦ by rw [← H'.map_comp_apply, e.hom_inv_id, H'.map_id_apply])
    (fun y ↦ by rw [← H'.map_comp_apply, e.inv_hom_id, H'.map_id_apply]))
    (fun x y ↦ _root_.map_add (H'.map e.hom n U) x y)

@[simp]
lemma H'.mapIso_apply (e : M ≅ N) {n : ℕ} {U : Opens X} (x : M.toAbSheaf.H' n U) :
    H'.mapIso e n U x = H'.map e.hom n U x :=
  rfl

/-! ### Linearity -/

/-- Morphisms of `𝒪_X`-modules commute with multiplication by global sections of `𝒪_X`. -/
@[reassoc]
lemma toAbFunctor_map_comp_smulHom (f : M ⟶ N) (r : X.presheaf.obj (op ⊤)) :
    (toAbFunctor X).map f ≫ N.smulHom r = M.smulHom r ≫ (toAbFunctor X).map f :=
  toAbSheaf_hom_ext fun V t ↦ by
    change (show X.ringCatSheaf.obj.obj (op V) from
        X.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op r) • (f.val.app (op V)).hom t =
      (f.val.app (op V)).hom ((show X.ringCatSheaf.obj.obj (op V) from
        X.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op r) • t)
    exact (map_smul (f.val.app (op V)).hom _ t).symm

/-- `H'.map f n U` commutes with the action of a global section of `𝒪_X`. -/
lemma H'.map_smulHom (f : M ⟶ N) (r : X.presheaf.obj (op ⊤)) {n : ℕ} {U : Opens X}
    (x : M.toAbSheaf.H' n U) :
    H'.map f n U (CategoryTheory.Sheaf.H'.map (M.smulHom r) n U x) =
      CategoryTheory.Sheaf.H'.map (N.smulHom r) n U (H'.map f n U x) := by
  rw [H'.map_apply, H'.map_apply, ← CategoryTheory.Sheaf.H'.map_comp_apply,
    ← CategoryTheory.Sheaf.H'.map_comp_apply, toAbFunctor_map_comp_smulHom]

variable {R : Type*} [Semiring R] (φ : R →+* X.presheaf.obj (op ⊤))

/-- The map `Hⁿ(U, M) → Hⁿ(U, N)` induced by `f : M ⟶ N` is `R`-linear for the module structures
`cohomologyModule φ` (along `φ : R → Γ(X, 𝒪_X)`). -/
def H'.mapLinear (f : M ⟶ N) (n : ℕ) (U : Opens X) :
    @LinearMap R R _ _ (RingHom.id R) (M.toAbSheaf.H' n U) (N.toAbSheaf.H' n U) _ _
      (cohomologyModule φ M n U) (cohomologyModule φ N n U) :=
  letI := cohomologyModule φ M n U
  letI := cohomologyModule φ N n U
  { toFun := H'.map f n U
    map_add' := _root_.map_add _
    map_smul' := fun r x ↦ H'.map_smulHom f (φ r) x }

@[simp]
lemma H'.mapLinear_apply (f : M ⟶ N) {n : ℕ} {U : Opens X} (x : M.toAbSheaf.H' n U) :
    H'.mapLinear φ f n U x = H'.map f n U x :=
  rfl

/-- Isomorphic modules have `R`-linearly isomorphic cohomology. -/
def H'.mapLinearEquiv (e : M ≅ N) (n : ℕ) (U : Opens X) :
    @LinearEquiv R R _ _ (RingHom.id R) (RingHom.id R) _ _ (M.toAbSheaf.H' n U)
      (N.toAbSheaf.H' n U) _ _ (cohomologyModule φ M n U) (cohomologyModule φ N n U) :=
  letI := cohomologyModule φ M n U
  letI := cohomologyModule φ N n U
  { H'.mapIso e n U with
    map_smul' := fun r x ↦ H'.map_smulHom e.hom (φ r) x }

@[simp]
lemma H'.mapLinearEquiv_apply (e : M ≅ N) {n : ℕ} {U : Opens X} (x : M.toAbSheaf.H' n U) :
    H'.mapLinearEquiv φ e n U x = H'.map e.hom n U x :=
  rfl

/-! ### The long exact sequence -/

/-- The free abelian sheaf `ℤ_U` on an open `U`, so that `Hⁿ(U, F) = Extⁿ(ℤ_U, F)`. -/
abbrev freeSheaf (U : Opens X) :
    Sheaf (Opens.grothendieckTopology X.carrier) AddCommGrpCat.{u} :=
  (presheafToSheaf (Opens.grothendieckTopology X.carrier) AddCommGrpCat.{u}).obj
    (yoneda.obj U ⋙ AddCommGrpCat.free)

/-- A class in `Hⁿ(U, M)`, as an element of `Extⁿ(ℤ_U, M)`. -/
abbrev H'.toExt {n : ℕ} {U : Opens X} (x : M.toAbSheaf.H' n U) :
    Ext (freeSheaf U) M.toAbSheaf n :=
  x

section LongExact

variable {S : ShortComplex X.Modules} (hS : S.ShortExact)

/-- The connecting map `Hⁿ(U, M₃) → H^{n+1}(U, M₁)` of a short exact sequence
`0 → M₁ → M₂ → M₃ → 0` of `𝒪_X`-modules: the Yoneda product with the class of the extension of
underlying abelian sheaves. -/
def H'.δ (n : ℕ) (U : Opens X) : S.X₃.toAbSheaf.H' n U →+ S.X₁.toAbSheaf.H' (n + 1) U where
  toFun x := (H'.toExt x).comp (shortExact_map_toAbFunctor hS).extClass rfl
  map_zero' := Ext.zero_comp _ _ _ _ _
  map_add' _ _ := Ext.add_comp _ _ _ _

lemma H'.δ_apply {n : ℕ} {U : Opens X} (x : S.X₃.toAbSheaf.H' n U) :
    H'.δ hS n U x = (H'.toExt x).comp (shortExact_map_toAbFunctor hS).extClass rfl :=
  rfl

/-- Multiplication by `r ∈ Γ(X, 𝒪_X)`, as an endomorphism of the short complex of underlying
abelian sheaves. -/
def smulShortComplexHom (S : ShortComplex X.Modules) (r : X.presheaf.obj (op ⊤)) :
    S.map (toAbFunctor X) ⟶ S.map (toAbFunctor X) where
  τ₁ := S.X₁.smulHom r
  τ₂ := S.X₂.smulHom r
  τ₃ := S.X₃.smulHom r
  comm₁₂ := (toAbFunctor_map_comp_smulHom S.f r).symm
  comm₂₃ := (toAbFunctor_map_comp_smulHom S.g r).symm

/-- The connecting map commutes with the action of a global section of `𝒪_X`. -/
lemma H'.δ_smulHom (r : X.presheaf.obj (op ⊤)) {n : ℕ} {U : Opens X}
    (x : S.X₃.toAbSheaf.H' n U) :
    H'.δ hS n U (CategoryTheory.Sheaf.H'.map (S.X₃.smulHom r) n U x) =
      CategoryTheory.Sheaf.H'.map (S.X₁.smulHom r) (n + 1) U (H'.δ hS n U x) := by
  change ((H'.toExt x).comp (Ext.mk₀ (smulShortComplexHom S r).τ₃) (add_zero n)).comp
      (shortExact_map_toAbFunctor hS).extClass rfl =
    ((H'.toExt x).comp (shortExact_map_toAbFunctor hS).extClass rfl).comp
      (Ext.mk₀ (smulShortComplexHom S r).τ₁) (add_zero (n + 1))
  rw [Ext.comp_assoc_of_second_deg_zero, Ext.comp_assoc_of_third_deg_zero,
    (shortExact_map_toAbFunctor hS).extClass_naturality (shortExact_map_toAbFunctor hS)
      (smulShortComplexHom S r)]

/-- The connecting map is `R`-linear for the module structures `cohomologyModule φ`. -/
def H'.δLinear (n : ℕ) (U : Opens X) :
    @LinearMap R R _ _ (RingHom.id R) (S.X₃.toAbSheaf.H' n U) (S.X₁.toAbSheaf.H' (n + 1) U) _ _
      (cohomologyModule φ S.X₃ n U) (cohomologyModule φ S.X₁ (n + 1) U) :=
  letI := cohomologyModule φ S.X₃ n U
  letI := cohomologyModule φ S.X₁ (n + 1) U
  { toFun := H'.δ hS n U
    map_add' := _root_.map_add _
    map_smul' := fun r x ↦ H'.δ_smulHom hS (φ r) x }

@[simp]
lemma H'.δLinear_apply {n : ℕ} {U : Opens X} (x : S.X₃.toAbSheaf.H' n U) :
    H'.δLinear φ hS n U x = H'.δ hS n U x :=
  rfl

include hS in
/-- Exactness of `Hⁿ(U, M₁) → Hⁿ(U, M₂) → Hⁿ(U, M₃)`. -/
lemma H'.exact_map_map (n : ℕ) (U : Opens X) :
    Function.Exact (H'.map S.f n U) (H'.map S.g n U) := by
  intro y
  constructor
  · intro hy
    obtain ⟨x, hx⟩ := Ext.covariant_sequence_exact₂ (freeSheaf U)
      (shortExact_map_toAbFunctor hS) (H'.toExt y) hy
    exact ⟨x, hx⟩
  · rintro ⟨x, rfl⟩
    rw [← H'.map_comp_apply, S.zero, H'.map_zero]
    rfl

/-- Exactness of `Hⁿ(U, M₂) → Hⁿ(U, M₃) → H^{n+1}(U, M₁)`. -/
lemma H'.exact_map_δ (n : ℕ) (U : Opens X) :
    Function.Exact (H'.map S.g n U) (H'.δ hS n U) := by
  intro y
  constructor
  · intro hy
    obtain ⟨x, hx⟩ := Ext.covariant_sequence_exact₃ (freeSheaf U)
      (shortExact_map_toAbFunctor hS) (H'.toExt y) rfl hy
    exact ⟨x, hx⟩
  · rintro ⟨x, rfl⟩
    change ((H'.toExt x).comp (Ext.mk₀ (S.map (toAbFunctor X)).g) (add_zero n)).comp
      (shortExact_map_toAbFunctor hS).extClass rfl = 0
    rw [Ext.comp_assoc_of_second_deg_zero, (shortExact_map_toAbFunctor hS).comp_extClass,
      Ext.comp_zero]

/-- Exactness of `Hⁿ(U, M₃) → H^{n+1}(U, M₁) → H^{n+1}(U, M₂)`. -/
lemma H'.exact_δ_map (n : ℕ) (U : Opens X) :
    Function.Exact (H'.δ hS n U) (H'.map S.f (n + 1) U) := by
  intro y
  constructor
  · intro hy
    obtain ⟨x, hx⟩ := Ext.covariant_sequence_exact₁ (freeSheaf U)
      (shortExact_map_toAbFunctor hS) (H'.toExt y) hy rfl
    exact ⟨x, hx⟩
  · rintro ⟨x, rfl⟩
    change ((H'.toExt x).comp (shortExact_map_toAbFunctor hS).extClass rfl).comp
      (Ext.mk₀ (S.map (toAbFunctor X)).f) (add_zero (n + 1)) = 0
    rw [Ext.comp_assoc_of_third_deg_zero, (shortExact_map_toAbFunctor hS).extClass_comp,
      Ext.comp_zero]

end LongExact

end AlgebraicGeometry.LocallyRingedSpace.Modules
