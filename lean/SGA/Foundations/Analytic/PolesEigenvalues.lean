/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Cohomology.QuasiCoherentAbelian
import SGA.Foundations.Cohomology.ExistenceLocallyFree
import StacksFrontier.AlgebraicGeometry.Coherent.HomColimit.GlobalSections
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Algebra.Colimit.Module

/-!
# Functions with poles: countably many eigenvalues

Let `X` be a noetherian `ℂ`-scheme, `I` an ideal sheaf, `U` the complement of its support, and
`f` a function on `U`. A map `I^m → I^n` "is multiplication by `f`" if it sends the section `1` over
`U` to `f`. Let `T` be a contravariant functor from `𝒪_X`-modules to complex vector spaces such that
every `T(I^n)` is finite-dimensional. Then `f` acts on the union (direct limit) of the spaces
`T(I^n)`, which has countable dimension. So `f` has only countably many eigenvalues on it
(`exists_countable_forall_eigenvector`).

Other results:
* `exists_hom_idealPow`: a section over `U` of a quasi-coherent module extends to a map from some
  `I^n` (Stacks Tag 01YB);
* `exists_idealPowMap_comp_eq`: two maps `I^n → F` with the same section over `U` agree on some
  smaller power.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite TopologicalSpace AlgebraicGeometry
open Stacks.AlgebraicGeometry.IdealPowerColimit

namespace AlgebraicGeometry.CohomologyAux

/-! ### Linear algebra -/

/-- An endomorphism of a complex vector space of countable dimension has countably many
eigenvalues. -/
theorem countable_setOf_hasEigenvalue {V : Type} [AddCommGroup V] [Module ℂ V]
    (hV : Module.rank ℂ V ≤ Cardinal.aleph0) (T : Module.End ℂ V) :
    {c | T.HasEigenvalue c}.Countable := by
  choose v hv using fun c : {c | T.HasEigenvalue c} ↦ c.2.exists_hasEigenvector
  have hli := T.eigenvectors_linearIndependent' (fun c : {c | T.HasEigenvalue c} ↦ c.1)
    Subtype.val_injective v hv
  have h : Cardinal.mk {c | T.HasEigenvalue c} ≤ Cardinal.aleph0 :=
    hli.cardinal_le_rank.trans hV
  rwa [Cardinal.mk_le_aleph0_iff, Set.countable_coe_iff] at h

/-! ### Sections over `U` and maps from powers of `I` -/

variable {X : Scheme.{u}} [IsNoetherian X] (I : X.IdealSheafData)

omit [IsNoetherian X] in
/-- The powers of an ideal sheaf are quasi-coherent. -/
lemma isQuasicoherent_idealPow (n : ℕ) : (idealPow I n).IsQuasicoherent :=
  have : (structureModule X).IsQuasicoherent :=
    Stacks.AlgebraicGeometry.AffineQcohPushforward.isQuasicoherent_unit X
  inferInstance

/-- The powers of an ideal sheaf are coherent. -/
lemma isCoherent_idealPow (n : ℕ) : Scheme.Modules.IsCoherent (idealPow I n) := by
  have hq := isQuasicoherent_idealPow I n
  let ι := submoduleι (Stacks.AlgebraicGeometry.IdealPower.idealPowerMultiple I n
    (structureModule X))
  have hO : Scheme.Modules.IsCoherent (structureModule X) := inferInstanceAs
    (unitModule X).IsCoherent
  have hS : (ShortComplex.mk ι (cokernel.π ι) (cokernel.condition ι)).ShortExact :=
    ShortComplex.ShortExact.mk' (ShortComplex.exact_cokernel ι) inferInstance inferInstance
  have : (ShortComplex.mk ι (cokernel.π ι) (cokernel.condition ι)).X₁.IsQuasicoherent := hq
  have : (ShortComplex.mk ι (cokernel.π ι) (cokernel.condition ι)).X₂.IsCoherent := hO
  exact isCoherent_X₁_of_shortExact hS

/-- The section of `F` over `U = X \ V(I)` defined by a map `I^n → F`: the image of `1`. -/
def poleValue {n : ℕ} {F : X.Modules} (φ : idealPow I n ⟶ F) :
    Γ(F, (I.support.compl : X.Opens)) :=
  φ.app (I.support.compl : X.Opens) (oneSection I n)

variable {I}

omit [IsNoetherian X] in
lemma poleValue_comp {n : ℕ} {F G : X.Modules} (φ : idealPow I n ⟶ F) (g : F ⟶ G) :
    poleValue I (φ ≫ g) = g.app _ (poleValue I φ) := rfl

omit [IsNoetherian X] in
lemma poleValue_idealPowMap_comp {n m : ℕ} (h : n ≤ m) {F : X.Modules} (φ : idealPow I n ⟶ F) :
    poleValue I (idealPowMap I h ≫ φ) = poleValue I φ :=
  congrArg (fun s ↦ φ.app (I.support.compl : X.Opens) s) (idealPowMap_app_oneSection I h)

omit [IsNoetherian X] in
lemma poleValue_sub {n : ℕ} {F : X.Modules} (φ ψ : idealPow I n ⟶ F) :
    poleValue I (φ - ψ) = poleValue I φ - poleValue I ψ := rfl

/-- **Stacks 01YB**: a section over `U` of a quasi-coherent module extends to a map from some power
of `I`. -/
theorem exists_hom_idealPow (F : X.Modules) [F.IsQuasicoherent]
    (s : Γ(F, (I.support.compl : X.Opens))) (n₀ : ℕ) :
    ∃ (n : ℕ) (_ : n₀ ≤ n) (φ : idealPow I n ⟶ F), poleValue I φ = s := by
  obtain ⟨n, φ, hφ⟩ := exists_hom_idealPow_app_oneSection_eq_of_isQuasicoherent I F s
  exact ⟨max n₀ n, le_max_left _ _, idealPowMap I (le_max_right _ _) ≫ φ,
    (poleValue_idealPowMap_comp _ φ).trans hφ⟩

/-- A map `I^n → F` whose section over `U` is zero vanishes on some smaller power of `I`. -/
theorem exists_idealPowMap_comp_eq_zero {F : X.Modules} [F.IsQuasicoherent] {n : ℕ}
    (φ : idealPow I n ⟶ F) (hφ : poleValue I φ = 0) :
    ∃ (m : ℕ) (h : n ≤ m), idealPowMap I h ≫ φ = 0 := by
  obtain ⟨N, hN⟩ := exists_comp_eq_zero
    (Stacks.AlgebraicGeometry.IdealPowerColimit.idealSheafData_ideal_fg I) φ hφ
  exact ⟨n + N, Nat.le_add_right n N, hN⟩

/-- Two maps `I^n → F` with the same section over `U` agree on some smaller power of `I`. -/
theorem exists_idealPowMap_comp_eq {F : X.Modules} [F.IsQuasicoherent] {n : ℕ}
    (φ ψ : idealPow I n ⟶ F) (h : poleValue I φ = poleValue I ψ) :
    ∃ (m : ℕ) (h : n ≤ m), idealPowMap I h ≫ φ = idealPowMap I h ≫ ψ := by
  obtain ⟨m, hm, h0⟩ := exists_idealPowMap_comp_eq_zero (φ - ψ)
    (by rw [poleValue_sub, h, sub_self])
  exact ⟨m, hm, sub_eq_zero.mp (by rw [← Preadditive.comp_sub, h0])⟩

/-- A map `I^m → I^n` is multiplication by the function `f` on `U`. -/
def IsMulBy (f : Γ(X, (I.support.compl : X.Opens))) {m n : ℕ}
    (σ : idealPow I m ⟶ idealPow I n) : Prop :=
  poleValue I σ = f • oneSection I n

/-- For every `n`, multiplication by `f` is defined on some power of `I`, with values in `I^n`. -/
theorem exists_isMulBy (f : Γ(X, (I.support.compl : X.Opens))) (n n₀ : ℕ) :
    ∃ (m : ℕ) (_ : n₀ ≤ m) (σ : idealPow I m ⟶ idealPow I n), IsMulBy f σ :=
  have := isQuasicoherent_idealPow I n
  exists_hom_idealPow (idealPow I n) (f • oneSection I n) n₀

omit [IsNoetherian X] in
lemma poleValue_comp_of_isMulBy {f : Γ(X, (I.support.compl : X.Opens))} {m n : ℕ}
    {σ : idealPow I m ⟶ idealPow I n} (hσ : IsMulBy f σ) {F : X.Modules} (φ : idealPow I n ⟶ F) :
    poleValue I (σ ≫ φ) = f • poleValue I φ := by
  rw [poleValue_comp]
  refine (congrArg (φ.app (I.support.compl : X.Opens)) hσ).trans ?_
  exact Scheme.Modules.Hom.app_smul φ f (oneSection I n)

omit [IsNoetherian X] in
lemma IsMulBy.idealPowMap_comp {f : Γ(X, (I.support.compl : X.Opens))} {m n k : ℕ}
    {σ : idealPow I m ⟶ idealPow I n} (hσ : IsMulBy f σ) (h : m ≤ k) :
    IsMulBy f (idealPowMap I h ≫ σ) :=
  (poleValue_idealPowMap_comp h σ).trans hσ

omit [IsNoetherian X] in
lemma IsMulBy.comp_idealPowMap {f : Γ(X, (I.support.compl : X.Opens))} {m n k : ℕ}
    {σ : idealPow I m ⟶ idealPow I n} (hσ : IsMulBy f σ) (h : k ≤ n) :
    IsMulBy f (σ ≫ idealPowMap I h) := by
  rw [IsMulBy, poleValue_comp_of_isMulBy hσ]
  exact congrArg (f • ·) (idealPowMap_app_oneSection I h)

/-! ### The direct limit -/

section Limit

variable (T : X.Modulesᵒᵖ ⥤ ModuleCat.{0} ℂ)

/-- The restriction maps `T(I^n) → T(I^m)`, `n ≤ m`. -/
def poleRes (n m : ℕ) (h : n ≤ m) :
    T.obj (op (idealPow I n)) →ₗ[ℂ] T.obj (op (idealPow I m)) :=
  (T.map (idealPowMap I h).op).hom

omit [IsNoetherian X] in
lemma map_comp_apply {A B C : X.Modules} (a : A ⟶ B) (b : B ⟶ C) (x : T.obj (op C)) :
    (T.map a.op).hom ((T.map b.op).hom x) = (T.map (a ≫ b).op).hom x := by
  rw [op_comp, T.map_comp]
  rfl

omit [IsNoetherian X] in
instance directedSystem_poleRes : DirectedSystem (fun n ↦ T.obj (op (idealPow I n)))
    fun n m h ↦ poleRes T n m h where
  map_self n x := by
    change (T.map (idealPowMap I (le_refl n)).op).hom x = x
    rw [idealPowMap_refl, op_id, T.map_id]
    rfl
  map_map n m k h h' x := by
    change (T.map (idealPowMap I h').op).hom ((T.map (idealPowMap I h).op).hom x) =
      (T.map (idealPowMap I (h.trans h')).op).hom x
    rw [map_comp_apply, idealPowMap_comp]

/-- The direct limit of the spaces `T(I^n)`. -/
abbrev PoleLimit (I : X.IdealSheafData) : Type :=
  Module.DirectLimit (fun n ↦ T.obj (op (idealPow I n))) (fun n m h ↦ poleRes (I := I) T n m h)

/-- The map `T(I^n) → lim T(I^m)`. -/
abbrev poleOf (n : ℕ) : T.obj (op (idealPow I n)) →ₗ[ℂ] PoleLimit T I :=
  Module.DirectLimit.of ℂ ℕ (fun n ↦ T.obj (op (idealPow I n)))
    (fun n m h ↦ poleRes (I := I) T n m h) n

omit [IsNoetherian X] in
lemma poleOf_map {n m : ℕ} (h : n ≤ m) (x : T.obj (op (idealPow I n))) :
    poleOf T m ((T.map (idealPowMap I h).op).hom x) = poleOf T n x :=
  Module.DirectLimit.of_f (f := fun n m h ↦ poleRes (I := I) T n m h) (hij := h)

/-- Two maps `I^m → I^n`, `I^m' → I^n` which are multiplication by `f` have the same effect in the
direct limit. -/
lemma poleOf_map_eq {f : Γ(X, (I.support.compl : X.Opens))} {m m' n : ℕ}
    {σ : idealPow I m ⟶ idealPow I n} {σ' : idealPow I m' ⟶ idealPow I n} (hσ : IsMulBy f σ)
    (hσ' : IsMulBy f σ') (x : T.obj (op (idealPow I n))) :
    poleOf T m ((T.map σ.op).hom x) = poleOf T m' ((T.map σ'.op).hom x) := by
  have := isQuasicoherent_idealPow I n
  obtain ⟨k, hk, e⟩ := exists_idealPowMap_comp_eq
    (idealPowMap I (le_max_left m m') ≫ σ) (idealPowMap I (le_max_right m m') ≫ σ')
    ((hσ.idealPowMap_comp _).trans (hσ'.idealPowMap_comp _).symm)
  rw [← poleOf_map T ((le_max_left m m').trans hk), ← poleOf_map T ((le_max_right m m').trans hk),
    map_comp_apply, map_comp_apply, ← idealPowMap_comp I (le_max_left m m') hk,
    ← idealPowMap_comp I (le_max_right m m') hk, Category.assoc, Category.assoc, e]

/-- The action of `f` on the direct limit. -/
def poleEnd (f : Γ(X, (I.support.compl : X.Opens))) : Module.End ℂ (PoleLimit T I) :=
  Module.DirectLimit.lift ℂ ℕ (fun n ↦ T.obj (op (idealPow I n)))
    (fun n m h ↦ poleRes (I := I) T n m h)
    (fun n ↦ (poleOf T (exists_isMulBy f n 0).choose).comp
      (T.map (exists_isMulBy f n 0).choose_spec.choose_spec.choose.op).hom)
    fun n m h x ↦ by
      change poleOf T _ ((T.map _).hom ((T.map (idealPowMap I h).op).hom x)) =
        poleOf T _ ((T.map _).hom x)
      rw [map_comp_apply]
      exact poleOf_map_eq T
        ((exists_isMulBy f m 0).choose_spec.choose_spec.choose_spec.comp_idealPowMap h)
        (exists_isMulBy f n 0).choose_spec.choose_spec.choose_spec x

lemma poleEnd_poleOf {f : Γ(X, (I.support.compl : X.Opens))} {m n : ℕ}
    {σ : idealPow I m ⟶ idealPow I n} (hσ : IsMulBy f σ) (x : T.obj (op (idealPow I n))) :
    poleEnd T f (poleOf T n x) = poleOf T m ((T.map σ.op).hom x) :=
  (Module.DirectLimit.lift_of _ _ _).trans
    (poleOf_map_eq T (exists_isMulBy f n 0).choose_spec.choose_spec.choose_spec hσ x)

omit [IsNoetherian X] in
lemma rank_poleLimit_le (hT : ∀ n, Module.Finite ℂ (T.obj (op (idealPow I n)))) :
    Module.rank ℂ (PoleLimit T I) ≤ Cardinal.aleph0 := by
  choose s hs using fun n ↦ (hT n).fg_top
  have hspan : Submodule.span ℂ (⋃ n, poleOf T n '' (s n : Set (T.obj (op (idealPow I n))))) = ⊤ :=
      by
    refine eq_top_iff.mpr fun z _ ↦ ?_
    obtain ⟨n, x, rfl⟩ := Module.DirectLimit.exists_of z
    have hx : x ∈ Submodule.span ℂ (s n : Set (T.obj (op (idealPow I n)))) := by
      rw [hs]
      trivial
    have h := Submodule.mem_map_of_mem (f := poleOf T n) hx
    rw [Submodule.map_span] at h
    exact Submodule.span_mono (Set.subset_iUnion _ n) h
  have h := rank_span_le (R := ℂ) (⋃ n, poleOf T n '' (s n : Set (T.obj (op (idealPow I n)))))
  rw [hspan, rank_top] at h
  exact h.trans (Cardinal.mk_le_aleph0_iff.mpr (Set.countable_coe_iff.mpr
    (Set.countable_iUnion fun n ↦ ((s n).finite_toSet.image _).countable)))

/-- **Countably many eigenvalues.** Let every `T(I^n)` be finite-dimensional. For all `c` outside a
countable set, an element of `T(I^n)` on which `f` acts as `c`, after restriction to a smaller power
of `I`, becomes zero in `T(I^m)` for some `m`. -/
theorem exists_countable_forall_eigenvector
    (hT : ∀ n, Module.Finite ℂ (T.obj (op (idealPow I n))))
    (f : Γ(X, (I.support.compl : X.Opens))) :
    ∃ D : Set ℂ, D.Countable ∧ ∀ c ∉ D, ∀ (n : ℕ) (x : T.obj (op (idealPow I n))),
      (∃ (m : ℕ) (h : n ≤ m) (σ : idealPow I m ⟶ idealPow I n), IsMulBy f σ ∧
        (T.map σ.op).hom x = c • (T.map (idealPowMap I h).op).hom x) →
      ∃ (m : ℕ) (h : n ≤ m), (T.map (idealPowMap I h).op).hom x = 0 := by
  refine ⟨_, countable_setOf_hasEigenvalue (rank_poleLimit_le T hT) (poleEnd T f),
    fun c hc n x ⟨m, h, σ, hσ, e⟩ ↦ ?_⟩
  have h0 : poleOf T n x = 0 := by
    by_contra hne
    refine hc (Module.End.hasEigenvalue_of_hasEigenvector (x := poleOf T n x)
      ⟨Module.End.mem_eigenspace_iff.mpr ?_, hne⟩)
    rw [poleEnd_poleOf T hσ, e, map_smul, poleOf_map]
  obtain ⟨m, hm, h0⟩ := Module.DirectLimit.of.zero_exact h0
  exact ⟨m, hm, h0⟩

end Limit

end AlgebraicGeometry.CohomologyAux
