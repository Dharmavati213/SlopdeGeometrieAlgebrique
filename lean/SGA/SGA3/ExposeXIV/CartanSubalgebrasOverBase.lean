/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.LieAlgebra.RankEquiv
import SGA.SGA3.ExposeXIII.NilSubalgebrasBaseChange
import SGA.SGA3.ExposeXIV.QuasiRegularSections


/-!
# SGA 3, Exposé XIV, 2.4 and 2.5 over an affine base: Cartan subalgebras and regular sections

Let `L` be a Lie algebra over a ring `A`, finite as an `A`-module.

* 2.4: `IsCartanSubalgebra A D`: `D` is a direct summand of `L` (the image of an idempotent
  endomorphism, i.e. it has a complement, `exists_isIdempotentElem_range_eq_iff`; SGA: locally a
  direct summand) and every fibre `k(p) ⊗ D` is a Cartan subalgebra of
  `k(p) ⊗ L` in the sense of XIII (`IsCartanOverClosure`). Stable under base change
  (`IsCartanSubalgebra.baseChange`).
* 2.5: `IsRegularSection A a`: `a` is quasi-regular (`QuasiRegularSections`) and lies in a Cartan
  subalgebra. Stable under base change (`IsRegularSection.baseChange`).

On the way, over fields: SGA's Cartan subalgebras stay Cartan after any extension of the field
(`isCartanOverClosure_baseChange`, through an embedding of the algebraic closures) and are mapped
to Cartan subalgebras by isomorphisms of Lie algebras (`IsCartanOverClosure.map_lieEquiv`). The
Lie subalgebra `A ⊗ D` is `lieSubalgebraBaseChange`.

SGA also says that the notions are local for the fpqc topology. For the fibres this is
`forall_isCartanOverClosure_fibre_baseChange_iff`; for Cartan subalgebras of a projective `L`,
see `CartanSubalgebrasDescent`; for quasi-regular sections, `isQuasiRegular_baseChange_iff`.
-/

open TensorProduct

namespace SGA.SGA3.ExposeXIV

section Tower

variable {R A B M : Type*} [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra A B]
  [Algebra R B] [IsScalarTower R A B] [AddCommGroup M] [Module R M]

/-- `B ⊗_A (A ⊗_R p)` is `B ⊗_R p` under `B ⊗_A (A ⊗_R M) ≅ B ⊗_R M`. -/
lemma map_cancelBaseChange_baseChange (p : Submodule R M) :
    ((p.baseChange A).baseChange B).map
        (AlgebraTensorModule.cancelBaseChange R A B B M).toLinearMap = p.baseChange B := by
  rw [Submodule.baseChange_eq_span (p := p) (A := A), Submodule.baseChange_span, Submodule.map_span,
    Submodule.baseChange_eq_span (p := p) (A := B)]
  congr 1
  ext y
  simp only [Set.mem_image, Submodule.map_coe, SetLike.mem_coe, TensorProduct.mk_apply,
    LinearEquiv.coe_coe]
  constructor
  · rintro ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩
    exact ⟨x, hx, by simp⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, by simp⟩

end Tower

section LieBaseChange

variable {K L : Type*} [CommRing K] [LieRing L] [LieAlgebra K L] (A : Type*) [CommRing A]
  [Algebra K A]

/-- The base change `A ⊗ D` of a Lie subalgebra `D` of `L`, as a Lie subalgebra of `A ⊗ L` (the
image of `A ⊗ D`). -/
def lieSubalgebraBaseChange (D : LieSubalgebra K L) : LieSubalgebra A (A ⊗[K] L) :=
  { D.toSubmodule.baseChange A with
    lie_mem' := by
      intro x y hx hy
      change x ∈ D.toSubmodule.baseChange A at hx
      change y ∈ D.toSubmodule.baseChange A at hy
      change ⁅x, y⁆ ∈ D.toSubmodule.baseChange A
      rw [Submodule.baseChange_eq_span] at hx hy ⊢
      induction hx using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨d, hd, rfl⟩ := hx
        induction hy using Submodule.span_induction with
        | mem y hy =>
          obtain ⟨d', hd', rfl⟩ := hy
          refine Submodule.subset_span ⟨⁅d, d'⁆, D.lie_mem hd hd', ?_⟩
          simp [LieAlgebra.ExtendScalars.bracket_tmul]
        | zero => simp
        | add y z _ _ hy hz => rw [lie_add]; exact Submodule.add_mem _ hy hz
        | smul a y _ hy => rw [lie_smul]; exact Submodule.smul_mem _ a hy
      | zero => simp
      | add x z _ _ hx hz => rw [add_lie]; exact Submodule.add_mem _ hx hz
      | smul a x _ hx => rw [smul_lie]; exact Submodule.smul_mem _ a hx }

@[simp]
lemma toSubmodule_lieSubalgebraBaseChange (D : LieSubalgebra K L) :
    (lieSubalgebraBaseChange A D).toSubmodule = D.toSubmodule.baseChange A := rfl

end LieBaseChange

section NilMap

variable {R L L' : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] [LieRing L'] [LieAlgebra R L']

lemma ad_pow_lieEquiv (e : L ≃ₗ⁅R⁆ L') (a x : L) (n : ℕ) :
    ((LieAlgebra.ad R L' (e a)) ^ n) (e x) = e (((LieAlgebra.ad R L a) ^ n) x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, ih, pow_succ', Module.End.mul_apply,
      LieAlgebra.ad_apply, LieAlgebra.ad_apply, LieEquiv.map_lie]

/-- An isomorphism of Lie algebras maps `Nil(a)` onto `Nil(e a)`. -/
lemma map_nil_lieEquiv (e : L ≃ₗ⁅R⁆ L') (a : L) :
    (ExposeXIII.nil R a).toSubmodule.map (e.toLieHom : L →ₗ[R] L') =
      (ExposeXIII.nil R (e a)).toSubmodule := by
  ext y
  simp only [Submodule.mem_map, LieSubalgebra.mem_toSubmodule, ExposeXIII.mem_nil_iff]
  constructor
  · rintro ⟨x, ⟨n, hn⟩, rfl⟩
    refine ⟨n, ?_⟩
    change ((LieAlgebra.ad R L' (e a)) ^ n) (e x) = 0
    rw [ad_pow_lieEquiv, hn, map_zero]
  · rintro ⟨n, hn⟩
    refine ⟨e.symm y, ⟨n, e.injective ?_⟩, by simp⟩
    change e (((LieAlgebra.ad R L a) ^ n) (e.symm y)) = e 0
    rw [← ad_pow_lieEquiv, LieEquiv.apply_symm_apply, hn, map_zero]

end NilMap

section Transport

variable {R M M' : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M']
  (A : Type*) [CommRing A] [Algebra R A]

/-- `A ⊗ f(p) = (A ⊗ f)(A ⊗ p)`. -/
lemma baseChange_map_submodule (f : M →ₗ[R] M') (p : Submodule R M) :
    (p.map f).baseChange A = (p.baseChange A).map (f.baseChange A) := by
  rw [Submodule.baseChange_eq_span (p := p.map f) (A := A),
    Submodule.baseChange_eq_span (p := p) (A := A), Submodule.map_span]
  congr 1
  ext y
  simp only [Submodule.map_coe, Set.mem_image, SetLike.mem_coe, TensorProduct.mk_apply]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨_, ⟨x, hx, rfl⟩, by simp⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨_, ⟨x, hx, rfl⟩, by simp⟩

end Transport

section LieTransport

variable {R L L' : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] [LieRing L'] [LieAlgebra R L']
  (A : Type*) [CommRing A] [Algebra R A]

/-- The base change `A ⊗ L ≅ A ⊗ L'` of an isomorphism of Lie algebras. -/
noncomputable def lieEquivBaseChange (e : L ≃ₗ⁅R⁆ L') : A ⊗[R] L ≃ₗ⁅A⁆ A ⊗[R] L' :=
  { e.toLinearEquiv.baseChange R A L L' with
    map_lie' := by
      intro x y
      let f := e.toLinearEquiv.baseChange R A L L'
      change f ⁅x, y⁆ = ⁅f x, f y⁆
      induction x using TensorProduct.induction_on with
      | zero => simp
      | add x x' hx hx' => rw [add_lie, map_add, hx, hx', map_add, add_lie]
      | tmul a l =>
        induction y using TensorProduct.induction_on with
        | zero => simp
        | add y y' hy hy' => rw [lie_add, map_add, hy, hy', map_add, lie_add]
        | tmul b l' =>
          simp only [f, LieAlgebra.ExtendScalars.bracket_tmul, LinearEquiv.baseChange_tmul,
            LieEquiv.coe_toLinearEquiv, LieEquiv.map_lie] }

lemma lieEquivBaseChange_tmul (e : L ≃ₗ⁅R⁆ L') (a : A) (x : L) :
    lieEquivBaseChange A e (a ⊗ₜ x) = a ⊗ₜ e x := rfl

end LieTransport

section CartanTransport

variable {K L L' : Type*} [Field K] [LieRing L] [LieAlgebra K L] [Module.Finite K L] [LieRing L']
  [LieAlgebra K L'] [Module.Finite K L']

/-- An isomorphism of Lie algebras maps Cartan subalgebras (in SGA's sense) to Cartan
subalgebras. -/
theorem IsCartanOverClosure.map_lieEquiv (e : L ≃ₗ⁅K⁆ L') {D : LieSubalgebra K L}
    (h : ExposeXIII.IsCartanOverClosure K D) :
    ExposeXIII.IsCartanOverClosure K (D.map e.toLieHom) := by
  obtain ⟨a', ha', hD⟩ := h
  let eb := lieEquivBaseChange (AlgebraicClosure K) e
  refine ⟨eb a', (LieAlgebra.isRegular_lieEquiv_iff eb a').2 ha', ?_⟩
  rw [← map_nil_lieEquiv, ← hD]
  change (D.toSubmodule.map (e.toLieHom : L →ₗ[K] L')).baseChange _ = _
  rw [baseChange_map_submodule]
  rfl

end CartanTransport

section FieldExtension

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L] [Module.Finite K L]
  (K' : Type*) [Field K'] [Algebra K K']

/-- A Cartan subalgebra (in SGA's sense, over an algebraic closure) stays one after any extension
`K'` of the base field. -/
theorem isCartanOverClosure_baseChange {D : LieSubalgebra K L}
    (h : ExposeXIII.IsCartanOverClosure K D) :
    ExposeXIII.IsCartanOverClosure K' (lieSubalgebraBaseChange K' D) := by
  obtain ⟨a', ha', hD⟩ := h
  let Kb := AlgebraicClosure K
  let Kb' := AlgebraicClosure K'
  let ι : Kb →ₐ[K] Kb' := IsAlgClosed.lift
  let : Algebra Kb Kb' := ι.toRingHom.toAlgebra
  have : IsScalarTower K Kb Kb' := IsScalarTower.of_algebraMap_eq fun x ↦ (ι.commutes x).symm
  have hC : ExposeXIII.IsCartan (lieSubalgebraBaseChange Kb D) :=
    ⟨a', ha', LieSubalgebra.toSubmodule_injective hD⟩
  obtain ⟨a'', ha'', hD''⟩ := hC.baseChange Kb'
  let e₁ := cancelBaseChangeLieEquiv K Kb Kb' L
  let e₂ := cancelBaseChangeLieEquiv K K' Kb' L
  refine ⟨e₂.symm (e₁ a''), (LieAlgebra.isRegular_lieEquiv_iff e₂.symm _).2
    ((LieAlgebra.isRegular_lieEquiv_iff e₁ _).2 ha''), ?_⟩
  have hinj : Function.Injective e₂.toLieHom.toLinearMap :=
    fun x y hxy ↦ e₂.injective hxy
  apply Submodule.map_injective_of_injective hinj
  rw [map_nil_lieEquiv, LieEquiv.apply_symm_apply, ← map_nil_lieEquiv, ← hD'',
    toSubmodule_lieSubalgebraBaseChange, toSubmodule_lieSubalgebraBaseChange]
  exact (map_cancelBaseChange_baseChange (A := K') (B := Kb') D.toSubmodule).trans
    (map_cancelBaseChange_baseChange (A := Kb) (B := Kb') D.toSubmodule).symm

/-- Conversely, a subalgebra which becomes a Cartan subalgebra after an extension `K'` of the field
is one: being a Cartan subalgebra does not depend on the base field. -/
theorem isCartanOverClosure_baseChange_iff {D : LieSubalgebra K L} :
    ExposeXIII.IsCartanOverClosure K' (lieSubalgebraBaseChange K' D) ↔
      ExposeXIII.IsCartanOverClosure K D := by
  refine ⟨fun h ↦ ?_, isCartanOverClosure_baseChange K'⟩
  obtain ⟨a'', ha'', hD''⟩ := h
  let Kb := AlgebraicClosure K
  let Kb' := AlgebraicClosure K'
  let ι : Kb →ₐ[K] Kb' := IsAlgClosed.lift
  let : Algebra Kb Kb' := ι.toRingHom.toAlgebra
  have : IsScalarTower K Kb Kb' := IsScalarTower.of_algebraMap_eq fun x ↦ (ι.commutes x).symm
  let e₁ := cancelBaseChangeLieEquiv K Kb Kb' L
  let e₂ := cancelBaseChangeLieEquiv K K' Kb' L
  have hinj : Function.Injective e₁.toLieHom.toLinearMap := fun x y hxy ↦ e₁.injective hxy
  obtain ⟨a, ha, hDa⟩ := ExposeXIII.isCartan_of_baseChange Kb' (lieSubalgebraBaseChange Kb D)
    (a' := e₁.symm (e₂ a''))
    ((LieAlgebra.isRegular_lieEquiv_iff e₁.symm _).2
      ((LieAlgebra.isRegular_lieEquiv_iff e₂ _).2 ha''))
    (by
      apply Submodule.map_injective_of_injective hinj
      rw [map_nil_lieEquiv, LieEquiv.apply_symm_apply, ← map_nil_lieEquiv, ← hD'',
        toSubmodule_lieSubalgebraBaseChange, toSubmodule_lieSubalgebraBaseChange]
      exact (map_cancelBaseChange_baseChange (A := Kb) (B := Kb') D.toSubmodule).trans
        (map_cancelBaseChange_baseChange (A := K') (B := Kb') D.toSubmodule).symm)
  exact ⟨a, ha, by rw [← toSubmodule_lieSubalgebraBaseChange, hDa]⟩

/-- **XIII**, the definition after 4.5: `D` is a Cartan subalgebra if it becomes one after "one
(and consequently every)" extension `K'` of `K` with `K'` infinite. The definition used here,
`IsCartanOverClosure`, takes an algebraic closure; any infinite extension gives the same notion. -/
theorem isCartanOverClosure_iff_isCartan_baseChange [Infinite K'] {D : LieSubalgebra K L} :
    ExposeXIII.IsCartanOverClosure K D ↔ ExposeXIII.IsCartan (lieSubalgebraBaseChange K' D) :=
  (isCartanOverClosure_baseChange_iff K').symm.trans (ExposeXIII.isCartanOverClosure_iff _)

end FieldExtension

section Base

universe u

/-- `A ⊗ range f = range (A ⊗ f)`. -/
lemma range_baseChange_eq {R M M' : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup M'] [Module R M'] (A : Type*) [CommRing A] [Algebra R A] (f : M →ₗ[R] M') :
    (LinearMap.range f).baseChange A = LinearMap.range (f.baseChange A) := by
  rw [LinearMap.range_eq_map, baseChange_map_submodule, Submodule.baseChange_top,
    ← LinearMap.range_eq_map]

variable {A : Type u} [CommRing A] {L : Type u} [LieRing L] [LieAlgebra A L] [Module.Finite A L]

omit [Module.Finite A L] in
/-- "Direct summand" as in `IsCartanSubalgebra` (the image of an idempotent endomorphism) is the
usual notion: the submodule has a complement. -/
lemma exists_isIdempotentElem_range_eq_iff (D : Submodule A L) :
    (∃ π : Module.End A L, IsIdempotentElem π ∧ LinearMap.range π = D) ↔
      ∃ C : Submodule A L, IsCompl D C :=
  ⟨fun ⟨π, hπ, hD⟩ ↦ ⟨LinearMap.ker π, hD ▸ LinearMap.IsIdempotentElem.isCompl hπ⟩,
    fun ⟨C, hC⟩ ↦ ⟨D.projection C hC, Submodule.isIdempotentElem_projection hC,
      Submodule.range_projection hC⟩⟩

variable (A) in
/-- **XIV 2.4** over `Spec A`: a Lie subalgebra `D` of `L` is a Cartan subalgebra if it is a direct
summand of the module `L` (the image of an idempotent endomorphism) and, for every point `p`, its
fibre `k(p) ⊗ D` (in `k(p) ⊗ L`) is a Cartan subalgebra of `k(p) ⊗ L` in the sense of XIII. -/
def IsCartanSubalgebra (D : LieSubalgebra A L) : Prop :=
  (∃ π : Module.End A L, IsIdempotentElem π ∧ LinearMap.range π = D.toSubmodule) ∧
    ∀ p : PrimeSpectrum A, ExposeXIII.IsCartanOverClosure p.asIdeal.ResidueField
      (lieSubalgebraBaseChange p.asIdeal.ResidueField D)

/-- The fibre of `A' ⊗ D` at a point `q` of `Spec A'` is a Cartan subalgebra if and only if the
fibre of `D` at the image of `q` is one. -/
theorem isCartanOverClosure_fibre_baseChange_iff (A' : Type u) [CommRing A'] [Algebra A A']
    (q : PrimeSpectrum A') (D : LieSubalgebra A L) :
    ExposeXIII.IsCartanOverClosure q.asIdeal.ResidueField
        (lieSubalgebraBaseChange q.asIdeal.ResidueField (lieSubalgebraBaseChange A' D)) ↔
      ExposeXIII.IsCartanOverClosure (q.asIdeal.comap (algebraMap A A')).ResidueField
        (lieSubalgebraBaseChange (q.asIdeal.comap (algebraMap A A')).ResidueField D) := by
  let p : Ideal A := q.asIdeal.comap (algebraMap A A')
  let Kp := p.ResidueField
  let Kq := q.asIdeal.ResidueField
  let : Algebra Kp Kq := (Ideal.ResidueField.map p q.asIdeal (algebraMap A A') rfl).toAlgebra
  have : IsScalarTower A Kp Kq := IsScalarTower.of_algebraMap_eq fun x ↦ by
    change _ = Ideal.ResidueField.map p q.asIdeal (algebraMap A A') rfl _
    rw [Ideal.ResidueField.map_algebraMap, IsScalarTower.algebraMap_apply A A' Kq]
  let e := (cancelBaseChangeLieEquiv A Kp Kq L).trans (cancelBaseChangeLieEquiv A A' Kq L).symm
  let X := lieSubalgebraBaseChange Kq (lieSubalgebraBaseChange Kp D)
  let Y := lieSubalgebraBaseChange Kq (lieSubalgebraBaseChange A' D)
  have heq : X.map e.toLieHom = Y := by
    apply LieSubalgebra.toSubmodule_injective
    apply Submodule.map_injective_of_injective
      (AlgebraTensorModule.cancelBaseChange A A' Kq Kq L).injective
    change Submodule.map _ (Submodule.map _ (Submodule.baseChange Kq (Submodule.baseChange Kp
      D.toSubmodule))) = Submodule.map _ (Submodule.baseChange Kq (Submodule.baseChange A'
      D.toSubmodule))
    have hcomp : (AlgebraTensorModule.cancelBaseChange A A' Kq Kq L).toLinearMap ∘ₗ
        e.toLieHom.toLinearMap = (AlgebraTensorModule.cancelBaseChange A Kp Kq Kq L).toLinearMap :=
      LinearMap.ext fun x ↦ (AlgebraTensorModule.cancelBaseChange A A' Kq Kq L).apply_symm_apply _
    rw [← Submodule.map_comp, hcomp, map_cancelBaseChange_baseChange (A := Kp),
      map_cancelBaseChange_baseChange (A := A')]
  have hback : Y.map e.symm.toLieHom = X := by
    rw [← heq]
    apply LieSubalgebra.toSubmodule_injective
    change Submodule.map _ (Submodule.map _ _) = _
    rw [← Submodule.map_comp]
    have hid : e.symm.toLieHom.toLinearMap ∘ₗ e.toLieHom.toLinearMap = LinearMap.id :=
      LinearMap.ext fun x ↦ e.symm_apply_apply x
    rw [hid, Submodule.map_id]
  change ExposeXIII.IsCartanOverClosure Kq Y ↔ ExposeXIII.IsCartanOverClosure Kp _
  rw [← isCartanOverClosure_baseChange_iff (K := Kp) Kq (D := lieSubalgebraBaseChange Kp D)]
  constructor
  · intro h
    have h' := IsCartanOverClosure.map_lieEquiv e.symm h
    rw [hback] at h'
    exact h'
  · intro h
    have h' := IsCartanOverClosure.map_lieEquiv e h
    rw [heq] at h'
    exact h'

/-- **XIV 2.4**: Cartan subalgebras are stable under base change: if `D` is a Cartan subalgebra of
`L`, then `A' ⊗ D` is one of `A' ⊗ L`, for every `A`-algebra `A'`. -/
theorem IsCartanSubalgebra.baseChange (A' : Type u) [CommRing A'] [Algebra A A']
    {D : LieSubalgebra A L} (h : IsCartanSubalgebra A D) :
    IsCartanSubalgebra A' (lieSubalgebraBaseChange A' D) := by
  obtain ⟨⟨π, hπ, hrange⟩, hfib⟩ := h
  refine ⟨⟨π.baseChange A', ?_, ?_⟩, fun q ↦ ?_⟩
  · change π.baseChange A' * π.baseChange A' = π.baseChange A'
    rw [Module.End.mul_eq_comp, ← LinearMap.baseChange_comp, ← Module.End.mul_eq_comp, hπ.eq]
  · rw [toSubmodule_lieSubalgebraBaseChange, ← hrange, range_baseChange_eq]
  · exact (isCartanOverClosure_fibre_baseChange_iff A' q D).2
      (hfib ⟨q.asIdeal.comap (algebraMap A A'), Ideal.IsPrime.comap _⟩)

/-- **XIV 2.4**, the fibre condition is local for the fpqc topology: if `Spec A' → Spec A` is
surjective (for instance if `A'` is faithfully flat), the fibres of `D` are Cartan subalgebras iff
those of `A' ⊗ D` are. -/
theorem forall_isCartanOverClosure_fibre_baseChange_iff (A' : Type u) [CommRing A']
    [Algebra A A'] (hs : ∀ p : PrimeSpectrum A, ∃ q : PrimeSpectrum A',
      q.asIdeal.comap (algebraMap A A') = p.asIdeal) (D : LieSubalgebra A L) :
    (∀ q : PrimeSpectrum A', ExposeXIII.IsCartanOverClosure q.asIdeal.ResidueField
        (lieSubalgebraBaseChange q.asIdeal.ResidueField (lieSubalgebraBaseChange A' D))) ↔
      ∀ p : PrimeSpectrum A, ExposeXIII.IsCartanOverClosure p.asIdeal.ResidueField
        (lieSubalgebraBaseChange p.asIdeal.ResidueField D) := by
  refine ⟨fun h p ↦ ?_, fun h q ↦ (isCartanOverClosure_fibre_baseChange_iff A' q D).2
    (h ⟨q.asIdeal.comap (algebraMap A A'), Ideal.IsPrime.comap _⟩)⟩
  obtain ⟨q, hq⟩ := hs p
  obtain ⟨P, hP⟩ := p
  subst hq
  exact (isCartanOverClosure_fibre_baseChange_iff A' q D).1 (h q)

variable (A) in
/-- **XIV 2.5**: a regular section of `L` over `Spec A` is a quasi-regular section which lies in a
Cartan subalgebra. -/
def IsRegularSection (a : L) : Prop :=
  IsQuasiRegular A a ∧ ∃ D : LieSubalgebra A L, IsCartanSubalgebra A D ∧ a ∈ D

/-- **XIV 2.5**: regular sections are stable under base change. -/
theorem IsRegularSection.baseChange (A' : Type u) [CommRing A'] [Algebra A A'] {a : L}
    (h : IsRegularSection A a) : IsRegularSection A' ((1 : A') ⊗ₜ[A] a) := by
  obtain ⟨hq, D, hD, haD⟩ := h
  exact ⟨hq.baseChange A', lieSubalgebraBaseChange A' D, hD.baseChange A',
    Submodule.tmul_mem_baseChange_of_mem (1 : A') haD⟩

end Base

end SGA.SGA3.ExposeXIV
