/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeXIV.CartanSubalgebrasDescent
import SGA.Foundations.CommAlg.FibrewiseCriteria


/-!
# SGA 3, Exposé XIV, 2.6 over an affine base: the Cartan subalgebra through a regular section

Let `L` be a Lie algebra over a ring `A`, finite and projective as an `A`-module (SGA: locally free
of finite type), `a` a quasi-regular section and `D` a Cartan subalgebra containing `a`.

* `eq_nil_of_isCartanSubalgebra`: **2.6**, `D = Nil(a, L)`;
* `eq_of_isCartanSubalgebra_of_mem`: so there is at most one Cartan subalgebra containing `a`.

The proof is SGA's, with the quotient `L / D` replaced by an idempotent `π` with image `D`:
`ad(a)` is nilpotent on `D`, because it is so on every fibre (`D(p) = Nil(a(p))` by XIII 4.6) and
an endomorphism of a finite projective module nilpotent on every fibre is nilpotent; and `ad(a)` is
bijective on `L / D` (`idempotentQuotMap`), because it is so on every fibre (XIII 4.6 b)) and an
endomorphism of a finite module surjective on every fibre is bijective (`FibrewiseCriteria`).

* `lieSubalgebra_map_eq_self_iff`: **2.7**, an automorphism `u` maps `D` onto itself iff
  `u(a) ∈ D` (`IsQuasiRegular.map`, `IsCartanSubalgebra.map`: automorphisms preserve both notions).

* `isRegularSection_iff`: **2.6**, the criterion: `a` lies in a Cartan subalgebra iff `Nil(a, L)` is
  a direct summand and `ad(a)` induces an automorphism of `L / Nil(a, L)`.
-/

universe u

open TensorProduct

namespace SGA.SGA3.ExposeXIV

variable {A : Type u} [CommRing A] {L : Type u} [LieRing L] [LieAlgebra A L]
  [Module.Finite A L]

/-- Over a field, the nilspace of an element is killed by the `n`-th power of `ad`, `n` the
dimension. -/
lemma ad_pow_finrank_eq_zero_of_mem_nil {K V : Type*} [Field K] [LieRing V] [LieAlgebra K V]
    [FiniteDimensional K V] {b x : V} (hx : x ∈ ExposeXIII.nil K b) :
    ((LieAlgebra.ad K V b) ^ Module.finrank K V) x = 0 := by
  obtain ⟨n, hn⟩ := (ExposeXIII.mem_nil_iff K b x).1 hx
  exact Module.End.ker_pow_le_ker_pow_finrank (LieAlgebra.ad K V b) n hn

section Idempotent

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {π f : Module.End R M}

lemma iterate_mem_range_idempotent (hf : ∀ y, f (π y) ∈ LinearMap.range π) (j : ℕ) (y : M) :
    (f ^ j) (π y) ∈ LinearMap.range π := by
  induction j with
  | zero => exact ⟨y, rfl⟩
  | succ j ih =>
    obtain ⟨z, hz⟩ := ih
    rw [pow_succ', Module.End.mul_apply, ← hz]
    exact hf z

/-- `(f π)^(k+1) = f^(k+1) π` if `π` is idempotent and `f` preserves the range of `π`. -/
lemma pow_comp_idempotent (hπ : IsIdempotentElem π) (hf : ∀ y, f (π y) ∈ LinearMap.range π)
    (k : ℕ) (y : M) : ((f ∘ₗ π) ^ (k + 1)) y = (f ^ (k + 1)) (π y) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply, ih]
    change f (π ((f ^ (k + 1)) (π y))) = (f ^ (k + 2)) (π y)
    rw [(LinearMap.IsIdempotentElem.mem_range_iff hπ).1 (iterate_mem_range_idempotent hf _ y),
      pow_succ' f (k + 1), Module.End.mul_apply]

/-- The map `(1 - π) f (1 - π) + π`, which is `f` on `M / range π` and the identity on `range π`. -/
def idempotentQuotMap (π f : Module.End R M) : Module.End R M :=
  (LinearMap.id - π) ∘ₗ f ∘ₗ (LinearMap.id - π) + π

/-- If `idempotentQuotMap π f` is injective, an element killed by a power of `f` is in the range
of `π`. -/
lemma mem_range_of_pow_eq_zero (hπ : IsIdempotentElem π) (hf : ∀ y, f (π y) ∈ LinearMap.range π)
    (hg : Function.Injective (idempotentQuotMap π f)) {n : ℕ} {x : M} (hx : (f ^ n) x = 0) :
    x ∈ LinearMap.range π := by
  have hππ (y : M) : π (π y) = π y := congr($(hπ.eq) y)
  have hfix (y : M) : π (f (π y)) = f (π y) :=
    (LinearMap.IsIdempotentElem.mem_range_iff hπ).1 (hf y)
  -- `(1 - π) f = (1 - π) f (1 - π)`
  have hq (y : M) : f y - π (f y) = f (y - π y) - π (f (y - π y)) := by
    rw [map_sub, map_sub, hfix]
    abel
  -- `idempotentQuotMap` on `y - π y` is `f y - π (f y)` (up to `π`)
  have hg' (y : M) : idempotentQuotMap π f (y - π y) = f y - π (f y) := by
    change (f (y - π y - π (y - π y)) - π (f (y - π y - π (y - π y)))) + π (y - π y) = _
    rw [map_sub π y, hππ, sub_self, sub_zero, add_zero, ← hq]
  have hiter (k : ℕ) (y : M) :
      (idempotentQuotMap π f ^ k) (y - π y) = (f ^ k) y - π ((f ^ k) y) := by
    induction k generalizing y with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ, Module.End.mul_apply, hg', ih, pow_succ, Module.End.mul_apply]
  have h0 : (idempotentQuotMap π f ^ n) (x - π x) = 0 := by rw [hiter, hx, map_zero, sub_zero]
  have hinj : Function.Injective (idempotentQuotMap π f ^ n) := by
    rw [Module.End.coe_pow]
    exact hg.iterate n
  have : x - π x = 0 := hinj (h0.trans (map_zero _).symm)
  exact (LinearMap.IsIdempotentElem.mem_range_iff hπ).2 (sub_eq_zero.mp this).symm

/-- On a finite-dimensional space, `idempotentQuotMap π f` is bijective if `f` is injective on
`V / range π`. -/
lemma surjective_idempotentQuotMap {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {π f : Module.End K V} (hπ : IsIdempotentElem π)
    (hinj : ∀ x, f x ∈ LinearMap.range π → x ∈ LinearMap.range π) :
    Function.Surjective (idempotentQuotMap π f) := by
  have hππ (y : V) : π (π y) = π y := congr($(hπ.eq) y)
  refine (LinearMap.injective_iff_surjective).1 fun z w hzw ↦ ?_
  rw [← sub_eq_zero, ← map_sub] at hzw
  rw [← sub_eq_zero]
  set x := z - w
  have h1 : π x = 0 := by
    have := congrArg π hzw
    change π ((f (x - π x) - π (f (x - π x))) + π x) = π 0 at this
    rwa [map_add, map_sub, hππ, sub_self, zero_add, hππ, map_zero] at this
  have h2 : f x ∈ LinearMap.range π := by
    have := hzw
    change (f (x - π x) - π (f (x - π x))) + π x = 0 at this
    rw [h1, sub_zero, add_zero, sub_eq_zero] at this
    exact (LinearMap.IsIdempotentElem.mem_range_iff hπ).2 this.symm
  have h3 := (LinearMap.IsIdempotentElem.mem_range_iff hπ).1 (hinj x h2)
  rw [h1] at h3
  exact h3.symm

end Idempotent

omit [Module.Finite A L] in
/-- The base change of an idempotent is idempotent. -/
lemma isIdempotentElem_baseChange {π : Module.End A L} (hπ : IsIdempotentElem π)
    (K : Type u) [CommRing K] [Algebra A K] : IsIdempotentElem (π.baseChange K) := by
  change π.baseChange K * π.baseChange K = π.baseChange K
  rw [Module.End.mul_eq_comp, ← LinearMap.baseChange_comp, ← Module.End.mul_eq_comp, hπ.eq]

omit [Module.Finite A L] in
/-- If `f` preserves the range of an idempotent `π`, so does its base change. -/
lemma baseChange_mem_range {π f : Module.End A L} (hπ : IsIdempotentElem π)
    (hf : ∀ y, f (π y) ∈ LinearMap.range π) (K : Type u) [CommRing K] [Algebra A K]
    (y : K ⊗[A] L) : f.baseChange K (π.baseChange K y) ∈ LinearMap.range (π.baseChange K) := by
  have hmap : π ∘ₗ f ∘ₗ π = f ∘ₗ π := LinearMap.ext fun z ↦
    (LinearMap.IsIdempotentElem.mem_range_iff hπ).1 (hf z)
  have hK := congrArg (LinearMap.baseChange K) hmap
  simp only [LinearMap.baseChange_comp] at hK
  refine ⟨f.baseChange K (π.baseChange K y), ?_⟩
  exact congr($hK y)

/-- A locally nilpotent endomorphism is nilpotent on a finitely generated submodule. -/
lemma exists_pow_eq_zero_of_fg {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {f : Module.End R M} {N : Submodule R M} (hN : N.FG) (h : ∀ x ∈ N, ∃ n, (f ^ n) x = 0) :
    ∃ m, ∀ x ∈ N, (f ^ m) x = 0 := by
  classical
  obtain ⟨S, rfl⟩ := hN
  have hmono (x : M) (n k : ℕ) (hx : (f ^ n) x = 0) (hk : n ≤ k) : (f ^ k) x = 0 := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [add_comm, pow_add, Module.End.mul_apply, hx, map_zero]
  obtain ⟨m, hm⟩ : ∃ m, ∀ s ∈ S, (f ^ m) s = 0 := by
    induction S using Finset.induction_on with
    | empty => exact ⟨0, by simp⟩
    | insert s S hs ih =>
      obtain ⟨m, hm⟩ := ih fun x hx ↦ h x (Submodule.span_mono (by simp) hx)
      obtain ⟨n, hn⟩ := h s (Submodule.subset_span (by simp))
      refine ⟨max m n, fun t ht ↦ ?_⟩
      rcases Finset.mem_insert.1 ht with rfl | ht
      · exact hmono _ _ _ hn (le_max_right _ _)
      · exact hmono _ _ _ (hm t ht) (le_max_left _ _)
  refine ⟨m, fun x hx ↦ ?_⟩
  induction hx using Submodule.span_induction with
  | mem x hx => exact hm x hx
  | zero => exact map_zero _
  | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
  | smul r x _ hx => rw [map_smul, hx, smul_zero]

variable [Module.Projective A L]

/-- **XIV 2.6**: let `a` be a quasi-regular section of `L` (finite projective) and `D` a Cartan
subalgebra containing `a`. Then `D = Nil(a, L)`. In particular there is at most one Cartan
subalgebra containing `a`. -/
theorem eq_nil_of_isCartanSubalgebra {a : L} (ha : IsQuasiRegular A a) {D : LieSubalgebra A L}
    (hD : IsCartanSubalgebra A D) (haD : a ∈ D) : D = ExposeXIII.nil A a := by
  obtain ⟨⟨π, hπ, hrange⟩, hfib⟩ := hD
  let ad := LieAlgebra.ad A L a
  have hππ (y : L) : π (π y) = π y := congr($(hπ.eq) y)
  have hmemD (y : L) : y ∈ D ↔ π y = y := by
    rw [← LieSubalgebra.mem_toSubmodule, ← hrange, LinearMap.IsIdempotentElem.mem_range_iff hπ]
  have hπD (y : L) : π y ∈ D := (hmemD _).2 (hππ y)
  have hadD (y : L) (hy : y ∈ D) : ad y ∈ D := D.lie_mem haD hy
  have hadpowD (j : ℕ) (y : L) (hy : y ∈ D) : (ad ^ j) y ∈ D := by
    induction j with
    | zero => exact hy
    | succ j ih => rw [pow_succ', Module.End.mul_apply]; exact hadD _ ih
  -- the fibres
  have hfibK (p : PrimeSpectrum A) :
      lieSubalgebraBaseChange p.asIdeal.ResidueField D =
        ExposeXIII.nil p.asIdeal.ResidueField ((1 : p.asIdeal.ResidueField) ⊗ₜ[A] a) := by
    have hreg := ha p
    obtain ⟨D', -, huniq⟩ := ExposeXIII.existsUnique_isCartanOverClosure hreg
    exact (huniq _ ⟨hfib p, Submodule.tmul_mem_baseChange_of_mem _ haD⟩).trans
      (huniq _ ⟨ExposeXIII.isCartanOverClosure_nil hreg,
        (ExposeXIII.mem_nil_iff _ _ _).2 ⟨1, by simp⟩⟩).symm
  have hf (y : L) : ad (π y) ∈ LinearMap.range π := by rw [hrange]; exact hadD _ (hπD y)
  -- the fibres of `π` and `ad`
  have hK (p : PrimeSpectrum A) :
      IsIdempotentElem (π.baseChange p.asIdeal.ResidueField) ∧
      LinearMap.range (π.baseChange p.asIdeal.ResidueField) =
        (lieSubalgebraBaseChange p.asIdeal.ResidueField D).toSubmodule ∧
      (ad.baseChange p.asIdeal.ResidueField = LieAlgebra.ad p.asIdeal.ResidueField
        (p.asIdeal.ResidueField ⊗[A] L) ((1 : p.asIdeal.ResidueField) ⊗ₜ[A] a)) := by
    refine ⟨?_, ?_, ?_⟩
    · change π.baseChange _ * π.baseChange _ = π.baseChange _
      rw [Module.End.mul_eq_comp, ← LinearMap.baseChange_comp, ← Module.End.mul_eq_comp, hπ.eq]
    · rw [← range_baseChange_eq, hrange]
      rfl
    · exact (LieModule.toEnd_baseChange (R := A) (A := p.asIdeal.ResidueField) (L := L) (M := L)
        a).symm
  apply LieSubalgebra.ext
  intro x
  constructor
  · -- `ad(a)` is nilpotent on `D`
    intro hx
    have hnil : IsNilpotent (ad ∘ₗ π) := by
      refine SGA.Foundations.isNilpotent_of_forall_residueField _ fun p ↦ ?_
      obtain ⟨hπK, hrK, hadK⟩ := hK p
      set K := p.asIdeal.ResidueField
      have hrK' : LinearMap.range (π.baseChange K) =
          (ExposeXIII.nil K ((1 : K) ⊗ₜ[A] a)).toSubmodule := by
        rw [hrK, hfibK p]
      have hfK (y : K ⊗[A] L) : ad.baseChange K (π.baseChange K y) ∈
          LinearMap.range (π.baseChange K) := by
        have hy : π.baseChange K y ∈ ExposeXIII.nil K ((1 : K) ⊗ₜ[A] a) := by
          rw [← LieSubalgebra.mem_toSubmodule, ← hrK']
          exact ⟨y, rfl⟩
        rw [hrK', hadK]
        exact (ExposeXIII.nil K _).lie_mem ((ExposeXIII.mem_nil_iff _ _ _).2 ⟨1, by simp⟩) hy
      refine ⟨Module.finrank K (K ⊗[A] L) + 1, LinearMap.ext fun y ↦ ?_⟩
      rw [LinearMap.baseChange_comp, pow_comp_idempotent hπK hfK, pow_succ, Module.End.mul_apply,
        LinearMap.zero_apply]
      have := hfK y
      rw [hrK'] at this
      rw [hadK] at this ⊢
      exact ad_pow_finrank_eq_zero_of_mem_nil this
    obtain ⟨m, hm⟩ := hnil
    refine (ExposeXIII.mem_nil_iff A a x).2 ⟨m + 1, ?_⟩
    have h1 := pow_comp_idempotent hπ hf m x
    rw [(hmemD x).1 hx] at h1
    rw [← h1, pow_succ, hm, zero_mul, LinearMap.zero_apply]
  · -- `ad(a)` is bijective on `L / D`
    intro hx
    obtain ⟨n, hn⟩ := (ExposeXIII.mem_nil_iff A a x).1 hx
    have hg : Function.Bijective (idempotentQuotMap π ad) := by
      refine SGA.Foundations.bijective_of_forall_surjective_residueField _ fun p ↦ ?_
      obtain ⟨hπK, hrK, hadK⟩ := hK p
      set K := p.asIdeal.ResidueField
      have hbc : (idempotentQuotMap π ad).baseChange K =
          idempotentQuotMap (π.baseChange K) (ad.baseChange K) := by
        simp only [idempotentQuotMap, LinearMap.baseChange_add, LinearMap.baseChange_comp,
          LinearMap.baseChange_sub, LinearMap.baseChange_id]
      change Function.Surjective ((idempotentQuotMap π ad).baseChange K)
      rw [hbc]
      refine surjective_idempotentQuotMap hπK fun y hy ↦ ?_
      have hadInj := (ExposeXIII.IsCartanOverClosure.isRegular_iff (hfib p)
        (Submodule.tmul_mem_baseChange_of_mem (1 : K) haD)).1 (ha p)
      rw [hrK] at hy ⊢
      rw [hadK] at hy
      exact hadInj y hy
    have := mem_range_of_pow_eq_zero hπ hf hg.1 hn
    rw [hrange] at this
    exact this

/-- **XIV 2.6**: there is at most one Cartan subalgebra containing a given quasi-regular section. -/
theorem eq_of_isCartanSubalgebra_of_mem {a : L} (ha : IsQuasiRegular A a) {D D' : LieSubalgebra A L}
    (hD : IsCartanSubalgebra A D) (hD' : IsCartanSubalgebra A D') (haD : a ∈ D) (haD' : a ∈ D') :
    D = D' :=
  (eq_nil_of_isCartanSubalgebra ha hD haD).trans (eq_nil_of_isCartanSubalgebra ha hD' haD').symm

omit [Module.Projective A L] in
/-- A Lie automorphism maps quasi-regular sections to quasi-regular sections. -/
theorem IsQuasiRegular.map (u : L ≃ₗ⁅A⁆ L) {a : L} (ha : IsQuasiRegular A a) :
    IsQuasiRegular A (u a) := fun p ↦ by
  have := (LieAlgebra.isRegular_lieEquiv_iff (lieEquivBaseChange p.asIdeal.ResidueField u)
    ((1 : p.asIdeal.ResidueField) ⊗ₜ[A] a)).2 (ha p)
  exact this

omit [Module.Projective A L] in
/-- A Lie automorphism maps Cartan subalgebras to Cartan subalgebras. -/
theorem IsCartanSubalgebra.map (u : L ≃ₗ⁅A⁆ L) {D : LieSubalgebra A L}
    (hD : IsCartanSubalgebra A D) : IsCartanSubalgebra A (D.map u.toLieHom) := by
  obtain ⟨⟨π, hπ, hrange⟩, hfib⟩ := hD
  let e : L ≃ₗ[A] L := u.toLinearEquiv
  refine ⟨⟨e.toLinearMap ∘ₗ π ∘ₗ e.symm.toLinearMap, ?_, ?_⟩, fun p ↦ ?_⟩
  · change (e.toLinearMap ∘ₗ π ∘ₗ e.symm.toLinearMap) * (e.toLinearMap ∘ₗ π ∘ₗ e.symm.toLinearMap) =
      e.toLinearMap ∘ₗ π ∘ₗ e.symm.toLinearMap
    refine LinearMap.ext fun x ↦ ?_
    change e (π (e.symm (e (π (e.symm x))))) = e (π (e.symm x))
    rw [LinearEquiv.symm_apply_apply]
    exact congrArg e congr($(hπ.eq) (e.symm x))
  · rw [LinearMap.range_comp, LinearMap.range_comp, LinearEquiv.range, Submodule.map_top, hrange]
    rfl
  · have h := IsCartanOverClosure.map_lieEquiv (lieEquivBaseChange p.asIdeal.ResidueField u)
      (hfib p)
    convert h using 1
    apply LieSubalgebra.toSubmodule_injective
    change ((D.toSubmodule.map (u.toLieHom : L →ₗ[A] L)).baseChange _) =
      (D.toSubmodule.baseChange _).map _
    rw [baseChange_map_submodule]
    rfl

/-- **XIV 2.7**: let `D` be a Cartan subalgebra, `a ∈ D` a quasi-regular section and `u` an
automorphism of `L`. Then `u` maps `D` onto itself if and only if `u(a) ∈ D`. -/
theorem lieSubalgebra_map_eq_self_iff {a : L} (ha : IsQuasiRegular A a) {D : LieSubalgebra A L}
    (hD : IsCartanSubalgebra A D) (haD : a ∈ D) (u : L ≃ₗ⁅A⁆ L) :
    D.map u.toLieHom = D ↔ u a ∈ D := by
  constructor
  · intro h
    rw [← h]
    exact ⟨a, haD, rfl⟩
  · intro h
    exact eq_of_isCartanSubalgebra_of_mem (ha.map u) (hD.map u) hD ⟨a, haD, rfl⟩ h

/-- **XIV 2.6**, the criterion: a quasi-regular section `a` is regular (lies in a Cartan
subalgebra) iff `Nil(a, L)` is a direct summand of `L` (the image of an idempotent `π`) and `ad(a)`
induces an automorphism of `L / Nil(a, L)`; then `Nil(a, L)` is the Cartan subalgebra. -/
theorem isRegularSection_iff {a : L} (ha : IsQuasiRegular A a) :
    IsRegularSection A a ↔ ∃ π : Module.End A L, IsIdempotentElem π ∧
      LinearMap.range π = (ExposeXIII.nil A a).toSubmodule ∧
      Function.Bijective (idempotentQuotMap π (LieAlgebra.ad A L a)) := by
  let ad := LieAlgebra.ad A L a
  have hanil : a ∈ ExposeXIII.nil A a := (ExposeXIII.mem_nil_iff _ _ _).2 ⟨1, by simp⟩
  have hf {π : Module.End A L} (hrange : LinearMap.range π = (ExposeXIII.nil A a).toSubmodule)
      (y : L) : ad (π y) ∈ LinearMap.range π := by
    have hy : π y ∈ ExposeXIII.nil A a := by
      rw [← LieSubalgebra.mem_toSubmodule, ← hrange]
      exact ⟨y, rfl⟩
    rw [hrange]
    exact (ExposeXIII.nil A a).lie_mem hanil hy
  have hadK (K : Type u) [Field K] [Algebra A K] :
      ad.baseChange K = LieAlgebra.ad K (K ⊗[A] L) ((1 : K) ⊗ₜ[A] a) :=
    (LieModule.toEnd_baseChange (R := A) (A := K) (L := L) (M := L) a).symm
  have hbc (π : Module.End A L) (K : Type u) [Field K] [Algebra A K] :
      (idempotentQuotMap π ad).baseChange K =
        idempotentQuotMap (π.baseChange K) (ad.baseChange K) := by
    simp only [idempotentQuotMap, LinearMap.baseChange_add, LinearMap.baseChange_comp,
      LinearMap.baseChange_sub, LinearMap.baseChange_id]
  constructor
  · rintro ⟨-, D, hD, haD⟩
    have hDnil := eq_nil_of_isCartanSubalgebra ha hD haD
    obtain ⟨⟨π, hπ, hrange⟩, hfib⟩ := hD
    subst hDnil
    refine ⟨π, hπ, hrange, ?_⟩
    refine SGA.Foundations.bijective_of_forall_surjective_residueField _ fun p ↦ ?_
    set K := p.asIdeal.ResidueField
    have hrK : LinearMap.range (π.baseChange K) =
        (lieSubalgebraBaseChange K (ExposeXIII.nil A a)).toSubmodule := by
      rw [← range_baseChange_eq, hrange]
      rfl
    change Function.Surjective ((idempotentQuotMap π ad).baseChange K)
    rw [hbc]
    refine surjective_idempotentQuotMap (isIdempotentElem_baseChange hπ K) fun y hy ↦ ?_
    have hadInj := (ExposeXIII.IsCartanOverClosure.isRegular_iff (hfib p)
      (Submodule.tmul_mem_baseChange_of_mem (1 : K) hanil)).1 (ha p)
    rw [hrK] at hy ⊢
    rw [hadK] at hy
    exact hadInj y hy
  · rintro ⟨π, hπ, hrange, hg⟩
    refine ⟨ha, ExposeXIII.nil A a, ⟨⟨π, hπ, hrange⟩, fun p ↦ ?_⟩, hanil⟩
    set K := p.asIdeal.ResidueField
    suffices h : lieSubalgebraBaseChange K (ExposeXIII.nil A a) =
        ExposeXIII.nil K ((1 : K) ⊗ₜ[A] a) by
      rw [h]
      exact ExposeXIII.isCartanOverClosure_nil (ha p)
    have hrK : LinearMap.range (π.baseChange K) =
        (lieSubalgebraBaseChange K (ExposeXIII.nil A a)).toSubmodule := by
      rw [← range_baseChange_eq, hrange]
      rfl
    -- `ad(a)` is nilpotent on `Nil(a)`, which is finitely generated
    have hfg : (LinearMap.range π).FG := Module.Finite.iff_fg.mp inferInstance
    obtain ⟨m, hm⟩ := exists_pow_eq_zero_of_fg hfg fun x hx ↦ by
      rw [hrange] at hx
      exact (ExposeXIII.mem_nil_iff A a x).1 hx
    have hnil : (ad ∘ₗ π) ^ (m + 1) = 0 := LinearMap.ext fun y ↦ by
      rw [pow_comp_idempotent hπ (hf hrange), LinearMap.zero_apply, pow_succ,
        Module.End.mul_apply]
      exact hm _ (hf hrange y)
    apply LieSubalgebra.toSubmodule_injective
    rw [← hrK]
    ext z
    constructor
    · rintro ⟨y, rfl⟩
      refine (ExposeXIII.mem_nil_iff K _ _).2 ⟨m + 1, ?_⟩
      have h1 := congr($(congrArg (LinearMap.baseChange K) hnil) y)
      rw [LinearMap.baseChange_pow, LinearMap.baseChange_comp,
        pow_comp_idempotent (isIdempotentElem_baseChange hπ K)
          (baseChange_mem_range hπ (hf hrange) K),
        LinearMap.baseChange_zero, LinearMap.zero_apply, hadK] at h1
      exact h1
    · intro hz
      obtain ⟨n, hn⟩ := (ExposeXIII.mem_nil_iff K _ _).1 hz
      rw [← hadK] at hn
      have hgK : Function.Injective (idempotentQuotMap (π.baseChange K) (ad.baseChange K)) := by
        rw [← hbc]
        exact (LinearEquiv.baseChange A K _ _ (LinearEquiv.ofBijective _ hg)).injective
      exact mem_range_of_pow_eq_zero (isIdempotentElem_baseChange hπ K)
        (baseChange_mem_range hπ (hf hrange) K)
        hgK hn

end SGA.SGA3.ExposeXIV
