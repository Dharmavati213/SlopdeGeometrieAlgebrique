/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.GroupScheme.DiagonalizableProperties
import SGA.Foundations.GroupScheme.FpqcQuotient

/-!
# Kernels and quotients of homomorphisms between diagonalizable groups

Let `u : M' → M` and `v : M → M''` be homomorphisms of commutative groups.

* `isPullback_unit_diagonalizableMap`: if `M' → M → M'' → 0` is exact, `D_S(M'')` is the kernel of
  `D_S(u) : D_S(M) ⟶ D_S(M')`.
* `isFpqcCoequalizer_diagonalizableMap`: if moreover `u` is injective, `D_S(M')` is the quotient of
  `D_S(M)` by `D_S(M'')`, for the fpqc topology.
* `injective_of_epi_diagonalizableMap`: if `S` is nonempty and `D_S(u)` is an epimorphism (for
  instance faithfully flat and quasi-compact), then `u` is injective.
* `isPullback_unit_diagonalizablePow`: the kernel of `x ↦ x ^ n` on `D_S(M)` is `D_S(M / M ^ n)`.
* `finite_iff_locallyOfFiniteType_and_pow_eq_one`: if `S` is nonempty, `M` is finite iff `D_S(M)` is
  of finite type and killed by some `n > 0`.

## References

* SGA 3, Exposé VIII, 2.1 c), 3.1–3.5.
-/

set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory Limits Opposite MonoidalCategory CartesianMonoidalCategory MonObj

namespace AlgebraicGeometry

variable (S : Scheme.{u}) {M M' M'' : Type u} [CommGroup M] [CommGroup M'] [CommGroup M'']

instance isMonHom_diagonalizableMap (u : M' →* M) : IsMonHom (diagonalizableMap S u) :=
  inferInstanceAs (IsMonHom ((diagonalizableGroupFunctor S).map (CommGrpCat.ofHom u).op).hom.hom)

variable {S}

lemma diagonalizableGroupPoints_diagonalizableMap (u : M' →* M) {T : Over S}
    (φ : T ⟶ diagonalizableGroup S M) : diagonalizableGroupPoints T (φ ≫ diagonalizableMap S u) =
      (diagonalizableGroupPoints T φ).comp u :=
  diagonalizableGroupPoints_comp_map u φ

lemma diagonalizableMap_comp (u : M' →* M) (v : M →* M'') :
    diagonalizableMap S (v.comp u) = diagonalizableMap S v ≫ diagonalizableMap S u := by
  refine (Category.id_comp _).symm.trans ((diagonalizableGroupPoints _).injective ?_)
  rw [diagonalizableGroupPoints_diagonalizableMap, ← MonoidHom.comp_assoc,
    diagonalizableGroupPoints_diagonalizableMap]
  congr 1
  rw [← Category.id_comp (diagonalizableMap S v), diagonalizableGroupPoints_diagonalizableMap]

/-- The homomorphism `D_S(u)` determines `u`, if `S` is nonempty. -/
lemma diagonalizableMap_injective [Nonempty S] {u u' : M' →* M}
    (h : diagonalizableMap S u = diagonalizableMap S u') : u = u' := by
  ext m
  have h' : (diagonalizableGroupFunctor S).map (CommGrpCat.ofHom u).op =
      (diagonalizableGroupFunctor S).map (CommGrpCat.ofHom u').op :=
    Grp.hom_ext _ _ h
  have := congrArg (diagonalizableGroupHomEquiv (S := S)) h'
  have h2 := DFunLike.congr_fun this m
  rw [diagonalizableGroupHomEquiv_map, diagonalizableGroupHomEquiv_map] at h2
  exact DFunLike.congr_fun h2 (Classical.arbitrary S)

/-- If `M' → M → M'' → 0` is exact, `D_S(M'')` is the kernel of `D_S(M) ⟶ D_S(M')`
(SGA 3 VIII 3.1 (i)). -/
lemma isPullback_unit_diagonalizableMap {u : M' →* M} {v : M →* M''} (hv : Function.Surjective v)
    (huv : v.ker = u.range) :
    IsPullback (diagonalizableMap S v) (toUnit _) (diagonalizableMap S u)
      η[diagonalizableGroup S M'] := by
  have hone {T : Over S} (m : M') : diagonalizableGroupPoints T
      (toUnit T ≫ η[diagonalizableGroup S M']) m = 1 := by
    rw [← Hom.one_def, map_one]
    rfl
  have hcomp : v.comp u = 1 := MonoidHom.ext fun m ↦
    (MonoidHom.mem_ker.mp (huv ▸ MonoidHom.mem_range.mpr ⟨m, rfl⟩ : u m ∈ v.ker))
  have hex {T : Over S} (φ : T ⟶ diagonalizableGroup S M) (hφ : φ ≫ diagonalizableMap S u =
      toUnit T ≫ η[diagonalizableGroup S M']) :
      ∃ ψ : T ⟶ diagonalizableGroup S M'', ψ ≫ diagonalizableMap S v = φ := by
    have hker : v.ker ≤ (diagonalizableGroupPoints T φ).ker := by
      rw [huv]
      rintro _ ⟨m, rfl⟩
      have := DFunLike.congr_fun (congrArg (diagonalizableGroupPoints T) hφ) m
      rw [diagonalizableGroupPoints_diagonalizableMap, hone] at this
      exact this
    refine ⟨(diagonalizableGroupPoints T).symm
      (v.liftOfSurjective hv ⟨diagonalizableGroupPoints T φ, hker⟩), ?_⟩
    refine (diagonalizableGroupPoints T).injective ?_
    rw [diagonalizableGroupPoints_diagonalizableMap, MulEquiv.apply_symm_apply]
    exact MonoidHom.liftOfRightInverse_comp v _ (Function.rightInverse_surjInv hv) _
  have hinj {T : Over S} {ψ ψ' : T ⟶ diagonalizableGroup S M''}
      (h : ψ ≫ diagonalizableMap S v = ψ' ≫ diagonalizableMap S v) : ψ = ψ' := by
    refine (diagonalizableGroupPoints T).injective ((MonoidHom.cancel_right hv).mp ?_)
    rw [← diagonalizableGroupPoints_diagonalizableMap, h,
      diagonalizableGroupPoints_diagonalizableMap]
  refine IsPullback.of_isLimit' ⟨?_⟩ (PullbackCone.IsLimit.mk _
    (fun s ↦ (hex s.fst (s.condition.trans (congrArg (· ≫ _) (toUnit_unique _ _)))).choose)
    (fun s ↦ (hex s.fst (s.condition.trans (congrArg (· ≫ _) (toUnit_unique _ _)))).choose_spec)
    (fun s ↦ toUnit_unique _ _) (fun s m h₁ _ ↦ hinj (h₁.trans
      (hex s.fst (s.condition.trans (congrArg (· ≫ _) (toUnit_unique _ _)))).choose_spec.symm)))
  rw [← diagonalizableMap_comp, hcomp]
  refine (Category.id_comp _).symm.trans ((diagonalizableGroupPoints _).injective ?_)
  ext m : 1
  rw [diagonalizableGroupPoints_diagonalizableMap, hone, MonoidHom.comp_apply, MonoidHom.one_apply,
    map_one]

/-- If `0 → M' → M → M'' → 0` is exact, `D_S(M')` is the quotient of `D_S(M)` by `D_S(M'')`, for
the fpqc topology (SGA 3 VIII 3.1 (ii)). -/
theorem isFpqcCoequalizer_diagonalizableMap {u : M' →* M} {v : M →* M''}
    (hu : Function.Injective u) (hv : Function.Surjective v) (huv : v.ker = u.range) :
    IsFpqcCoequalizer (diagonalizableGroup S M ◁ diagonalizableMap S v ≫ μ) (fst _ _)
      (diagonalizableMap S u) :=
  isFpqcCoequalizer_of_kernel (isPullback_unit_diagonalizableMap hv huv)
    (flat_diagonalizableMap S hu) inferInstance (surjective_diagonalizableMap S hu)

/-- If `S` is nonempty and `D_S(u)` is an epimorphism, then `u` is injective. -/
theorem injective_of_epi_diagonalizableMap [Nonempty S] {u : M' →* M}
    (h : Epi (diagonalizableMap S u)) : Function.Injective u := by
  have key : u.ker.subtype = 1 := by
    refine diagonalizableMap_injective (S := S) ?_
    rw [← cancel_epi (diagonalizableMap S u), ← diagonalizableMap_comp, ← diagonalizableMap_comp]
    congr 1
    ext m
    exact m.2.trans (map_one u).symm
  refine (injective_iff_map_eq_one u).mpr fun m hm ↦ ?_
  exact DFunLike.congr_fun key ⟨m, hm⟩

/-- If `S` is nonempty, `u` is injective iff `D_S(u)` is flat and surjective
(SGA 3 VIII 3.2 a)). -/
theorem injective_iff_flat_surjective_diagonalizableMap [Nonempty S] {u : M' →* M} :
    Function.Injective u ↔
      Flat (diagonalizableMap S u).left ∧ Surjective (diagonalizableMap S u).left := by
  refine ⟨fun h ↦ ⟨flat_diagonalizableMap S h, surjective_diagonalizableMap S h⟩, fun ⟨h₁, h₂⟩ ↦ ?_⟩
  have : Epi (diagonalizableMap S u).left := inferInstance
  exact injective_of_epi_diagonalizableMap ((Over.forget S).epi_of_epi_map this)

section Pow

variable (S M)

/-- The homomorphism `D_S(M) ⟶ D_S(M)` defined by `m ↦ m ^ n` is `x ↦ x ^ n`. -/
lemma diagonalizableMap_powMonoidHom (n : ℕ) :
    diagonalizableMap S (powMonoidHom n : M →* M) = (𝟙 (diagonalizableGroup S M)) ^ n := by
  refine (Category.id_comp _).symm.trans ((diagonalizableGroupPoints _).injective ?_)
  rw [diagonalizableGroupPoints_diagonalizableMap, map_pow]
  ext m : 1
  rw [MonoidHom.comp_apply, powMonoidHom_apply, map_pow]
  rfl

/-- The kernel of `x ↦ x ^ n` on `D_S(M)` is `D_S(M / M ^ n)` (SGA 3 VIII 3.5). -/
theorem isPullback_unit_diagonalizablePow (n : ℕ) :
    IsPullback (diagonalizableMap S (QuotientGroup.mk' (powMonoidHom n : M →* M).range))
      (toUnit _) ((𝟙 (diagonalizableGroup S M)) ^ n) η[diagonalizableGroup S M] := by
  rw [← diagonalizableMap_powMonoidHom]
  exact isPullback_unit_diagonalizableMap (QuotientGroup.mk'_surjective _) (QuotientGroup.ker_mk' _)

lemma isMulTorsion_quotient_pow {n : ℕ} (hn : 0 < n) :
    IsMulTorsion (M ⧸ (powMonoidHom n : M →* M).range) := by
  intro x
  obtain ⟨m, rfl⟩ := QuotientGroup.mk_surjective x
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, ?_⟩
  rw [← QuotientGroup.mk_pow]
  exact (QuotientGroup.eq_one_iff _).mpr (MonoidHom.mem_range.mpr ⟨m, rfl⟩)

/-- The kernel of `x ↦ x ^ n` on `D_S(M)` is integral over `S` if `n > 0` (SGA 3 VIII 3.5). -/
theorem isIntegralHom_diagonalizableGroup_quotient_pow {n : ℕ} (hn : 0 < n) :
    IsIntegralHom (diagonalizableGroup S (M ⧸ (powMonoidHom n : M →* M).range)).hom :=
  isIntegralHom_diagonalizableGroup S _ (isMulTorsion_quotient_pow M hn)

/-- If `M` is finitely generated, the kernel of `x ↦ x ^ n` on `D_S(M)` is finite over `S`, for
`n > 0` (SGA 3 VIII 3.5). -/
theorem isFinite_diagonalizableGroup_quotient_pow [Group.FG M] {n : ℕ} (hn : 0 < n) :
    IsFinite (diagonalizableGroup S (M ⧸ (powMonoidHom n : M →* M).range)).hom :=
  have := CommGroup.finite_of_fg_isMulTorsion _ (isMulTorsion_quotient_pow M hn)
  inferInstance

/-- If `S` is nonempty, `D_S(M)` is killed by `n` iff `M` is killed by `n`. -/
theorem diagonalizableGroup_pow_eq_one_iff [Nonempty S] (n : ℕ) :
    (𝟙 (diagonalizableGroup S M)) ^ n = 1 ↔ ∀ m : M, m ^ n = 1 := by
  rw [← diagonalizableMap_powMonoidHom]
  have h1 : diagonalizableMap S (1 : M →* M) = 1 := by
    refine (Category.id_comp _).symm.trans ((diagonalizableGroupPoints _).injective ?_)
    rw [diagonalizableGroupPoints_diagonalizableMap, map_one, MonoidHom.comp_one]
  rw [← h1]
  refine ⟨fun h m ↦ DFunLike.congr_fun (diagonalizableMap_injective h) m, fun h ↦ ?_⟩
  congr 1
  exact MonoidHom.ext h

/-- If `S` is nonempty, `M` is finite iff `D_S(M)` is of finite type over `S` and killed by an
integer `n > 0` (SGA 3 VIII 2.1 c)). -/
theorem finite_iff_locallyOfFiniteType_and_pow_eq_one [Nonempty S] :
    Finite M ↔ LocallyOfFiniteType (diagonalizableGroup S M).hom ∧
      ∃ n : ℕ, 0 < n ∧ (𝟙 (diagonalizableGroup S M)) ^ n = 1 := by
  simp only [locallyOfFiniteType_diagonalizableGroup_iff, diagonalizableGroup_pow_eq_one_iff]
  refine ⟨fun _ ↦ ⟨inferInstance, Nat.card M, Nat.card_pos, fun m ↦ pow_card_eq_one'⟩, ?_⟩
  rintro ⟨_, n, hn, h⟩
  exact CommGroup.finite_of_fg_isMulTorsion M fun m ↦
    isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, h m⟩

end Pow

end AlgebraicGeometry
