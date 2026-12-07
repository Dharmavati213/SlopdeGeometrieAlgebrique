/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.GroupScheme.DiagonalizableHomScheme
import SGA.Foundations.GroupScheme.DiagonalizableKernel

/-!
# SGA 3, Exposé VIII, §§1–3: diagonalizable groups

* 1.1: diagonalizable and locally diagonalizable groups.
* 1.5 a): the functor of homomorphisms `D_S(N) ⟶ D_S(M)`, for `M` finitely generated, is
  represented by a constant scheme.
* 2.1 b)–e): finiteness, integrality and smoothness of `D_S(M)`.
* 3.1 (ii), 3.2 a) (both directions), 3.3, 3.5.
* 3.4, a local form: a homomorphism of diagonalizable groups `D_S(M) ⟶ D_S(N)`, with `N` finitely
  generated, is locally on `S` of the form `D_S(u')`. The statements of 3.4 then follow locally from
  3.1–3.3.

Missing: 1.5 b); 3.4 in global form (in particular the quotients `G / G'` and `H / G` of locally
diagonalizable groups).
-/

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open MonObj

namespace SGA.SGA3.ExposeVIII

variable (S : Scheme.{u}) (M N : Type u) [CommGroup M] [CommGroup N]

section Definitions

variable {S}

/-- VIII.1.1: a group scheme over `S` is diagonalizable if it is isomorphic to some `D_S(M)`. -/
def IsDiagonalizable (G : Grp (Over S)) : Prop :=
  ∃ (M : Type u) (_ : CommGroup M), Nonempty (G ≅ Grp.mk (diagonalizableGroup S M))

/-- VIII.1.1: a group scheme over `S` is locally diagonalizable if every point of `S` has an open
neighbourhood over which it is diagonalizable. -/
def IsLocallyDiagonalizable (G : Grp (Over S)) : Prop :=
  ∀ s : S, ∃ U : S.Opens, s ∈ U ∧ IsDiagonalizable ((GroupScheme.baseChange U.ι).obj G)

end Definitions

/-- VIII.1.5 a): if `M` is finitely generated, the functor of homomorphisms `D_S(N) ⟶ D_S(M)` is
represented by the constant scheme with value the group `M →* N`. -/
noncomputable def representableByHom [Group.FG M] :
    (groupHomFunctor (characterFunctor S N) (characterFunctor S M)).RepresentableBy
      (constantGroupScheme (M →* N) S).X :=
  representableByHomCharacterFunctor S M N

section Properties

variable [Nonempty S]

/-- VIII.2.1 b): `D_S(M)` is locally of finite type over `S` iff `M` is finitely generated.
(`D_S(M)` is affine over `S`, so "of finite type" is the same as "locally of finite type".) -/
theorem locallyOfFiniteType_iff :
    LocallyOfFiniteType (diagonalizableGroup S M).hom ↔ Group.FG M :=
  locallyOfFiniteType_diagonalizableGroup_iff S M

/-- VIII.2.1 b): `D_S(M)` is locally of finite presentation over `S` iff `M` is finitely generated.
(`D_S(M)` is affine over `S`, so this is the same as "of finite presentation".) -/
theorem locallyOfFinitePresentation_iff :
    LocallyOfFinitePresentation (diagonalizableGroup S M).hom ↔ Group.FG M :=
  locallyOfFinitePresentation_diagonalizableGroup_iff S M

/-- VIII.2.1 c): `D_S(M)` is finite over `S` iff `M` is finite. -/
theorem isFinite_iff : IsFinite (diagonalizableGroup S M).hom ↔ Finite M :=
  isFinite_diagonalizableGroup_iff S M

/-- VIII.2.1 c): `M` is finite iff `D_S(M)` is of finite type over `S` and killed by an integer
`n > 0`. -/
theorem finite_iff_pow_eq_one : Finite M ↔ LocallyOfFiniteType (diagonalizableGroup S M).hom ∧
    ∃ n : ℕ, 0 < n ∧ (𝟙 (diagonalizableGroup S M)) ^ n = 1 :=
  finite_iff_locallyOfFiniteType_and_pow_eq_one S M

omit [Nonempty S] in
/-- VIII.2.1 c): if `M` is finite, the degree of `D_S(M)` over `S` is the number of elements of
`M`. -/
theorem finrank_eq_card [Finite M] (s : S) : (diagonalizableGroup S M).hom.finrank s = Nat.card M :=
  finrank_diagonalizableGroup S M s

/-- VIII.2.1 c'): `D_S(M)` is integral over `S` iff `M` is a torsion group. -/
theorem isIntegralHom_iff : IsIntegralHom (diagonalizableGroup S M).hom ↔ IsMulTorsion M :=
  isIntegralHom_diagonalizableGroup_iff S M

/-- VIII.2.1 d): `D_S(M)` is the unit group iff `M` is trivial. -/
theorem isIso_iff : IsIso (diagonalizableGroup S M).hom ↔ Subsingleton M :=
  isIso_diagonalizableGroup_iff S M

/-- VIII.2.1 e): `D_S(M)` is smooth over `S` iff `M` is finitely generated and the order of its
torsion subgroup is nonzero in all residue fields of `S`. -/
theorem smooth_iff : Smooth (diagonalizableGroup S M).hom ↔ Group.FG M ∧
    ∀ s : S, (Nat.card (CommGroup.torsion M) : S.residueField s) ≠ 0 :=
  smooth_diagonalizableGroup_iff S M

end Properties

section Exactness

variable {S} {M} {M' M'' : Type u} [CommGroup M'] [CommGroup M'']

/-- VIII.3.1 (i): if `M' → M → M'' → 0` is exact, `D_S(M'')` is the kernel of
`D_S(M) ⟶ D_S(M')`, as a fibre product. -/
theorem isPullback_unit {u : M' →* M} {v : M →* M''} (hv : Function.Surjective v)
    (huv : v.ker = u.range) : IsPullback (diagonalizableMap S v) (toUnit _) (diagonalizableMap S u)
      η[diagonalizableGroup S M'] :=
  isPullback_unit_diagonalizableMap hv huv

/-- VIII.3.1 (ii): if `0 → M' → M → M'' → 0` is exact, `D_S(M')` represents the quotient sheaf
`D_S(M) / D_S(M'')` for the fpqc topology (see `IsFpqcCoequalizer`). -/
theorem isFpqcCoequalizer {u : M' →* M} {v : M →* M''} (hu : Function.Injective u)
    (hv : Function.Surjective v) (huv : v.ker = u.range) :
    IsFpqcCoequalizer (diagonalizableGroup S M ◁ diagonalizableMap S v ≫ μ) (fst _ _)
      (diagonalizableMap S u) :=
  isFpqcCoequalizer_diagonalizableMap hu hv huv

/-- VIII.3.2 a): if `S` is nonempty, `u` is injective iff `D_S(u)` is faithfully flat. -/
theorem injective_iff_flat_surjective [Nonempty S] {u : M' →* M} : Function.Injective u ↔
    Flat (diagonalizableMap S u).left ∧ Surjective (diagonalizableMap S u).left :=
  injective_iff_flat_surjective_diagonalizableMap

/-- VIII.3.3: if `M' → M → M''` is exact, the kernel of `D_S(u) : D_S(M) ⟶ D_S(M')` is
`D_S(v(M))`, and `D_S(v)` is the composite of a faithfully flat affine morphism
`D_S(M'') ⟶ D_S(v(M))` with the inclusion of the kernel. (SGA says "faithfully flat and
quasi-compact".) -/
theorem kernel_of_exact {u : M' →* M} {v : M →* M''} (huv : v.ker = u.range) :
    IsPullback (diagonalizableMap S v.rangeRestrict) (toUnit _) (diagonalizableMap S u)
        η[diagonalizableGroup S M'] ∧
      diagonalizableMap S v.range.subtype ≫ diagonalizableMap S v.rangeRestrict =
        diagonalizableMap S v ∧
      Flat (diagonalizableMap S v.range.subtype).left ∧
      Surjective (diagonalizableMap S v.range.subtype).left ∧
      IsAffineHom (diagonalizableMap S v.range.subtype).left := by
  refine ⟨isPullback_unit_diagonalizableMap v.rangeRestrict_surjective ?_, ?_,
    flat_diagonalizableMap S v.range.subtype_injective,
    surjective_diagonalizableMap S v.range.subtype_injective, inferInstance⟩
  · rw [MonoidHom.ker_rangeRestrict, huv]
  · rw [← diagonalizableMap_comp, MonoidHom.subtype_comp_rangeRestrict]

variable (S M) in
/-- VIII.3.5: the kernel of `x ↦ x ^ n` on `D_S(M)` is `D_S(M / M ^ n)`. For `n > 0` it is integral
over `S`, and finite over `S` if `M` is finitely generated. -/
theorem kernel_pow {n : ℕ} (hn : 0 < n) :
    IsPullback (diagonalizableMap S (QuotientGroup.mk' (powMonoidHom n : M →* M).range))
        (toUnit _) ((𝟙 (diagonalizableGroup S M)) ^ n) η[diagonalizableGroup S M] ∧
      IsIntegralHom (diagonalizableGroup S (M ⧸ (powMonoidHom n : M →* M).range)).hom ∧
      (Group.FG M → IsFinite (diagonalizableGroup S (M ⧸ (powMonoidHom n : M →* M).range)).hom) :=
  ⟨isPullback_unit_diagonalizablePow S M n, isIntegralHom_diagonalizableGroup_quotient_pow S M hn,
    fun _ ↦ isFinite_diagonalizableGroup_quotient_pow S M hn⟩

/-- VIII.3.4, local form: let `N` be finitely generated. A homomorphism `φ : D_S(M) ⟶ D_S(N)` (here
a morphism of the group functors) is, locally on `S`, the homomorphism `D(u')` defined by a
homomorphism `u' : N → M`. -/
theorem exists_open_eq_characterFunctorMap [hN : Group.FG N]
    (φ : characterFunctor S M ⟶ characterFunctor S N) (s : S) :
    ∃ U : S.Opens, s ∈ U ∧ ∃ u' : N →* M, ∀ T : Over S, Set.range T.hom ⊆ U →
      φ.app (op T) = (characterFunctorMap (S := S) u').app (op T) := by
  let ψ : N →* LocallyConstant S M := characterFunctorHomEquiv φ
  let θ : LocallyConstant S (N →* M) := (LocallyConstant.homEquivOfFG S N M).symm ψ
  have hθ (n : N) (x : S) : ψ n x = θ x n := rfl
  let U : S.Opens := ⟨θ ⁻¹' {θ s}, θ.isLocallyConstant _⟩
  refine ⟨U, rfl, θ s, fun T hT ↦ GrpCat.hom_ext (MonoidHom.ext fun χ ↦ ?_)⟩
  refine MonoidHom.ext fun n ↦ ?_
  have hφ : φ = characterFunctorHomEquiv.symm ψ := (Equiv.symm_apply_apply _ _).symm
  have h1 : (show N →* Γ(T.left, ⊤)ˣ from (φ.app (op T)).hom χ) n =
      Scheme.evalUnit (Scheme.pullbackLocallyConstant T.hom (ψ n)) χ := by
    rw [hφ]
    rfl
  have h2 : Scheme.pullbackLocallyConstant T.hom (ψ n) = LocallyConstant.const T.left (θ s n) := by
    ext x
    have hx : θ (T.hom x) = θ s := hT ⟨x, rfl⟩
    rw [Scheme.pullbackLocallyConstant_apply, hθ, hx]
    rfl
  exact h1.trans ((congrArg (fun f ↦ Scheme.evalUnit f (show M →* Γ(T.left, ⊤)ˣ from χ)) h2).trans
    (Scheme.evalUnit_const _ _))

end Exactness

end SGA.SGA3.ExposeVIII
