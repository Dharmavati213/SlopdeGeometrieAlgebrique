/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXI.KummerGroupScheme
import SGA.Foundations.GroupScheme.DiagonalizableExact

/-!
# SGA 3, Exposé XVII, 3.11 a) and 3.12: homomorphisms from `μ_n`, subgroups `μ_r`

* `nonempty_kummerHom_equiv_of_field`: **3.11 a)**, for a field `k` containing a primitive `n`-th
  root of unity, `n ≠ 0` in `k`: `Hom(μ_n, G) ≅ Hom(ℤ/n, G) ≅ {x ∈ G(k) | x ^ n = 1}`.
* `nonempty_kummerHom_equiv`: the same over any base `S` on which `μ_n ≅ (ℤ/n)_S` (SGA 1 XI 6.3:
  `μ_n` étale and an `n`-th root of unity of exact order `n` on every component).
* `mulZModHomEquiv`: the homomorphisms from `ℤ/n` to any group are the elements killed by `n`.

* `exists_kummerGroup_closedImmersion`: **3.12**, a diagonalizable group `D_S(M)` of finite type
  which is not the unit group contains a subgroup `μ_r`, `r` prime (`exists_surjective_mulZMod`:
  a maximal subgroup of `M` has a quotient `ℤ/r`).

3.11 b), `Hom(μ_p, G) ≅ {X ∈ Lie G | X^(p) = X}`, is in `MuPHomomorphisms`.
-/

universe u

open CategoryTheory AlgebraicGeometry SGA.SGA1.ExposeXI MonoidalCategory CartesianMonoidalCategory
open MonObj

namespace SGA.SGA3.ExposeXVII

variable (n : ℕ) [NeZero n]

/-- The homomorphisms from `ℤ/n` to a group `H` are the elements `x` with `x ^ n = 1`. -/
noncomputable def mulZModHomEquiv (H : Type*) [Group H] :
    (MulZMod.{u} n →* H) ≃ {x : H // x ^ n = 1} where
  toFun χ := ⟨χ (zmodGenerator n), by rw [← map_pow, mulZMod_pow_eq_one, map_one]⟩
  invFun x :=
    { toFun := fun m ↦ x.1 ^ (Multiplicative.toAdd m).down.val
      map_one' := by simp
      map_mul' := fun a b ↦ by
        change x.1 ^ ((Multiplicative.toAdd a).down + (Multiplicative.toAdd b).down).val = _
        rw [ZMod.val_add, ← pow_eq_pow_mod _ x.2, pow_add] }
  left_inv χ := by
    refine MonoidHom.ext fun m ↦ ?_
    change χ (zmodGenerator n) ^ (Multiplicative.toAdd m).down.val = χ m
    rw [← map_pow]
    congr 1
    refine Multiplicative.toAdd.injective (ULift.down_injective ?_)
    rw [down_zmodGenerator_pow, ZMod.natCast_zmod_val]
  right_inv x := by
    refine Subtype.ext ?_
    change x.1 ^ (1 : ZMod n).val = x.1
    rw [ZMod.val_one_eq_one_mod, ← pow_eq_pow_mod _ x.2, pow_one]

/-- **XVII 3.11 a)**, over any base: if `μ_n` is étale over `S` (`n` is invertible on `S`) and
there is an `n`-th root of unity of exact order `n` on every component, the homomorphisms
`μ_n ⟶ G` are the points `x ∈ G(S)` with `x ^ n = 1`. (`μ_n ≅ (ℤ/n)_S`, SGA 1 XI 6.3.) -/
theorem nonempty_kummerHom_equiv {S : Scheme.{u}} (hn : Etale (kummerGroup S n).hom)
    (hζ : ∃ ζ : Γ(S, ⊤), HasExactOrderOnComponents ζ n) (G : Over S) [GrpObj G] :
    Nonempty ((yonedaGrpObj (kummerGroup S n) ⟶ yonedaGrpObj G) ≃
      {x : overSelf S ⟶ G // x ^ n = 1}) := by
  obtain ⟨e⟩ := (nonempty_constantKummerIso_iff S n).mpr ⟨hn, hζ⟩
  exact ⟨(e.homCongr (Iso.refl _)).symm.trans ((Equiv.ofBijective _
    (bijective_constantHomSections (S := S) (M := MulZMod.{u} n) (G := G))).trans
      (mulZModHomEquiv n _))⟩

/-- **XVII 3.11 a)**, as SGA states it: let `k` be a field containing a primitive `n`-th root of
unity, `n` prime to the characteristic. For an algebraic group `G` over `k`, the homomorphisms
`μ_n ⟶ G` are the points `x ∈ G(k)` with `x ^ n = 1`. -/
theorem nonempty_kummerHom_equiv_of_field {k : Type u} [Field k] (hn : (n : k) ≠ 0) {ζ : k}
    (hζ : IsPrimitiveRoot ζ n) (G : Over (Spec (.of k))) [GrpObj G] :
    Nonempty ((yonedaGrpObj (kummerGroup (Spec (.of k)) n) ⟶ yonedaGrpObj G) ≃
      {x : overSelf (Spec (.of k)) ⟶ G // x ^ n = 1}) := by
  let φ (s : Spec (.of k)) : k →+* (Spec (.of k)).residueField s :=
    ((Spec (.of k)).Γevaluation s).hom.comp (Scheme.ΓSpecIso (.of k)).inv.hom
  have hres (s : Spec (.of k)) : ((n : ℕ) : (Spec (.of k)).residueField s) ≠ 0 := by
    rw [← map_natCast (φ s)]
    exact fun h ↦ hn ((φ s).injective (h.trans (map_zero _).symm))
  let ζ' : Γ(Spec (.of k), ⊤) := (Scheme.ΓSpecIso (.of k)).inv.hom ζ
  have hζ'n : ζ' ^ n = 1 := by rw [← map_pow, hζ.pow_eq_one, map_one]
  have hprim : IsPrimitiveAtPoints ζ' n := fun s ↦ hζ.map_of_injective (φ s).injective
  exact nonempty_kummerHom_equiv n ((etale_kummerGroup_iff (Spec (.of k)) n).mpr hres)
    ⟨ζ', (isPrimitiveAtPoints_iff hres hζ'n).mp hprim⟩ G

/-- A nontrivial finitely generated commutative group has a quotient `ℤ/r` with `r` prime. -/
lemma exists_surjective_mulZMod (M : Type u) [CommGroup M] [Group.FG M] [Nontrivial M] :
    ∃ r : ℕ, r.Prime ∧ ∃ q : M →* MulZMod.{u} r, Function.Surjective q := by
  let A := Additive M
  have hfg : AddGroup.FG A := GroupFG.iff_add_fg.mp inferInstance
  have : Module.Finite ℤ A := Module.Finite.iff_addGroup_fg.mpr hfg
  have : Nontrivial A := inferInstanceAs (Nontrivial M)
  obtain ⟨N, hN, -⟩ :=
    (IsCoatomic.eq_top_or_exists_le_coatom (⊥ : Submodule ℤ A)).resolve_left bot_ne_top
  have hs : IsSimpleModule ℤ (A ⧸ N) := isSimpleModule_iff_isCoatom.mpr hN
  have : Nontrivial (A ⧸ N) := IsSimpleModule.nontrivial ℤ _
  have : IsSimpleAddGroup (A ⧸ N) :=
    { eq_bot_or_eq_top_of_normal := fun H _ ↦ by
        rcases IsSimpleOrder.eq_bot_or_eq_top (AddSubgroup.toIntSubmodule H) with h | h
        · left
          rw [← AddSubgroup.toIntSubmodule.symm_apply_apply H, h]
          rfl
        · right
          rw [← AddSubgroup.toIntSubmodule.symm_apply_apply H, h]
          rfl }
  have hp : (Nat.card (A ⧸ N)).Prime := IsSimpleAddGroup.prime_card
  let e := zmodAddCyclicAddEquiv (inferInstance : IsAddCyclic (A ⧸ N))
  let qA : A →+ ZMod (Nat.card (A ⧸ N)) := e.symm.toAddMonoidHom.comp N.mkQ.toAddMonoidHom
  have hqA : Function.Surjective qA := e.symm.surjective.comp N.mkQ_surjective
  refine ⟨_, hp, { toFun := fun m ↦ Multiplicative.ofAdd ⟨qA (Additive.ofMul m)⟩
                   map_one' := ?_
                   map_mul' := fun a b ↦ ?_ }, fun z ↦ ?_⟩
  · exact Multiplicative.toAdd.injective (ULift.down_injective (map_zero qA))
  · exact Multiplicative.toAdd.injective (ULift.down_injective (map_add qA _ _))
  · obtain ⟨a, ha⟩ := hqA (Multiplicative.toAdd z).down
    exact ⟨Additive.toMul a, Multiplicative.toAdd.injective (ULift.down_injective ha)⟩

/-- **XVII 3.12**: a diagonalizable group `D_S(M)` of finite type (`M` finitely generated) which is
not the unit group (`M` nontrivial) contains a subgroup isomorphic to `μ_r = D_S(ℤ/r)` for a prime
`r`: the dual of a quotient `M ⟶ ℤ/r`, a closed immersion. -/
theorem exists_kummerGroup_closedImmersion (S : Scheme.{u}) (M : Type u) [CommGroup M]
    [Group.FG M] [Nontrivial M] :
    ∃ r : ℕ, r.Prime ∧ ∃ i : kummerGroup S r ⟶ diagonalizableGroup S M,
      IsMonHom i ∧ IsClosedImmersion i.left := by
  obtain ⟨r, hr, q, hq⟩ := exists_surjective_mulZMod M
  exact ⟨r, hr, diagonalizableMap S q, inferInstance, isClosedImmersion_diagonalizableMap S hq⟩

end SGA.SGA3.ExposeXVII
