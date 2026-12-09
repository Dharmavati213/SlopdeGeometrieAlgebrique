/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeXVII.MuPHomomorphisms
import SGA.SGA3.ExposeXVII.KummerHomomorphisms
import SGA.SGA3.ExposeXVII.MultiplicativeSubgroups
import SGA.SGA3.ExposeIX.CharacterCriterionSchemes
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import SGA.SGA3.ExposeX.SeparablyClosed
import SGA.SGA3.ExposeXII.SubgroupCentralizers


/-!
# SGA 3, Exposé XVII, 3.10, for affine groups

Let `k` be a field of characteristic `p > 0` and `G = Spec B` an affine group over `k`. Condition
i) of 3.10: every homomorphism from a group of multiplicative type (locally of finite type) to `G`
is trivial.

* `muPIso`: `μ_p = Spec k[ℤ/p]` is `D(ℤ/p)` (mathlib's `toMultiplicativeBialgEquiv`), so it is of
  multiplicative type (`isMultiplicativeType_muP`) and of finite type.
* `lie_eq_zero_of_forall_hom_eq_one`: i) ⇒ ii) b), second half: `X^(p) = X` implies `X = 0` in
  `Lie G` (3.11 b), `subsingleton_hom_muP_iff`).
* `eq_one_of_pow_prime_eq_one`: i) ⇒ ii), first half, over an algebraically closed `k`: a point
  `x ∈ G(k)` with `x^q = 1`, `q` a prime invertible in `k`, is `1` (3.11 a),
  `nonempty_kummerHom_equiv_of_field`).

* `forall_hom_eq_one_of`: ii) ⇒ i) over an algebraically closed field: a nontrivial subgroup of
  multiplicative type is `D(N)` with `N` nontrivial (X, `isDiagonalizable_of_isSepClosed`), it
  contains some `μ_r` (3.12, `exists_kummerGroup_closedImmersion`), and `μ_r → G` is trivial.
* `forall_hom_eq_one_iff_conditions`, `forall_hom_eq_one_iff_conditions'`: **3.10**, i) ⇔ ii) and
  i) ⇔ ii bis).

* `forall_hom_eq_one_iff_of_charZero`: **3.10**, i) ⇔ ii) a), in characteristic `0`.

Missing: groups that are not affine.
-/

universe u

open CategoryTheory AlgebraicGeometry SGA.SGA3.ExposeIX SGA.SGA3.ExposeVIIA SGA.SGA1.ExposeXI
open MonoidalCategory CartesianMonoidalCategory MonObj

namespace SGA.SGA3.ExposeXVII

variable {k : Type u} [Field k] (p : ℕ) [Fact p.Prime] [CharP k p]

/-- `μ_p = Spec k[ℤ/p]` is diagonalizable: it is `D(ℤ/p)`. -/
noncomputable def muPIso :
    specGrp k (AddMonoidAlgebra k (ZMod p)) ≅
      Grp.mk (diagonalizableGroup (Spec (.of k)) (MulZMod.{u} p)) :=
  specGrpIsoOfBialgEquiv ((AddMonoidAlgebra.toMultiplicativeBialgEquiv k k (ZMod p)).trans
    (MonoidAlgebra.domCongrBialgEquiv k k
      (AddEquiv.toMultiplicative AddEquiv.ulift.symm))) ≪≫
    (diagonalizableGroupSpecIso k).symm

omit [CharP k p] in
lemma isMultiplicativeType_muP :
    IsMultiplicativeType (specGrp k (AddMonoidAlgebra k (ZMod p))) :=
  (isMultiplicativeType_diagonalizableGroup _ _).of_iso (muPIso p)

omit [CharP k p] in
lemma locallyOfFiniteType_muP :
    LocallyOfFiniteType (specGrp k (AddMonoidAlgebra k (ZMod p))).X.hom := by
  have hD : LocallyOfFiniteType (diagonalizableGroup (Spec (.of k)) (MulZMod.{u} p)).hom :=
    (locallyOfFiniteType_diagonalizableGroup_iff _ _).2 inferInstance
  have : IsIso (muPIso (k := k) p).hom.hom.hom.left :=
    inferInstanceAs (IsIso ((Over.forget _).map ((Grp.forget _).mapIso (muPIso (k := k) p)).hom))
  rw [← Over.w (muPIso (k := k) p).hom.hom.hom]
  infer_instance

variable {B : Type u} [CommRing B] [HopfAlgebra k B]

/-- **XVII 3.10**, i) ⇒ ii) b), the condition on the Lie algebra: if every homomorphism from a
group of multiplicative type to `G = Spec B` is trivial, then `X^(p) = X` implies `X = 0` in
`Lie G`. -/
theorem lie_eq_zero_of_forall_hom_eq_one
    (h : ∀ (M : Grp (Over (Spec (.of k)))) [LocallyOfFiniteType M.X.hom],
      IsMultiplicativeType M → ∀ u : M ⟶ specGrp k B, u.hom.hom = 1) :
    ∀ D : HopfDual k B, HopfDual.toDual D ∈ pointDerivations k B k → D ^ p = D → D = 0 := by
  have := locallyOfFiniteType_muP (k := k) p
  refine (subsingleton_hom_muP_iff k p B).1 ⟨fun u v ↦ Grp.hom_ext _ _ ?_⟩
  rw [h _ (isMultiplicativeType_muP p) u, h _ (isMultiplicativeType_muP p) v]

omit [CharP k p] in
/-- **XVII 3.10**, i) ⇒ ii): if every homomorphism from a group of multiplicative type to
`G = Spec B` is trivial, over an algebraically closed field `k`, then `G(k)` has no point of
prime order `q` invertible in `k` (3.11 a)). -/
theorem eq_one_of_pow_prime_eq_one [IsAlgClosed k]
    (h : ∀ (M : Grp (Over (Spec (.of k)))) [LocallyOfFiniteType M.X.hom],
      IsMultiplicativeType M → ∀ u : M ⟶ specGrp k B, u.hom.hom = 1)
    {q : ℕ} (hq : q.Prime) (hqk : (q : k) ≠ 0)
    (x : overSelf (Spec (.of k)) ⟶ (specGrp k B).X) (hx : x ^ q = 1) : x = 1 := by
  have : NeZero q := ⟨hq.ne_zero⟩
  have : NeZero (q : k) := ⟨hqk⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot k q
  obtain ⟨e⟩ := nonempty_kummerHom_equiv_of_field q hqk hζ (specGrp k B).X
  have hK : IsMultiplicativeType (Grp.mk (kummerGroup (Spec (.of k)) q)) :=
    isMultiplicativeType_diagonalizableGroup _ _
  have : LocallyOfFiniteType (Grp.mk (kummerGroup (Spec (.of k)) q)).X.hom :=
    (locallyOfFiniteType_diagonalizableGroup_iff _ _).2 inferInstance
  have hsub : Subsingleton (yonedaGrpObj (kummerGroup (Spec (.of k)) q) ⟶
      yonedaGrpObj (specGrp k B).X) := ⟨fun φ ψ ↦ by
    rw [← yonedaGrpFullyFaithful.map_preimage (X := Grp.mk (kummerGroup (Spec (.of k)) q))
      (Y := specGrp k B) φ, ← yonedaGrpFullyFaithful.map_preimage
      (X := Grp.mk (kummerGroup (Spec (.of k)) q)) (Y := specGrp k B) ψ]
    congr 1
    exact Grp.hom_ext _ _ ((h _ hK _).trans (h _ hK _).symm)⟩
  have hs := e.subsingleton_congr.1 hsub
  exact congrArg Subtype.val (hs.elim ⟨x, hx⟩ ⟨1, one_pow q⟩)

section Converse

/-- For a nontrivial group `N`, `D(N)` has a nontrivial point: the tautological character over
`Spec R[N]`. -/
lemma exists_point_ne_one_diagonalizable {R : Type u} [CommRing R] [Nontrivial R] {N : Type u}
    [CommGroup N] [Nontrivial N] :
    ∃ (T : Over (Spec (.of R))) (x : T ⟶ diagonalizableGroup (Spec (.of R)) N), x ≠ 1 := by
  obtain ⟨m, hm⟩ := exists_ne (1 : N)
  refine ⟨specT R (MonoidAlgebra R N), charPt (univChar R N), fun h ↦ hm ?_⟩
  have h1 := charPt_apply (R := R) (univChar R N) m
  rw [h, map_one] at h1
  have h2 : specΓ R (MonoidAlgebra R N) (MonoidAlgebra.single m 1) =
      specΓ R (MonoidAlgebra R N) (MonoidAlgebra.single 1 1) := by
    rw [← univChar_apply, ← h1, ← MonoidAlgebra.one_def, map_one]
    rfl
  have h3 := specΓ_injective _ h2
  exact (MonoidAlgebra.single_left_inj one_ne_zero).1 h3

/-- The trivial homomorphism of group schemes. -/
noncomputable def trivialGrpHom {S : Scheme.{u}} (A C : Grp (Over S)) : A ⟶ C :=
  Grp.homMk (toUnit A.X ≫ η[C.X])

lemma trivialGrpHom_hom {S : Scheme.{u}} (A C : Grp (Over S)) :
    (trivialGrpHom A C).hom.hom = 1 := (Hom.one_def).symm

variable {k : Type u} [Field k] (p : ℕ) [Fact p.Prime] [CharP k p]
variable {B : Type u} [CommRing B] [HopfAlgebra k B]

omit [Fact p.Prime] [CharP k p] in
/-- XVII 3.10, ii) ⇒ i), the reduction to `μ_r`: over a separably closed field, if every
homomorphism from `μ_r` (`r` prime) to `G = Spec B` is trivial, so is every homomorphism from a
group of multiplicative type. A nontrivial subgroup of multiplicative type is some `D(N)` (X), which
contains some `μ_r` (3.12). -/
theorem forall_hom_eq_one_of_kummer [IsSepClosed k]
    (hK : ∀ r : ℕ, r.Prime → ∀ c : Grp.mk (kummerGroup (Spec (.of k)) r) ⟶ specGrp k B,
      c.hom.hom = 1) :
    ∀ (M : Grp (Over (Spec (.of k)))) [LocallyOfFiniteType M.X.hom], IsMultiplicativeType M →
      ∀ u : M ⟶ specGrp k B, u.hom.hom = 1 := by
  have : IsSeparated (specGrp k B).X.hom :=
    inferInstanceAs (IsSeparated (Spec.map (CommRingCat.ofHom (algebraMap k B))))
  refine (forall_hom_eq_one_iff (G := specGrp k B)).2 fun M _ hM i hi T x ↦ ?_
  obtain ⟨N, _, ⟨e⟩⟩ := ExposeX.isDiagonalizable_of_isSepClosed hM
  -- it is enough that all points of `D(N)` are trivial
  suffices hD : ∀ ⦃T' : Over (Spec (.of k))⦄ (y : T' ⟶ diagonalizableGroup (Spec (.of k)) N),
      y = 1 by
    have he : e.hom.hom.hom ≫ e.inv.hom.hom = 𝟙 _ := congr(($(e.hom_inv_id)).hom.hom)
    calc x = (x ≫ e.hom.hom.hom) ≫ e.inv.hom.hom := by rw [Category.assoc, he, Category.comp_id]
      _ = 1 := by rw [hD (x ≫ e.hom.hom.hom), MonObj.one_comp]
  intro T' y
  by_contra hy
  have hN : Nontrivial N := by
    by_contra hN
    rw [not_nontrivial_iff_subsingleton] at hN
    refine hy ((diagonalizableGroupPoints T').injective ?_)
    rw [map_one]
    ext m
    rw [Subsingleton.elim m 1, map_one, map_one]
  -- `N` is finitely generated
  have hlft : LocallyOfFiniteType (diagonalizableGroup (Spec (.of k)) N).hom := by
    have : IsIso e.inv.hom.hom.left :=
      inferInstanceAs (IsIso ((Over.forget _).map ((Grp.forget _).mapIso e).inv))
    rw [← Over.w e.inv.hom.hom]
    infer_instance
  have hfg : Group.FG N := (locallyOfFiniteType_diagonalizableGroup_iff _ _).1 hlft
  obtain ⟨r, hr, j, hjm, hjcl⟩ := exists_kummerGroup_closedImmersion (Spec (.of k)) N
  have : Fact r.Prime := ⟨hr⟩
  let J : Grp.mk (kummerGroup (Spec (.of k)) r) ⟶ Grp.mk (diagonalizableGroup (Spec (.of k)) N) :=
    Grp.homMk j
  let c : Grp.mk (kummerGroup (Spec (.of k)) r) ⟶ specGrp k B := J ≫ e.inv ≫ i
  -- `c` is trivial
  have hc : c.hom.hom = 1 := hK r hr c
  -- so every point of `μ_r` is trivial, which is false
  have : Nontrivial (MulZMod.{u} r) := by
    have : Nontrivial (ZMod r) := ZMod.nontrivial r
    exact inferInstanceAs (Nontrivial (Multiplicative (ULift (ZMod r))))
  obtain ⟨T'', z, hz⟩ := exists_point_ne_one_diagonalizable (R := k) (N := MulZMod.{u} r)
  apply hz
  have hjmono : Mono j := ExposeXII.mono_of_isClosedImmersion j
  have h1 : (z ≫ j ≫ e.inv.hom.hom) ≫ i.hom.hom = (1 : T'' ⟶ M.X) ≫ i.hom.hom := by
    rw [MonObj.one_comp, Category.assoc, Category.assoc]
    change z ≫ c.hom.hom = 1
    rw [hc, MonObj.comp_one]
  have h2 : z ≫ j ≫ e.inv.hom.hom = 1 := (cancel_mono _).1 h1
  have he : e.inv.hom.hom ≫ e.hom.hom.hom = 𝟙 _ := congr(($(e.inv_hom_id)).hom.hom)
  have h3 : z ≫ j = 1 := by
    calc z ≫ j = (z ≫ j ≫ e.inv.hom.hom) ≫ e.hom.hom.hom := by
          rw [Category.assoc, Category.assoc, he, Category.comp_id]
      _ = 1 := by rw [h2, MonObj.one_comp]
  exact (cancel_mono j).1 (h3.trans (MonObj.one_comp j).symm)

omit [Fact p.Prime] [CharP k p] in
/-- 3.11 a): over an algebraically closed field, if `r` is a prime invertible in `k` and `G(k)` has
no point of order `r`, every homomorphism `μ_r → G` is trivial. -/
lemma kummerHom_eq_one_of_points [IsAlgClosed k] {r : ℕ} (hr : r.Prime) (hrk : (r : k) ≠ 0)
    (hpts : ∀ x : overSelf (Spec (.of k)) ⟶ (specGrp k B).X, x ^ r = 1 → x = 1)
    (c : Grp.mk (kummerGroup (Spec (.of k)) r) ⟶ specGrp k B) : c.hom.hom = 1 := by
  have : NeZero r := ⟨hr.ne_zero⟩
  have : NeZero (r : k) := ⟨hrk⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot k r
  obtain ⟨e'⟩ := nonempty_kummerHom_equiv_of_field r hrk hζ (specGrp k B).X
  have hs : Subsingleton {x : overSelf (Spec (.of k)) ⟶ (specGrp k B).X // x ^ r = 1} :=
    ⟨fun a b ↦ Subtype.ext ((hpts a.1 a.2).trans (hpts b.1 b.2).symm)⟩
  have hsub := e'.subsingleton_congr.2 hs
  have h1 : yonedaGrp.map c = yonedaGrp.map (trivialGrpHom _ (specGrp k B)) := hsub.elim _ _
  rw [yonedaGrpFullyFaithful.map_injective h1, trivialGrpHom_hom]

/-- 3.11 b): if `X^(p) = X` implies `X = 0` in `Lie G`, every homomorphism `μ_p → G` is
trivial. -/
lemma kummerHom_eq_one_of_lie
    (hlie : ∀ D : HopfDual k B, HopfDual.toDual D ∈ pointDerivations k B k → D ^ p = D → D = 0)
    (c : Grp.mk (kummerGroup (Spec (.of k)) p) ⟶ specGrp k B) : c.hom.hom = 1 := by
  have hsub := (subsingleton_hom_muP_iff k p B).2 hlie
  have h1 : (muPIso (k := k) p).hom ≫ c =
      trivialGrpHom (specGrp k (AddMonoidAlgebra k (ZMod p))) (specGrp k B) :=
    hsub.elim _ _
  have h2 : c = (muPIso (k := k) p).inv ≫ trivialGrpHom _ (specGrp k B) := by
    rw [← h1, Iso.inv_hom_id_assoc]
  rw [h2]
  change (muPIso (k := k) p).inv.hom.hom ≫ (trivialGrpHom _ (specGrp k B)).hom.hom = 1
  rw [trivialGrpHom_hom, MonObj.comp_one]

/-- **XVII 3.10**, ii) ⇒ i), for `G = Spec B` affine over an algebraically closed field `k` of
characteristic `p > 0`: if `G(k)` has no point of prime order `q ≠ p` and `X^(p) = X` implies
`X = 0` in `Lie G`, every homomorphism from a group of multiplicative type to `G` is trivial. -/
theorem forall_hom_eq_one_of [IsAlgClosed k]
    (hpts : ∀ q : ℕ, q.Prime → q ≠ p → ∀ x : overSelf (Spec (.of k)) ⟶ (specGrp k B).X,
      x ^ q = 1 → x = 1)
    (hlie : ∀ D : HopfDual k B, HopfDual.toDual D ∈ pointDerivations k B k → D ^ p = D → D = 0) :
    ∀ (M : Grp (Over (Spec (.of k)))) [LocallyOfFiniteType M.X.hom], IsMultiplicativeType M →
      ∀ u : M ⟶ specGrp k B, u.hom.hom = 1 := by
  refine forall_hom_eq_one_of_kummer fun r hr c ↦ ?_
  by_cases hrp : r = p
  · subst hrp
    exact kummerHom_eq_one_of_lie r hlie c
  · refine kummerHom_eq_one_of_points hr ?_ (hpts r hr hrp) c
    rw [Ne, CharP.cast_eq_zero_iff k p]
    exact fun h ↦ hrp ((Nat.prime_dvd_prime_iff_eq (Fact.out) hr).1 h).symm

/-- **XVII 3.10**, i) ⇔ ii), for `G = Spec B` affine over an algebraically closed field `k` of
characteristic `p > 0`: every homomorphism from a group of multiplicative type to `G` is trivial
iff `G(k)` has no point of prime order `q ≠ p` and `X^(p) = X` implies `X = 0` in `Lie G`. -/
theorem forall_hom_eq_one_iff_conditions [IsAlgClosed k] :
    (∀ (M : Grp (Over (Spec (.of k)))) [LocallyOfFiniteType M.X.hom], IsMultiplicativeType M →
      ∀ u : M ⟶ specGrp k B, u.hom.hom = 1) ↔
    (∀ q : ℕ, q.Prime → q ≠ p → ∀ x : overSelf (Spec (.of k)) ⟶ (specGrp k B).X,
      x ^ q = 1 → x = 1) ∧
    ∀ D : HopfDual k B, HopfDual.toDual D ∈ pointDerivations k B k → D ^ p = D → D = 0 := by
  refine ⟨fun h ↦ ⟨fun q hq hqp x hx ↦ eq_one_of_pow_prime_eq_one h hq ?_ x hx,
    lie_eq_zero_of_forall_hom_eq_one p h⟩, fun h ↦ forall_hom_eq_one_of p h.1 h.2⟩
  rw [Ne, CharP.cast_eq_zero_iff k p]
  exact fun h ↦ hqp ((Nat.prime_dvd_prime_iff_eq (Fact.out) hq).1 h).symm

/-- **XVII 3.10**, i) ⇔ ii bis), for `G = Spec B` affine over an algebraically closed field `k` of
characteristic `p > 0`: every homomorphism from a group of multiplicative type to `G` is trivial
iff every finite subgroup of `G(k)` is a `p`-group and `X^(p) = X` implies `X = 0` in `Lie G`. -/
theorem forall_hom_eq_one_iff_conditions' [IsAlgClosed k] :
    (∀ (M : Grp (Over (Spec (.of k)))) [LocallyOfFiniteType M.X.hom], IsMultiplicativeType M →
      ∀ u : M ⟶ specGrp k B, u.hom.hom = 1) ↔
    (∀ H : Subgroup (overSelf (Spec (.of k)) ⟶ (specGrp k B).X), Finite H → IsPGroup p H) ∧
    ∀ D : HopfDual k B, HopfDual.toDual D ∈ pointDerivations k B k → D ^ p = D → D = 0 := by
  rw [forall_hom_eq_one_iff_conditions p, forall_pow_prime_eq_one_iff p]

end Converse

section CharZero

variable {k : Type u} [Field k] {B : Type u} [CommRing B] [HopfAlgebra k B]

/-- **XVII 3.10**, i) ⇔ ii) a), in characteristic `0`: for `G = Spec B` affine over an
algebraically closed field of characteristic `0`, every homomorphism from a group of multiplicative
type to `G` is trivial iff `G(k)` has no point of prime order (equivalently, of finite order
`> 1`). -/
theorem forall_hom_eq_one_iff_of_charZero [IsAlgClosed k] [CharZero k] :
    (∀ (M : Grp (Over (Spec (.of k)))) [LocallyOfFiniteType M.X.hom], IsMultiplicativeType M →
      ∀ u : M ⟶ specGrp k B, u.hom.hom = 1) ↔
    ∀ q : ℕ, q.Prime → ∀ x : overSelf (Spec (.of k)) ⟶ (specGrp k B).X, x ^ q = 1 → x = 1 :=
  ⟨fun h _ hq x hx ↦ eq_one_of_pow_prime_eq_one h hq (Nat.cast_ne_zero.2 hq.ne_zero) x hx,
    fun h ↦ forall_hom_eq_one_of_kummer fun r hr c ↦
      kummerHom_eq_one_of_points hr (Nat.cast_ne_zero.2 hr.ne_zero) (h r hr) c⟩

end CharZero

end SGA.SGA3.ExposeXVII
