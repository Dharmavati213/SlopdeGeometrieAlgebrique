/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXI.AbelianVarietyCovering
import SGA.SGA1.ExposeXI.TateModulePrimary
import StacksFrontier.AlgebraicGeometry.GroupScheme.AbelianVariety.TateModule
import StacksFrontier.AlgebraicGeometry.GroupScheme.AbelianVariety.TorsionDegree
import StacksFrontier.AlgebraicGeometry.Morphisms.FiniteLocallyFreeProper

/-!
# SGA 1, Exposé XI.2: multiplication by `n` on an abelian variety is an isogeny

Before XI.2.1 SGA recalls that for an abelian variety `A` over an algebraically closed field `k`
and an integer `n > 0`, multiplication by `n` is surjective with finite kernel, i.e. an isogeny
(`MulNIsogenyStatement`, in `TateModule`), and deduces XI.2.1 from it. The repository proved this
for `n` invertible in `k` (`mulNIsogeny_of_ne_zero`) and deduced XI.2.1 from the general case
(`abelianVarietyFundamentalGroupStatement_of_mulNIsogeny`); the case of `p_A` in characteristic
`p > 0` needs the theorem of the cube.

Here the general case is taken from Axiom's Stacks Project in Lean (package `Stacks`), which
proves the theorem of the cube for abelian varieties and from it that `[n]` is finite locally
free of rank `|n|^{2g}` (`Stacks.Groupoids.isFiniteLocallyFreeOfRank_zpow_id`, Tag 0BFG) and
surjective (`Stacks.Groupoids.surjective_zpow_id`, Tag 03RP). The bridge is short: an abelian
variety in SGA's sense (a group scheme over `k` which is proper, smooth and connected) is one in
the sense of that library (proper, integral and geometrically integral,
`isAbelianVariety_of_smooth`), and SGA's `mulN A n` is its `(𝟙 A) ^ (n : ℤ)` (`mulN_eq_zpow`).

## Main results

* `mulNIsogenyStatement`: `n_A` is finite and surjective for every `n > 0`; more precisely it is
  finite locally free of degree `n^{2g}`, `g = dim A` (`isFiniteLocallyFreeOfRank_mulN_left`).
* `abelianVarietyFundamentalGroupStatement`: XI.2.1, `π₁(A) ≅ T(A) = lim_n K_n`, in every
  characteristic; `abelianVarietyPrimaryComponentStatement`: its last clause, the `ℓ`-primary
  component of `π₁(A)` is `T_ℓ(A)`, for every prime `ℓ` (including `ℓ = char k`).
* `exists_surjective_isMonHom_coveringOver_comp_eq_mulN`: SGA's "every isogeny `A' ⟶ A` is a
  quotient of an isogeny `n_A`" for the connected étale coverings of `A`, in every
  characteristic.
* Weil's results recalled after XI.2.1: a) `K_n ≅ (ℤ/n)^{2g}` for `n` invertible in `k`
  (`nonempty_torsionPoints_addEquiv`) and `T_ℓ(A) ≅ ℤ_ℓ^{2g}` for `ℓ ≠ char k`
  (`nonempty_tateModuleAt_linearEquiv`); b) in characteristic `p > 0`, `K_{p^m} ≅ (ℤ/p^m)^ν` and
  `T_p(A) ≅ ℤ_p^ν` for one `ν ≤ g` (`exists_torsionPoints_char_pow_addEquiv`); the kernel `ₙA`
  is a finite group scheme of degree `n^{2g}` (`isFiniteLocallyFreeOfRank_torsion_hom`). They are
  `Stacks.Groupoids.nonempty_torsionBy_addEquiv_of_isUnit`,
  `Stacks.Groupoids.nonempty_linearEquiv_tateModule`,
  `Stacks.Groupoids.exists_torsionBy_char_pow_addEquiv` and
  `Stacks.Groupoids.isFiniteLocallyFreeOfRank_torsion`, transported along the identifications
  `torsionPointsAddEquiv` and `tateModuleAtAddEquiv` of SGA's `K_n` and `T_ℓ` (written
  multiplicatively in this repository) with that library's.

The dimension `g = dim A` is `Stacks.Groupoids.abelianVarietyDimension A`, the Krull dimension of
the underlying space of `A`.
-/

universe u v

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj

namespace SGA.SGA1.ExposeXI

section Points

/-! ### `K_n` and `T_ℓ` written additively -/

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  (G : C) [GrpObj G] [IsCommMonObj G]

/-- XI.2.1: the group `K_n` (`torsionPoints`), written additively, is the `n`-torsion subgroup of
the group of points `𝟙 ⟶ G` written additively. -/
def torsionPointsAddEquiv (n : ℕ) :
    Additive (torsionPoints G n) ≃+ AddSubgroup.torsionBy (Additive (𝟙_ C ⟶ G)) (n : ℤ) where
  toFun x := ⟨Additive.ofMul (x.toMul : 𝟙_ C ⟶ G), AddSubgroup.torsionBy.nsmul_iff.2 <| by
    rw [← ofMul_pow, (mem_torsionPoints G).mp x.toMul.2, ofMul_one]⟩
  invFun y := Additive.ofMul ⟨(y : Additive (𝟙_ C ⟶ G)).toMul, (mem_torsionPoints G).mpr <| by
    rw [← toMul_nsmul, AddSubgroup.torsionBy.nsmul_iff.1 y.2, toMul_zero]⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

@[simp]
lemma coe_torsionPointsAddEquiv (n : ℕ) (x : Additive (torsionPoints G n)) :
    (torsionPointsAddEquiv G n x : Additive (𝟙_ C ⟶ G)) =
      Additive.ofMul (x.toMul : 𝟙_ C ⟶ G) :=
  rfl

/-- XI.2.1: `T_ℓ(G) = lim_r K_{ℓ^r}` (`tateModuleAt`), written additively, is the `ℓ`-adic Tate
module, in the sense of Axiom's Stacks library, of the group of points `𝟙 ⟶ G` written
additively: the sequences `(x_r)` of points with `x_0 = 0` and `ℓ x_{r+1} = x_r`. -/
def tateModuleAtAddEquiv (ℓ : ℕ) :
    Additive (tateModuleAt G ℓ) ≃+ Stacks.AbelianGroup.tateModule (Additive (𝟙_ C ⟶ G)) ℓ where
  toFun y := ⟨fun r ↦ Additive.ofMul (y.toMul.1 r : 𝟙_ C ⟶ G),
    Stacks.AbelianGroup.mem_tateSubgroup.2 ⟨by
      rw [tateModuleAt_apply_zero y.toMul]
      rfl, fun r ↦ by
      rw [← ofMul_pow]
      exact congrArg Additive.ofMul (y.toMul.2 r)⟩⟩
  invFun x := Additive.ofMul ⟨fun r ↦ ⟨((x : ℕ → Additive (𝟙_ C ⟶ G)) r).toMul,
    (mem_torsionPoints G).mpr <| by
      rw [← toMul_nsmul, Stacks.AbelianGroup.pow_smul_seq x r, toMul_zero]⟩, fun r ↦ by
      change ((x : ℕ → Additive (𝟙_ C ⟶ G)) (r + 1)).toMul ^ ℓ = _
      rw [← toMul_nsmul, Stacks.AbelianGroup.smul_seq_succ x r]⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

@[simp]
lemma tateModuleAtAddEquiv_apply (ℓ : ℕ) (y : Additive (tateModuleAt G ℓ)) (r : ℕ) :
    (tateModuleAtAddEquiv G ℓ y : ℕ → Additive (𝟙_ C ⟶ G)) r =
      Additive.ofMul (y.toMul.1 r : 𝟙_ C ⟶ G) :=
  rfl

/-- XI.2.1: the structure of `ℤ_ℓ`-module of `T_ℓ(G)` (written additively), for which
`a ∈ ℤ_ℓ` acts on the component in `K_{ℓ^r}` through its class modulo `ℓ^r`
(`coe_smul_tateModuleAt`). It is the one of the Tate module of Axiom's Stacks library, along
`tateModuleAtAddEquiv`. Not an instance. -/
noncomputable abbrev tateModuleAtModule (ℓ : ℕ) [Fact ℓ.Prime] :
    Module ℤ_[ℓ] (Additive (tateModuleAt G ℓ)) :=
  (tateModuleAtAddEquiv G ℓ).module ℤ_[ℓ]

/-- `a ∈ ℤ_ℓ` acts on the `r`-th component of `T_ℓ(G)` through its class modulo `ℓ^r`. -/
lemma coe_smul_tateModuleAt (ℓ : ℕ) [Fact ℓ.Prime] (a : ℤ_[ℓ])
    (y : Additive (tateModuleAt G ℓ)) (r : ℕ) :
    letI := tateModuleAtModule G ℓ
    (((a • y).toMul.1 r : 𝟙_ C ⟶ G)) =
      (y.toMul.1 r : 𝟙_ C ⟶ G) ^ (PadicInt.toZModPow r a).val :=
  rfl

end Points

section Bridge

/-! ### Abelian varieties in SGA's sense and in the sense of the Stacks library -/

variable {k : Type u} [Field k] [IsAlgClosed k] (A : Over (Spec (.of k))) [GrpObj A]
  [IsProper A.hom] [Smooth A.hom] [ConnectedSpace A.left]

/-- An abelian variety in SGA's sense (a group scheme over an algebraically closed field `k`
which is proper, smooth and connected) is an abelian variety in the sense of Axiom's Stacks
library (Tag 03RO: a group scheme over `k` which is a proper variety, i.e. integral, separated
and of finite type, and geometrically integral). -/
theorem isAbelianVariety_of_smooth : AlgebraicGeometry.IsAbelianVariety k A := by
  have := geometricallyIntegral_of_smooth_of_isAlgClosed A.hom
  have : IsIntegral A.left := GeometricallyIntegral.isIntegral_of_subsingleton A.hom
  have : IsVariety k A.hom := IsVariety.mk
  have : IsProperVariety k A.hom := IsProperVariety.mk
  exact IsAbelianVariety.mk

omit [IsAlgClosed k] [IsProper A.hom] [Smooth A.hom] [ConnectedSpace A.left] in
/-- SGA's `n_A` is the `n`-th power of the identity of `A` in the group `A ⟶ A`, `n` being
seen as an integer. -/
lemma mulN_eq_zpow (n : ℕ) : mulN A n = (𝟙 A : A ⟶ A) ^ (n : ℤ) :=
  (zpow_natCast (𝟙 A : A ⟶ A) n).symm

end Bridge

section Isogeny

/-! ### `n_A` is an isogeny -/

variable {k : Type u} [Field k] [IsAlgClosed k] (A : Over (Spec (.of k))) [GrpObj A]
  [IsProper A.hom] [Smooth A.hom] [ConnectedSpace A.left]

/-- XI.2 (recalled by SGA: "`ₙA` is a finite group scheme over `k` of degree `n^{2g}`", in the
form "`n_A` is finite and flat of degree `n^{2g}`"): for an abelian variety `A` of dimension `g`
over an algebraically closed field and `n > 0`, multiplication by `n` is finite locally free of
rank `n^{2g}`. This is Tag 0BFG of Axiom's Stacks library
(`Stacks.Groupoids.isFiniteLocallyFreeOfRank_zpow_id`). -/
theorem isFiniteLocallyFreeOfRank_mulN_left {n : ℕ} (hn : 0 < n) :
    Stacks.Morphisms.IsFiniteLocallyFreeOfRank (mulN A n).left
      (n ^ (2 * Stacks.Groupoids.abelianVarietyDimension A)) := by
  have := isAbelianVariety_of_smooth A
  rw [mulN_eq_zpow]
  simpa only [Int.natAbs_natCast] using
    Stacks.Groupoids.isFiniteLocallyFreeOfRank_zpow_id k A n (Nat.cast_ne_zero.mpr hn.ne')

/-- XI.2 (recalled by SGA): for an abelian variety `A` over an algebraically closed field and
`n > 0`, multiplication by `n` is an isogeny: finite and surjective. This is the conclusion of
`MulNIsogenyStatement` for `A`; for `n` invertible in `k` it is `mulNIsogeny_of_ne_zero`, proved
without the theorem of the cube. -/
theorem mulNIsogeny_of_pos {n : ℕ} (hn : 0 < n) :
    IsFinite (mulN A n).left ∧ Surjective (mulN A n).left := by
  have := isAbelianVariety_of_smooth A
  have := isFiniteLocallyFreeOfRank_mulN_left A hn
  refine ⟨Stacks.Morphisms.isFinite_of_isFiniteLocallyFreeOfRank _
    (n ^ (2 * Stacks.Groupoids.abelianVarietyDimension A)), ?_⟩
  rw [mulN_eq_zpow]
  exact Stacks.Groupoids.surjective_zpow_id k A n (Nat.cast_ne_zero.mpr hn.ne')

/-- XI.2 (recalled by SGA): for an abelian variety `A` over an algebraically closed field,
`A(k)` is divisible. -/
theorem exists_pow_eq_of_pos {n : ℕ} (hn : 0 < n) (a : 𝟙_ (Over (Spec (.of k))) ⟶ A) :
    ∃ b, b ^ n = a :=
  have := (mulNIsogeny_of_pos A hn).2
  exists_pow_eq_of_surjective A a

/-- XI.2.1: for an abelian variety `A` over an algebraically closed field and `n > 0`, the group
`K_n` of `n`-torsion points is finite. -/
theorem finite_torsionPoints_of_pos {n : ℕ} (hn : 0 < n) :
    haveI := isCommMonObj_of_smooth A
    Finite (torsionPoints A n) :=
  have := isCommMonObj_of_smooth A
  have := (mulNIsogeny_of_pos A hn).1
  finite_torsionPoints A

end Isogeny

/-- XI.2 (recalled by SGA; Mumford, *Abelian varieties*, §6, Application 2): for an abelian
variety `A` over an algebraically closed field `k` and an integer `n > 0`, multiplication by `n`
is an isogeny: `MulNIsogenyStatement` holds, in every characteristic. The proof is the one of
Axiom's Stacks library (theorem of the cube, Tags 0BFG and 03RP). -/
theorem mulNIsogenyStatement : MulNIsogenyStatement.{u} :=
  fun _ _ _ A _ _ _ _ _ hn ↦ mulNIsogeny_of_pos A hn

/-- XI.2.1 (Serre–Lang): for an abelian variety `A` over an algebraically closed field `k` of any
characteristic, `π₁(A)` (at the origin) is canonically isomorphic to `T(A) = lim_n K_n`:
`AbelianVarietyFundamentalGroupStatement` holds. From `mulNIsogenyStatement` by
`abelianVarietyFundamentalGroupStatement_of_mulNIsogeny`. -/
theorem abelianVarietyFundamentalGroupStatement : AbelianVarietyFundamentalGroupStatement.{u} :=
  abelianVarietyFundamentalGroupStatement_of_mulNIsogeny mulNIsogenyStatement

/-- XI.2.1, last clause: for an abelian variety `A` over an algebraically closed field `k` and
every prime number `ℓ` (including `ℓ = char k`), the `ℓ`-primary component of `π₁(A)` is
canonically isomorphic to `T_ℓ(A) = lim_r K_{ℓ^r}`: `AbelianVarietyPrimaryComponentStatement`
holds. -/
theorem abelianVarietyPrimaryComponentStatement : AbelianVarietyPrimaryComponentStatement.{u} :=
  abelianVarietyPrimaryComponentStatement_of_mulNIsogeny mulNIsogenyStatement

section Covering

variable {k : Type u} [Field k] [IsAlgClosed k] {A : Over (Spec (.of k))} [GrpObj A]
  [IsProper A.hom] [Smooth A.hom] [ConnectedSpace A.left] {Y : ExposeV.FEt A.left}
  [ConnectedSpace Y.left]

/-- XI.2: "every isogeny `A' ⟶ A` is a quotient of an isogeny `n_A`", for the connected étale
coverings `p : A' ⟶ A` of an abelian variety over an algebraically closed field of any
characteristic. With any group-scheme structure on `A'` as in
`existsUnique_grpObj_coveringOver`, there are `n > 0` and a surjective homomorphism
`g : A ⟶ A'` with `g ≫ p = n_A`. This is `exists_surjective_isMonHom_comp_eq_mulN` with its
hypothesis (the multiplications `n_A` are surjective) discharged by `mulNIsogeny_of_pos`.

SGA states this for every isogeny `A' ⟶ A`; only the étale ones, which are the ones used for
`π₁(A)`, are covered here. -/
theorem exists_surjective_isMonHom_coveringOver_comp_eq_mulN (o : Spec (.of k) ⟶ Y.left)
    (ho : o ≫ Y.hom = unitSection A) (G : GrpObj (coveringOver A Y))
    (hG1 : G.one = coveringUnit o ho)
    (hGp : @IsMonHom _ _ _ _ _ G.toMonObj _ (coveringHom A Y)) :
    ∃ n : ℕ, 0 < n ∧ ∃ g : A ⟶ coveringOver A Y,
      @IsMonHom _ _ _ _ _ _ G.toMonObj g ∧ g ≫ coveringHom A Y = mulN A n ∧
        Surjective g.left :=
  exists_surjective_isMonHom_comp_eq_mulN (fun _ hn ↦ (mulNIsogeny_of_pos A hn).2) o ho G hG1 hGp

end Covering

section Weil

/-! ### Weil's results on the structure of `K_n` and `T_ℓ(A)` -/

variable {k : Type u} [Field k] [IsAlgClosed k] (A : Over (Spec (.of k))) [GrpObj A]
  [IsProper A.hom] [Smooth A.hom] [ConnectedSpace A.left]

/-- XI.2 (recalled by SGA after XI.2.1): for an abelian variety `A` of dimension `g` over an
algebraically closed field and `n > 0`, the kernel `ₙA` of multiplication by `n`
(`CategoryTheory.GrpObj.torsion`, the fibre of `n_A` at the origin, with its group-scheme
structure) is a finite group scheme over `k` of degree `n^{2g}`, whether or not `n` is prime to
the characteristic. This is Tag 03RP (5) of Axiom's Stacks library. SGA's assertion for abelian
schemes over a base is not covered. -/
theorem isFiniteLocallyFreeOfRank_torsion_hom {n : ℕ} (hn : 0 < n) :
    haveI := isCommMonObj_of_smooth A
    Stacks.Morphisms.IsFiniteLocallyFreeOfRank (GrpObj.torsion A (n : ℤ)).X.hom
      (n ^ (2 * Stacks.Groupoids.abelianVarietyDimension A)) := by
  have := isCommMonObj_of_smooth A
  have := isAbelianVariety_of_smooth A
  simpa only [Int.natAbs_natCast] using
    Stacks.Groupoids.isFiniteLocallyFreeOfRank_torsion k A n (Nat.cast_ne_zero.mpr hn.ne')

/-- XI.2 a) (Weil; recalled by SGA after XI.2.1), first half: for an abelian variety `A` of
dimension `g` over an algebraically closed field `k` and `n` prime to the characteristic of `k`
(i.e. invertible in `k`), `K_n` is a free `ℤ/nℤ`-module of rank `2g`. Stated as an isomorphism of
groups `K_n ≅ (ℤ/nℤ)^{2g}`, `K_n` being written additively (such an isomorphism is
`ℤ/nℤ`-linear). This is Tag 03RP (7) of Axiom's Stacks library. -/
theorem nonempty_torsionPoints_addEquiv {n : ℕ} (hn : (n : k) ≠ 0) :
    haveI := isCommMonObj_of_smooth A
    Nonempty (Additive (torsionPoints A n) ≃+
      (Fin (2 * Stacks.Groupoids.abelianVarietyDimension A) → ZMod n)) := by
  have := isCommMonObj_of_smooth A
  have := isAbelianVariety_of_smooth A
  obtain ⟨e⟩ := Stacks.Groupoids.nonempty_torsionBy_addEquiv_of_isUnit k A n
    (isUnit_iff_ne_zero.mpr hn)
  exact Nonempty.intro ((torsionPointsAddEquiv A n).trans e)

/-- XI.2 a) (Weil; recalled by SGA after XI.2.1), second half: for an abelian variety `A` of
dimension `g` over an algebraically closed field `k` and a prime number `ℓ` different from the
characteristic of `k`, `T_ℓ(A)` is a free `ℤ_ℓ`-module of rank `2g`. The `ℤ_ℓ`-module structure
of `T_ℓ(A)` (written additively) is `tateModuleAtModule`. This is
`Stacks.Groupoids.nonempty_linearEquiv_tateModule` of Axiom's Stacks library. -/
theorem nonempty_tateModuleAt_linearEquiv {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : (ℓ : k) ≠ 0) :
    haveI := isCommMonObj_of_smooth A
    letI := tateModuleAtModule A ℓ
    Nonempty (Additive (tateModuleAt A ℓ) ≃ₗ[ℤ_[ℓ]]
      (Fin (2 * Stacks.Groupoids.abelianVarietyDimension A) → ℤ_[ℓ])) := by
  have := isCommMonObj_of_smooth A
  have := isAbelianVariety_of_smooth A
  obtain ⟨e⟩ := Stacks.Groupoids.nonempty_linearEquiv_tateModule A ℓ (isUnit_iff_ne_zero.mpr hℓ)
  exact Nonempty.intro (((tateModuleAtAddEquiv A ℓ).linearEquiv ℤ_[ℓ]).trans e)

/-- XI.2 b) (Weil; recalled by SGA after XI.2.1): for an abelian variety `A` of dimension `g`
over an algebraically closed field `k` of characteristic `p > 0`, there is `ν ≤ g` such that, for
every power `n = p^m` of `p`, `K_n` is a free `ℤ/nℤ`-module of rank `ν`, and `T_p(A)` is a free
`ℤ_p`-module of rank `ν`. `K_n` is written additively and "free of rank `ν`" is stated as an
isomorphism of groups with `(ℤ/nℤ)^ν` (it is `ℤ/nℤ`-linear); the `ℤ_p`-module structure of
`T_p(A)` is `tateModuleAtModule`. The first part is Tag 03RP (8) of Axiom's Stacks library, the
second follows from it and the divisibility of `A(k)` by
`Stacks.AbelianGroup.nonempty_linearEquiv_tateModule`. -/
theorem exists_torsionPoints_char_pow_addEquiv (p : ℕ) [Fact p.Prime] [CharP k p] :
    haveI := isCommMonObj_of_smooth A
    letI := tateModuleAtModule A p
    ∃ ν ≤ Stacks.Groupoids.abelianVarietyDimension A,
      (∀ m : ℕ, Nonempty (Additive (torsionPoints A (p ^ m)) ≃+ (Fin ν → ZMod (p ^ m)))) ∧
      Nonempty (Additive (tateModuleAt A p) ≃ₗ[ℤ_[p]] (Fin ν → ℤ_[p])) := by
  have := isCommMonObj_of_smooth A
  have := isAbelianVariety_of_smooth A
  obtain ⟨ν, hν, h⟩ := Stacks.Groupoids.exists_torsionBy_char_pow_addEquiv k A p
    (Fact.out : p.Prime).pos
  obtain ⟨e⟩ := Stacks.AbelianGroup.nonempty_linearEquiv_tateModule
    (Stacks.Groupoids.exists_nsmul_eq_point A p) h
  exact ⟨ν, hν, fun m ↦ (h m).map fun e ↦ (torsionPointsAddEquiv A (p ^ m)).trans e,
    ⟨((tateModuleAtAddEquiv A p).linearEquiv ℤ_[p]).trans e⟩⟩

end Weil

end SGA.SGA1.ExposeXI
