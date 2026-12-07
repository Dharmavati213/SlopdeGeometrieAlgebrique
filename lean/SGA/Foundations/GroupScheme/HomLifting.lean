/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.Tactic.Group
import SGA.Foundations.GroupScheme.LowDegreeCochains

/-!
# Lifting homomorphisms of group functors

Let `1 → M → E → Q` be an exact sequence of group functors with `M` commutative, and `f : H ⟶ Q` a homomorphism which lifts
to a map of functors `H → E`. Then `H` acts on `M`.

* `HomLiftingData`: the sequence, `f`, and the action of `H` on `M` (a `H`-`O`-module).
* `HomLiftingData.MapLift`: a lift of `f` to a map of functors.
* `HomLiftingData.defect`: the cocycle of degree 2 which measures how far a lift is from a homomorphism.
* `HomLiftingData.obstruction`: its class in `H²(H, M)`. It does not depend on the lift (`obstruction_eq`), and it vanishes
  if and only if `f` lifts to a homomorphism (`obstruction_eq_zero_iff`).
* `HomLiftingData.diff`: the difference of two lifts. For homomorphisms it is a cocycle, and every cocycle occurs
  (`isHom_twist_iff`). Its class in `H¹(H, M)` is zero if and only if the two lifts are conjugate by a section of `M`
  (`toCohomology_diff_eq_zero_iff`).
* `HomLiftingData.conj_eq_conj_iff`: two sections of `M` give the same conjugate of a homomorphism if and only if their
  difference is invariant.

## References

* SGA 3, Exposé III, 1.2.
-/

universe t w v u

open CategoryTheory Opposite Limits CategoryTheory.GModule

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] {O : Cᵒᵖ ⥤ RingCat.{w}}

/-- A homomorphism of group functors `f : H ⟶ Q` and an exact sequence of group functors `1 → M → E → Q`, with `M` commutative,
such that every point of `E` over `f(h)` acts on `M` by conjugation as `h` does. -/
structure HomLiftingData (H E Q : Cᵒᵖ ⥤ GrpCat.{w}) (M : GModule.{t} O H) where
  /-- The homomorphism from `E` to `Q`. -/
  v : E ⟶ Q
  /-- The homomorphism which we want to lift. -/
  f : H ⟶ Q
  /-- The map from `M` to `E`. -/
  j (U : Cᵒᵖ) : M.module.obj U → E.obj U
  map_j {U V : Cᵒᵖ} (φ : U ⟶ V) (m : M.module.obj U) : (E.map φ).hom (j U m) = j V (M.module.restrictₛₗ φ m)
  j_add (U : Cᵒᵖ) (m n : M.module.obj U) : j U (m + n) = j U m * j U n
  j_injective (U : Cᵒᵖ) : Function.Injective (j U)
  v_eq_one_iff (U : Cᵒᵖ) (e : E.obj U) : (v.app U).hom e = 1 ↔ ∃ m, j U m = e
  conj (U : Cᵒᵖ) (h : H.obj U) (e : E.obj U) (he : (v.app U).hom e = (f.app U).hom h) (m : M.module.obj U) :
    e * j U m * e⁻¹ = j U (h • m)

namespace HomLiftingData

variable {H E Q : Cᵒᵖ ⥤ GrpCat.{w}} {M : GModule.{t} O H} (L : HomLiftingData H E Q M)

lemma map_map_hom {F F' : Cᵒᵖ ⥤ GrpCat.{w}} (α : F ⟶ F') {U V : Cᵒᵖ} (φ : U ⟶ V) (x : F.obj U) :
    (α.app V).hom ((F.map φ).hom x) = (F'.map φ).hom ((α.app U).hom x) :=
  congr($(α.naturality φ).hom x)

@[simp] lemma j_zero (U : Cᵒᵖ) : L.j U 0 = 1 := by
  have h := L.j_add U 0 0
  rw [add_zero] at h
  exact left_eq_mul.mp h

lemma j_neg (U : Cᵒᵖ) (m : M.module.obj U) : L.j U (-m) = (L.j U m)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← L.j_add, neg_add_cancel, j_zero]

lemma j_sub (U : Cᵒᵖ) (m n : M.module.obj U) : L.j U (m - n) = L.j U m * (L.j U n)⁻¹ := by
  rw [sub_eq_add_neg, L.j_add, j_neg]

lemma v_j (U : Cᵒᵖ) (m : M.module.obj U) : (L.v.app U).hom (L.j U m) = 1 := (L.v_eq_one_iff U _).mpr ⟨m, rfl⟩

/-- The point of `M` defined by a point of `E` which is trivial in `Q`. -/
noncomputable def log (U : Cᵒᵖ) (e : E.obj U) (he : (L.v.app U).hom e = 1) : M.module.obj U :=
  ((L.v_eq_one_iff U e).mp he).choose

@[simp] lemma j_log (U : Cᵒᵖ) (e : E.obj U) (he : (L.v.app U).hom e = 1) : L.j U (L.log U e he) = e :=
  ((L.v_eq_one_iff U e).mp he).choose_spec

/-- A lift of `f` to a map of functors, not necessarily a homomorphism. -/
@[ext]
structure MapLift where
  /-- The lift. -/
  toFun (U : Cᵒᵖ) : H.obj U → E.obj U
  map_toFun {U V : Cᵒᵖ} (φ : U ⟶ V) (h : H.obj U) : (E.map φ).hom (toFun U h) = toFun V ((H.map φ).hom h)
  v_toFun (U : Cᵒᵖ) (h : H.obj U) : (L.v.app U).hom (toFun U h) = (L.f.app U).hom h

variable {L}

namespace MapLift

/-- The lift is a homomorphism. -/
def IsHom (s : L.MapLift) : Prop := ∀ (U : Cᵒᵖ) (x y : H.obj U), s.toFun U (x * y) = s.toFun U x * s.toFun U y

/-- A lift which is a homomorphism, as a morphism of group functors. -/
def toHom (s : L.MapLift) (hs : s.IsHom) : H ⟶ E where
  app U := GrpCat.ofHom (MonoidHom.mk' (s.toFun U) (hs U))
  naturality U V φ := by
    ext x
    exact (s.map_toFun φ x).symm

@[simp] lemma toHom_app (s : L.MapLift) (hs : s.IsHom) (U : Cᵒᵖ) (x : H.obj U) :
    ((s.toHom hs).app U).hom x = s.toFun U x := rfl

lemma toHom_comp (s : L.MapLift) (hs : s.IsHom) : s.toHom hs ≫ L.v = L.f := by
  ext U x
  exact s.v_toFun U x

/-- A morphism of group functors which lifts `f`, as a lift. -/
def ofHom (s : H ⟶ E) (hs : s ≫ L.v = L.f) : L.MapLift where
  toFun U x := (s.app U).hom x
  map_toFun φ h := (map_map_hom s φ h).symm
  v_toFun U h := congr(($hs).app U |>.hom h)

lemma isHom_ofHom (s : H ⟶ E) (hs : s ≫ L.v = L.f) : (ofHom s hs).IsHom := fun U x y ↦ map_mul (s.app U).hom x y

lemma conj (s : L.MapLift) (U : Cᵒᵖ) (h : H.obj U) (m : M.module.obj U) :
    s.toFun U h * L.j U m * (s.toFun U h)⁻¹ = L.j U (h • m) :=
  L.conj U h _ (s.v_toFun U h) m

lemma mul_j (s : L.MapLift) (U : Cᵒᵖ) (h : H.obj U) (m : M.module.obj U) :
    s.toFun U h * L.j U m = L.j U (h • m) * s.toFun U h := by
  rw [← s.conj, inv_mul_cancel_right]

end MapLift

section Defect

variable (s : L.MapLift)

lemma v_defect (U : Cᵒᵖ) (x y : H.obj U) :
    (L.v.app U).hom (s.toFun U (x * y) * (s.toFun U y)⁻¹ * (s.toFun U x)⁻¹) = 1 := by
  simp only [map_mul, map_inv, s.v_toFun]
  group

/-- The cochain of degree 2 which measures how far a lift is from a homomorphism:
`D s (x, y) = s(xy) s(y)⁻¹ s(x)⁻¹`. -/
noncomputable def defect : globalMaps (groupPower H 2) M.module :=
  ⟨fun U g ↦ L.log U _ (v_defect s U (g 0) (g 1)), fun U V φ g ↦ by
    refine L.j_injective V ?_
    rw [← L.map_j, j_log, j_log]
    simp only [map_mul, map_inv, s.map_toFun]
    rfl⟩

lemma j_defect (U : Cᵒᵖ) (x y : H.obj U) :
    L.j U ((defect s).1 U ![x, y]) = s.toFun U (x * y) * (s.toFun U y)⁻¹ * (s.toFun U x)⁻¹ :=
  L.j_log U _ (v_defect s U x y)

lemma fin_two_eta {X : Type*} (g : Fin 2 → X) : g = ![g 0, g 1] := by
  ext i; fin_cases i <;> rfl

lemma fin_three_eta {X : Type*} (g : Fin 3 → X) : g = ![g 0, g 1, g 2] := by
  ext i; fin_cases i <;> rfl

lemma fin_one_eta {X : Type*} (g : Fin 1 → X) : g = ![g 0] := by
  ext i; fin_cases i; rfl

/-- The defect of a lift is a cocycle. -/
lemma defect_mem_cocycles : defect s ∈ M.cocycles 2 := by
  refine M.mem_cocycles.mpr (Subtype.ext (funext fun U ↦ funext fun g ↦ ?_))
  rw [fin_three_eta g]
  generalize g 0 = x, g 1 = y, g 2 = z
  refine L.j_injective U ?_
  refine (congrArg (L.j U) (GroupCochain.d_two_apply ((defect s).1 U) x y z)).trans ?_
  have h : x • (defect s).1 U ![y, z] - (defect s).1 U ![x * y, z] + (defect s).1 U ![x, y * z] -
      (defect s).1 U ![x, y] = x • (defect s).1 U ![y, z] + (-(defect s).1 U ![x, y] +
        (-(defect s).1 U ![x * y, z] + (defect s).1 U ![x, y * z])) := by abel
  rw [h, L.j_add, L.j_add, L.j_add, ← s.conj, j_neg, j_neg, j_defect, j_defect, j_defect, j_defect]
  refine Eq.trans ?_ (L.j_zero U).symm
  simp [_root_.mul_assoc]

/-- A lift is a homomorphism if and only if its defect is zero. -/
lemma isHom_iff : s.IsHom ↔ defect s = 0 := by
  constructor
  · intro h
    refine Subtype.ext (funext fun U ↦ funext fun g ↦ ?_)
    rw [fin_two_eta g]
    refine L.j_injective U ?_
    rw [j_defect, h]
    refine Eq.trans ?_ (L.j_zero U).symm
    simp
  · intro h U x y
    have h' := j_defect s U x y
    rw [h] at h'
    have h'' : s.toFun U (x * y) * (s.toFun U y)⁻¹ * (s.toFun U x)⁻¹ = 1 := h'.symm.trans (L.j_zero U)
    rwa [mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at h''

/-- The lift `c · s`, for a cochain `c` of degree 1: `(c · s)(x) = c(x) s(x)`. -/
def twist (c : globalMaps (groupPower H 1) M.module) : L.MapLift where
  toFun U x := L.j U (c.1 U ![x]) * s.toFun U x
  map_toFun {U V} φ h := by
    rw [map_mul, s.map_toFun, L.map_j, c.2 φ]
    exact congrArg (fun z ↦ L.j V (c.1 V z) * s.toFun V ((H.map φ).hom h)) (fin_one_eta _)
  v_toFun U h := by rw [map_mul, v_j, _root_.one_mul, s.v_toFun]

lemma twist_toFun (c : globalMaps (groupPower H 1) M.module) (U : Cᵒᵖ) (x : H.obj U) :
    (twist s c).toFun U x = L.j U (c.1 U ![x]) * s.toFun U x := rfl

lemma twist_zero : twist s 0 = s := by
  refine MapLift.ext (funext fun U ↦ funext fun x ↦ ?_)
  refine (congrArg (· * _) (L.j_zero U)).trans (_root_.one_mul _)

lemma twist_add (c c' : globalMaps (groupPower H 1) M.module) : twist s (c + c') = twist (twist s c') c := by
  refine MapLift.ext (funext fun U ↦ funext fun x ↦ ?_)
  exact (congrArg (· * _) (L.j_add U _ _)).trans (_root_.mul_assoc _ _ _)

lemma v_diff (s s' : L.MapLift) (U : Cᵒᵖ) (x : H.obj U) :
    (L.v.app U).hom (s'.toFun U x * (s.toFun U x)⁻¹) = 1 := by
  rw [map_mul, map_inv, s.v_toFun, s'.v_toFun, mul_inv_cancel]

/-- The difference of two lifts. -/
noncomputable def diff (s s' : L.MapLift) : globalMaps (groupPower H 1) M.module :=
  ⟨fun U g ↦ L.log U (s'.toFun U (g 0) * (s.toFun U (g 0))⁻¹) (v_diff s s' U (g 0)), fun U V φ g ↦ by
    refine L.j_injective V ?_
    rw [← L.map_j, j_log, j_log, map_mul, map_inv, s.map_toFun, s'.map_toFun]
    rfl⟩

lemma j_diff (s s' : L.MapLift) (U : Cᵒᵖ) (x : H.obj U) :
    L.j U ((diff s s').1 U ![x]) = s'.toFun U x * (s.toFun U x)⁻¹ :=
  L.j_log U _ (v_diff s s' U x)

lemma twist_diff (s s' : L.MapLift) : twist s (diff s s') = s' := by
  refine MapLift.ext (funext fun U ↦ funext fun x ↦ ?_)
  rw [twist_toFun, j_diff, inv_mul_cancel_right]

/-- The lifts of `f` to maps are a principal homogeneous set under the cochains of degree 1, if there are any. -/
lemma twist_eq_iff (s s' : L.MapLift) (c : globalMaps (groupPower H 1) M.module) : twist s c = s' ↔ c = diff s s' := by
  refine ⟨?_, fun h ↦ h ▸ twist_diff s s'⟩
  rintro rfl
  refine Subtype.ext (funext fun U ↦ funext fun g ↦ ?_)
  rw [fin_one_eta g]
  refine L.j_injective U ?_
  rw [j_diff, twist_toFun, mul_inv_cancel_right]

lemma diff_twist (c : globalMaps (groupPower H 1) M.module) : diff s (twist s c) = c :=
  ((twist_eq_iff s _ c).mp rfl).symm

lemma diff_add_diff (s s' s'' : L.MapLift) : diff s s'' = diff s' s'' + diff s s' := by
  rw [eq_comm, ← twist_eq_iff, twist_add, twist_diff, twist_diff]

/-- The defects of two lifts differ by a coboundary. -/
lemma defect_twist (c : globalMaps (groupPower H 1) M.module) : defect (twist s c) = defect s - M.globalD 1 c := by
  refine Subtype.ext (funext fun U ↦ funext fun g ↦ ?_)
  rw [fin_two_eta g]
  generalize g 0 = x, g 1 = y
  refine L.j_injective U ?_
  refine (j_defect _ U x y).trans ?_
  have h₁ : (defect s - M.globalD 1 c).1 U ![x, y] =
      c.1 U ![x * y] + ((defect s).1 U ![x, y] + (-(x • c.1 U ![y]) + -c.1 U ![x])) := by
    have h := GroupCochain.d_one_apply (c.1 U) x y
    change (defect s).1 U ![x, y] - GroupCochain.d 1 (c.1 U) ![x, y] = _
    rw [h]
    abel
  rw [h₁, L.j_add, L.j_add, L.j_add, j_neg, j_neg, j_defect, ← s.conj]
  simp only [twist_toFun, mul_inv_rev, _root_.mul_assoc, inv_inv, inv_mul_cancel_left]

/-- The lift `c · s` of a homomorphism `s` is a homomorphism if and only if `c` is a cocycle. So the homomorphisms which lift `f`
are a principal homogeneous set under `Z¹(H, M)`, if there are any. -/
lemma isHom_twist_iff (hs : s.IsHom) (c : globalMaps (groupPower H 1) M.module) :
    (twist s c).IsHom ↔ c ∈ M.cocycles 1 := by
  rw [isHom_iff, defect_twist, (isHom_iff s).mp hs, zero_sub, neg_eq_zero, M.mem_cocycles]

lemma diff_mem_cocycles {s s' : L.MapLift} (hs : s.IsHom) (hs' : s'.IsHom) : diff s s' ∈ M.cocycles 1 := by
  rw [← isHom_twist_iff s hs, twist_diff]
  exact hs'

/-- The class in `H²(H, M)` of the defect of a lift. -/
noncomputable def obstruction : (GModule.cohomology.{t} O H 2).obj M :=
  M.toCohomology 1 ⟨defect s, defect_mem_cocycles s⟩

/-- The obstruction does not depend on the lift. -/
theorem obstruction_eq (s s' : L.MapLift) : obstruction s = obstruction s' := by
  refine (M.toCohomology_eq_iff _ _).mpr ⟨-diff s s', ?_⟩
  change defect s' = defect s + M.globalD 1 (-diff s s')
  rw [map_neg, ← sub_eq_add_neg, ← defect_twist, twist_diff]

/-- The obstruction is zero if and only if `f` lifts to a homomorphism. -/
theorem obstruction_eq_zero_iff : obstruction s = 0 ↔ ∃ g : H ⟶ E, g ≫ L.v = L.f := by
  constructor
  · intro h
    obtain ⟨c, hc⟩ := (M.toCohomology_eq_zero_iff _).mp h
    have hc' : M.globalD 1 c = defect s := hc
    refine ⟨(twist s c).toHom ((isHom_iff _).mpr ?_), MapLift.toHom_comp _ _⟩
    rw [defect_twist, hc', sub_self]
  · rintro ⟨g, hg⟩
    rw [obstruction_eq s (MapLift.ofHom g hg)]
    refine (M.toCohomology_eq_zero_iff _).mpr ⟨0, ?_⟩
    rw [map_zero]
    exact ((isHom_iff _).mp (MapLift.isHom_ofHom g hg)).symm

end Defect

section Conj

/-- A global section of `M`, as a cochain of degree 0. -/
def zeroCochain (m : M.module.globalSectionsSubgroup) : globalMaps (groupPower H 0) M.module :=
  ⟨fun U _ ↦ m.1 U, fun _ _ φ _ ↦ m.2 φ⟩

lemma zeroCochain_surjective (c : globalMaps (groupPower H 0) M.module) : ∃ m, zeroCochain m = c := by
  refine ⟨⟨fun U ↦ c.1 U default, fun U V φ ↦ ?_⟩, Subtype.ext (funext fun U ↦ funext fun g ↦ ?_)⟩
  · refine (c.2 φ default).trans (congrArg (c.1 V) (Subsingleton.elim _ _))
  · exact congrArg (c.1 U) (Subsingleton.elim _ _)

/-- The lift deduced from `s` by the inner automorphism defined by a global section `m` of `M`. -/
def conjLift (m : M.module.globalSectionsSubgroup) (s : L.MapLift) : L.MapLift where
  toFun U x := L.j U (m.1 U) * s.toFun U x * (L.j U (m.1 U))⁻¹
  map_toFun φ x := by rw [map_mul, map_mul, map_inv, L.map_j, m.2 φ, s.map_toFun]
  v_toFun U x := by rw [map_mul, map_mul, map_inv, v_j, inv_one, _root_.mul_one, _root_.one_mul, s.v_toFun]

/-- A conjugate by a section of `M` is a twist by a coboundary. -/
lemma conjLift_eq_twist (m : M.module.globalSectionsSubgroup) (s : L.MapLift) :
    conjLift m s = twist s (M.globalD 0 (zeroCochain (-m))) := by
  refine MapLift.ext (funext fun U ↦ funext fun x ↦ ?_)
  have h₁ : (M.globalD 0 (zeroCochain (-m))).1 U ![x] = m.1 U + -(x • m.1 U) := by
    refine (GroupCochain.d_zero_apply _ _).trans ?_
    change x • (-m.1 U) - -(m.1 U) = _
    rw [smul_neg]
    abel
  rw [twist_toFun, h₁, L.j_add, j_neg, ← s.conj]
  change L.j U (m.1 U) * s.toFun U x * (L.j U (m.1 U))⁻¹ = _
  simp only [mul_inv_rev, inv_inv, _root_.mul_assoc, inv_mul_cancel, _root_.mul_one]

lemma isHom_conjLift (m : M.module.globalSectionsSubgroup) {s : L.MapLift} (hs : s.IsHom) : (conjLift m s).IsHom := by
  intro U x y
  change _ * s.toFun U (x * y) * _ = _ * s.toFun U x * _ * (_ * s.toFun U y * _)
  rw [hs]
  simp only [_root_.mul_assoc, inv_mul_cancel_left]

/-- Two homomorphisms which lift `f` have difference zero in `H¹(H, M)` if and only if they are conjugate by a global section
of `M`. -/
theorem toCohomology_diff_eq_zero_iff {s s' : L.MapLift} (hs : s.IsHom) (hs' : s'.IsHom) :
    M.toCohomology 0 ⟨diff s s', diff_mem_cocycles hs hs'⟩ = 0 ↔ ∃ m, conjLift m s = s' := by
  rw [M.toCohomology_eq_zero_iff]
  constructor
  · rintro ⟨c, hc⟩
    obtain ⟨m, rfl⟩ := zeroCochain_surjective c
    refine ⟨-m, ?_⟩
    rw [conjLift_eq_twist, neg_neg, twist_eq_iff]
    exact hc
  · rintro ⟨m, hm⟩
    refine ⟨zeroCochain (-m), ?_⟩
    rw [conjLift_eq_twist, twist_eq_iff] at hm
    exact hm

/-- Every class in `H¹(H, M)` is the difference of a given homomorphism which lifts `f` with another one. -/
theorem exists_toCohomology_diff {s : L.MapLift} (hs : s.IsHom) (c : (GModule.cohomology.{t} O H 1).obj M) :
    ∃ (s' : L.MapLift) (hs' : s'.IsHom), M.toCohomology 0 ⟨diff s s', diff_mem_cocycles hs hs'⟩ = c := by
  obtain ⟨z, rfl⟩ := M.toCohomology_surjective 0 c
  refine ⟨twist s z.1, (isHom_twist_iff s hs _).mpr z.2, congrArg _ (Subtype.ext ?_)⟩
  exact diff_twist s z.1

/-- Two homomorphisms which lift `f` have the same difference in `H¹(H, M)` with a third one if and only if they are conjugate by
a global section of `M`. -/
theorem toCohomology_diff_eq_iff {s s' s'' : L.MapLift} (hs : s.IsHom) (hs' : s'.IsHom) (hs'' : s''.IsHom) :
    M.toCohomology 0 ⟨diff s s', diff_mem_cocycles hs hs'⟩ = M.toCohomology 0 ⟨diff s s'', diff_mem_cocycles hs hs''⟩ ↔
      ∃ m, conjLift m s' = s'' := by
  rw [← toCohomology_diff_eq_zero_iff hs' hs'']
  have h : (⟨diff s s'', diff_mem_cocycles hs hs''⟩ : M.cocycles 1) =
      ⟨diff s' s'', diff_mem_cocycles hs' hs''⟩ + ⟨diff s s', diff_mem_cocycles hs hs'⟩ :=
    Subtype.ext (diff_add_diff s s' s'')
  rw [h, map_add, right_eq_add]

/-- Two global sections `m`, `m'` of `M` give the same conjugate of `s` if and only if `m - m'` is invariant under `H`. -/
theorem conj_eq_conj_iff (m m' : M.module.globalSectionsSubgroup) (s : L.MapLift) :
    conjLift m s = conjLift m' s ↔ ∀ (U : Cᵒᵖ) (h : H.obj U), h • (m - m').1 U = (m - m').1 U := by
  rw [conjLift_eq_twist, conjLift_eq_twist, twist_eq_iff, diff_twist]
  have key : M.globalD 0 (zeroCochain (-m)) = M.globalD 0 (zeroCochain (-m')) ↔ M.globalD 0 (zeroCochain (m - m')) = 0 := by
    have h : zeroCochain (H := H) (m - m') = zeroCochain (-m') - zeroCochain (-m) := by
      refine Subtype.ext (funext fun U ↦ funext fun _ ↦ ?_)
      change m.1 U - m'.1 U = -m'.1 U - -m.1 U
      abel
    rw [h, map_sub, sub_eq_zero, eq_comm]
  rw [key]
  constructor
  · intro h U x
    have h' : GroupCochain.d 0 ((zeroCochain (H := H) (m - m')).1 U) ![x] = 0 := congrArg (fun c ↦ c.1 U ![x]) h
    rw [GroupCochain.d_zero_apply] at h'
    exact sub_eq_zero.mp h'
  · intro h
    refine Subtype.ext (funext fun U ↦ funext fun g ↦ ?_)
    refine (GroupCochain.d_zero_apply _ _).trans ?_
    exact sub_eq_zero.mpr (h U (g 0))

end Conj

end HomLiftingData

end CategoryTheory
