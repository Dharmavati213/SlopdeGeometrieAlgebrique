/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXI.SerreSurfacePoint

/-!
# Serre's surface: functions near the base locus (SGA 1, XI.3)

On the Fermat surface `F : xⁿ + yⁿ + zⁿ + tⁿ = 0` we work on the open set `W : z t ≠ 0`, which
contains the base locus `x = y = 0` and is stable under `μ_n(k)`. Write `a = x/z`, `b = y/z`,
`d = t/z` and `d' = z/t` for the functions on `W`, and `I = (a, b)`.

* `exists_eq_eval₂`: every function on `W` is `d'ᵐ P(a, b, 1, d)` for a polynomial `P`.
* `exists_sub_cst_mem`: every function on `W` is congruent modulo `I` to `d'ᴺ Q(d)` for a
  polynomial `Q` in one variable.
* `exists_sub_cst_eq`: for an invariant function `s` there are a constant `c` and invariant
  functions `β₁, β₂` with `s - c = u β₁ + v β₂`, where `u = x t²/z³ = a d²` and `v = y t/z² = b d`.

The last statement says that `u, v` generate the ideal of the orbit `x = y = 0` in the ring of
invariant functions on `W`; `SerreSurfaceParameters` descends it to the quotient `V`.

Functions on `W` are handled as fractions `Proj.fracSection`, and identities between them are
checked through their values `ev x` in the localizations of the coordinate ring.
-/

universe u

open CategoryTheory AlgebraicGeometry MvPolynomial

noncomputable section

namespace SGA.SGA1.ExposeXI.SerreSurface

open FermatHypersurface ExposeV

variable {k : Type u} [Field k] {n : ℕ}

section Chart

variable (k n) in
/-- The open set `z t ≠ 0` of the Fermat surface. -/
abbrev chartW : (hypersurface k 4 n).Opens := Proj.basicOpen (Gr k 4 n) (coord vz * coord vt)

lemma chartW_le_z : chartW k n ≤ Proj.basicOpen (Gr k 4 n) (coord vz) :=
  (Proj.basicOpen_mul _ _ _).trans_le inf_le_left

lemma chartW_le_t : chartW k n ≤ Proj.basicOpen (Gr k 4 n) (coord vt) :=
  (Proj.basicOpen_mul _ _ _).trans_le inf_le_right

lemma zt_mem : (coord vz * coord vt : Coord k 4 n) ∈ Gr k 4 n 2 :=
  SetLike.mul_mem_graded (coord_mem vz) (coord_mem vt)

/-- The ring of functions on `W`. -/
abbrev Fun : Type u := Γ(hypersurface k 4 n, chartW k n)

/-- The point of `Proj` underlying a point of `W`. -/
abbrev pt (x : chartW k n) : ProjectiveSpectrum (Gr k 4 n) := x.1

/-- The localization of the coordinate ring at a point. -/
abbrev Loc (x : chartW k n) : Type u :=
  Localization (pt x).asHomogeneousIdeal.toIdeal.primeCompl

lemma mem_primeCompl (x : chartW k n) {b : Coord k 4 n} (h : x.1 ∈ Proj.basicOpen (Gr k 4 n) b) :
    b ∈ (pt x).asHomogeneousIdeal.toIdeal.primeCompl :=
  h

/-- The value of a function on `W` at a point `x`, in the localization of the coordinate ring. -/
def ev (x : chartW k n) : Fun (k := k) (n := n) →+* Loc x where
  toFun s := (s.1 x).val
  map_one' := Proj.val_one_apply x
  map_mul' s t := Proj.val_mul_apply s t x
  map_zero' := HomogeneousLocalization.val_zero
  map_add' _ _ := HomogeneousLocalization.val_add _ _

lemma ext_ev {s t : Fun (k := k) (n := n)} (h : ∀ x, ev x s = ev x t) : s = t :=
  Proj.section_ext _ h

lemma ev_fracSection (x : chartW k n) {d : ℕ} {a b : Coord k 4 n} (ha : a ∈ Gr k 4 n d)
    (hb : b ∈ Gr k 4 n d) (hW : chartW k n ≤ Proj.basicOpen _ b) :
    ev x (Proj.fracSection _ ha hb _ hW) =
      (Localization.mk a ⟨b, mem_primeCompl x (hW x.2)⟩ : Loc x) :=
  rfl

/-- `1/z` at a point of `W`. -/
def wz (x : chartW k n) : Loc x := Localization.mk 1 ⟨coord vz, mem_primeCompl x (chartW_le_z x.2)⟩

/-- `1/t` at a point of `W`. -/
def wt (x : chartW k n) : Loc x := Localization.mk 1 ⟨coord vt, mem_primeCompl x (chartW_le_t x.2)⟩

lemma mk_eq_mul_wz (x : chartW k n) (a : Coord k 4 n) :
    (Localization.mk a ⟨coord vz, mem_primeCompl x (chartW_le_z x.2)⟩ : Loc x) =
      algebraMap (Coord k 4 n) (Loc x) a * wz x := by
  rw [wz, ← Localization.mk_one_eq_algebraMap, Localization.mk_mul, one_mul, mul_one]

lemma mk_eq_mul_wt (x : chartW k n) (a : Coord k 4 n) :
    (Localization.mk a ⟨coord vt, mem_primeCompl x (chartW_le_t x.2)⟩ : Loc x) =
      algebraMap (Coord k 4 n) (Loc x) a * wt x := by
  rw [wt, ← Localization.mk_one_eq_algebraMap, Localization.mk_mul, one_mul, mul_one]

lemma z_mul_wz (x : chartW k n) : algebraMap (Coord k 4 n) (Loc x) (coord vz) * wz x = 1 := by
  rw [← mk_eq_mul_wz]
  exact Localization.mk_self_mk _ (mem_primeCompl x (chartW_le_z x.2))

lemma t_mul_wt (x : chartW k n) : algebraMap (Coord k 4 n) (Loc x) (coord vt) * wt x = 1 := by
  rw [← mk_eq_mul_wt]
  exact Localization.mk_self_mk _ (mem_primeCompl x (chartW_le_t x.2))

/-- The fraction `a / z` on `W`, for `a` of degree one. -/
def overZ {a : Coord k 4 n} (ha : a ∈ Gr k 4 n 1) : Fun (k := k) (n := n) :=
  Proj.fracSection _ ha (coord_mem vz) _ chartW_le_z

lemma ev_overZ (x : chartW k n) {a : Coord k 4 n} (ha : a ∈ Gr k 4 n 1) :
    ev x (overZ ha) = algebraMap (Coord k 4 n) (Loc x) a * wz x :=
  mk_eq_mul_wz x a

lemma smul_z_mem (c : k) : (c • coord vz : Coord k 4 n) ∈ Gr k 4 n 1 :=
  Submodule.smul_mem _ _ (coord_mem vz)

/-- The constant functions. -/
def cst : k →+* Fun (k := k) (n := n) where
  toFun c := overZ (smul_z_mem c)
  map_one' := ext_ev fun x ↦ by
    rw [ev_overZ, one_smul, z_mul_wz, map_one]
  map_mul' c c' := ext_ev fun x ↦ by
    rw [map_mul, ev_overZ, ev_overZ, ev_overZ, Algebra.smul_def, Algebra.smul_def,
      Algebra.smul_def, map_mul, map_mul, map_mul, map_mul, map_mul]
    linear_combination (-(algebraMap (Coord k 4 n) (Loc x) (algebraMap k _ c) *
      algebraMap (Coord k 4 n) (Loc x) (algebraMap k _ c') *
      (algebraMap (Coord k 4 n) (Loc x) (coord vz) * wz x))) * z_mul_wz x
  map_zero' := ext_ev fun x ↦ by
    rw [ev_overZ, zero_smul, map_zero, map_zero, zero_mul]
  map_add' c c' := ext_ev fun x ↦ by
    rw [map_add, ev_overZ, ev_overZ, ev_overZ, add_smul, map_add, add_mul]

lemma ev_cst (x : chartW k n) (c : k) :
    ev x (cst c) = algebraMap (Coord k 4 n) (Loc x) (algebraMap k _ c) := by
  change ev x (overZ (smul_z_mem c)) = _
  rw [ev_overZ, Algebra.smul_def, map_mul, mul_assoc, z_mul_wz, mul_one]

/-- The function `a = x/z`. -/
def fa : Fun (k := k) (n := n) := overZ (coord_mem vx)
/-- The function `b = y/z`. -/
def fb : Fun (k := k) (n := n) := overZ (coord_mem vy)
/-- The function `d = t/z`. -/
def fd : Fun (k := k) (n := n) := overZ (coord_mem vt)
/-- The function `d' = z/t`. -/
def fd' : Fun (k := k) (n := n) := Proj.fracSection _ (coord_mem vz) (coord_mem vt) _ chartW_le_t

/-- The functions `xᵢ / z`. -/
def ratioZ (i : Var.{u} 4) : Fun (k := k) (n := n) := overZ (coord_mem i)

lemma ev_fd' (x : chartW k n) :
    ev x fd' = algebraMap (Coord k 4 n) (Loc x) (coord vz) * wt x :=
  mk_eq_mul_wt x _

lemma fd_mul_fd' : (fd : Fun (k := k) (n := n)) * fd' = 1 := ext_ev fun x ↦ by
  rw [map_mul, fd, ev_overZ, ev_fd', map_one]
  linear_combination (algebraMap (Coord k 4 n) (Loc x) (coord vt) * wt x) * z_mul_wz x +
    t_mul_wt x

lemma ratioZ_vz : ratioZ (k := k) (n := n) vz = 1 := ext_ev fun x ↦ by
  rw [ratioZ, ev_overZ, z_mul_wz, map_one]

/-- **Every function on `W` is `d'ᵐ P(x/z, y/z, 1, t/z)`**: the fraction `P / (z t)ᵐ`, for `P` of
degree `2m`. -/
lemma fracSection_eq_eval₂ (m : ℕ) (P : MvPolynomial (Var.{u} 4) k) (hP : P.IsHomogeneous (2 * m))
    (hmem : Ideal.Quotient.mk _ P ∈ Gr k 4 n (2 * m))
    (hden : (coord vz * coord vt : Coord k 4 n) ^ m ∈ Gr k 4 n (2 * m))
    (hW : chartW k n ≤ Proj.basicOpen (Gr k 4 n) ((coord vz * coord vt) ^ m)) :
    Proj.fracSection _ hmem hden _ hW = fd' ^ m * eval₂ cst ratioZ P := ext_ev fun x ↦ by
  set L := Loc x
  set Z := algebraMap (Coord k 4 n) L (coord vz)
  set T := algebraMap (Coord k 4 n) L (coord vt)
  set H := algebraMap (Coord k 4 n) L (Ideal.Quotient.mk _ P)
  set M := (Localization.mk (Ideal.Quotient.mk _ P)
    ⟨(coord vz * coord vt) ^ m, mem_primeCompl x (hW x.2)⟩ : L)
  have hM : M * (Z * T) ^ m = H := by
    simp only [Z, T, H, M, ← map_mul, ← map_pow]
    rw [Localization.mk_eq_mk']
    exact IsLocalization.mk'_spec _ _ _
  have hev : ev x (eval₂ cst ratioZ P) = aeval (fun i ↦ wz x * algebraMap (Coord k 4 n) L
      (coord i)) P := by
    rw [hom_eval₂, aeval_def]
    congr 1
    · exact RingHom.ext fun c ↦ by
        rw [RingHom.comp_apply, ev_cst, ← IsScalarTower.algebraMap_apply]
    · funext i
      rw [ratioZ, ev_overZ, mul_comm]
  have hH : aeval (fun i ↦ algebraMap (Coord k 4 n) L (coord i)) P = H := by
    have h1 : (aeval fun i ↦ algebraMap (Coord k 4 n) L (coord i)) =
        (IsScalarTower.toAlgHom k (Coord k 4 n) L).comp (Ideal.Quotient.mkₐ k _) :=
      MvPolynomial.algHom_ext fun i ↦ by rw [aeval_X]; rfl
    rw [h1]
    rfl
  have h1 : (Z * wz x) ^ m = 1 := by rw [z_mul_wz, one_pow]
  have h2 : (T * wt x) ^ m = 1 := by rw [t_mul_wt, one_pow]
  change M = _
  rw [map_mul, map_pow, ev_fd', hev, aeval_mul_of_isHomogeneous hP, hH]
  linear_combination ((Z * wt x) ^ m * wz x ^ (2 * m)) * hM - (M + M * (Z * wz x) ^ m) * h1 -
    M * (Z * wz x) ^ (2 * m) * h2

lemma chartW_le_pow (m : ℕ) :
    chartW k n ≤ Proj.basicOpen (Gr k 4 n) ((coord vz * coord vt) ^ m) := fun x hx h ↦
  hx (x.isPrime.mem_of_pow_mem m h)

/-- **Every function on `W` is `d'ᵐ P(x/z, y/z, 1, t/z)`** for a polynomial `P`. -/
lemma exists_eq_eval₂ (s : Fun (k := k) (n := n)) :
    ∃ (m : ℕ) (P : MvPolynomial (Var.{u} 4) k), s = fd' ^ m * eval₂ cst ratioZ P := by
  obtain ⟨y, rfl⟩ : ∃ y, Proj.awayToSection (Gr k 4 n) (coord vz * coord vt) y = s :=
    ⟨(Proj.basicOpenIsoAway (Gr k 4 n) (coord vz * coord vt) zt_mem two_pos).inv s, by
      rw [← Proj.basicOpenIsoAway_hom _ _ zt_mem two_pos, Iso.inv_hom_id_apply]⟩
  obtain ⟨m, h, hh, rfl⟩ := HomogeneousLocalization.Away.mk_surjective _ zt_mem y
  have hh' := hh
  obtain ⟨P, hP, rfl⟩ := hh'
  have e : m • 2 = 2 * m := by rw [smul_eq_mul, mul_comm]
  have hP2 : P.IsHomogeneous (2 * m) := e ▸ IndexedProjectiveSpace.mem_grading.mp hP
  have hmem : Ideal.Quotient.mk _ P ∈ Gr k 4 n (2 * m) :=
    HomogeneousIdeal.mk_mem_quotientGrading (IndexedProjectiveSpace.mem_grading.mpr hP2)
  have hden : (coord vz * coord vt : Coord k 4 n) ^ m ∈ Gr k 4 n (2 * m) :=
    e ▸ SetLike.pow_mem_graded m zt_mem
  refine ⟨m, P, Eq.trans ?_ (fracSection_eq_eval₂ m P hP2 hmem hden (chartW_le_pow m))⟩
  have h1 : Proj.fracSection _ hh (SetLike.pow_mem_graded m zt_mem) _ (chartW_le_pow m) =
      (Proj.awayToSection (Gr k 4 n) (coord vz * coord vt)
        (HomogeneousLocalization.Away.mk _ zt_mem m _ hh) : Fun (k := k) (n := n)) := by
    refine Proj.section_ext _ fun x ↦ ?_
    rw [Proj.val_fracSection_apply]
    erw [ProjectiveSpectrum.Proj.awayToSection_apply]
    rw [HomogeneousLocalization.Away.val_mk, Localization.mk_eq_mk', Localization.mk_eq_mk',
      IsLocalization.map_mk']
    rfl
  rw [← h1]
  exact Proj.fracSection_eq _ _ _ _ _ _ _ rfl

/-- `a / b` with scalars: `(c a) / (c' b) = (c / c') (a / b)`. -/
lemma fracSection_smul_smul {d : ℕ} {a b : Coord k 4 n} (c c' : k) (hc' : c' ≠ 0)
    (ha : a ∈ Gr k 4 n d) (hb : b ∈ Gr k 4 n d) (ha' : algebraMap k _ c * a ∈ Gr k 4 n d)
    (hb' : algebraMap k _ c' * b ∈ Gr k 4 n d) (hW : chartW k n ≤ Proj.basicOpen _ b)
    (hW' : chartW k n ≤ Proj.basicOpen _ (algebraMap k _ c' * b)) :
    Proj.fracSection _ ha' hb' _ hW' = cst (c / c') * Proj.fracSection _ ha hb _ hW := by
  change _ = overZ (smul_z_mem _) * _
  rw [overZ, Proj.fracSection_mul]
  refine Proj.fracSection_eq _ _ _ _ _ _ _ ?_
  rw [Algebra.smul_def]
  have h : algebraMap k (Coord k 4 n) (c / c') * algebraMap k _ c' = algebraMap k _ c := by
    rw [← map_mul, div_mul_cancel₀ _ hc']
  linear_combination (-(coord vz * a * b)) * h

end Chart

section Action

variable [NeZero n]

/-- The value in `k` of a root of unity. -/
abbrev rv (ζ : _root_.rootsOfUnity n k) : k := ((ζ : kˣ) : k)

lemma act_preimage_chartW (ζ : _root_.rootsOfUnity n k) :
    act k 4 n ζ ⁻¹ᵁ chartW k n = chartW k n := by
  ext x
  change x ∈ Proj.basicOpen (Gr k 4 n) (scaleCoord (root_pow ζ) (coord vz * coord vt)) ↔ _
  rw [map_mul, scaleCoord_coord, scaleCoord_coord, mul_mul_mul_comm, ← map_mul]
  exact mem_basicOpen_smul (mul_ne_zero (pow_ne_zero _ (root_ne_zero ζ))
    (pow_ne_zero _ (root_ne_zero ζ))) _ x

/-- The action of `ζ` on the functions on `W`. -/
def σ (ζ : _root_.rootsOfUnity n k) : Fun (k := k) (n := n) →+* Fun (k := k) (n := n) :=
  ((act k 4 n ζ).appLE (chartW k n) (chartW k n) (act_preimage_chartW ζ).ge).hom

omit [NeZero n] in
/-- Applying the sections map of a composite, for an abstract scheme. -/
lemma appLE_apply_of_eq {X : Scheme.{u}} {f g h : X ⟶ X} (hfg : h = f ≫ g) (W : X.Opens)
    (e : W ≤ h ⁻¹ᵁ W) (e₁ : W ≤ f ⁻¹ᵁ W) (e₂ : W ≤ g ⁻¹ᵁ W) (s : Γ(X, W)) :
    h.appLE W W e s = f.appLE W W e₁ (g.appLE W W e₂ s) := by
  subst hfg
  rw [← CommRingCat.comp_apply, Scheme.Hom.appLE_comp_appLE]

lemma σ_mul (ζ η : _root_.rootsOfUnity n k) (s : Fun (k := k) (n := n)) :
    σ (ζ * η) s = σ ζ (σ η s) :=
  appLE_apply_of_eq ((isRightAction_act (k := k) (M := 4) (n := n)).map_mul ζ η) _ _ _ _ s

omit [NeZero n] in
lemma mem_one_smul (c : k) (l : Var.{u} 4) :
    algebraMap k (Coord k 4 n) c * coord l ∈ Gr k 4 n 1 := by
  rw [← Algebra.smul_def]
  exact Submodule.smul_mem _ _ (coord_mem l)

omit [NeZero n] in
lemma chartW_le_smul {c : k} (hc : c ≠ 0) {b : Coord k 4 n}
    (h : chartW k n ≤ Proj.basicOpen (Gr k 4 n) b) :
    chartW k n ≤ Proj.basicOpen (Gr k 4 n) (algebraMap k _ c * b) := fun x hx ↦
  (mem_basicOpen_smul hc _ x).2 (h hx)

lemma chartW_le_scale (ζ : _root_.rootsOfUnity n k) {b : Coord k 4 n}
    (hW : chartW k n ≤ Proj.basicOpen (Gr k 4 n) b) :
    chartW k n ≤ Proj.basicOpen (Gr k 4 n) (scaleGraded (root_pow ζ) b) := fun x hx ↦ by
  have h1 : act k 4 n ζ x ∈ chartW k n := (act_preimage_chartW ζ).ge hx
  exact hW h1

/-- The action on a fraction: `ζ · (a / b) = ζ(a) / ζ(b)`. -/
lemma σ_fracSection (ζ : _root_.rootsOfUnity n k) {d : ℕ} {a b : Coord k 4 n}
    (ha : a ∈ Gr k 4 n d) (hb : b ∈ Gr k 4 n d) (hW : chartW k n ≤ Proj.basicOpen _ b) :
    σ ζ (Proj.fracSection _ ha hb _ hW) = Proj.fracSection _
      ((scaleGraded (root_pow ζ)).map_mem ha) ((scaleGraded (root_pow ζ)).map_mem hb) _
      (chartW_le_scale ζ hW) :=
  CohomologyAux.proj_map_appLE_fracSection (scaleGraded (root_pow ζ)) (irrelevant_le _) ha hb
    (chartW k n) hW (chartW k n) (act_preimage_chartW ζ).ge

lemma σ_ratioZ (ζ : _root_.rootsOfUnity n k) (j : Var.{u} 4) :
    σ ζ (ratioZ j) = cst (rv ζ ^ (j.down : ℕ) / rv ζ ^ 2) * ratioZ j := by
  change σ ζ (Proj.fracSection _ (coord_mem j) (coord_mem vz) _ chartW_le_z) = _
  rw [σ_fracSection]
  have hW' := chartW_le_smul (pow_ne_zero ((vz : Var.{u} 4).down : ℕ) (root_ne_zero ζ))
    (chartW_le_z (n := n))
  refine (CohomologyAux.fracSection_congr _ (mem_one_smul _ j) _ (mem_one_smul _ vz)
    (scaleCoord_coord (root_pow ζ) j) (scaleCoord_coord (root_pow ζ) vz) _ _ hW').trans ?_
  exact fracSection_smul_smul _ _ (pow_ne_zero _ (root_ne_zero ζ)) (coord_mem j) (coord_mem vz)
    _ _ chartW_le_z _

lemma σ_fd' (ζ : _root_.rootsOfUnity n k) : σ ζ fd' = cst (rv ζ)⁻¹ * fd' := by
  change σ ζ (Proj.fracSection _ (coord_mem vz) (coord_mem vt) _ chartW_le_t) = _
  rw [σ_fracSection]
  have hW' := chartW_le_smul (pow_ne_zero ((vt : Var.{u} 4).down : ℕ) (root_ne_zero ζ))
    (chartW_le_t (n := n))
  refine (CohomologyAux.fracSection_congr _ (mem_one_smul _ vz) _ (mem_one_smul _ vt)
    (scaleCoord_coord (root_pow ζ) vz) (scaleCoord_coord (root_pow ζ) vt) _ _ hW').trans ?_
  rw [fracSection_smul_smul _ _ (pow_ne_zero _ (root_ne_zero ζ)) (coord_mem vz) (coord_mem vt)
    _ _ chartW_le_t _]
  congr 2
  change rv ζ ^ 2 / rv ζ ^ 3 = _
  field_simp [root_ne_zero ζ]

lemma σ_cst (ζ : _root_.rootsOfUnity n k) (c : k) : σ ζ (cst c) = cst c := by
  change σ ζ (Proj.fracSection _ (smul_z_mem c) (coord_mem vz) _ chartW_le_z) = _
  rw [σ_fracSection]
  have hW' := chartW_le_smul (pow_ne_zero ((vz : Var.{u} 4).down : ℕ) (root_ne_zero ζ))
    (chartW_le_z (n := n))
  have hmem : algebraMap k (Coord k 4 n) (rv ζ ^ ((vz : Var.{u} 4).down : ℕ)) * (c • coord vz) ∈
      Gr k 4 n 1 := by
    rw [← Algebra.smul_def]
    exact Submodule.smul_mem _ _ (smul_z_mem c)
  have heq : scaleGraded (root_pow ζ) (c • coord vz : Coord k 4 n) =
      algebraMap k (Coord k 4 n) (rv ζ ^ ((vz : Var.{u} 4).down : ℕ)) * (c • coord vz) := by
    change scaleCoord (root_pow ζ) (c • coord vz) = _
    rw [map_smul, scaleCoord_coord, mul_smul_comm]
  refine (CohomologyAux.fracSection_congr _ hmem _ (mem_one_smul _ vz) heq
    (scaleCoord_coord (root_pow ζ) vz) _ _ hW').trans ?_
  rw [fracSection_smul_smul _ _ (pow_ne_zero _ (root_ne_zero ζ)) (smul_z_mem c) (coord_mem vz)
    _ _ chartW_le_z _, div_self (pow_ne_zero _ (root_ne_zero ζ)), map_one, one_mul]
  rfl

lemma σ_fa (ζ : _root_.rootsOfUnity n k) : σ ζ fa = cst (rv ζ ^ 2)⁻¹ * fa := by
  have h := σ_ratioZ ζ vx
  rw [show ((vx : Var.{u} 4).down : ℕ) = 0 from rfl, pow_zero, one_div] at h
  exact h

lemma σ_fb (ζ : _root_.rootsOfUnity n k) : σ ζ fb = cst (rv ζ)⁻¹ * fb := by
  have h := σ_ratioZ ζ vy
  rw [show ((vy : Var.{u} 4).down : ℕ) = 1 from rfl, pow_one] at h
  refine h.trans ?_
  congr 2
  field_simp [root_ne_zero ζ]

lemma σ_fd (ζ : _root_.rootsOfUnity n k) : σ ζ fd = cst (rv ζ) * fd := by
  have h := σ_ratioZ ζ vt
  rw [show ((vt : Var.{u} 4).down : ℕ) = 3 from rfl] at h
  refine h.trans ?_
  congr 2
  field_simp [root_ne_zero ζ]

end Action

section Congruence

/-- The ideal `(x/z, y/z)` of the base locus in the functions on `W`. -/
def idealAB : Ideal (Fun (k := k) (n := n)) := Ideal.span {fa, fb}

lemma fa_mem : fa ∈ idealAB (k := k) (n := n) := Ideal.subset_span (Set.mem_insert _ _)

lemma fb_mem : fb ∈ idealAB (k := k) (n := n) :=
  Ideal.subset_span (Set.mem_insert_of_mem _ rfl)

/-- `s` is congruent modulo `(x/z, y/z)` to `d'ᴺ Q(d)` for a polynomial `Q`. -/
def NearPoly (s : Fun (k := k) (n := n)) : Prop :=
  ∃ (N : ℕ) (Q : Polynomial k), s - fd' ^ N * Q.eval₂ cst fd ∈ idealAB

lemma fd'_pow_mul_eval₂ (N M : ℕ) (Q : Polynomial k) :
    (fd' : Fun (k := k) (n := n)) ^ N * Q.eval₂ cst fd =
      fd' ^ (N + M) * (Q * Polynomial.X ^ M).eval₂ cst fd := by
  rw [Polynomial.eval₂_mul, Polynomial.eval₂_X_pow, pow_add]
  have h : ((fd : Fun (k := k) (n := n)) * fd') ^ M = 1 := by rw [fd_mul_fd', one_pow]
  linear_combination (-((fd' : Fun (k := k) (n := n)) ^ N * Q.eval₂ cst fd)) * h

lemma nearPoly_add {s t : Fun (k := k) (n := n)} (hs : NearPoly s) (ht : NearPoly t) :
    NearPoly (s + t) := by
  obtain ⟨N, Q, hQ⟩ := hs
  obtain ⟨N', Q', hQ'⟩ := ht
  refine ⟨N + N', Q * Polynomial.X ^ N' + Q' * Polynomial.X ^ N, ?_⟩
  rw [Polynomial.eval₂_add, mul_add, ← fd'_pow_mul_eval₂ N N' Q, add_comm N N',
    ← fd'_pow_mul_eval₂ N' N Q']
  convert add_mem hQ hQ' using 1
  ring

lemma nearPoly_cst (c : k) : NearPoly (cst (n := n) c) :=
  ⟨0, Polynomial.C c, by rw [Polynomial.eval₂_C, pow_zero, one_mul, sub_self]; exact zero_mem _⟩

lemma nearPoly_mul_ratioZ {s : Fun (k := k) (n := n)} (hs : NearPoly s) (j : Var.{u} 4) :
    NearPoly (s * ratioZ j) := by
  obtain ⟨N, Q, h⟩ := hs
  obtain ⟨j⟩ := j
  fin_cases j
  · change NearPoly (s * fa)
    refine ⟨0, 0, ?_⟩
    rw [Polynomial.eval₂_zero, mul_zero, sub_zero]
    exact Ideal.mul_mem_left _ _ fa_mem
  · change NearPoly (s * fb)
    refine ⟨0, 0, ?_⟩
    rw [Polynomial.eval₂_zero, mul_zero, sub_zero]
    exact Ideal.mul_mem_left _ _ fb_mem
  · refine ⟨N, Q, ?_⟩
    have h1 : ratioZ (k := k) (n := n) ⟨2⟩ = 1 := ratioZ_vz
    simp only [Fin.reduceFinMk, Fin.isValue] at h1 ⊢
    rw [h1, mul_one]
    exact h
  · change NearPoly (s * fd)
    refine ⟨N, Q * Polynomial.X, ?_⟩
    rw [Polynomial.eval₂_mul, Polynomial.eval₂_X]
    convert Ideal.mul_mem_right (fd : Fun (k := k) (n := n)) _ h using 1
    ring

lemma nearPoly_fd'_mul {s : Fun (k := k) (n := n)} (hs : NearPoly s) (m : ℕ) :
    NearPoly (fd' ^ m * s) := by
  obtain ⟨N, Q, h⟩ := hs
  refine ⟨N + m, Q, ?_⟩
  convert Ideal.mul_mem_left _ ((fd' : Fun (k := k) (n := n)) ^ m) h using 1
  ring

lemma nearPoly_eval₂ (P : MvPolynomial (Var.{u} 4) k) :
    NearPoly (eval₂ cst (ratioZ (n := n)) P) := by
  induction P using MvPolynomial.induction_on with
  | C c => rw [eval₂_C]; exact nearPoly_cst c
  | add p q hp hq => rw [eval₂_add]; exact nearPoly_add hp hq
  | mul_X p j hp => rw [eval₂_mul, eval₂_X]; exact nearPoly_mul_ratioZ hp j

/-- Every function on `W` is congruent modulo `(x/z, y/z)` to `d'ᴺ Q(d)`. -/
theorem nearPoly (s : Fun (k := k) (n := n)) : NearPoly s := by
  obtain ⟨m, P, rfl⟩ := exists_eq_eval₂ s
  exact nearPoly_fd'_mul (nearPoly_eval₂ P) m

/-- The equation of the surface on `W`: `(x/z)ⁿ + (y/z)ⁿ + 1 + (t/z)ⁿ = 0`. -/
lemma fa_pow_add : (fa : Fun (k := k) (n := n)) ^ n + fb ^ n + 1 + fd ^ n = 0 := ext_ev fun x ↦ by
  rw [map_add, map_add, map_add, map_pow, map_pow, map_pow, map_one, fa, fb, fd, ev_overZ,
    ev_overZ, ev_overZ, map_zero]
  have hsum := congrArg (algebraMap (Coord k 4 n) (Loc x)) (sum_coord_pow k 4 n)
  rw [sum_var_four, map_add, map_add, map_add, map_pow, map_pow, map_pow, map_pow,
    map_zero] at hsum
  have h1 : (algebraMap (Coord k 4 n) (Loc x) (coord vz) * wz x) ^ n = 1 := by
    rw [z_mul_wz, one_pow]
  linear_combination (wz x ^ n) * hsum - h1

lemma fd_pow_add_one_mem [NeZero n] : (fd : Fun (k := k) (n := n)) ^ n + 1 ∈ idealAB := by
  have h : (fd : Fun (k := k) (n := n)) ^ n + 1 = -(fa ^ n + fb ^ n) := by
    linear_combination (fa_pow_add (k := k) (n := n))
  rw [h]
  have hn := Nat.pos_of_ne_zero (NeZero.ne n)
  exact neg_mem (add_mem (Ideal.pow_mem_of_mem _ fa_mem _ hn) (Ideal.pow_mem_of_mem _ fb_mem _ hn))

lemma fd'_pow_add_one_mem [NeZero n] : (fd' : Fun (k := k) (n := n)) ^ n + 1 ∈ idealAB := by
  have h : (fd' : Fun (k := k) (n := n)) ^ n + 1 = fd' ^ n * (fd ^ n + 1) := by
    have h1 : ((fd : Fun (k := k) (n := n)) * fd') ^ n = 1 := by rw [fd_mul_fd', one_pow]
    linear_combination (-1 : Fun (k := k) (n := n)) * h1
  rw [h]
  exact Ideal.mul_mem_left _ _ fd_pow_add_one_mem

lemma pow_sub_cst_mem [NeZero n] {f : Fun (k := k) (n := n)} (hf : f ^ n + 1 ∈ idealAB)
    (j : ℕ) : f ^ (n * j) - cst ((-1) ^ j) ∈ idealAB := by
  obtain ⟨r, hr⟩ := sub_dvd_pow_sub_pow (f ^ n) (-1) j
  rw [pow_mul, map_pow, map_neg, map_one, hr]
  rw [sub_neg_eq_add] at *
  exact Ideal.mul_mem_right _ _ hf

end Congruence

section Average

variable [NeZero n]

/-- A `Fintype` structure on `μ_n(k)`, for sums over it. -/
noncomputable local instance fintypeRoots : Fintype (_root_.rootsOfUnity n k) := Fintype.ofFinite _

/-- `s` is invariant under `μ_n(k)`. -/
def IsInvariant (s : Fun (k := k) (n := n)) : Prop := ∀ ζ, σ ζ s = s

/-- The average over `μ_n(k)`. -/
def avg (s : Fun (k := k) (n := n)) : Fun (k := k) (n := n) :=
  cst (n : k)⁻¹ * ∑ ζ : _root_.rootsOfUnity n k, σ ζ s

lemma card_roots [NeZero (n : k)] [IsAlgClosed k] :
    Fintype.card (_root_.rootsOfUnity n k) = n := by
  rw [← Nat.card_eq_fintype_card, HasEnoughRootsOfUnity.natCard_rootsOfUnity]

lemma avg_of_isInvariant [NeZero (n : k)] [IsAlgClosed k] {s : Fun (k := k) (n := n)}
    (hs : IsInvariant s) : avg s = s := by
  have h1 : ∑ ζ : _root_.rootsOfUnity n k, σ ζ s = (n : Fun (k := k) (n := n)) * s := by
    rw [Finset.sum_congr rfl fun ζ _ ↦ hs ζ, Finset.sum_const, Finset.card_univ, card_roots,
      nsmul_eq_mul]
  rw [avg, h1, ← map_natCast (cst (n := n)) n, ← mul_assoc, ← map_mul,
    inv_mul_cancel₀ (NeZero.ne _), map_one, one_mul]

lemma isInvariant_avg (s : Fun (k := k) (n := n)) : IsInvariant (avg s) := fun η ↦ by
  have h : ∑ ζ : _root_.rootsOfUnity n k, σ η (σ ζ s) = ∑ ζ : _root_.rootsOfUnity n k, σ ζ s :=
    Fintype.sum_equiv (Equiv.mulLeft η) _ _ fun ζ ↦ by rw [Equiv.coe_mulLeft, σ_mul]
  rw [avg, map_mul, σ_cst, map_sum, h]

lemma isInvariant_cst (c : k) : IsInvariant (cst (n := n) c) := fun ζ ↦ σ_cst ζ c

lemma avg_add (s t : Fun (k := k) (n := n)) : avg (s + t) = avg s + avg t := by
  simp only [avg, map_add, Finset.sum_add_distrib, mul_add]

lemma avg_sub (s t : Fun (k := k) (n := n)) : avg (s - t) = avg s - avg t := by
  simp only [avg, map_sub, Finset.sum_sub_distrib, mul_sub]

lemma avg_mul_of_isInvariant {γ : Fun (k := k) (n := n)} (hγ : IsInvariant γ)
    (s : Fun (k := k) (n := n)) : avg (γ * s) = γ * avg s := by
  have h1 : ∑ ζ : _root_.rootsOfUnity n k, σ ζ (γ * s) =
      γ * ∑ ζ : _root_.rootsOfUnity n k, σ ζ s := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun ζ _ ↦ by rw [map_mul, hγ ζ]
  rw [avg, avg, h1]
  ring

lemma σ_mem_idealAB (ζ : _root_.rootsOfUnity n k) {s : Fun (k := k) (n := n)}
    (hs : s ∈ idealAB) : σ ζ s ∈ idealAB := by
  obtain ⟨α, β, rfl⟩ := Ideal.mem_span_pair.1 hs
  rw [map_add, map_mul, map_mul, σ_fa, σ_fb]
  exact add_mem (Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ fa_mem))
    (Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ fb_mem))

lemma avg_mem_idealAB {s : Fun (k := k) (n := n)} (hs : s ∈ idealAB) : avg s ∈ idealAB :=
  Ideal.mul_mem_left _ _ (Ideal.sum_mem _ fun ζ _ ↦ σ_mem_idealAB ζ hs)

omit [NeZero n] in
lemma rv_mul (ζ η : _root_.rootsOfUnity n k) : rv (ζ * η) = rv ζ * rv η := by
  simp [rv]

/-- The sum of a nontrivial character `ζ ↦ ζʲ` of `μ_n(k)` vanishes. -/
lemma sum_rv_pow_eq_zero [NeZero (n : k)] [IsAlgClosed k] {j : ℕ} (hj : ¬ n ∣ j) :
    ∑ ζ : _root_.rootsOfUnity n k, rv ζ ^ j = 0 := by
  obtain ⟨ω, hω⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot k n
  let η := rootsOfUnity.mkOfPowEq ω hω.pow_eq_one
  have hη : rv η ^ j ≠ 1 := by
    rw [rv, rootsOfUnity.coe_mkOfPowEq]
    exact fun h ↦ hj ((hω.pow_eq_one_iff_dvd j).1 h)
  have h : ∑ ζ : _root_.rootsOfUnity n k, rv η ^ j * rv ζ ^ j =
      ∑ ζ : _root_.rootsOfUnity n k, rv ζ ^ j :=
    Fintype.sum_equiv (Equiv.mulLeft η) _ _ fun ζ ↦ by
      rw [Equiv.coe_mulLeft, rv_mul, mul_pow]
  rw [← Finset.mul_sum] at h
  have h2 : (rv η ^ j - 1) * ∑ ζ : _root_.rootsOfUnity n k, rv ζ ^ j = 0 := by
    linear_combination h
  exact (mul_eq_zero.1 h2).resolve_left (sub_ne_zero.2 hη)

omit [NeZero n] in
lemma rv_pow_of_dvd {j : ℕ} (hj : n ∣ j) (ζ : _root_.rootsOfUnity n k) : rv ζ ^ j = 1 := by
  obtain ⟨m, rfl⟩ := hj
  rw [pow_mul, rv, root_pow, one_pow]

/-- The average of a function on which `μ_n(k)` acts by the character `χ`. -/
lemma avg_of_σ_eq {s : Fun (k := k) (n := n)} {χ : _root_.rootsOfUnity n k → k}
    (h : ∀ ζ, σ ζ s = cst (χ ζ) * s) :
    avg s = cst ((n : k)⁻¹ * ∑ ζ : _root_.rootsOfUnity n k, χ ζ) * s := by
  simp only [avg, h, ← Finset.sum_mul, ← map_sum, map_mul]
  ring

lemma σ_fd_pow (ζ : _root_.rootsOfUnity n k) (j : ℕ) :
    σ ζ ((fd : Fun (k := k) (n := n)) ^ j) = cst (rv ζ ^ j) * fd ^ j := by
  rw [map_pow, σ_fd, mul_pow, map_pow]

lemma σ_fd'_pow (ζ : _root_.rootsOfUnity n k) (j : ℕ) :
    σ ζ ((fd' : Fun (k := k) (n := n)) ^ j) = cst ((rv ζ⁻¹) ^ j) * fd' ^ j := by
  have h : rv ζ⁻¹ = (rv ζ)⁻¹ := by simp [rv]
  rw [map_pow, σ_fd', mul_pow, ← map_pow, h]

lemma exists_avg_fd_pow_sub_mem [NeZero (n : k)] [IsAlgClosed k] (j : ℕ) :
    ∃ c : k, avg ((fd : Fun (k := k) (n := n)) ^ j) - cst c ∈ idealAB := by
  by_cases hj : n ∣ j
  · have hinv : IsInvariant ((fd : Fun (k := k) (n := n)) ^ j) := fun ζ ↦ by
      rw [σ_fd_pow, rv_pow_of_dvd hj, map_one, one_mul]
    rw [avg_of_isInvariant hinv]
    obtain ⟨m, rfl⟩ := hj
    exact ⟨_, pow_sub_cst_mem fd_pow_add_one_mem m⟩
  · refine ⟨0, ?_⟩
    rw [avg_of_σ_eq (σ_fd_pow · j), sum_rv_pow_eq_zero hj, mul_zero, map_zero, zero_mul,
      sub_zero]
    exact zero_mem _

lemma exists_avg_fd'_pow_sub_mem [NeZero (n : k)] [IsAlgClosed k] (j : ℕ) :
    ∃ c : k, avg ((fd' : Fun (k := k) (n := n)) ^ j) - cst c ∈ idealAB := by
  by_cases hj : n ∣ j
  · have hinv : IsInvariant ((fd' : Fun (k := k) (n := n)) ^ j) := fun ζ ↦ by
      rw [σ_fd'_pow, rv_pow_of_dvd hj, map_one, one_mul]
    rw [avg_of_isInvariant hinv]
    obtain ⟨m, rfl⟩ := hj
    exact ⟨_, pow_sub_cst_mem fd'_pow_add_one_mem m⟩
  · refine ⟨0, ?_⟩
    have h : ∑ ζ : _root_.rootsOfUnity n k, rv ζ⁻¹ ^ j = ∑ ζ : _root_.rootsOfUnity n k, rv ζ ^ j :=
      Fintype.sum_equiv (Equiv.inv _) _ _ fun ζ ↦ rfl
    rw [avg_of_σ_eq (σ_fd'_pow · j), h, sum_rv_pow_eq_zero hj, mul_zero, map_zero, zero_mul,
      sub_zero]
    exact zero_mem _

lemma exists_avg_monomial_sub_mem [NeZero (n : k)] [IsAlgClosed k] (N i : ℕ) :
    ∃ c : k, avg ((fd' : Fun (k := k) (n := n)) ^ N * fd ^ i) - cst c ∈ idealAB := by
  rcases le_or_gt N i with h | h
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
    have h1 : ((fd : Fun (k := k) (n := n)) * fd') ^ N = 1 := by rw [fd_mul_fd', one_pow]
    have h2 : (fd' : Fun (k := k) (n := n)) ^ N * fd ^ (N + j) = fd ^ j := by
      linear_combination (fd : Fun (k := k) (n := n)) ^ j * h1
    rw [h2]
    exact exists_avg_fd_pow_sub_mem j
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt h
    have h1 : ((fd : Fun (k := k) (n := n)) * fd') ^ i = 1 := by rw [fd_mul_fd', one_pow]
    have h2 : (fd' : Fun (k := k) (n := n)) ^ (i + j + 1) * fd ^ i = fd' ^ (j + 1) := by
      linear_combination (fd' : Fun (k := k) (n := n)) ^ (j + 1) * h1
    rw [h2]
    exact exists_avg_fd'_pow_sub_mem (j + 1)

lemma exists_avg_sub_mem [NeZero (n : k)] [IsAlgClosed k] (N : ℕ) (Q : Polynomial k) :
    ∃ c : k, avg ((fd' : Fun (k := k) (n := n)) ^ N * Q.eval₂ cst fd) - cst c ∈ idealAB := by
  induction Q using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨c₁, h₁⟩ := hp
    obtain ⟨c₂, h₂⟩ := hq
    refine ⟨c₁ + c₂, ?_⟩
    rw [Polynomial.eval₂_add, mul_add, avg_add, map_add]
    convert add_mem h₁ h₂ using 1
    ring
  | monomial i a =>
    obtain ⟨c, hc⟩ := exists_avg_monomial_sub_mem (k := k) (n := n) N i
    refine ⟨a * c, ?_⟩
    rw [Polynomial.eval₂_monomial, show (fd' : Fun (k := k) (n := n)) ^ N * (cst a * fd ^ i) =
      cst a * (fd' ^ N * fd ^ i) by ring, avg_mul_of_isInvariant (isInvariant_cst a), map_mul]
    convert Ideal.mul_mem_left _ (cst a) hc using 1
    ring

/-- An invariant function on `W` is congruent to a constant modulo `(x/z, y/z)`. -/
theorem exists_sub_cst_mem [NeZero (n : k)] [IsAlgClosed k] {s : Fun (k := k) (n := n)}
    (hs : IsInvariant s) :
    ∃ c : k, s - cst c ∈ idealAB := by
  obtain ⟨N, Q, h⟩ := nearPoly s
  obtain ⟨c, hc⟩ := exists_avg_sub_mem (k := k) (n := n) N Q
  refine ⟨c, ?_⟩
  have h1 := avg_mem_idealAB h
  rw [avg_sub, avg_of_isInvariant hs] at h1
  convert add_mem h1 hc using 1
  ring

/-- The function `u = x t² / z³ = (x/z) (t/z)²`. -/
def fu : Fun (k := k) (n := n) := fa * fd ^ 2

/-- The function `v = y t / z² = (y/z) (t/z)`. -/
def fv : Fun (k := k) (n := n) := fb * fd

/-- The function `e = (t/z)ⁿ`. -/
def fe : Fun (k := k) (n := n) := fd ^ n

lemma isInvariant_fu : IsInvariant (fu (k := k) (n := n)) := fun ζ ↦ by
  have h : cst (rv ζ ^ 2)⁻¹ * cst (rv ζ ^ 2) = (1 : Fun (k := k) (n := n)) := by
    rw [← map_mul, inv_mul_cancel₀ (pow_ne_zero _ (root_ne_zero ζ)), map_one]
  rw [fu, map_mul, map_pow, σ_fa, σ_fd, mul_pow, ← map_pow]
  linear_combination ((fa : Fun (k := k) (n := n)) * fd ^ 2) * h

lemma isInvariant_fv : IsInvariant (fv (k := k) (n := n)) := fun ζ ↦ by
  have h : cst (rv ζ)⁻¹ * cst (rv ζ) = (1 : Fun (k := k) (n := n)) := by
    rw [← map_mul, inv_mul_cancel₀ (root_ne_zero ζ), map_one]
  rw [fv, map_mul, σ_fb, σ_fd]
  linear_combination ((fb : Fun (k := k) (n := n)) * fd) * h

lemma isInvariant_fe : IsInvariant (fe (k := k) (n := n)) := fun ζ ↦ by
  rw [fe, σ_fd_pow, rv_pow_of_dvd dvd_rfl, map_one, one_mul]

omit [NeZero n] in
/-- `e = (t/z)ⁿ` is a unit on `W`. -/
lemma fe_mul_fd'_pow : (fe : Fun (k := k) (n := n)) * fd' ^ n = 1 := by
  rw [fe, ← mul_pow, fd_mul_fd', one_pow]

omit [NeZero n] in
/-- `f = (x/y)ⁿ = e⁻¹ (u/v)ⁿ`, written without denominators: `uⁿ (y/z)ⁿ = e vⁿ (x/z)ⁿ`. -/
lemma fu_pow_mul : (fu : Fun (k := k) (n := n)) ^ n * fb ^ n = fe * fv ^ n * fa ^ n := by
  rw [fu, fv, fe]
  ring

/-- **The parameters `u, v` on `W`.** For an invariant function `s` there are a constant `c` and
invariant functions `β₁, β₂` with `s - c = u β₁ + v β₂`. -/
theorem exists_sub_cst_eq [NeZero (n : k)] [IsAlgClosed k] {s : Fun (k := k) (n := n)}
    (hs : IsInvariant s) :
    ∃ (c : k) (β₁ β₂ : Fun (k := k) (n := n)), IsInvariant β₁ ∧ IsInvariant β₂ ∧
      s - cst c = fu * β₁ + fv * β₂ := by
  obtain ⟨c, hc⟩ := exists_sub_cst_mem hs
  obtain ⟨α, β, hαβ⟩ := Ideal.mem_span_pair.1 hc
  refine ⟨c, avg (α * fd' ^ 2), avg (β * fd'), isInvariant_avg _, isInvariant_avg _, ?_⟩
  have hinv : IsInvariant (s - cst c) := fun ζ ↦ by rw [map_sub, hs ζ, σ_cst]
  have h1 : s - cst c = fu * (α * fd' ^ 2) + fv * (β * fd') := by
    rw [← hαβ, fu, fv]
    have h := fd_mul_fd' (k := k) (n := n)
    linear_combination (-(α * fa * (fd * fd' + 1) + β * fb)) * h
  rw [← avg_of_isInvariant hinv, h1, avg_add, avg_mul_of_isInvariant isInvariant_fu,
    avg_mul_of_isInvariant isInvariant_fv]

end Average

end SGA.SGA1.ExposeXI.SerreSurface
