/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.AlgebraicGeometry.Morphisms.Affine
import Mathlib.RingTheory.Valuation.LocalSubring

/-!
# Functions on an integral scheme, inside the function field

Let `X` be an integral scheme with function field `F`. Each local ring `𝒪_{X,x}` is a subring of
`F` (`localRingAt x`). For an open set `U`, the sections of `𝒪_X` over `U` are the elements of `F`
that lie in all the local rings at the points of `U` (`exists_germ_eq_of_forall_mem`).

* `mem_basicOpen_iff_inv_mem`: a section is invertible at `x` if the inverse of its germ lies in
  `𝒪_{X,x}`.
* `exists_pow_mul_mem`: a function on the open set `g ≠ 0` of an affine open `U` becomes a function
  on `U` after multiplication with a power of `g`.
* `exists_valuationSubring_localRingAt`: each local ring is dominated by a valuation ring of `F`.
-/

universe u

open CategoryTheory TopologicalSpace Opposite

namespace AlgebraicGeometry.FunctionFieldCharts

variable {X : Scheme.{u}} [IsIntegral X]

/-- The local ring of `X` at `x`, as a subring of the function field. -/
noncomputable def localRingAt (x : X) : Subring X.functionField :=
  (algebraMap (X.presheaf.stalk x) X.functionField).range

/-- The generic point lies in each nonempty open set. -/
lemma genericPoint_mem {U : X.Opens} {x : X} (hx : x ∈ U) : genericPoint X ∈ U :=
  (genericPoint_specializes x).mem_open U.isOpen hx

lemma algebraMap_germ {U : X.Opens} {x : X} (hx : x ∈ U) (hη : genericPoint X ∈ U)
    (s : Γ(X, U)) : algebraMap (X.presheaf.stalk x) X.functionField (X.presheaf.germ U x hx s) =
      X.presheaf.germ U (genericPoint X) hη s :=
  congr($(X.presheaf.germ_stalkSpecializes hx (genericPoint_specializes x)) s)

/-- A section over `U` lies in the local rings at the points of `U`. -/
lemma germ_mem_localRingAt {U : X.Opens} {x : X} (hx : x ∈ U) (hη : genericPoint X ∈ U)
    (s : Γ(X, U)) : X.presheaf.germ U (genericPoint X) hη s ∈ localRingAt x :=
  ⟨_, algebraMap_germ hx hη s⟩

lemma algebraMap_stalk_injective (x : X) :
    Function.Injective (algebraMap (X.presheaf.stalk x) X.functionField) :=
  IsFractionRing.injective _ _

/-- An element of the function field that lies in the local rings at the points of `U` is a
section over `U`. -/
theorem exists_germ_eq_of_forall_mem {U : X.Opens} (hη : genericPoint X ∈ U)
    {g : X.functionField} (hg : ∀ x ∈ U, g ∈ localRingAt x) :
    ∃ s : Γ(X, U), X.presheaf.germ U (genericPoint X) hη s = g := by
  have hloc : ∀ x : U, ∃ (W : X.Opens) (hxW : x.1 ∈ W) (hWU : W ≤ U) (s : Γ(X, W)),
      X.presheaf.germ W (genericPoint X) (genericPoint_mem hxW) s = g := by
    intro x
    obtain ⟨t, ht⟩ := hg x.1 x.2
    obtain ⟨W, hxW, s, hs⟩ := X.presheaf.exists_germ_eq t
    have hxWU : x.1 ∈ W ⊓ U := ⟨hxW, x.2⟩
    refine ⟨W ⊓ U, hxWU, inf_le_right, X.presheaf.map (homOfLE inf_le_left).op s, ?_⟩
    rw [← algebraMap_germ hxWU, TopCat.Presheaf.germ_res_apply, hs, ht]
  choose W hxW hWU s hs using hloc
  have hcompat : TopCat.Presheaf.IsCompatible X.presheaf W s := by
    intro x y
    by_cases h : Nonempty (W x ⊓ W y : X.Opens)
    · obtain ⟨z, hz⟩ := h
      refine germ_injective_of_isIntegral X (genericPoint X) (genericPoint_mem hz) ?_
      rw [TopCat.Presheaf.germ_res_apply, TopCat.Presheaf.germ_res_apply, hs, hs]
    · have hbot : W x ⊓ W y = ⊥ := by
        rw [eq_bot_iff]
        exact fun z hz ↦ h ⟨⟨z, hz⟩⟩
      have : Subsingleton Γ(X, W x ⊓ W y) := by
        rw [hbot]
        infer_instance
      exact Subsingleton.elim _ _
  obtain ⟨t, ht, -⟩ := X.sheaf.existsUnique_gluing' W U (fun x ↦ homOfLE (hWU x))
    (fun x hx ↦ Opens.mem_iSup.2 ⟨⟨x, hx⟩, hxW ⟨x, hx⟩⟩) s hcompat
  refine ⟨t, ?_⟩
  have h1 := ht ⟨genericPoint X, hη⟩
  rw [← hs ⟨genericPoint X, hη⟩, ← h1]
  exact (TopCat.Presheaf.germ_res_apply X.presheaf (homOfLE (hWU ⟨genericPoint X, hη⟩))
    (genericPoint X) (hxW ⟨genericPoint X, hη⟩) t).symm

/-- A section is invertible at `x` if and only if the inverse of its germ lies in the local ring
at `x`. -/
theorem mem_basicOpen_iff_inv_mem {U : X.Opens} {x : X} (hx : x ∈ U) (hη : genericPoint X ∈ U)
    (s : Γ(X, U)) : x ∈ X.basicOpen s ↔ X.presheaf.germ U (genericPoint X) hη s ≠ 0 ∧
      (X.presheaf.germ U (genericPoint X) hη s)⁻¹ ∈ localRingAt x := by
  rw [Scheme.mem_basicOpen _ _ _ hx]
  have hgerm := algebraMap_germ hx hη s
  constructor
  · intro h
    have h1 := h.map (algebraMap (X.presheaf.stalk x) X.functionField)
    rw [hgerm] at h1
    refine ⟨h1.ne_zero, ?_⟩
    obtain ⟨t, ht⟩ := isUnit_iff_exists_inv.1 h
    refine ⟨t, ?_⟩
    have h2 := congrArg (algebraMap (X.presheaf.stalk x) X.functionField) ht
    rw [map_mul, map_one, hgerm] at h2
    exact eq_inv_of_mul_eq_one_right h2
  · rintro ⟨h0, t, ht⟩
    refine isUnit_iff_exists_inv.2 ⟨t, algebraMap_stalk_injective x ?_⟩
    rw [map_mul, map_one, hgerm, ht, mul_inv_cancel₀ h0]

/-- A function on the open set `g ≠ 0` of an affine open set `U` becomes a function on `U` after
multiplication with a power of `g`. -/
theorem exists_pow_mul_mem {U : X.Opens} (hU : IsAffineOpen U) (hη : genericPoint X ∈ U)
    {g b : X.functionField} (hg : ∀ x ∈ U, g ∈ localRingAt x) (hg0 : g ≠ 0)
    (hb : ∀ x ∈ U, g⁻¹ ∈ localRingAt x → b ∈ localRingAt x) :
    ∃ N : ℕ, ∀ x ∈ U, g ^ N * b ∈ localRingAt x := by
  obtain ⟨s, hs⟩ := exists_germ_eq_of_forall_mem hη hg
  have hηs : genericPoint X ∈ X.basicOpen s := by
    rw [Scheme.mem_basicOpen _ _ _ hη, hs]
    exact isUnit_iff_ne_zero.2 hg0
  obtain ⟨t, ht⟩ := exists_germ_eq_of_forall_mem hηs (g := b) fun x hx ↦
    hb x (X.basicOpen_le s hx)
      (hs ▸ ((mem_basicOpen_iff_inv_mem (X.basicOpen_le s hx) hη s).1 hx).2)
  have := hU.isLocalization_basicOpen s
  obtain ⟨N, r, hr⟩ := IsLocalization.Away.surj s t
  refine ⟨N, fun x hx ↦ ?_⟩
  have h1 := congrArg (X.presheaf.germ (X.basicOpen s) (genericPoint X) hηs) hr
  have h2 (y : Γ(X, U)) : X.presheaf.germ (X.basicOpen s) (genericPoint X) hηs
      (algebraMap Γ(X, U) Γ(X, X.basicOpen s) y) = X.presheaf.germ U (genericPoint X) hη y :=
    TopCat.Presheaf.germ_res_apply X.presheaf (homOfLE (X.basicOpen_le s)) _ hηs y
  have h3 : b * g ^ N = X.presheaf.germ U (genericPoint X) hη r := by
    rw [← h2, ← h1, ← ht, ← hs, ← h2, map_mul, map_pow]
  rw [mul_comm, h3]
  exact germ_mem_localRingAt hx hη r

/-- Each local ring is dominated by a valuation ring of the function field. -/
theorem exists_valuationSubring_localRingAt (x : X) : ∃ V : ValuationSubring X.functionField,
    localRingAt x ≤ V.toSubring ∧ ∀ g ∈ localRingAt x, g ≠ 0 → g⁻¹ ∈ V → g⁻¹ ∈ localRingAt x := by
  let e : X.presheaf.stalk x ≃+* localRingAt x := RingEquiv.ofBijective
    (algebraMap (X.presheaf.stalk x) X.functionField).rangeRestrict
    ⟨fun a b h ↦ algebraMap_stalk_injective x (congrArg Subtype.val h),
      RingHom.rangeRestrict_surjective _⟩
  have : IsLocalRing (localRingAt x) := e.isLocalRing
  let A : LocalSubring X.functionField := { toSubring := localRingAt x, isLocalRing := this }
  obtain ⟨V, hV⟩ := A.exists_le_valuationSubring
  refine ⟨V, hV.1, fun g hg hg0 hgV ↦ ?_⟩
  have hloc := hV.2
  have hu : IsUnit (Subring.inclusion hV.1 ⟨g, hg⟩) :=
    isUnit_iff_exists_inv.2 ⟨⟨g⁻¹, hgV⟩, Subtype.ext (mul_inv_cancel₀ hg0)⟩
  obtain ⟨y, hy⟩ := isUnit_iff_exists_inv.1 (hloc.map_nonunit _ hu)
  have h1 : g * y.1 = 1 := congrArg Subtype.val hy
  rw [← eq_inv_of_mul_eq_one_right h1]
  exact y.2

end AlgebraicGeometry.FunctionFieldCharts
