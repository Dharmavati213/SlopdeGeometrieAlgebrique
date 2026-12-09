/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeXIX.TorusDimension
import SGA.SGA3.ExposeXIX.SemisimpleCentre

/-!
# SGA 3, Exposé XIX, 1.11 (i) ⇔ (ii): a central torus of codimension one

Let `k` be an algebraically closed field and `G` a reductive group over `k`.

* `isSolvable_points_of_central_quotient`: if `G / Q` is commutative for a central `Q`, the group `G(k)` is solvable.
* `IsSemisimpleGroup.eq_one_of_reductiveRank_eq_zero`: a semisimple group of reductive rank `0` is trivial.
* `IsReductiveGroup.isSemisimpleGroup_of_reductiveRank_radical_eq_zero`: a reductive group whose radical has
  reductive rank `0` is semisimple.
* `IsReductiveGroup.isSemisimpleGroup_quotient_of_central_torus`: 1.11 (ii) ⇒ (i). If `G` is not a torus and has a central
  torus `Q` of codimension one in a maximal torus, then `G / Q` is semisimple of reductive rank `1`, and `Q` is the radical
  of `G`. So `rgss(G) = 1` and `Q = rad(G)`.
* `IsReductiveGroup.isCentralHom_radical_of_reductiveRank_eq_one`: 1.11 (i) ⇒ (ii). If `rgss(G) = 1`, then `G` is not a
  torus and its radical is a central torus of codimension one in a maximal torus.
-/

set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory IsLocalRing
open MonObj SGA.SGA3.ExposeVIII SGA.SGA3.ExposeIX SGA.SGA3.ExposeXII GroupScheme

namespace SGA.SGA3.ExposeXIX

variable {k : Type u} [Field k]

/-- The rational points `G(k) → G'(k)` of a homomorphism, as a homomorphism of groups. -/
noncomputable def pointsHom {G G' : Grp (Over (Spec (.of k)))} (q : G ⟶ G') :
    (Over.mk (𝟙 (Spec (.of k))) ⟶ G.X) →* (Over.mk (𝟙 (Spec (.of k))) ⟶ G'.X) where
  toFun x := x ≫ q.hom.hom
  map_one' := MonObj.one_comp _
  map_mul' _ _ := MonObj.mul_comp _ _ _

/-- Let `i : Q ⟶ G` be the kernel of `q : G ⟶ G'`, with `Q` and `G'` commutative. Then the group `G(k)` of rational
points is solvable. (In 1.11 this is used with `Q` central and `G' = G / Q` a torus.) -/
theorem isSolvable_points_of_central_quotient {G G' Q : Grp (Over (Spec (.of k)))} (i : Q ⟶ G) (q : G ⟶ G')
    (hP : IsKernel i q) [IsCommMonObj Q.X] [IsCommMonObj G'.X] :
    Group.IsSolvable (Over.mk (𝟙 (Spec (.of k))) ⟶ G.X) := by
  have hQ : Group.IsSolvable (Over.mk (𝟙 (Spec (.of k))) ⟶ Q.X) := Group.isSolvable_of_comm fun a b ↦ mul_comm a b
  have hG' : Group.IsSolvable (Over.mk (𝟙 (Spec (.of k))) ⟶ G'.X) := Group.isSolvable_of_comm fun a b ↦ mul_comm a b
  refine Group.isSolvable_of_ker_le_range (pointsHom i) (pointsHom q) fun x hx ↦ ?_
  obtain ⟨y, hy⟩ := hP.exists_fac x hx
  exact ⟨y, hy⟩

/-- The whole group, as a normal subgroup of itself. -/
lemma isNormal_rangeFunctor_id (G : Grp (Over (Spec (.of k)))) : (rangeFunctor (𝟙 G.X)).IsNormal :=
  fun T ↦ ⟨fun n _ g ↦ (mem_rangeFunctor_iff (𝟙 G.X) (T := T.unop) (g * n * g⁻¹)).mpr ⟨g * n * g⁻¹, Category.comp_id _⟩⟩

variable [IsAlgClosed k]

/-- A semisimple group of reductive rank `0` is trivial: it is unipotent (XIX 1.5), so it is a connected unipotent normal
subgroup of itself. -/
theorem IsSemisimpleGroup.eq_one_of_reductiveRank_eq_zero {S : Grp (Over (Spec (.of k)))} (hS : IsSemisimpleGroup S)
    (h : reductiveRank S (closedPoint k) = 0) : 𝟙 S.X = 1 := by
  have := hS.isAffineHom
  have := hS.smooth
  have := hS.connectedSpace
  have hu : IsConnectedUnipotentNormal (𝟙 S) :=
    ⟨inferInstanceAs (IsClosedImmersion (𝟙 S.X.left)), hS.smooth, hS.connectedSpace, isUnipotent_of_reductiveRank_eq_zero h,
      isNormal_rangeFunctor_id S⟩
  exact hS.isReductiveGroup.eq_one S (𝟙 S) hu

/-- A reductive group whose radical has reductive rank `0` is semisimple: the radical is then unipotent (XIX 1.5), so it is
trivial. -/
theorem IsReductiveGroup.isSemisimpleGroup_of_reductiveRank_radical_eq_zero {G R : Grp (Over (Spec (.of k)))}
    (hG : IsReductiveGroup G) {j : R ⟶ G} (hj : IsConnectedSolvableNormal j)
    (hmax : ∀ (U : Grp (Over (Spec (.of k)))) (i : U ⟶ G), IsConnectedSolvableNormal i → ∃ v : U ⟶ R, v ≫ j = i)
    (h : reductiveRank R (closedPoint k) = 0) : IsSemisimpleGroup G := by
  have := hG.isAffineHom
  have := hG.smooth
  have := hG.connectedSpace
  have := hj.smooth
  have := hj.connectedSpace
  have := hj.isClosedImmersion
  have : IsAffineHom R.X.hom := by
    rw [← Over.w j.hom.hom]
    infer_instance
  refine (isSemisimpleGroup_iff_radical hj hmax).mpr (hG.eq_one R j ?_)
  exact ⟨hj.isClosedImmersion, hj.smooth, hj.connectedSpace, isUnipotent_of_reductiveRank_eq_zero h, hj.isNormal⟩

/-- XIX 1.11, (ii) ⇒ (i) and "`Q = rad(G)`": let `G` be a reductive group over an algebraically closed field that is not a
torus, and `i : Q ⟶ G` a central torus with `dim Q + 1 = rgred(G)`. Let `q : G ⟶ G'` be a surjective homomorphism onto a
smooth connected affine group with kernel `Q` (so `G' = G / Q`). Then `G'` is semisimple of reductive rank `1`, and `Q` is
the radical of `G`: every smooth connected solvable normal closed subgroup of `G` factors through `Q`. So
`rgss(G) = rgred(G / rad(G)) = 1`.

How this differs from SGA:
* SGA takes a maximal torus `T` with `G ≠ T`, and a subtorus `Q` of `T` of codimension `1`, central in `G`. Here `G ≠ T`
  is "`G` is not diagonalizable" (for a maximal torus `T`, `G = T` iff `G` is a torus), and "`Q ⊆ T` of codimension `1`"
  is `dim Q + 1 = rgred(G)`: a central torus lies in every maximal torus (1.6.2 (iii)), and `dim T = rgred(G)`.
* A torus is a smooth connected closed subgroup of multiplicative type. Its dimension is the Krull dimension.
* `G / Q` is given by `q`, as in `isSemisimpleGroup_quotient_iff`.
* SGA uses `rgss(G) = rgss(G / Q)`. The proof here does not: if `rgss(G / Q) = 0`, then `G / Q` is a torus, so `G(k)` is
  solvable, so `G` is a torus (1.6.1). -/
theorem IsReductiveGroup.isSemisimpleGroup_quotient_of_central_torus {G G' Q : Grp (Over (Spec (.of k)))}
    (hG : IsReductiveGroup G) (hGT : ¬ IsDiagonalizable G) (i : Q ⟶ G) [IsClosedImmersion i.hom.hom.left]
    [Smooth Q.X.hom] [ConnectedSpace Q.X.left] (hi : IsCentralHom i) (hQ : IsMultiplicativeType Q)
    (hdim : topologicalKrullDim Q.X.left + 1 = reductiveRank G (closedPoint k))
    [IsAffineHom G'.X.hom] [Smooth G'.X.hom] [ConnectedSpace G'.X.left] (q : G ⟶ G') [Surjective q.hom.hom.left]
    (hP : IsKernel i q) :
    IsSemisimpleGroup G' ∧
      (∀ (U : Grp (Over (Spec (.of k)))) (c : U ⟶ G), IsConnectedSolvableNormal c → ∃ v : U ⟶ Q, v ≫ i = c) ∧
      reductiveRank G' (closedPoint k) = 1 := by
  have := hG.isAffineHom
  have := hG.smooth
  have := hG.connectedSpace
  have : IsAffineHom Q.X.hom := by
    rw [← Over.w i.hom.hom]
    infer_instance
  have hcQ : IsCommMonObj Q.X := hQ.isCommMonObj
  have hQd : IsDiagonalizable Q :=
    isDiagonalizable_of_isReductiveGroup (isReductiveGroup_of_isMultiplicativeType hQ) fun _ x y ↦ mul_comm x y
  -- the reductive rank of `G / Q` is `1`
  have hrQ := reductiveRank_eq_topologicalKrullDim hQd
  have hrk := reductiveRank_eq_add q i hP
  have hr1 : reductiveRank G' (closedPoint k) = 1 := by
    rw [← hrQ] at hdim
    have h2 : ((reductiveRank Q (closedPoint k) + 1 : ℕ) : WithBot ℕ∞) = reductiveRank G (closedPoint k) := by
      push_cast
      exact hdim
    have h3 := Nat.cast_injective h2
    omega
  have hG' : IsReductiveGroup G' := hG.of_surjective q
  -- the radical of `G / Q`, and the semisimple quotient
  obtain ⟨R', S', j', q', hj', hmax', hS', -, hsu', hker', hrk'⟩ := exists_semisimple_quotient_reductiveRank (G := G')
  have hGs : IsSemisimpleGroup G' := by
    rcases Nat.eq_zero_or_pos (reductiveRank R' (closedPoint k)) with h0 | hpos
    · exact hG'.isSemisimpleGroup_of_reductiveRank_radical_eq_zero hj' hmax' h0
    · -- otherwise `G / Q` is its radical, a torus, and `G` is solvable
      exfalso
      have hS0 : reductiveRank S' (closedPoint k) = 0 := by omega
      have h1 : 𝟙 S'.X = 1 := hS'.eq_one_of_reductiveRank_eq_zero hS0
      have hR'd : IsDiagonalizable R' := (isReductiveGroup_iff_radical hj' hmax').mp hG'
      have hcR' : IsCommMonObj R'.X := (isMultiplicativeType_of_isDiagonalizable hR'd).isCommMonObj
      have hcomm : ∀ ⦃T : Over (Spec (.of k))⦄ (x y : T ⟶ G'.X), x * y = y * x := by
        intro T x y
        have hx : x ≫ q'.hom.hom = 1 := by rw [← Category.comp_id q'.hom.hom, h1, MonObj.comp_one, MonObj.comp_one]
        have hy : y ≫ q'.hom.hom = 1 := by rw [← Category.comp_id q'.hom.hom, h1, MonObj.comp_one, MonObj.comp_one]
        obtain ⟨x', rfl⟩ := hker'.exists_fac x hx
        obtain ⟨y', rfl⟩ := hker'.exists_fac y hy
        rw [← MonObj.mul_comp, ← MonObj.mul_comp, mul_comm x' y']
      have hcG' : IsCommMonObj G'.X := (isDiagonalizable_of_isReductiveGroup hG' hcomm |> isMultiplicativeType_of_isDiagonalizable).isCommMonObj
      have hsol := isSolvable_points_of_central_quotient i q hP
      exact hGT (isDiagonalizable_of_isReductiveGroup hG fun _ x y ↦ hG.mul_comm_of_isSolvable x y)
  obtain ⟨-, hfac⟩ := (isSemisimpleGroup_quotient_iff i hi hQ q hP).mp hGs
  exact ⟨hGs, hfac, hr1⟩

/-- XIX 1.11, (i) ⇒ (ii): let `G` be a reductive group over an algebraically closed field, `j : R ⟶ G` its radical, and
`q : G ⟶ S` a surjective homomorphism onto a semisimple group with kernel `R` (so `S = G / rad(G)`). If `rgss(G) = 1`,
that is, `rgred(S) = 1`, then `G` is not a torus, and `R` is a central torus with `dim R + 1 = rgred(G)`.

How this differs from SGA:
* SGA proves (i) ⇒ (v) ⇒ (iv) ⇒ (iii) ⇒ (ii), through BIBLE 6.1, 10.4, 11.3 and 12.1. The direct proof here takes
  `Q = rad(G)`: the radical is a central torus (1.6.2 (iv)), and `rgred(G) = rgss(G) + dim(rad(G))` (1.8).
* "`G ≠ T`" is "`G` is not diagonalizable", and "`Q ⊆ T` of codimension `1`" is `dim Q + 1 = rgred(G)`, as in
  `isSemisimpleGroup_quotient_of_central_torus`. -/
theorem IsReductiveGroup.isCentralHom_radical_of_reductiveRank_eq_one {G R S : Grp (Over (Spec (.of k)))}
    (hG : IsReductiveGroup G) {j : R ⟶ G} (hj : IsConnectedSolvableNormal j)
    (hmax : ∀ (U : Grp (Over (Spec (.of k)))) (i : U ⟶ G), IsConnectedSolvableNormal i → ∃ v : U ⟶ R, v ≫ j = i)
    (hS : IsSemisimpleGroup S) (q : G ⟶ S) [Surjective q.hom.hom.left] (hker : IsKernel j q)
    (h1 : reductiveRank S (closedPoint k) = 1) :
    ¬ IsDiagonalizable G ∧ IsCentralHom j ∧ IsMultiplicativeType R ∧
      topologicalKrullDim R.X.left + 1 = reductiveRank G (closedPoint k) := by
  have := hG.isAffineHom
  have := hG.smooth
  have := hG.connectedSpace
  have := hS.isAffineHom
  have := hS.smooth
  have := hS.connectedSpace
  have := hj.smooth
  have := hj.connectedSpace
  have := hj.isClosedImmersion
  have : IsAffineHom R.X.hom := by
    rw [← Over.w j.hom.hom]
    infer_instance
  obtain ⟨hRd, hjc⟩ := hG.isDiagonalizable_radical hj
  have hrR := reductiveRank_eq_topologicalKrullDim hRd
  have hrk := reductiveRank_eq_add q j hker
  have hdim : topologicalKrullDim R.X.left + 1 = reductiveRank G (closedPoint k) := by
    rw [← hrR, hrk, h1, add_comm]
    push_cast
    rfl
  refine ⟨fun hGd ↦ ?_, hjc, isMultiplicativeType_of_isDiagonalizable hRd, hdim⟩
  -- if `G` is a torus, it is its own radical, so `dim R = dim G = rgred(G)`
  have hcG : IsCommMonObj G.X := (isMultiplicativeType_of_isDiagonalizable hGd).isCommMonObj
  have hGs : IsConnectedSolvableNormal (𝟙 G) :=
    ⟨inferInstanceAs (IsClosedImmersion (𝟙 G.X.left)), hG.smooth, hG.connectedSpace,
      Group.isSolvable_of_comm fun a b ↦ mul_comm a b, isNormal_rangeFunctor_id G⟩
  obtain ⟨v, hv⟩ := hmax G (𝟙 G) hGs
  have hv' : v.hom.hom.left ≫ j.hom.hom.left = 𝟙 _ := congr(($hv).hom.hom.left)
  have hjv : j.hom.hom.left ≫ v.hom.hom.left = 𝟙 _ := by
    rw [← cancel_mono j.hom.hom.left, Category.assoc, hv', Category.comp_id, Category.id_comp]
  have : IsIso j.hom.hom.left := ⟨⟨v.hom.hom.left, hjv, hv'⟩⟩
  have hGr := reductiveRank_eq_topologicalKrullDim hGd
  rw [IsHomeomorph.topologicalKrullDim_eq _ (Scheme.Hom.homeomorph j.hom.hom.left).isHomeomorph, ← hGr] at hdim
  have h2 : ((reductiveRank G (closedPoint k) + 1 : ℕ) : WithBot ℕ∞) = reductiveRank G (closedPoint k) := by
    push_cast
    exact hdim
  have h3 := Nat.cast_injective h2
  omega

end SGA.SGA3.ExposeXIX
