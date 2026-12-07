/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeXIX.SolvableRadical
import SGA.SGA3.ExposeXVII.UnipotentSeries

/-!
# SGA 3, Exposé XVII, 4.1.1 and 4.6.1: groups without tori are unipotent

Let `G` be a smooth connected affine group over an algebraically closed field `k`.

* `isUnipotent_iff_reductiveRank_eq_zero`: 4.1.1, (i) ⇔ (v). The group `G` is unipotent iff its reductive rank is
  zero, so iff its maximal tori are trivial.
* `isUnipotent_iff_forall_torus`: 4.6.1 (i). The group `G` is unipotent iff every homomorphism from a torus to `G`
  is trivial.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open SGA.SGA3.ExposeIX SGA.SGA3.ExposeXI SGA.SGA3.ExposeXII

namespace SGA.SGA3.ExposeXVII

variable {k : Type u} [Field k] [IsAlgClosed k] {G : Grp (Over (Spec (.of k)))} [IsAffineHom G.X.hom]
  [Smooth G.X.hom] [ConnectedSpace G.X.left]

omit [IsAlgClosed k] in
/-- A group of multiplicative type that embeds by the trivial homomorphism has rank zero. -/
lemma rank_eq_zero_of_hom_eq_one {H G' : Grp (Over (Spec (.of k)))} (h : H ⟶ G') [Mono h.hom.hom]
    (hH : IsMultiplicativeType H) (h1 : h.hom.hom = 1) {s : Spec (.of k)} {r : ℕ}
    (hr : HasType H s (TorusChar.{u} r)) : r = 0 := by
  have hid : H.X.hom ≫ (η[H.X]).left = 𝟙 H.X.left := by
    have h2 : toUnit H.X ≫ η[H.X] = 𝟙 H.X := by
      rw [← cancel_mono h.hom.hom, h1, MonObj.comp_one, MonObj.comp_one]
    exact congrArg (fun f ↦ f.left) h2
  have hiso : IsIso H.X.hom := by
    refine ⟨(η[H.X]).left, hid, ?_⟩
    exact Over.w η[H.X]
  have hsub : Subsingleton (TorusChar.{u} r) := (hH.isIso_iff.mp hiso) s _ hr
  by_contra hne
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hne
  have h01 := Subsingleton.elim (Multiplicative.ofAdd (fun _ ↦ 0 : ULift.{u} (Fin (n + 1)) → ℤ))
    (Multiplicative.ofAdd (fun _ ↦ 1))
  exact zero_ne_one (congrFun (congrArg Multiplicative.toAdd h01) ⟨0⟩)

omit [ConnectedSpace G.X.left] in
/-- If every homomorphism from a torus to `G` is trivial, the reductive rank of `G` is zero. -/
lemma reductiveRank_eq_zero_of_forall_torus
    (h : ∀ (H : Grp (Over (Spec (.of k)))) (v : H ⟶ G), IsTorus H → v.hom.hom = 1) :
    reductiveRank G (IsLocalRing.closedPoint k) = 0 := by
  obtain ⟨L, hL, hr⟩ := exists_subtorus_of_isAlgClosed (G := G) (IsLocalRing.closedPoint k)
    (𝟙 (Spec (.of k))) rfl
  obtain ⟨H, j, hH, hft, hmono, rfl⟩ := hL.1
  have hT : IsTorus H := (isTorusSubgroup_image_iff j hH).mp hL
  have h2 : (j ≫ (GroupScheme.baseChangeId G).hom).hom.hom = 1 := h H _ hT
  have hm : Mono (j ≫ (GroupScheme.baseChangeId G).hom).hom.hom := by
    have : IsIso (GroupScheme.baseChangeId G).hom.hom.hom :=
      inferInstanceAs (IsIso ((Grp.forget _).map (GroupScheme.baseChangeId G).hom))
    exact mono_comp j.hom.hom (GroupScheme.baseChangeId G).hom.hom.hom
  exact rank_eq_zero_of_hom_eq_one _ hH h2 ((hasTypeAt_image_iff j hH _).mp hr)

/-- XVII.4.6.1 (i), for `𝔾ₘ`, over an algebraically closed field: a smooth connected affine group is unipotent iff
every homomorphism from a torus to it is trivial. (SGA: iff it has no subgroup isomorphic to `𝔾ₘ`. SGA also has the
version with the groups `μ_n`.) -/
theorem isUnipotent_iff_forall_torus :
    IsUnipotent G ↔ ∀ (H : Grp (Over (Spec (.of k)))) (v : H ⟶ G), IsTorus H → v.hom.hom = 1 :=
  ⟨fun hG _ v hH ↦ hom_eq_one_of_isUnipotent hH.isMultiplicativeType hG v,
    fun h ↦ ExposeXIX.isUnipotent_of_reductiveRank_eq_zero (reductiveRank_eq_zero_of_forall_torus h)⟩

/-- XVII.4.1.1, (i) ⇔ (v), over an algebraically closed field: a smooth connected affine group is unipotent iff its
reductive rank is zero. The reductive rank is the largest rank of a torus in `G`. -/
theorem isUnipotent_iff_reductiveRank_eq_zero :
    IsUnipotent G ↔ reductiveRank G (IsLocalRing.closedPoint k) = 0 :=
  ⟨fun hG ↦ reductiveRank_eq_zero_of_forall_torus (isUnipotent_iff_forall_torus.mp hG),
    fun h ↦ ExposeXIX.isUnipotent_of_reductiveRank_eq_zero h⟩

end SGA.SGA3.ExposeXVII
