/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeXVII.UnipotentRankZero
import SGA.SGA3.ExposeXVII.UnipotentKummer
import SGA.SGA3.ExposeXIX.FieldExtension
import SGA.SGA3.ExposeVIA.ConnectedComponents
import SGA.SGA3.ExposeXII.BaseChange


/-!
# SGA 3, Exposé XVII, 4.1.1, (i) ⇔ (iv) ⇔ (v), over any field

* `isUnipotent_iff_reductiveRank_eq_zero_of_field`: a smooth connected affine group over any field
  is unipotent iff its reductive rank is zero.
* `isUnipotent_iff_exists_not_mono_kummer_of_field`: (i) ⇔ (iv), `G_K` contains no `μ_n` for some
  `n > 1`, `K` an algebraic closure. The case of an algebraically closed field is
  `isUnipotent_iff_reductiveRank_eq_zero` (`UnipotentRankZero`).
-/

set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open SGA.SGA3.ExposeIX SGA.SGA3.ExposeXI SGA.SGA3.ExposeXII SGA.SGA3.ExposeVIII GroupScheme
open SGA.SGA1.ExposeXI (kummerGroup)

namespace SGA.SGA3.ExposeXVII

variable {k : Type u} [Field k] {G : Grp (Over (Spec (.of k)))} [IsAffineHom G.X.hom]
  [Smooth G.X.hom] [ConnectedSpace G.X.left]

/-- **XVII 4.1.1**, (i) ⇔ (v), over any field: a smooth connected affine group is unipotent iff its
reductive rank is zero (its maximal tori are trivial). Over an algebraic closure `K` of `k`, `G_K`
is still smooth, affine and connected (`G` has a rational point, VI_A 2.1.2), and both conditions
are invariant under the extension (`isUnipotent_baseChange_iff`, `reductiveRank_baseChange`). -/
theorem isUnipotent_iff_reductiveRank_eq_zero_of_field :
    IsUnipotent G ↔ reductiveRank G (IsLocalRing.closedPoint k) = 0 := by
  let K := AlgebraicClosure k
  let G' := (GroupScheme.baseChange (specBase k K)).obj G
  obtain ⟨C, _, _, ⟨eG⟩⟩ := exists_specGrp_iso (R := CommRingCat.of k) G
  have hft : Algebra.FiniteType k C := finiteType_of_iso eG
  have haff : IsAffineHom G'.X.hom :=
    MorphismProperty.pullback_snd (P := @IsAffineHom) G.X.hom (specBase k K) inferInstance
  have hsm : Smooth G'.X.hom :=
    MorphismProperty.pullback_snd (P := @Smooth) G.X.hom (specBase k K) inferInstance
  have hconn : ConnectedSpace G'.X.left :=
    ExposeVIA.connectedSpace_pullback G.X.hom (specBase k K) (η[G.X]).left (Over.w η[G.X])
  have hrank : reductiveRank G' (IsLocalRing.closedPoint K) =
      reductiveRank G (IsLocalRing.closedPoint k) := by
    rw [reductiveRank_baseChange]
    congr 1
    exact Subsingleton.elim _ _
  rw [← isUnipotent_baseChange_iff eG K, ← hrank]
  exact isUnipotent_iff_reductiveRank_eq_zero

/-- **XVII 4.1.1**, (i) ⇔ (iv), over any field: a smooth connected affine group is unipotent iff,
for some `n > 1`, `G_K` contains no subgroup isomorphic to `μ_n`, where `K` is an algebraic closure
of `k`. -/
theorem isUnipotent_iff_exists_not_mono_kummer_of_field :
    IsUnipotent G ↔ ∃ n : ℕ, 1 < n ∧
      ∀ i : Grp.mk (kummerGroup (Spec (.of (AlgebraicClosure k))) n) ⟶
        (GroupScheme.baseChange (specBase k (AlgebraicClosure k))).obj G, ¬ Mono i.hom.hom := by
  let K := AlgebraicClosure k
  let G' := (GroupScheme.baseChange (specBase k K)).obj G
  obtain ⟨C, _, _, ⟨eG⟩⟩ := exists_specGrp_iso (R := CommRingCat.of k) G
  have hft : Algebra.FiniteType k C := finiteType_of_iso eG
  have : IsAffineHom G'.X.hom :=
    MorphismProperty.pullback_snd (P := @IsAffineHom) G.X.hom (specBase k K) inferInstance
  have : Smooth G'.X.hom :=
    MorphismProperty.pullback_snd (P := @Smooth) G.X.hom (specBase k K) inferInstance
  have : ConnectedSpace G'.X.left :=
    ExposeVIA.connectedSpace_pullback G.X.hom (specBase k K) (η[G.X]).left (Over.w η[G.X])
  rw [← isUnipotent_baseChange_iff eG K]
  exact isUnipotent_iff_exists_not_mono_kummer

end SGA.SGA3.ExposeXVII
