/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeXVII.UnipotentRankZero
import SGA.SGA3.ExposeXVII.MultiplicativeHomCriterion
import SGA.SGA3.ExposeXII.MaximalTorusContainsCentre
import SGA.SGA3.ExposeX.HomDescent


/-!
# SGA 3, Exposé XVII, 4.6.1 (i), with the groups `μ_n`

Let `G` be a smooth connected affine group over an algebraically closed field `k`.

* `isUnipotent_iff_exists_not_mono_kummer`: **4.6.1 (i)**. `G` is unipotent iff, for some `n > 1`,
  `G` contains no subgroup isomorphic to `μ_n` (no monomorphism `μ_n → G`); then this holds for
  every `n > 1` (`not_mono_kummer_of_isUnipotent`). The version with `𝔾ₘ` is
  `isUnipotent_iff_forall_torus` (`UnipotentRankZero`).

If `G` is not unipotent, its reductive rank `m` is positive (4.1.1), a maximal torus is a
monomorphism `D(ℤ^m) → G` (`exists_torusSections_mono`), and `μ_n = D(ℤ/n) → D(ℤ^m)` is a closed
immersion, dual to the projection `ℤ^m → ℤ/n` on the first coordinate.
-/

set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open SGA.SGA3.ExposeIX SGA.SGA3.ExposeX SGA.SGA3.ExposeXI SGA.SGA3.ExposeXII SGA.SGA1.ExposeXI

namespace SGA.SGA3.ExposeXVII

variable {k : Type u} [Field k] [IsAlgClosed k] {G : Grp (Over (Spec (.of k)))}
  [IsAffineHom G.X.hom] [Smooth G.X.hom] [ConnectedSpace G.X.left]

omit [IsAlgClosed k] [IsAffineHom G.X.hom] [Smooth G.X.hom] [ConnectedSpace G.X.left] in
/-- A unipotent group contains no `μ_n`, `n > 1`. -/
theorem not_mono_kummer_of_isUnipotent (hG : IsUnipotent G) {n : ℕ} (hn : 1 < n)
    (i : Grp.mk (kummerGroup (Spec (.of k)) n) ⟶ G) : ¬ Mono i.hom.hom := by
  intro hi
  have h1 := hom_eq_one_of_isUnipotent (isMultiplicativeType_diagonalizableGroup _ _) hG i
  have : Fact (1 < n) := ⟨hn⟩
  have : Nontrivial (MulZMod.{u} n) :=
    inferInstanceAs (Nontrivial (Multiplicative (ULift (ZMod n))))
  obtain ⟨T, y, hy⟩ := exists_point_ne_one_diagonalizable (R := k) (N := MulZMod.{u} n)
  refine hy ((cancel_mono i.hom.hom).1 ?_)
  change y ≫ i.hom.hom = (1 : T ⟶ (Grp.mk (kummerGroup (Spec (.of k)) n)).X) ≫ i.hom.hom
  rw [MonObj.one_comp, h1, MonObj.comp_one]

omit [IsAlgClosed k] [IsAffineHom G.X.hom] [Smooth G.X.hom] [ConnectedSpace G.X.left] in
/-- A homomorphism over the base from sections that are injective is a monomorphism. -/
lemma mono_homOfSections {H : Grp (Over (Spec (.of k)))}
    {φ : HomSections H G (𝟙_ (Over (Spec (.of k))))} (hφ : IsMonoSections φ) :
    Mono (homOfSections φ).hom.hom :=
  ⟨fun {T} x y hxy ↦ by
    rw [comp_homOfSections, comp_homOfSections] at hxy
    exact hφ (toUnit T) hxy⟩

/-- For `m ≥ 1` and any `n`, the map `ℤ^m → ℤ/n` on the first coordinate is onto. -/
lemma exists_surjective_torusChar {m : ℕ} (hm : m ≠ 0) (n : ℕ) :
    ∃ q : TorusChar.{u} m →* MulZMod.{u} n, Function.Surjective q := by
  let i₀ : ULift.{u} (Fin m) := ⟨⟨0, Nat.pos_of_ne_zero hm⟩⟩
  let qa : (ULift.{u} (Fin m) → ℤ) →+ ULift.{u} (ZMod n) :=
    AddEquiv.ulift.symm.toAddMonoidHom.comp
      ((Int.castAddHom (ZMod n)).comp (Pi.evalAddMonoidHom _ i₀))
  refine ⟨AddMonoidHom.toMultiplicative qa, fun z ↦ ?_⟩
  obtain ⟨w, hw⟩ := ZMod.intCast_surjective (Multiplicative.toAdd z).down
  refine ⟨Multiplicative.ofAdd (Pi.single i₀ w), ?_⟩
  apply Multiplicative.toAdd.injective
  apply ULift.ext
  change ((Pi.single i₀ w : ULift.{u} (Fin m) → ℤ) i₀ : ZMod n) = (Multiplicative.toAdd z).down
  rw [Pi.single_eq_same, hw]

/-- **XVII 4.6.1 (i)**, with `μ_n`: over an algebraically closed field, a smooth connected affine
group which contains no `μ_n` for some `n > 1` is unipotent. Otherwise its reductive rank `m` is
positive (4.1.1), a maximal torus is a monomorphism `D(ℤ^m) → G`, and `μ_n = D(ℤ/n) ⊂ D(ℤ^m)`. -/
theorem isUnipotent_of_forall_not_mono_kummer {n : ℕ}
    (h : ∀ i : Grp.mk (kummerGroup (Spec (.of k)) n) ⟶ G, ¬ Mono i.hom.hom) : IsUnipotent G := by
  by_contra hG
  rw [isUnipotent_iff_reductiveRank_eq_zero] at hG
  obtain ⟨L, hL, hr⟩ := exists_subtorus_of_isAlgClosed (G := G) (IsLocalRing.closedPoint k)
    (𝟙 (Spec (.of k))) rfl
  obtain ⟨m, φ, hφ, hLφ⟩ := exists_torusSections_mono hL
  have hm : HasRankAt L (IsLocalRing.closedPoint k) m :=
    hasTypeAt_of_imageSections (𝟙 _) hφ ((SubgroupSections.res_id _).trans hLφ) _
  have hm0 : m ≠ 0 := by
    rw [← hr.eq hm]
    exact hG
  obtain ⟨q, hq⟩ := exists_surjective_torusChar hm0 n
  have : IsClosedImmersion (diagonalizableMap (Spec (.of k)) q).left :=
    isClosedImmersion_diagonalizableMap _ hq
  let W : Grp.mk (kummerGroup (Spec (.of k)) n) ⟶
      Grp.mk (diagonalizableGroup (Spec (.of k)) (TorusChar.{u} m)) :=
    Grp.homMk (diagonalizableMap _ q)
  have hWm : Mono W.hom.hom := ExposeXII.mono_of_isClosedImmersion (diagonalizableMap _ q)
  let ψ := precompSections W φ
  have hψ : IsMonoSections ψ := fun Z f x y hxy ↦ (cancel_mono W.hom.hom).1 (hφ f hxy)
  exact h (homOfSections ψ) (mono_homOfSections hψ)

/-- **XVII 4.6.1 (i)**, with `μ_n`: over an algebraically closed field, a smooth connected affine
group is unipotent iff it contains no `μ_n` for some (equivalently, every) `n > 1`. -/
theorem isUnipotent_iff_exists_not_mono_kummer :
    IsUnipotent G ↔ ∃ n : ℕ, 1 < n ∧
      ∀ i : Grp.mk (kummerGroup (Spec (.of k)) n) ⟶ G, ¬ Mono i.hom.hom :=
  ⟨fun hG ↦ ⟨2, one_lt_two, not_mono_kummer_of_isUnipotent hG one_lt_two⟩,
    fun ⟨_, _, h⟩ ↦ isUnipotent_of_forall_not_mono_kummer h⟩

end SGA.SGA3.ExposeXVII
