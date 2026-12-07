/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.CommAlg.LaurentKrullDimension
import SGA.SGA3.ExposeXII.MaximalTorusContainsCentre
import SGA.SGA3.ExposeXII.NilpotentRank
import SGA.SGA3.ExposeXIX.CartanSubgroups
import SGA.SGA3.ExposeXIX.SemisimpleRank

/-!
# SGA 3, Exposé XIX, 1.8: the reductive rank of a torus is its dimension

Let `k` be an algebraically closed field.

* `topologicalKrullDim_torusChar`: the split torus `D(ℤ ^ r)` over a field has dimension `r`.
* `reductiveRank_eq_topologicalKrullDim`: a smooth connected diagonalizable group (a torus) has reductive rank equal to its
  dimension.
* `IsReductiveGroup.exists_semisimple_quotient_dim_radical`: 1.8, in SGA's form. For reductive `G`,
  `rgred(G) = rgss(G) + dim(rad(G))`.

The dimension of a scheme is the Krull dimension of its underlying space (`topologicalKrullDim`).

For the rank: a maximal torus `K` of the torus `R` is its own centralizer (1.6.2 (ii)), and every point of `R` centralizes `K`
because `R` is commutative. So `K` is all of `R`, and `R ≅ D(ℤ ^ r)` with `r` the reductive rank.
-/

set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory IsLocalRing
open MonObj SGA.SGA3.ExposeVIII SGA.SGA3.ExposeIX SGA.SGA3.ExposeXI SGA.SGA3.ExposeXII GroupScheme

namespace SGA.SGA3.ExposeXIX

variable {k : Type u} [Field k]

/-- The ring `k[ℤ ^ r]` has Krull dimension `r`. -/
lemma ringKrullDim_torusChar (r : ℕ) : ringKrullDim (MonoidAlgebra k (TorusChar.{u} r)) = r := by
  refine le_antisymm ?_ (le_ringKrullDim_torus k r)
  have h := ringKrullDim_monoidAlgebra_le k (ULift.{u} (Fin r))
  rw [Nat.card_ulift, Nat.card_eq_fintype_card, Fintype.card_fin] at h
  exact h

/-- The split torus `D(ℤ ^ r)` over a field has dimension `r`. -/
lemma topologicalKrullDim_torusChar (r : ℕ) : topologicalKrullDim (diagonalizableGroup (Spec (.of k)) (TorusChar.{u} r)).left = r := by
  let e := diagonalizableGroupSpecIso (M := TorusChar.{u} r) k
  have : IsIso e.hom.hom.hom := inferInstanceAs (IsIso ((Grp.forget _).mapIso e).hom)
  have : IsIso e.hom.hom.hom.left := inferInstanceAs (IsIso ((Over.forget _).map e.hom.hom.hom))
  rw [IsHomeomorph.topologicalKrullDim_eq _ (Scheme.Hom.homeomorph e.hom.hom.hom.left).isHomeomorph]
  change topologicalKrullDim (PrimeSpectrum (MonoidAlgebra k (TorusChar.{u} r))) = r
  rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim, ringKrullDim_torusChar]

variable [IsAlgClosed k]

/-- XIX 1.8, the step "the reductive rank of a torus is its dimension": let `R` be a smooth connected diagonalizable group over an
algebraically closed field (a torus). Its reductive rank is the Krull dimension of `R`. -/
theorem reductiveRank_eq_topologicalKrullDim {R : Grp (Over (Spec (.of k)))} [IsAffineHom R.X.hom] [Smooth R.X.hom] [ConnectedSpace R.X.left]
    (hR : IsDiagonalizable R) : (reductiveRank R (closedPoint k) : WithBot ℕ∞) = topologicalKrullDim R.X.left := by
  let T : Over (Spec (.of k)) := Over.mk (𝟙 (Spec (.of k)))
  let toT (Z : Over (Spec (.of k))) : Z ⟶ T := Over.homMk Z.hom (Category.comp_id _)
  have hRm : IsMultiplicativeType R := isMultiplicativeType_of_isDiagonalizable hR
  have hcomm : IsCommMonObj R.X := hRm.isCommMonObj
  have hred : IsReductiveGroup R := isReductiveGroup_of_isMultiplicativeType hRm
  -- a maximal torus `L`, of rank `rgred(R)`
  obtain ⟨L, hL, hLr⟩ := (hasTorusOfRank_reductiveRank (G := R) (closedPoint k)).exists_subtorus (𝟙 (Spec (.of k))) rfl
  have hK : Maximal IsTorusSubgroup L := maximal_of_hasRankAt hL.1 hLr
  -- every point of `R` is in `L`
  have hall {Z : Over (Spec (.of k))} (f : Z ⟶ T) (g : Z ⟶ R.X) : g ∈ L.carrier f := by
    rw [← hred.centralizer_eq hK]
    exact (mem_centralizerSections f g).mpr fun Z' k' x _ ↦ mul_comm (k' ≫ g) x
  obtain ⟨r, φ, hφ, hLφ⟩ := exists_torusSections_mono hK.1
  have hr : HasRankAt L (closedPoint k) r := hasTypeAt_of_imageSections (𝟙 _) hφ ((SubgroupSections.res_id _).trans hLφ) _
  have hrr : r = reductiveRank R (closedPoint k) := hr.eq hLr
  -- `L` is the image of `ψ : D(ℤ ^ r) ⟶ R`, which is an isomorphism
  let D₀ : Grp (Over (Spec (.of k))) := Grp.mk (diagonalizableGroup (Spec (.of k)) (TorusChar.{u} r))
  let ψ₀ := homOfSectionsOver φ ≫ (GroupScheme.baseChangeId R).hom
  let ψ : D₀ ⟶ R := (GroupScheme.baseChangeId D₀).inv ≫ ψ₀
  have hLψ : L = rangeSections ψ₀ T := by
    rw [hLφ, ← image_homOfSectionsOver, image_eq_rangeSections]
  have hiso1 : IsIso (GroupScheme.baseChangeId D₀).inv.hom.hom :=
    inferInstanceAs (IsIso ((Grp.forget _).mapIso (GroupScheme.baseChangeId D₀)).inv)
  have hiso2 : IsIso (GroupScheme.baseChangeId R).hom.hom.hom :=
    inferInstanceAs (IsIso ((Grp.forget _).mapIso (GroupScheme.baseChangeId R)).hom)
  have hψm : Mono ψ.hom.hom := by
    have m1 : Mono (GroupScheme.baseChangeId D₀).inv.hom.hom := IsIso.mono_of_iso _
    have m2 : Mono (homOfSectionsOver φ).hom.hom := mono_homOfSectionsOver hφ
    have m3 : Mono (GroupScheme.baseChangeId R).hom.hom.hom := IsIso.mono_of_iso _
    have m23 : Mono ((homOfSectionsOver φ).hom.hom ≫ (GroupScheme.baseChangeId R).hom.hom.hom) := mono_comp _ _
    exact mono_comp (GroupScheme.baseChangeId D₀).inv.hom.hom ((homOfSectionsOver φ).hom.hom ≫ (GroupScheme.baseChangeId R).hom.hom.hom)
  obtain ⟨y, hy⟩ := (mem_rangeSections ψ₀ (toT R.X) (𝟙 R.X)).mp (hLψ ▸ hall (toT R.X) (𝟙 R.X))
  have hψe : IsSplitEpi ψ.hom.hom := IsSplitEpi.mk' ⟨y ≫ (GroupScheme.baseChangeId D₀).hom.hom.hom, by
    change y ≫ (GroupScheme.baseChangeId D₀).hom.hom.hom ≫ (GroupScheme.baseChangeId D₀).inv.hom.hom ≫ ψ₀.hom.hom = 𝟙 R.X
    have h1 : (GroupScheme.baseChangeId D₀).hom.hom.hom ≫ (GroupScheme.baseChangeId D₀).inv.hom.hom = 𝟙 _ :=
      congr(($((GroupScheme.baseChangeId D₀).hom_inv_id)).hom.hom)
    rw [reassoc_of% h1, hy]⟩
  have hψi : IsIso ψ.hom.hom := isIso_of_mono_of_isSplitEpi _
  have hψl : IsIso ψ.hom.hom.left := inferInstanceAs (IsIso ((Over.forget _).map ψ.hom.hom))
  rw [← IsHomeomorph.topologicalKrullDim_eq _ (Scheme.Hom.homeomorph ψ.hom.hom.left).isHomeomorph, topologicalKrullDim_torusChar, hrr]

/-- XIX 1.8, SGA's form of the semisimple rank: let `G` be a reductive group over an algebraically closed field. There is a
faithfully flat homomorphism `q : G ⟶ Q` onto a semisimple group whose kernel `j : R ⟶ G` is the radical of `G`, and
`rgred(G) = rgss(G) + dim(rad(G))`: the reductive rank of `G` is the reductive rank of `Q = G / rad(G)` plus the dimension of `R`.
(Dimensions are Krull dimensions of the underlying spaces.) -/
theorem IsReductiveGroup.exists_semisimple_quotient_dim_radical {G : Grp (Over (Spec (.of k)))} (hG : IsReductiveGroup G) :
    ∃ (R Q : Grp (Over (Spec (.of k)))) (j : R ⟶ G) (q : G ⟶ Q), IsConnectedSolvableNormal j ∧
      (∀ (U : Grp (Over (Spec (.of k)))) (i : U ⟶ G), IsConnectedSolvableNormal i → ∃ v : U ⟶ R, v ≫ j = i) ∧ IsSemisimpleGroup Q ∧
      Flat q.hom.hom.left ∧ Surjective q.hom.hom.left ∧ IsKernel j q ∧
      (reductiveRank G (closedPoint k) : WithBot ℕ∞) = reductiveRank Q (closedPoint k) + topologicalKrullDim R.X.left := by
  have := hG.isAffineHom
  have := hG.smooth
  have := hG.connectedSpace
  obtain ⟨R, Q, j, q, hj, hmax, hQ, hfl, hsu, hker, hrk⟩ := exists_semisimple_quotient_reductiveRank (G := G)
  have hR : IsDiagonalizable R := (isReductiveGroup_iff_radical hj hmax).mp hG
  have := hj.smooth
  have := hj.connectedSpace
  have := hj.isClosedImmersion
  have : IsAffineHom R.X.hom := by
    rw [← Over.w j.hom.hom]
    infer_instance
  refine ⟨R, Q, j, q, hj, hmax, hQ, hfl, hsu, hker, ?_⟩
  rw [← reductiveRank_eq_topologicalKrullDim hR, hrk]
  push_cast
  rfl

end SGA.SGA3.ExposeXIX
