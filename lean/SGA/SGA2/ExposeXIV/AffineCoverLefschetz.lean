/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA2.ExposeXIV.AffineLefschetzComplexes
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ClopenDecomposition
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.OpensAcyclicityTransport
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ClosedFibreTwoChartVanishing
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.CohomologicalDimension.AffineOpensReduction

/-!
# The affine Lefschetz theorem on a union of `c + 1` affine opens (the first step of XIV.4.3)

SGA 2 XIV.4.3 covers `U` by `c + 1` affine opens. On each of them `Hⁱ = 0` for `i > N` (XIV.3.1). The spectral
sequence of the covering (SGA 4 V 2.4) then gives `Hⁱ(U) = 0` for `i > N + c`. This file proves that step, with
Mayer–Vietoris in place of the spectral sequence.

* `smallEtalePullbackAbIsoOpensRestrict`: the inverse image along the inclusion of an open `V` is the restriction to
  `V` (Stacks' `smallEtaleOpensRestrict`).
* `subsingleton_H_smallEtaleOpensRestrict_of_pointDelta_le`: XIV.3.7 (ii) ⇒ (i) for one sheaf, on an affine open,
  with Stacks' restriction.
* `subsingleton_opensH_iSup_of_isAffineOpen`: if `Hᵠ(V, F) = 0` for `q > N` on every affine open `V`, then
  `Hᵠ(V₀ ∪ … ∪ V_c, F) = 0` for `q > N + c` (on Stacks' one-universe model of the small étale site).
* `subsingleton_sheafH_of_affine_cover`: the same for the whole scheme, on Mathlib's small étale site.
* `subsingleton_etaleDerivedCohomology_of_pointDelta_le_of_cover`: XIV.3.7 (ii) ⇒ (i) for a complex on a scheme
  that is a union of `c + 1` affine opens: `Hⁱ(X, K) = 0` for `i > n + c`.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite Stacks.EtaleCohomology

attribute [local instance] HasDerivedCategory.standard

namespace SGA.SGA2.ExposeXIV

/-- The inverse image along the inclusion of an open subscheme `V` is the restriction to `V` (Stacks'
`smallEtaleOpensRestrict`, which sends a sheaf to its sections over schemes étale over `V`). -/
def smallEtalePullbackAbIsoOpensRestrict {X : Scheme.{u}} (V : X.Opens) :
    smallEtalePullbackAb V.ι ≅ OpensAcyclicity.smallEtaleOpensRestrict X V :=
  smallEtalePullbackAbRestrictionIso V.ι

/-- XIV.3.7, (ii) ⇒ (i), for one sheaf on an affine open `V`, with Stacks' restriction to `V`, from XIV.3.1
(`AffineLefschetzStatement`). Let `S = Spec A` be strictly local, excellent, of characteristic zero, `f : X ⟶ S`
locally of finite type, `F` a torsion sheaf on `X` with `δ(x) ≤ n` wherever a geometric stalk of `F` is not zero.
Then `Hᵠ(V, F|_V) = 0` for `q > n`. -/
theorem subsingleton_H_smallEtaleOpensRestrict_of_pointDelta_le (hL : AffineLefschetzStatement.{u})
    (A : CommRingCat.{u}) [StrictlyHenselianLocalRing A] [Algebra ℚ A] (hA : IsExcellent A) {X : Scheme.{u}}
    (f : X ⟶ Spec A) [LocallyOfFiniteType f] (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1})
    (hF : Stacks.Torsion.torsionSheafProperty X.smallEtaleTopology F) (n : ℕ)
    (hn : ∀ x ∈ smallEtaleSupport F, pointDelta f x ≤ n) (V : X.Opens) (hV : IsAffineOpen V) (q : ℕ)
    (hq : n < q) :
    Subsingleton (Sheaf.H.{u + 1} ((OpensAcyclicity.smallEtaleOpensRestrict X V).obj F) q) := by
  have : IsAffine V := hV
  refine hL A hA V (V.ι ≫ f) _ (Scheme.torsionSheafProperty_smallEtaleOpensRestrict X V F hF) n
    (fun x hx ↦ ?_) q hq
  -- the support of the restriction lies over the support of `F`
  have hsupp : smallEtaleSupport ((OpensAcyclicity.smallEtaleOpensRestrict X V).obj F) ⊆
      V.ι ⁻¹' smallEtaleSupport F := by
    rw [smallEtaleSupport_subset_iff]
    intro s hs
    exact (((smallEtaleSupport_subset_iff F _).1 le_rfl ⟨s.residueField, s.hom ≫ V.ι⟩ hs).of_iso
      ((smallEtaleStalkPullbackAbIso V.ι s.hom).app F)).of_iso
      ((smallEtaleStalkAb s.hom).mapIso ((smallEtalePullbackAbIsoOpensRestrict V).app F).symm)
  rw [pointDelta_comp_of_etale]
  exact hn _ (hsupp hx)

/-- **The Mayer–Vietoris step of XIV.4.3**, on Stacks' one-universe model of the small étale site. Let `X` have
affine diagonal (for example `X` separated), and let `F` be an abelian sheaf with `Hᵠ(V, F) = 0` for `q > N` on every
affine open `V`. Then `Hᵠ(V₀ ∪ … ∪ V_c, F) = 0` for `q > N + c` whenever `V₀, …, V_c` are affine opens. -/
theorem subsingleton_opensH_iSup_of_isAffineOpen {X : Scheme.{u}}
    [IsAffineHom (pullback.diagonal (terminal.from X))]
    (F : Sheaf (MayerVietoris.topology X) AddCommGrpCat.{u + 1}) (N : ℕ)
    (hF : ∀ V : X.Opens, IsAffineOpen V → ∀ q, N < q →
      Subsingleton (F.H' q ((MayerVietoris.opensToSite X).obj V))) :
    ∀ (c : ℕ) (V : Fin (c + 1) → X.Opens), (∀ k, IsAffineOpen (V k)) → ∀ q, N + c < q →
      Subsingleton (F.H' q ((MayerVietoris.opensToSite X).obj (⨆ k, V k))) := by
  intro c
  induction c with
  | zero =>
    intro V hV q hq
    have : ⨆ k, V k = V 0 := le_antisymm (iSup_le fun k ↦ by rw [Fin.fin_one_eq_zero k]) (le_iSup V 0)
    rw [this]
    exact hF _ (hV 0) q (by omega)
  | succ c ih =>
    intro V hV q hq
    obtain ⟨q₀, rfl⟩ : ∃ q₀, q = q₀ + 1 := ⟨q - 1, by omega⟩
    -- split off the last open
    have hsplit : ⨆ k, V k = (⨆ k : Fin (c + 1), V k.castSucc) ⊔ V (Fin.last _) := by
      refine le_antisymm (iSup_le fun k ↦ ?_) (sup_le (iSup_le fun k ↦ le_iSup V _) (le_iSup V _))
      induction k using Fin.lastCases with
      | last => exact le_sup_right
      | cast k => exact le_sup_of_le_left (le_iSup (fun k : Fin (c + 1) ↦ V k.castSucc) k)
    rw [hsplit]
    refine MayerVietoris.subsingleton_cohomologySup_of_subsingleton F _ _ q₀ (q₀ + 1) rfl ?_ ?_ ?_
    · rw [iSup_inf_eq]
      exact ih _ (fun k ↦ (hV k.castSucc).inf (hV (Fin.last _))) q₀ (by omega)
    · exact ih _ (fun k ↦ hV k.castSucc) _ (by omega)
    · exact hF _ (hV _) _ (by omega)

/-- **Vanishing above `N + c` on a union of `c + 1` affine opens**, for a sheaf on Mathlib's small étale site. Let
`X` have affine diagonal and be covered by `c + 1` affine opens, and let `G` be an abelian sheaf on `X_ét` such that,
on every affine open `V`, `Hᵠ(V, G|_V) = 0` for `q > N`. Then `Hᵠ(X, G) = 0` for `q > N + c`. -/
theorem subsingleton_sheafH_of_affine_cover {X : Scheme.{u}}
    [IsAffineHom (pullback.diagonal (terminal.from X))]
    (G : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}) (N : ℕ)
    (hG : ∀ V : X.Opens, IsAffineOpen V → ∀ q, N < q →
      Subsingleton (Sheaf.H.{u + 1} ((OpensAcyclicity.smallEtaleOpensRestrict X V).obj G) q))
    (c : ℕ) (V : Fin (c + 1) → X.Opens) (hV : ∀ k, IsAffineOpen (V k)) (hcov : ⨆ k, V k = ⊤)
    (q : ℕ) (hq : N + c < q) :
    Subsingleton (Sheaf.H.{u + 1} G q) := by
  have h := subsingleton_opensH_iSup_of_isAffineOpen ((MayerVietoris.mayerVietorisRestrict X).obj G) N
    (fun W hW p hp ↦ OpensAcyclicity.subsingleton_opensCohomology_of_subsingleton_H_smallEtale X W G p
      (hG W hW p hp)) c V hV q hq
  rw [hcov] at h
  have h' : Subsingleton (Sheaf.H.{u + 1} ((MayerVietoris.mayerVietorisRestrict X).obj G) q) :=
    AddCommGrpCat.subsingleton_of_isZero
      (Limits.IsZero.of_iso (AddCommGrpCat.isZero_of_subsingleton
        (G := ((MayerVietoris.mayerVietorisRestrict X).obj G).H' q
          ((MayerVietoris.opensToSite X).obj ⊤)))
        (MayerVietoris.cohomologyTopIsoH X _ q).symm)
  exact Stacks.Cohomology.DenseSubsiteSheaf.subsingleton_H_of_subsingleton_H_restriction_of_isDenseSubsite
    (MayerVietoris.topology X) X.smallEtaleTopology (AsSmall.down : MayerVietoris.Site X ⥤ X.Etale)
    (MayerVietoris.selfIsTerminal X) (MayerVietoris.isTerminalAsSmallDownSelf X) G q h'

/-- **XIV.3.7, (ii) ⇒ (i), on a union of `c + 1` affine opens**, from XIV.3.1 (`AffineLefschetzStatement`) and
Mayer–Vietoris. This is the first step of SGA's proof of XIV.4.3. Let `S = Spec A` be strictly local, excellent, of
characteristic zero, `f : X ⟶ S` locally of finite type, with `X` covered by `c + 1` affine opens and with affine
diagonal (for example `X` separated). Let `K` be a complex on `X` with degrees bounded below whose cohomology sheaves
are torsion, such that `j ≤ n` and `δ(x) ≤ n - j` wherever a geometric stalk of `ℋ^j(K)` at `x` is not zero. Then
`Hⁱ(X, K) = 0` for `i > n + c`. -/
theorem subsingleton_etaleDerivedCohomology_of_pointDelta_le_of_cover (hL : AffineLefschetzStatement.{u})
    (A : CommRingCat.{u}) [StrictlyHenselianLocalRing A] [Algebra ℚ A] (hA : IsExcellent A) {X : Scheme.{u}}
    [IsAffineHom (pullback.diagonal (terminal.from X))]
    (f : X ⟶ Spec A) [LocallyOfFiniteType f] (K : EtaleDerived X) (a : ℤ) [K.IsGE a]
    (hK : ∀ j : ℤ, Stacks.Torsion.torsionSheafProperty X.smallEtaleTopology
      ((DerivedCategory.homologyFunctor _ j).obj K))
    (n : ℤ) (hn : ∀ j : ℤ, ∀ x ∈ smallEtaleSupport ((DerivedCategory.homologyFunctor _ j).obj K),
      j ≤ n ∧ pointDelta f x ≤ (n - j).toNat)
    (c : ℕ) (V : Fin (c + 1) → X.Opens) (hV : ∀ k, IsAffineOpen (V k)) (hcov : ⨆ k, V k = ⊤)
    (i : ℤ) (hi : n + c < i) :
    Subsingleton (etaleDerivedCohomology.{u, 0} X i K) := by
  refine subsingleton_etaleDerivedCohomology_of_isGE (n + c) a K (fun q i hi ↦ ?_) i hi
  by_cases hq : q ≤ n
  · refine subsingleton_etaleDerivedCohomology_single _ q i fun p hp ↦ ?_
    refine subsingleton_sheafH_of_affine_cover _ (n - q).toNat (fun W hW r hr ↦ ?_) c V hV hcov p (by lia)
    exact subsingleton_H_smallEtaleOpensRestrict_of_pointDelta_le hL A hA f _ (hK q) (n - q).toNat
      (fun x hx ↦ (hn q x hx).2) W hW r hr
  · -- the support of `ℋ^q(K)` is empty, so `ℋ^q(K) = 0`
    have hempty : smallEtaleSupport ((DerivedCategory.homologyFunctor _ q).obj K) = ∅ :=
      Set.eq_empty_of_forall_notMem fun x hx ↦ hq (hn q x hx).1
    exact subsingleton_single_of_isZero (isZero_of_smallEtaleSupport_eq_empty _ hempty) q i

end SGA.SGA2.ExposeXIV
