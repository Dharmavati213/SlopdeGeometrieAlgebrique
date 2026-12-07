/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA4.ExposeX.HenselianUpperBound
import SGA.SGA4.ExposeX.UpperBound
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.CohomologicalDimension.ResidueFieldIntegral
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.CohomologicalDimension.StrictHenselizationField
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.HenselianRings.SpecializationLifting
import StacksFrontier.RingTheory.Henselian.PermanenceOfProperties.NormalityAndDimension

/-!
# SGA 4, Exposé X, 3.2: strict localizations of schemes of finite type over a field, upper bound

Let `X` be locally of finite type over a field `k`, let `A` be the strict localization of `X` at a geometric point, and let `ℓ` be a number which is
invertible in `k`. Then `cd_ℓ R(A) ≤ dim A` (`etaleCohomologicalDimensionAt_rationalFunctionRing_etaleLocalRing_le`). In fact
`cd_ℓ κ(P) ≤ dim A` for every prime `P` of `A` (`etaleCohomologicalDimensionAt_residueField_strictLocalization_le`).

SGA has an equality, and also the case of schemes over a discrete valuation ring. Both are missing.

The proof does not use Lemma 3.3. Let `x` be the image of the geometric point in `X`. The ring `A` contains a separably closed field `L` whose
transcendence degree over `k` is at least that of `κ(x)` (Stacks). The field `κ(P)` is algebraic over the residue field of a generization of `x`. So
its transcendence degree over `L` is at most the dimension of `X` at `x`, minus the transcendence degree of `κ(x)`. This is `dim A`. Now use X.2.1.
-/

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry AlgebraicGeometry.Scheme Stacks.EtaleCohomology IsLocalRing

namespace SGA.SGA4.ExposeX

/-- The dimension of `X` at a point is at most its dimension at a specialization of this point. -/
theorem topologicalKrullDimAt_le_of_specializes {T : Type*} [TopologicalSpace T] {x y : T} (h : x ⤳ y) :
    topologicalKrullDimAt T x ≤ topologicalKrullDimAt T y :=
  le_iInf fun U ↦ iInf_le_of_le ⟨U.1, h.mem_open U.2.2 U.2.1, U.2.2⟩ le_rfl

variable (B : BigEtaleSite.{u}) {X : Scheme.{u}} (hS : B.Contains X) (s : GeometricPoint X)

/-- The residue fields of a strict localization are algebraic over those of the scheme. -/
theorem isIntegral_residueFieldMap_strictHenselizationToBase (w : strictHenselization B X hS s) :
    ((strictHenselizationToBase B X hS s).residueFieldMap w).hom.IsIntegral := by
  let φ := CommRingCat.ofHom (structureSheafStalkFromLocalRing B X hS s)
  have h₁ (z : PrimeSpectrum (etaleLocalRing B X hS s)) : ((Spec.map φ).residueFieldMap z).hom.IsIntegral := by
    refine isIntegral_residueFieldMap_Spec_map φ (fun P _ ↦ ?_) z
    have h := (isSeparable_and_isAlgebraic_residueField_of_weaklyEtale (X.presheaf.stalk (s.hom (closedPoint s.residueField)))
      (etaleLocalRing B X hS s) (weaklyEtale_etaleLocalRing B X hS s) _ P rfl).2
    let : Algebra (P.comap φ.hom).ResidueField P.ResidueField := (Ideal.ResidueField.map (P.comap φ.hom) P φ.hom rfl).toAlgebra
    have h' : Algebra.IsAlgebraic (P.comap φ.hom).ResidueField P.ResidueField := h
    exact algebraMap_isIntegral_iff.2 h'.isIntegral
  have h₂ (z : Spec (X.presheaf.stalk (s.hom (closedPoint s.residueField)))) :
      ((X.fromSpecStalk (s.hom (closedPoint s.residueField))).residueFieldMap z).hom.IsIntegral := by
    refine RingHom.isIntegral_of_surjective _ ?_
    have h := (X.fromSpecStalk (s.hom (closedPoint s.residueField))).stalkMap_surjective z
    intro y
    obtain ⟨y, rfl⟩ := residue_surjective y
    obtain ⟨t, rfl⟩ := h y
    exact ⟨residue _ t, rfl⟩
  exact isIntegral_residueFieldMap_comp (Spec.map φ) (X.fromSpecStalk _) w (h₁ _) (h₂ _)

/-- A strict localization is noetherian and has the dimension of the local ring. Here: its dimension is at least that of the local ring. -/
theorem ringKrullDim_stalk_le_etaleLocalRing :
    ringKrullDim (X.presheaf.stalk (s.hom (closedPoint s.residueField))) ≤ ringKrullDim (etaleLocalRing B X hS s) := by
  have : Module.FaithfullyFlat (X.presheaf.stalk (s.hom (closedPoint s.residueField))) (etaleLocalRing B X hS s) :=
    IsLocalRing.IsHenselization.faithfullyFlat (L := ResidueField (etaleLocalRing B X hS s))
  exact ringKrullDim_le_of_faithfullyFlat _ _

/-- X.3.2, over a field, for one point: let `X` be locally of finite type over a field `k`, and `ℓ ≠ 0` in `k`. Let `A` be the strict localization of
`X` at a geometric point. Then `cd_ℓ κ(w) ≤ dim A` for every point `w` of `Spec A`. -/
theorem etaleCohomologicalDimensionAt_residueField_strictLocalization_le (k : Type u) [Field k] (g : X ⟶ Spec (.of k)) [LocallyOfFiniteType g] {ℓ : ℕ}
    (hℓ : (ℓ : k) ≠ 0) (w : strictHenselization B X hS s) :
    (etaleCohomologicalDimensionAt ℓ (Spec (.of ((strictHenselization B X hS s).residueField w))) : WithBot ℕ∞) ≤
      ringKrullDim (etaleLocalRing B X hS s) := by
  refine le_trans ?_ (ringKrullDim_stalk_le_etaleLocalRing B hS s)
  set x := s.hom (closedPoint s.residueField) with hx
  let i := strictHenselizationToBase B X hS s
  let W := strictHenselization B X hS s
  let O := etaleLocalRing B X hS s
  let : Algebra k (X.residueField x) := ((Scheme.ΓSpecIso (.of k)).inv ≫ g.appTop ≫ X.Γevaluation x).hom.toAlgebra
  let : Algebra k (X.residueField (i w)) := ((Scheme.ΓSpecIso (.of k)).inv ≫ g.appTop ≫ X.Γevaluation (i w)).hom.toAlgebra
  let : Algebra k (W.residueField w) := ((Scheme.ΓSpecIso (.of k)).inv ≫ (i ≫ g).appTop ≫ W.Γevaluation w).hom.toAlgebra
  obtain ⟨L, _, _, _, ψ, -, -, hψ, htr, -⟩ := exists_sepClosed_field_strictHenselization B hS s g
  let ev : O →+* W.residueField w := ((Scheme.ΓSpecIso (.of O)).inv ≫ W.Γevaluation w).hom
  let : Algebra L (W.residueField w) := (ev.comp ψ).toAlgebra
  have : IsScalarTower k L (W.residueField w) := by
    refine IsScalarTower.of_algebraMap_eq' ?_
    change _ = (ev.comp ψ).comp (algebraMap k L)
    rw [RingHom.comp_assoc, hψ]
    change _ = (((Scheme.ΓSpecIso (.of k)).inv ≫ g.appTop ≫ i.appTop ≫ (Scheme.ΓSpecIso (.of O)).hom) ≫
      (Scheme.ΓSpecIso (.of O)).inv ≫ W.Γevaluation w).hom
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    change ((Scheme.ΓSpecIso (.of k)).inv ≫ (i ≫ g).appTop ≫ W.Γevaluation w).hom = _
    rw [Scheme.Hom.comp_appTop, Category.assoc]
  -- `cd_ℓ κ(w) ≤ tr.deg(κ(w)/L)`
  have hL : (ℓ : L) ≠ 0 := by
    rw [← map_natCast (algebraMap k L)]
    exact (map_ne_zero _).2 hℓ
  have hpos : 0 < ℓ := Nat.pos_of_ne_zero fun h ↦ hℓ (by rw [h, Nat.cast_zero])
  have hcd := etaleCohomologicalDimensionAt_le_add_trdeg L (W.residueField w) ℓ hL
  rw [etaleCohomologicalDimensionAt_spec_of_isSepClosed hpos L, zero_add] at hcd
  refine (WithBot.coe_le_coe.2 hcd).trans ?_
  -- transcendence degrees
  have hadd : Algebra.trdeg k L + Algebra.trdeg L (W.residueField w) = Algebra.trdeg k (W.residueField w) := trdeg_add_eq k L
  have hw : Algebra.trdeg k (W.residueField w) ≤ Algebra.trdeg k (X.residueField (i w)) :=
    trdeg_residueField_le_of_isIntegral k g i w (isIntegral_residueFieldMap_strictHenselizationToBase B hS s w)
  have hspec : i w ⤳ x := ((IsLocalRing.specializes_closedPoint w).map i.continuous).trans
    (specializes_of_eq (strictHenselizationToBase_closedPoint B X hS s))
  have hdim := topologicalKrullDimAt_le_of_specializes hspec
  rw [topologicalKrullDimAt_eq_trdeg_add_krullDim_stalk k X g (i w), topologicalKrullDimAt_eq_trdeg_add_krullDim_stalk k X g x] at hdim
  have hfin : FinTrdeg k (X.residueField x) := residueField_finTrdeg k g x
  have hfin' : Cardinal.toENat (Algebra.trdeg k (X.residueField x)) ≠ ⊤ := by
    rw [Ne, Cardinal.toENat_eq_top, not_le]
    exact trdeg_lt_aleph0 k (X.residueField x)
  have h₁ : Cardinal.toENat (Algebra.trdeg k L + Algebra.trdeg L (W.residueField w)) ≤
      Cardinal.toENat (Algebra.trdeg k (X.residueField (i w))) := Cardinal.toENat.monotone' (hadd.le.trans hw)
  have h₂ : Cardinal.toENat (Algebra.trdeg k (X.residueField x)) ≤ Cardinal.toENat (Algebra.trdeg k L) := Cardinal.toENat.monotone' htr
  have h₀ : (0 : WithBot ℕ∞) ≤ ringKrullDim (X.presheaf.stalk (i w)) := ringKrullDim_nonneg_of_nontrivial
  have h₀' : (0 : WithBot ℕ∞) ≤ ringKrullDim (X.presheaf.stalk x) := ringKrullDim_nonneg_of_nontrivial
  generalize ringKrullDim (X.presheaf.stalk x) = d at hdim h₀' ⊢
  obtain ⟨d, rfl⟩ : ∃ e : ℕ∞, d = e := ⟨d.unbot (by rintro rfl; simp at h₀'), by simp⟩
  have h₃ : Cardinal.toENat (Algebra.trdeg k (X.residueField (i w))) ≤ Cardinal.toENat (Algebra.trdeg k (X.residueField x)) + d := by
    have := (le_add_of_nonneg_right h₀).trans hdim
    exact_mod_cast this
  have h₄ : Cardinal.toENat (Algebra.trdeg k (X.residueField x)) + Cardinal.toENat (Algebra.trdeg L (W.residueField w)) ≤
      Cardinal.toENat (Algebra.trdeg k (X.residueField x)) + d := by
    refine le_trans ?_ h₃
    refine le_trans (add_le_add_left h₂ _) ?_
    rw [← map_add]
    exact h₁
  exact WithBot.coe_le_coe.2 ((ENat.add_le_add_iff_left hfin').1 h₄)

/-- X.3.2, over a field, the inequality `cd_ℓ R(A) ≤ dim A`: let `X` be locally of finite type over a field `k`, and `ℓ ≠ 0` in `k`. Let `A` be the
strict localization of `X` at a geometric point. Then `cd_ℓ R(A) ≤ dim A`. (SGA has an equality.) -/
theorem etaleCohomologicalDimensionAt_rationalFunctionRing_etaleLocalRing_le (k : Type u) [Field k] (g : X ⟶ Spec (.of k)) [LocallyOfFiniteType g]
    {ℓ : ℕ} (hℓ : (ℓ : k) ≠ 0) : (etaleCohomologicalDimensionAt ℓ (Spec (.of (RationalFunctionRing (etaleLocalRing B X hS s)))) : WithBot ℕ∞) ≤
      ringKrullDim (etaleLocalRing B X hS s) := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian g
  have : IsNoetherianRing (etaleLocalRing B X hS s) := isNoetherianRing_etaleLocalRing_of_stalk B hS s
  have h₀ : (0 : WithBot ℕ∞) ≤ ringKrullDim (etaleLocalRing B X hS s) := ringKrullDim_nonneg_of_nontrivial
  obtain ⟨d, hd⟩ : ∃ e : ℕ∞, ringKrullDim (etaleLocalRing B X hS s) = e :=
    ⟨(ringKrullDim (etaleLocalRing B X hS s)).unbot (by intro h; simp [h] at h₀), by simp⟩
  rw [hd]
  refine WithBot.coe_le_coe.2 (etaleCohomologicalDimensionAt_rationalFunctionRing_le_of_forall _ fun p ↦ ?_)
  have hp : p.1.IsPrime := Ideal.IsMinimalPrime.isPrime p.2
  let w : strictHenselization B X hS s := (⟨p.1, hp⟩ : PrimeSpectrum (etaleLocalRing B X hS s))
  have h := etaleCohomologicalDimensionAt_residueField_strictLocalization_le B hS s k g hℓ w
  rw [hd] at h
  let e : CommRingCat.of p.1.ResidueField ≅ (Spec (.of (etaleLocalRing B X hS s))).residueField w :=
    (Scheme.Spec.residueFieldIso (.of (etaleLocalRing B X hS s)) w).symm
  exact (etaleCohomologicalDimensionAt_eq_of_iso (Scheme.Spec.mapIso e.symm.op)).le.trans (WithBot.coe_le_coe.1 h)

end SGA.SGA4.ExposeX
