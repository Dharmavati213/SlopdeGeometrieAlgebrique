/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA4.ExposeXVIII.OrderOfExtensions
import SGA.SGA4.ExposeXVIII.UpperShriekUnitClass

/-!
# SGA 4, Exposé XVIII, 3.2.5: Poincaré duality over an algebraically closed field, coefficients `ℤ/N`

Let `k` be algebraically closed, `N` invertible in `k`, and `f : W → Spec k` smooth of relative dimension
`d`, with `W` irreducible. Then `Rf^!(ℤ/N) ≅ ℤ/N[2d]`, for every compactification of `f`.

The case of a prime `N` is in `PoincareDualityField`. For `N = d e`, apply `Rf^!` to
`0 → ℤ/e → ℤ/N → ℤ/d → 0`. Since `Rf^!` respects changes of rings (XVIII 3.1.12.1), `Rf^!(ℤ/N)` is an
extension of `ℤ/d[2n]` by `ℤ/e[2n]`. By `UpperShriekUnitClass` there is a map `ℤ/N[2n] → Rf^!(ℤ/N)` of order
`N`, and by `OrderOfExtensions` such a map is an isomorphism.
-/

universe u

open CategoryTheory Limits CategoryTheory.Abelian AlgebraicGeometry Opposite Stacks.EtaleCohomology
open Stacks.EtaleCohomology.ExtensionTorsor Pretriangulated

namespace SGA.SGA4.ExposeXVIII

attribute [local instance] HasDerivedCategory.standard

/-- A triangle stays distinguished if its three objects are replaced by isomorphic ones. -/
theorem exists_mor₃_of_iso {T : Type*} [Category* T] [Preadditive T] [HasZeroObject T] [HasShift T ℤ]
    [∀ n : ℤ, (shiftFunctor T n).Additive] [Pretriangulated T] {T' : Triangle T}
    (hT' : T' ∈ distTriang T) {A B C : T} {i : A ⟶ B} {p : B ⟶ C} (a : A ≅ T'.obj₁) (b : B ≅ T'.obj₂)
    (c : C ≅ T'.obj₃) (h₁ : i ≫ b.hom = a.hom ≫ T'.mor₁) (h₂ : p ≫ c.hom = b.hom ≫ T'.mor₂) :
    ∃ δ, Triangle.mk i p δ ∈ distTriang T := by
  refine ⟨c.hom ≫ T'.mor₃ ≫ a.inv⟦(1 : ℤ)⟧', isomorphic_distinguished _ hT' _
    (Triangle.isoMk _ T' a b c h₁ h₂ ?_)⟩
  show (c.hom ≫ T'.mor₃ ≫ a.inv⟦(1 : ℤ)⟧') ≫ a.hom⟦(1 : ℤ)⟧' = c.hom ≫ T'.mor₃
  rw [Category.assoc, Category.assoc, ← Functor.map_comp, Iso.inv_hom_id,
    CategoryTheory.Functor.map_id, Category.comp_id]

/-- A short exact sequence gives a distinguished triangle of complexes placed in one even degree. -/
theorem exists_distTriang_singleShift {A : Type*} [Category* A] [Abelian A] [HasDerivedCategory A]
    {S : ShortComplex A} (hS : S.ShortExact) (n : ℤ) (hn : Even n) :
    ∃ δ, Triangle.mk ((singleShift A n).map S.f) ((singleShift A n).map S.g) δ ∈
      distTriang (DerivedCategory A) := by
  have h := Triangle.shift_distinguished _ hS.singleTriangle_distinguished n
  have h₁ : ((Triangle.shiftFunctor (DerivedCategory A) n).obj hS.singleTriangle).mor₁ =
      (singleShift A n).map S.f := by
    have e : n.negOnePow • (shiftFunctor (DerivedCategory A) n).map
        ((DerivedCategory.singleFunctor A 0).map S.f) = (singleShift A n).map S.f := by
      rw [Int.negOnePow_even n hn, one_smul]
      rfl
    exact e
  have h₂ : ((Triangle.shiftFunctor (DerivedCategory A) n).obj hS.singleTriangle).mor₂ =
      (singleShift A n).map S.g := by
    have e : n.negOnePow • (shiftFunctor (DerivedCategory A) n).map
        ((DerivedCategory.singleFunctor A 0).map S.g) = (singleShift A n).map S.g := by
      rw [Int.negOnePow_even n hn, one_smul]
      rfl
    exact e
  exact exists_mor₃_of_iso h (Iso.refl _) (Iso.refl _) (Iso.refl _)
    ((Category.comp_id _).trans (h₁.symm.trans (Category.id_comp _).symm))
    ((Category.comp_id _).trans (h₂.symm.trans (Category.id_comp _).symm))

variable {k : Type u} [Field k] [IsAlgClosed k]

/-- The step of the induction. -/
theorem nonempty_iso_upperShriek_of_mul {N d e : ℕ} (hde : d * e = N) (hN : IsUnit (N : k)) (n : ℕ)
    {W : Scheme.{u}} (f : W ⟶ Spec (.of k)) [SmoothOfRelativeDimension n f]
    [TopologicalSpace.NoetherianSpace W] [IrreducibleSpace W] [IsSeparated f] [LocallyOfFiniteType f]
    [QuasiCompact f]
    (hN' : ∃ m : ℕ, 0 < m ∧ (m : ZMod N) = 0) (hd' : ∃ m : ℕ, 0 < m ∧ (m : ZMod d) = 0)
    (he' : ∃ m : ℕ, 0 < m ∧ (m : ZMod e) = 0)
    (hd : Nonempty ((singleShift _ ((2 * n : ℕ) : ℤ)).obj (unitSheaf (X := W) d) ≅
      (f.etaleDerivedUpperShriek (ZMod d) hd').obj (pointUnit d k)))
    (he : Nonempty ((singleShift _ ((2 * n : ℕ) : ℤ)).obj (unitSheaf (X := W) e) ≅
      (f.etaleDerivedUpperShriek (ZMod e) he').obj (pointUnit e k))) :
    Nonempty ((singleShift _ ((2 * n : ℕ) : ℤ)).obj (unitSheaf (X := W) N) ≅
      (f.etaleDerivedUpperShriek (ZMod N) hN').obj (pointUnit N k)) := by
  have hN0 : NeZero N := ⟨by rintro rfl; simp at hN⟩
  have hd0 : NeZero d := LevelChange.neZero_left_of_mul_eq hde
  have he0 : NeZero e := LevelChange.neZero_right_of_mul_eq hde
  have hW : ConnectedSpace W := IrreducibleSpace.connectedSpace W
  let R := f.etaleDerivedUpperShriek (ZMod N) hN'
  let adj := f.etaleDerivedLowerShriekUpperShriekAdjunction (ZMod N) hN'
  let Φ := derivedLowerShriekUnbounded.{u, 0} f f.chosenCompactification (ZMod N)
  let := derivedLowerShriekUnboundedCommShift.{u, 0} (ZMod N) f.chosenCompactification
  have := derivedLowerShriekUnbounded_isTriangulated.{u, 0} (ZMod N) f.chosenCompactification
  let : R.CommShift ℤ := adj.rightAdjointCommShift ℤ
  have := adj.commShift_of_leftAdjoint ℤ
  have : R.IsTriangulated := adj.isTriangulated_rightAdjoint
  -- the two identifications
  have key : ∀ (c : ℕ) (hc : c ∣ N) (hc' : ∃ m : ℕ, 0 < m ∧ (m : ZMod c) = 0),
      Nonempty ((singleShift _ ((2 * n : ℕ) : ℤ)).obj (unitSheaf (X := W) c) ≅
        (f.etaleDerivedUpperShriek (ZMod c) hc').obj (pointUnit c k)) →
      Nonempty ((singleShift _ ((2 * n : ℕ) : ℤ)).obj ((LevelChange.restrict W hc).obj (unitSheaf (X := W) c)) ≅
        R.obj ((DerivedCategory.singleFunctor _ 0).obj ((LevelChange.restrict (Spec (.of k)) hc).obj
          (unitSheaf c)))) := by
    rintro c hc hc' ⟨i⟩
    exact ⟨mapSingleShiftIso (LevelChange.restrict W hc) (unitSheaf (X := W) c) ((2 * n : ℕ) : ℤ) ≪≫
      (etaleModuleDerivedRestrictScalars.{u, 0} (ZMod.castHom hc (ZMod c)) W).mapIso i ≪≫
      (etaleDerivedUpperShriekRestrictScalarsIso f (ZMod.castHom hc (ZMod c)) hN').app _ ≪≫
      R.mapIso (((LevelChange.restrict (Spec (.of k)) hc).mapDerivedCategorySingleFunctor 0).app _)⟩
  obtain ⟨iA⟩ := key e (LevelChange.dvd_of_mul_eq_left hde) he' he
  obtain ⟨iC⟩ := key d (Dvd.intro e hde) hd' hd
  obtain ⟨δ, hT⟩ := exists_distTriang_singleShift (LevelChange.inclusionShortComplex_shortExact W hde)
    ((2 * n : ℕ) : ℤ) ⟨(n : ℤ), by push_cast; ring⟩
  have hT' := R.map_distinguished _
    (LevelChange.inclusionShortComplex_shortExact (Spec (.of k)) hde).singleTriangle_distinguished
  let T' := R.mapTriangle.obj
    (LevelChange.inclusionShortComplex_shortExact (Spec (.of k)) hde).singleTriangle
  obtain ⟨δ', hT''⟩ := exists_mor₃_of_iso hT' (i := iA.hom ≫ T'.mor₁) (p := T'.mor₂ ≫ iC.inv) iA
    (Iso.refl _) iC (Category.comp_id _) (by
      refine (Category.assoc _ _ _).trans ?_
      exact (congrArg (T'.mor₂ ≫ ·) iC.inv_hom_id).trans
        ((Category.comp_id _).trans (Category.id_comp _).symm))
  obtain ⟨s, hs⟩ := exists_hom_upperShriek_of_order N hN n f f.chosenCompactification adj
  let F := singleShift (EtaleModules.{u, 0} (ZMod N) W) ((2 * n : ℕ) : ℤ)
  have hiso : IsIso s := by
    refine isIso_of_extension_of_order hT hT'' hd0.out he0.out
      (r := F.map (LevelChange.reduction W (LevelChange.dvd_of_mul_eq_left hde))) ?_ ?_ ?_ ?_ ?_
      (fun m hm => hde ▸ hs m hm)
    · rw [← F.map_comp, LevelChange.reduction_comp_inclusion, Functor.map_nsmul,
        CategoryTheory.Functor.map_id]
    · rw [← CategoryTheory.Functor.map_id, ← Functor.map_nsmul, LevelChange.nsmul_id_restrict,
        Functor.map_zero]
    · rw [← CategoryTheory.Functor.map_id, ← Functor.map_nsmul, LevelChange.nsmul_id_restrict,
        Functor.map_zero]
    · intro a
      obtain ⟨c, hc⟩ := exists_eq_nsmul_map F (𝟙 _) (exists_eq_nsmul_id_restrict
        (LevelChange.dvd_of_mul_eq_left hde)) a
      exact ⟨c, by rw [hc, CategoryTheory.Functor.map_id]⟩
    · intro b
      exact exists_eq_nsmul_map F _ (exists_eq_nsmul_reduction (Dvd.intro e hde)) b
  exact ⟨asIso s⟩

/-- `N` kills `ℤ/N`. -/
theorem exists_natCast_zmod_eq_zero (N : ℕ) (h : N ≠ 0) : ∃ m : ℕ, 0 < m ∧ (m : ZMod N) = 0 :=
  ⟨N, Nat.pos_of_ne_zero h, ZMod.natCast_self N⟩

/-- XVIII.3.2.5 for the sheaf `ℤ/N` on `Spec k`, `k` algebraically closed, `N` invertible in `k`: if
`f : W → Spec k` is smooth of relative dimension `d`, and `W` is irreducible and noetherian, then
`Rf^!(ℤ/N) ≅ ℤ/N[2d]`. -/
theorem nonempty_iso_etaleDerivedUpperShriek_unitSheaf (N : ℕ) (hN : IsUnit (N : k)) (d : ℕ)
    {W : Scheme.{u}} (f : W ⟶ Spec (.of k)) [SmoothOfRelativeDimension d f]
    [TopologicalSpace.NoetherianSpace W] [IrreducibleSpace W] [IsSeparated f] [LocallyOfFiniteType f]
    [QuasiCompact f] (hN' : ∃ m : ℕ, 0 < m ∧ (m : ZMod N) = 0) :
    Nonempty ((singleShift _ ((2 * d : ℕ) : ℤ)).obj (unitSheaf (X := W) N) ≅
      (f.etaleDerivedUpperShriek (ZMod N) hN').obj (pointUnit N k)) := by
  induction N using induction_on_primes with
  | zero => simp at hN
  | one =>
    obtain ⟨m, hm⟩ := hN'
    have h : ∀ X : Scheme.{u}, 𝟙 (unitSheaf (X := X) 1) = 0 := fun X => by
      rw [← one_smul ℕ (𝟙 _), LevelChange.nsmul_id_unitSheaf]
    refine ⟨IsZero.iso ((IsZero.iff_id_eq_zero _).2 ?_) ((IsZero.iff_id_eq_zero _).2 ?_)⟩
    · rw [← CategoryTheory.Functor.map_id, h, Functor.map_zero]
    · have h2 : IsZero (pointUnit 1 k) := by
        rw [IsZero.iff_id_eq_zero, ← CategoryTheory.Functor.map_id, h, Functor.map_zero]
      apply ((f.etaleDerivedLowerShriekUpperShriekAdjunction (ZMod 1) ⟨m, hm⟩).homEquiv _ _).symm.injective
      exact h2.eq_of_tgt _ _
  | prime_mul p N hp ih =>
    have : Fact p.Prime := ⟨hp⟩
    have hp' : IsUnit ((p : ℕ) : k) := by
      rw [Nat.cast_mul] at hN
      exact isUnit_of_mul_isUnit_left hN
    have hNu : IsUnit ((N : ℕ) : k) := by
      rw [Nat.cast_mul] at hN
      exact isUnit_of_mul_isUnit_right hN
    have hN0 : N ≠ 0 := by rintro rfl; simp at hNu
    refine nonempty_iso_upperShriek_of_mul (d := p) (e := N) rfl hN d f hN'
      (exists_natCast_zmod_eq_zero p hp.ne_zero) (exists_natCast_zmod_eq_zero N hN0) ?_
      (ih hNu (exists_natCast_zmod_eq_zero N hN0))
    have : CompactSpace W := inferInstance
    obtain ⟨jc, hjc⟩ := exists_compactification_topologicalKrullDim_le d f
    exact nonempty_iso_upperShriek_unitSheaf p hp' d f jc hjc
      ((f.etaleDerivedLowerShriekUpperShriekAdjunction (ZMod p)
        (exists_natCast_zmod_eq_zero p hp.ne_zero)).ofNatIsoLeft
          (derivedLowerShriekUnboundedCompactificationIso f f.chosenCompactification jc (ZMod p)
            (exists_natCast_zmod_eq_zero p hp.ne_zero)))

/-- XVIII.3.2.5 for the sheaf `ℤ/N` on `Spec k`, `k` algebraically closed, with any compactification and
any right adjoint `R` of `Rf_!`: `R(ℤ/N) ≅ ℤ/N[2d]`. Here `f : W → Spec k` is smooth of relative
dimension `d`, `W` is irreducible and noetherian, and `N` is invertible in `k`.

SGA: any base, and any sheaf or complex killed by `N`. There is no twist: over `k` it does nothing, once
a root of unity is chosen. -/
theorem nonempty_iso_upperShriek_unitSheaf_level (N : ℕ) (hN : IsUnit (N : k)) (d : ℕ)
    {W : Scheme.{u}} (f : W ⟶ Spec (.of k)) [SmoothOfRelativeDimension d f]
    [TopologicalSpace.NoetherianSpace W] [IrreducibleSpace W] (jc : CompactificationOf (Over.mk f))
    {R : DerivedCategory (EtaleModules.{u, 0} (ZMod N) (Spec (.of k))) ⥤
      DerivedCategory (EtaleModules.{u, 0} (ZMod N) W)}
    (adj : derivedLowerShriekUnbounded.{u, 0} f jc (ZMod N) ⊣ R) :
    Nonempty ((singleShift _ ((2 * d : ℕ) : ℤ)).obj (unitSheaf (X := W) N) ≅ R.obj (pointUnit N k)) := by
  have hsm : Smooth f := SmoothOfRelativeDimension.smooth d f
  have : IsSeparated f := by
    rw [← CompactificationOf.immersion_toBase jc]; infer_instance
  have : CompactSpace W := inferInstance
  have : QuasiCompact f := inferInstance
  have hN0 : N ≠ 0 := by rintro rfl; simp at hN
  have hN' := exists_natCast_zmod_eq_zero N hN0
  obtain ⟨i⟩ := nonempty_iso_etaleDerivedUpperShriek_unitSheaf N hN d f hN'
  exact ⟨i ≪≫ (Adjunction.rightAdjointUniq (f.etaleDerivedLowerShriekUpperShriekAdjunction (ZMod N) hN')
    (adj.ofNatIsoLeft (derivedLowerShriekUnboundedCompactificationIso f jc f.chosenCompactification
      (ZMod N) hN'))).app _⟩

end SGA.SGA4.ExposeXVIII
