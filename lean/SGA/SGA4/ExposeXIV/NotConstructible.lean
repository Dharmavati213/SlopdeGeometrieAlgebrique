/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Etale.TorsorEtale
import SGA.SGA4.ExposeVIII.GaloisCohomology
import SGA.SGA4.ExposeIX.ConstructibleSets
import StacksFrontier.AlgebraicGeometry.AffineCohomologyVanishing.AffineBase
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ArtinSchreierSequence.AffineLine

/-!
# SGA 4, Exposé XIV, 1.3: a direct image which is not constructible

Let `k` be an algebraically closed field of characteristic `p > 0` and `f : 𝔸¹ ⟶ Spec k` the affine line. Then `R¹f_* (ℤ/p)` is not constructible
(`not_isConstructible_higherDirectImage_affineLine`). So XIV 1.1 is false if `f` is not proper.

Proof. `H¹(𝔸¹, ℤ/p)` is infinite (Artin–Schreier theory): it contains the classes of the polynomials `a X`. It is the group of sections of
`R¹f_* (ℤ/p)`. A constructible sheaf of sets on `Spec k` is a noetherian object, and sheaves on `Spec k` are sets. A noetherian set is finite.

* `nonempty_iso_sections_higherDirectImage`: over a separably closed field, the group of sections of `R^q f_* F` is `H^q(X, F)`.

"Constructible" is the condition of IX 2.3 for the sheaf of sets. For a sheaf of groups it is the same (IX 2.3.1).
Not done: SGA's other example, the inclusion of the affine line in the projective line.
-/

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry Stacks.EtaleCohomology

namespace SGA.SGA4.ExposeXIV

section Sections

variable {k : Type u} [Field k] [IsSepClosed k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))

/-- Over a separably closed field, the group of global sections of `R^q f_* F` is `H^q(X, F)`. -/
theorem nonempty_iso_sections_higherDirectImage (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}) (q : ℕ) :
    Nonempty (((Scheme.etaleHigherDirectImage f q).obj F).obj.obj (op (Scheme.Etale.mk (𝟙 (Spec (.of k))))) ≅
      AddCommGrpCat.of (Sheaf.H.{u + 1} F q)) := by
  have : HasLimitsOfSize.{0, u} AddCommGrpCat.{u + 1} := hasLimitsOfSizeShrink.{0, u, u + 1, u + 1} _
  let G := (sheafSections (Spec (.of k)).smallEtaleTopology AddCommGrpCat.{u + 1}).obj (op (Scheme.Etale.mk (𝟙 (Spec (.of k)))))
  have hG : G.IsEquivalence := SGA.SGA4.ExposeVIII.isEquivalence_globalSections_of_isSepClosed k AddCommGrpCat.{u + 1}
  have : G.Additive := inferInstanceAs ((sheafToPresheaf _ _ ⋙ (evaluation _ _).obj _).Additive)
  have hT : IsTerminal ((Stacks.EtaleCohomology.smallEtaleBaseChange f).obj (Scheme.Etale.mk (𝟙 (Spec (.of k))))) :=
    IsTerminal.isTerminalObj (Stacks.EtaleCohomology.smallEtaleBaseChange f) _
      (Scheme.Etale.isTerminalTop (Spec (.of k)))
  let e₁ : Sheaf.Γ X.smallEtaleTopology AddCommGrpCat.{u + 1} ≅ Scheme.etalePushforwardAb f ⋙ G := Sheaf.ΓNatIsoSheafSections _ _ hT
  have : (Scheme.etalePushforwardAb f ⋙ G).Additive := inferInstance
  have hΓ : (Sheaf.Γ X.smallEtaleTopology AddCommGrpCat.{u + 1}).Additive := Functor.additive_of_iso e₁.symm
  let e₂ := Stacks.Cohomology.CompositeRightDerived.rightDerivedNatIso e₁ q
  let e₃ := Stacks.Cohomology.AffineBase.rightDerivedCompNatIso (𝟭 (Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1})) (Scheme.etalePushforwardAb f) G q
    (fun _ ↦ inferInstance)
  exact ⟨e₃.app F ≪≫ e₂.symm.app F ≪≫ ((Scheme.etaleSheafHIsoRightDerivedΓ X q).app F).symm⟩

end Sections

section AffineLine

variable (k : Type u) [Field k] [IsAlgClosed k] (p : ℕ) [Fact p.Prime] [CharP k p]

/-- `H¹(𝔸¹, ℤ/p)` is infinite, for `k` algebraically closed of characteristic `p`. -/
theorem infinite_sheafH_one_affineLine :
    Infinite (Sheaf.H.{u + 1} (Stacks.ArtinSchreier.etaleConstantZMod (Stacks.ArtinSchreier.affineLine k) p) 1) := by
  have : Infinite k := IsAlgClosed.instInfinite
  refine Infinite.of_injective (fun a : k ↦ Stacks.ArtinSchreier.affineLineBoundary.{u + 1} k p (Polynomial.C a * Polynomial.X)) fun a b h ↦ ?_
  obtain ⟨g, -, hg⟩ := Stacks.ArtinSchreier.existsUnique_affineLineBoundary_eq.{u + 1} k p
    (Stacks.ArtinSchreier.affineLineBoundary.{u + 1} k p (Polynomial.C a * Polynomial.X))
  have hcoeff (c : k) (n : ℕ) (hn : p ∣ n) : (Polynomial.C c * Polynomial.X).coeff n = 0 := by
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_of_ne_one, mul_zero]
    rintro rfl
    exact (Fact.out : p.Prime).one_lt.ne' (Nat.dvd_one.1 hn)
  have h₁ := (hg _ ⟨hcoeff a, rfl⟩).trans (hg _ ⟨hcoeff b, h.symm⟩).symm
  have h₂ := congrArg (fun f ↦ Polynomial.coeff f 1) h₁
  simpa using h₂

end AffineLine

section Finite

/-- A noetherian set is finite. -/
theorem finite_of_isNoetherianObject {A : Type u} (hA : IsNoetherianObject A) : Finite A := by
  by_contra h
  rw [not_finite_iff_infinite] at h
  -- an infinite set has an infinite chain of subsets
  have : WellFoundedGT (Subobject A) := inferInstance
  have hw : WellFoundedGT (Set A) := (Types.subobjectEquivSet A).symm.strictMono.wellFoundedGT
  let g := Infinite.natEmbedding A
  let s : ℕ → Set A := fun n ↦ g '' Set.Iio n
  have hs : StrictMono s := fun m n hmn ↦ g.injective.image_strictMono (Set.Iio_ssubset_Iio hmn)
  have hN : WellFoundedGT ℕ := hs.wellFoundedGT
  obtain ⟨m, -, hm⟩ := hN.wf.has_min Set.univ ⟨0, trivial⟩
  exact hm (m + 1) trivial (Nat.lt_succ_self m)

variable {k : Type u} [Field k] [IsSepClosed k]

/-- The set of global sections of a constructible sheaf of sets over a separably closed field is finite. -/
theorem finite_sections_of_isConstructible (S : Sheaf (Spec (.of k)).smallEtaleTopology (Type (u + 1))) (hS : IsConstructibleEtaleSetSheaf S) :
    Finite (S.obj.obj (op (Scheme.Etale.mk (𝟙 (Spec (.of k)))))) := by
  have : HasLimitsOfSize.{0, u} (Type (u + 1)) := hasLimitsOfSizeShrink.{0, u, u + 1, u + 1} _
  have hE := SGA.SGA4.ExposeVIII.isEquivalence_globalSections_of_isSepClosed k (Type (u + 1))
  have : IsNoetherian (Spec (.of k)) := inferInstance
  have h := SGA.SGA4.ExposeIX.isNoetherianObject_of_isConstructibleEtaleSetSheaf S hS
  let E := ((sheafSections (Spec (.of k)).smallEtaleTopology (Type (u + 1))).obj (op (Scheme.Etale.mk (𝟙 (Spec (.of k)))))).asEquivalence
  have h' : IsNoetherianObject (E.inverse.obj (E.functor.obj S)) := @isNoetherianObject_of_mono _ _ _ S (E.unitIso.inv.app S) inferInstance h
  exact finite_of_isNoetherianObject (E.symm.isNoetherianObject_of_obj h')

end Finite

section Main

variable (k : Type u) [Field k] [IsAlgClosed k] (p : ℕ) [Fact p.Prime] [CharP k p]

/-- XIV.1.3, the second example: let `k` be an algebraically closed field of characteristic `p`, and `f : 𝔸¹ ⟶ Spec k`. The sheaf `R¹f_* (ℤ/p)` is not
constructible. (SGA does not ask that `k` is algebraically closed.) -/
theorem not_isConstructible_higherDirectImage_affineLine :
    ¬ IsConstructibleEtaleSetSheaf ((sheafCompose (Spec (.of k)).smallEtaleTopology (forget AddCommGrpCat.{u + 1})).obj
      ((Scheme.etaleHigherDirectImage (Stacks.ArtinSchreier.affineLineStructure k) 1).obj
        (Stacks.ArtinSchreier.etaleConstantZMod (Stacks.ArtinSchreier.affineLine k) p))) := by
  intro h
  have h₁ := finite_sections_of_isConstructible _ h
  obtain ⟨e⟩ := nonempty_iso_sections_higherDirectImage (Stacks.ArtinSchreier.affineLineStructure k)
    (Stacks.ArtinSchreier.etaleConstantZMod (Stacks.ArtinSchreier.affineLine k) p) 1
  have h₂ := infinite_sheafH_one_affineLine k p
  exact not_finite_iff_infinite.2 h₂ (@Finite.of_equiv _ _ h₁ e.addCommGroupIsoToAddEquiv.toEquiv)

end Main

end SGA.SGA4.ExposeXIV
