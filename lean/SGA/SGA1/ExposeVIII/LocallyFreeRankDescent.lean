/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeVIII.ModuleProperties
import SGA.SGA1.ExposeVIII.QuasiCoherentDescent

/-!
# SGA 1, VIII.1.12: descent of quasi-coherent modules with a finiteness condition

VIII.1.12 says that VIII.1.1 (descent of quasi-coherent modules) stays true for the quasi-coherent modules of
finite type, of finite presentation, locally free of finite type, and locally free of rank `n`.

* `Scheme.Modules.IsLocallyFreeOfConstRank M n`: every point has a neighbourhood `U` with `M|_U ≅ 𝒪ⁿ`.
* `isLocallyFreeOfConstRank_pullback_iff_of_flat`: this condition descends.
* `exists_modules_of_descentData`: VIII.1.12, all four cases.
-/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Scheme.Modules
open scoped TensorProduct

namespace AlgebraicGeometry.Scheme.Modules

/-- A Module `M` on a scheme `X` is locally free of rank `n` if every point has an open neighbourhood over which
`M` is isomorphic to `𝒪ⁿ`. -/
def IsLocallyFreeOfConstRank {X : Scheme.{u}} (M : X.Modules) (n : ℕ) : Prop :=
  ∀ x : X, ∃ (U : Scheme.{u}) (j : U ⟶ X) (_ : IsOpenImmersion j), x ∈ Set.range j ∧
    Nonempty ((Scheme.Modules.pullback j).obj M ≅
      (SheafOfModules.free (ULift.{u} (Fin n)) : U.Modules))

variable {X Y : Scheme.{u}} {n : ℕ}

/-- The inverse image of a free Module is free. -/
noncomputable def pullbackObjFreeIsoFree (f : X ⟶ Y) (I : Type u) :
    (Scheme.Modules.pullback f).obj (SheafOfModules.free I : Y.Modules) ≅
      (SheafOfModules.free I : X.Modules) := by
  let σ : (SheafOfModules.free I : Y.Modules).GeneratingSections :=
    SheafOfModules.free.generatingSections I
  have : IsIso (generatingSectionsPullback f σ).π :=
    SheafOfModules.GeneratingSections.isIso_mapOfAdjunction_π _ _ _
  exact (asIso (generatingSectionsPullback f σ).π).symm

lemma IsLocallyFreeOfConstRank.of_iso {M N : X.Modules} (e : M ≅ N)
    (h : IsLocallyFreeOfConstRank M n) : IsLocallyFreeOfConstRank N n := fun x ↦ by
  obtain ⟨U, j, hj, hx, ⟨φ⟩⟩ := h x
  exact ⟨U, j, hj, hx, ⟨(Scheme.Modules.pullback j).mapIso e.symm ≪≫ φ⟩⟩

lemma IsLocallyFreeOfConstRank.pullback (f : X ⟶ Y) {M : Y.Modules}
    (h : IsLocallyFreeOfConstRank M n) :
    IsLocallyFreeOfConstRank ((Scheme.Modules.pullback f).obj M) n := fun x ↦ by
  obtain ⟨U, j, hj, hx, ⟨φ⟩⟩ := h (f x)
  refine ⟨Limits.pullback f j, Limits.pullback.fst f j, inferInstance, ?_,
    ⟨(Scheme.Modules.pullbackComp (Limits.pullback.fst f j) f).app M ≪≫
      (Scheme.Modules.pullbackCongr Limits.pullback.condition).app M ≪≫
      ((Scheme.Modules.pullbackComp (Limits.pullback.snd f j) j).app M).symm ≪≫
      (Scheme.Modules.pullback (Limits.pullback.snd f j)).mapIso φ ≪≫ pullbackObjFreeIsoFree _ _⟩⟩
  rw [Scheme.Pullback.range_fst]
  exact hx

lemma isLocallyFreeOfConstRank_of_forall_pullback {M : X.Modules} {ι : Type u} {V : ι → Scheme.{u}}
    (g : ∀ i, V i ⟶ X) (hg : ∀ i, IsOpenImmersion (g i)) (hcov : ∀ x, ∃ i, x ∈ Set.range (g i))
    (h : ∀ i, IsLocallyFreeOfConstRank ((Scheme.Modules.pullback (g i)).obj M) n) :
    IsLocallyFreeOfConstRank M n := fun x ↦ by
  obtain ⟨i, y, rfl⟩ := hcov x
  obtain ⟨U, j, hj, ⟨z, rfl⟩, ⟨φ⟩⟩ := h i y
  exact ⟨U, j ≫ g i, inferInstance, ⟨z, rfl⟩,
    ⟨((Scheme.Modules.pullbackComp j (g i)).app M).symm ≪≫ φ⟩⟩

/-- A locally free Module of rank `n` is locally free of finite type. -/
lemma IsLocallyFreeOfConstRank.isLocallyFree_and_isFiniteType {M : X.Modules}
    (h : IsLocallyFreeOfConstRank M n) : M.IsLocallyFree ∧ M.IsFiniteType := by
  choose U j hj hx φ using h
  let σ (x : X) : ((Scheme.Modules.pullback (j x)).obj M).GeneratingSections :=
    (SheafOfModules.free.generatingSections (ULift.{u} (Fin n))).ofIso (φ x).some.symm
  have hcov (x : X) : ∃ i, x ∈ Set.range (j i) := ⟨x, hx x⟩
  exact ⟨isLocallyFree_of_pullback_generatingSections j hcov σ
      (hσ := fun x ↦ SheafOfModules.GeneratingSections.isIso_ofIso_π _ _),
    isFiniteType_of_pullback_generatingSections j hcov σ
      (hσ := fun x ↦ ⟨inferInstanceAs (Finite (ULift.{u} (Fin n)))⟩)⟩

end AlgebraicGeometry.Scheme.Modules

namespace SGA.SGA1.ExposeVIII

/-- `M^~` is locally free of rank `n` if and only if `M` is finitely generated and projective, of rank `n` at
every point. -/
theorem isLocallyFreeOfConstRank_tilde_iff {R : CommRingCat.{u}} (M : ModuleCat.{u} R) (n : ℕ) :
    IsLocallyFreeOfConstRank (tilde M) n ↔ (Module.Projective R M ∧ Module.Finite R M) ∧
      ∀ p : PrimeSpectrum R, Module.rankAtStalk M p = n := by
  -- the rank at a point of `D(r)`
  have hrank (r : R) (p : PrimeSpectrum R) (hp : r ∉ p.asIdeal) [Module.Projective R M]
      [Module.Finite R M] : ∃ q : PrimeSpectrum (away r), Module.rankAtStalk M p =
        Module.rankAtStalk (R := away r) ((ModuleCat.extendScalars (awayMap r).hom).obj M) q := by
    have hp' : p ∈ (Spec.map (awayMap r)).opensRange := by
      rw [opensRange_awayMap]
      exact hp
    obtain ⟨q, rfl⟩ := hp'
    refine ⟨q, ?_⟩
    let : Algebra R (away r) := (awayMap r).hom.toAlgebra
    exact (Module.rankAtStalk_baseChange (R := R) (S := away r) (M := M) q).symm
  constructor
  · intro h
    have h1 := (isLocallyFree_and_isFiniteType_tilde_iff M).mp h.isLocallyFree_and_isFiniteType
    refine ⟨h1, fun p ↦ ?_⟩
    have := h1.1
    have := h1.2
    obtain ⟨U, j, hj, hx, ⟨φ⟩⟩ := h p
    obtain ⟨_, ⟨_, ⟨r, rfl⟩, rfl⟩, hpr, hrj⟩ := PrimeSpectrum.isBasis_basic_opens.exists_subset_of_mem_open
      (show p ∈ (j.opensRange : Set (Spec R)) from hx) j.opensRange.2
    have hr : Set.range (Spec.map (awayMap r)) ⊆ Set.range j := by
      rw [← Scheme.Hom.coe_opensRange, opensRange_awayMap]
      exact hrj
    let l : Spec (away r) ⟶ U := IsOpenImmersion.lift j (Spec.map (awayMap r)) hr
    have hl : l ≫ j = Spec.map (awayMap r) := IsOpenImmersion.lift_fac _ _ _
    let e : tilde ((ModuleCat.extendScalars (awayMap r).hom).obj M) ≅
        tilde (ModuleCat.of (away r) (ULift.{u} (Fin n) →₀ away r)) :=
      (pullbackSpecMapTildeIso (awayMap r) M).symm ≪≫
        (Scheme.Modules.pullbackCongr hl.symm).app _ ≪≫
        ((Scheme.Modules.pullbackComp l j).app _).symm ≪≫
        (Scheme.Modules.pullback l).mapIso φ ≪≫ pullbackObjFreeIsoFree _ _ ≪≫ (tildeFinsupp _).symm
    let e' := ((tilde.functor (away r)).preimageIso e).toLinearEquiv
    obtain ⟨q, hq⟩ := hrank r p hpr
    rw [hq, Module.rankAtStalk_eq_of_equiv e']
    have : Nontrivial (away r) := q.nontrivial
    rw [Module.rankAtStalk_eq_finrank_of_free]
    simp
  · rintro ⟨⟨_, _⟩, h⟩ p
    obtain ⟨r, hr, hfree⟩ := exists_free_away_of_projective M p
    let E := (ModuleCat.extendScalars (awayMap r).hom).obj M
    have hfin : Module.Finite (away r) E := by
      let : Algebra R (away r) := (awayMap r).hom.toAlgebra
      exact inferInstanceAs (Module.Finite (away r) (away r ⊗[R] M))
    obtain ⟨q, hq⟩ := hrank r p hr
    have : Nontrivial (away r) := q.nontrivial
    have hn : Module.finrank (away r) E = n := by
      have hq' := (h p).symm.trans hq
      rw [Module.rankAtStalk_eq_finrank_of_free] at hq'
      exact hq'.symm
    let b : Module.Basis (ULift.{u} (Fin n)) (away r) E :=
      (Module.finBasisOfFinrankEq (away r) E hn).reindex Equiv.ulift.symm
    refine ⟨Spec (away r), Spec.map (awayMap r), inferInstance, ?_,
      ⟨pullbackSpecMapTildeIso _ M ≪≫ (tilde.functor _).mapIso b.repr.toModuleIso ≪≫
        tildeFinsupp _⟩⟩
    rw [← Scheme.Hom.coe_opensRange, opensRange_awayMap]
    exact hr

/-- VIII.1.10 for "locally free of rank `n`": for `g : S' ⟶ S` faithfully flat and quasi-compact, a
quasi-coherent Module `F` on `S` is locally free of rank `n` if and only if `g^* F` is. -/
theorem isLocallyFreeOfConstRank_pullback_iff_of_flat {S S' : Scheme.{u}} (g : S' ⟶ S) [Flat g]
    [Surjective g] [QuasiCompact g] (F : S.Modules) [F.IsQuasicoherent] (n : ℕ) :
    IsLocallyFreeOfConstRank ((Scheme.Modules.pullback g).obj F) n ↔ IsLocallyFreeOfConstRank F n := by
  refine ⟨fun h ↦ prop_of_prop_pullback_of_flat (fun M ↦ IsLocallyFreeOfConstRank M n)
    (fun {A} M ↦ (Module.Projective A M ∧ Module.Finite A M) ∧
      ∀ p : PrimeSpectrum A, Module.rankAtStalk M p = n)
    (fun e h ↦ h.of_iso e) (fun f _ h ↦ h.pullback f)
    (fun {_} _ {_} {_} g hg hcov h ↦ isLocallyFreeOfConstRank_of_forall_pullback g hg hcov h)
    (fun M ↦ isLocallyFreeOfConstRank_tilde_iff M n) (fun {A B} φ hφ M h ↦ ?_) g F h,
    fun h ↦ h.pullback g⟩
  algebraize [φ.hom]
  have : Module.FaithfullyFlat A B := hφ
  have h1 := (moduleProjective_and_finite_baseChange_iff A B M).mp h.1
  have := h1.1
  have := h1.2
  exact ⟨h1, (rankAtStalk_baseChange_eq_iff A B M n).mp h.2⟩

section DescentData

variable {S S' : Scheme.{u}} (g : S' ⟶ S) [Flat g] [Surjective g] [QuasiCompact g]

/-- A property of quasi-coherent Modules that is invariant under isomorphisms and descends along `g` is
respected by VIII.1.1. -/
theorem exists_modules_of_descentData (P : S.Modules → Prop) (P' : S'.Modules → Prop)
    (hiso : ∀ {M N : S'.Modules}, (M ≅ N) → P' M → P' N)
    (hdesc : ∀ (M : S.Modules) [M.IsQuasicoherent], P' ((Scheme.Modules.pullback g).obj M) → P M)
    (D : modulesPseudofunctor.DescentData (fun _ : Unit ↦ g)) (hD : (D.obj ()).IsQuasicoherent)
    (hP : P' (D.obj ())) :
    ∃ M : S.Modules, M.IsQuasicoherent ∧ P M ∧
      Nonempty ((modulesPseudofunctor.toDescentData (fun _ : Unit ↦ g)).obj M ≅ D) := by
  obtain ⟨M, hM, ⟨e⟩⟩ := (quasiCoherentDescentStatement g).2 D hD
  refine ⟨M, hM, hdesc M (hiso ?_ hP), ⟨e⟩⟩
  exact
    { hom := e.inv.hom ()
      inv := e.hom.hom ()
      hom_inv_id := congrArg (fun φ ↦ φ.hom ()) e.inv_hom_id
      inv_hom_id := congrArg (fun φ ↦ φ.hom ()) e.hom_inv_id }

/-- **VIII.1.12**: let `g : S' ⟶ S` be faithfully flat and quasi-compact. VIII.1.1 stays true for the quasi-coherent
Modules of finite type, of finite presentation, locally free of finite type, and locally free of rank `n`: a
descent datum on such a Module comes from such a Module on `S`. (The other half of VIII.1.1, that morphisms
descend, holds for all quasi-coherent Modules.) -/
theorem exists_finite_modules_of_descentData
    (D : modulesPseudofunctor.DescentData (fun _ : Unit ↦ g)) (hD : (D.obj ()).IsQuasicoherent) :
    ((D.obj ()).IsFiniteType → ∃ M : S.Modules, M.IsQuasicoherent ∧ M.IsFiniteType ∧
      Nonempty ((modulesPseudofunctor.toDescentData (fun _ : Unit ↦ g)).obj M ≅ D)) ∧
    ((D.obj ()).IsFinitePresentation → ∃ M : S.Modules, M.IsQuasicoherent ∧ M.IsFinitePresentation ∧
      Nonempty ((modulesPseudofunctor.toDescentData (fun _ : Unit ↦ g)).obj M ≅ D)) ∧
    ((D.obj ()).IsLocallyFree ∧ (D.obj ()).IsFiniteType →
      ∃ M : S.Modules, M.IsQuasicoherent ∧ (M.IsLocallyFree ∧ M.IsFiniteType) ∧
        Nonempty ((modulesPseudofunctor.toDescentData (fun _ : Unit ↦ g)).obj M ≅ D)) ∧
    ∀ n : ℕ, IsLocallyFreeOfConstRank (D.obj ()) n →
      ∃ M : S.Modules, M.IsQuasicoherent ∧ IsLocallyFreeOfConstRank M n ∧
        Nonempty ((modulesPseudofunctor.toDescentData (fun _ : Unit ↦ g)).obj M ≅ D) := by
  refine ⟨exists_modules_of_descentData g (fun M ↦ M.IsFiniteType) (fun M ↦ M.IsFiniteType)
      (fun e _ ↦ isFiniteType_of_iso e) (fun M _ ↦ (isFiniteType_pullback_iff_of_flat g M).mp) D hD,
    exists_modules_of_descentData g (fun M ↦ M.IsFinitePresentation) (fun M ↦ M.IsFinitePresentation)
      (fun e _ ↦ isFinitePresentation_of_iso e)
      (fun M _ ↦ (isFinitePresentation_pullback_iff_of_flat g M).mp) D hD,
    exists_modules_of_descentData g (fun M ↦ M.IsLocallyFree ∧ M.IsFiniteType)
      (fun M ↦ M.IsLocallyFree ∧ M.IsFiniteType)
      (fun e h ↦ ⟨@isLocallyFree_of_iso _ _ _ e h.1, @isFiniteType_of_iso _ _ _ e h.2⟩)
      (fun M _ ↦ (isLocallyFree_and_isFiniteType_pullback_iff_of_flat g M).mp) D hD,
    fun n ↦ exists_modules_of_descentData g (fun M ↦ IsLocallyFreeOfConstRank M n)
      (fun M ↦ IsLocallyFreeOfConstRank M n) (fun e h ↦ h.of_iso e)
      (fun M _ ↦ (isLocallyFreeOfConstRank_pullback_iff_of_flat g M n).mp) D hD⟩

end DescentData

end SGA.SGA1.ExposeVIII
