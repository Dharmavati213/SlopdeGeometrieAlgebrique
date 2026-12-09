/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeVIA.FlatParameters
import SGA.SGA3.ExposeVIA.CohenMacaulay
import SGA.Foundations.FiberStalk
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.ClosedPointDegree


/-!
# SGA 3, Exposé VI_A, 1.1.1 for group schemes over an artinian ring

**1.1.1**: let `A` be an artinian local ring, `G` a flat group scheme locally of finite presentation
over `Spec A` and `x` a point of `G`. The local ring `B = 𝒪_{G,x}` has a system of parameters
`a₁, …, a_d` (`d = dim B`, `√(a) = 𝔪_B`) which is a regular sequence, with `B / (a)` flat over the
local ring of `Spec A` (which is `A`) (`exists_isRegular_flat_quotient_of_grp`); at a closed point
`B / (a)` is finite and free over it (`exists_isRegular_finite_free_quotient_of_grp`).

The group is Cohen–Macaulay over `Spec A` (`isCohenMacaulayAt_hom`); the local ring of its fibre at
`x` is `B / 𝔪_A B` (`fiberStalkEquiv`, from `FiberStalk.ker_fiberι_stalkMap`), so this closed fibre
is Cohen–Macaulay (`isCohenMacaulayLocalRing_stalk_quotient`), and `FlatParameters` applies. At a
closed point the residue field is finite over `A` (`finite_baseToResidue`, the Nullstellensatz over
the Jacobson ring `A`, with Stacks' `evaluation_surjective`).
-/

universe u

open CategoryTheory Limits AlgebraicGeometry IsLocalRing

namespace SGA.SGA3.ExposeVIA

/-- The local ring of the fibre `X_s` at `x` is `𝒪_{X,x} / 𝔪_s 𝒪_{X,x}`. -/
noncomputable def fiberStalkEquiv {X S : Scheme.{u}} (f : X ⟶ S) (s : S) (x : f.fiber s) :
    X.presheaf.stalk (f.fiberι s x) ⧸ (maximalIdeal (S.presheaf.stalk (f (f.fiberι s x)))).map
      (f.stalkMap (f.fiberι s x)).hom ≃+* (f.fiber s).presheaf.stalk x :=
  (Ideal.quotEquivOfEq (FiberStalk.ker_fiberι_stalkMap f s x).symm).trans
    (RingHom.quotientKerEquivOfSurjective ((f.fiberι s).stalkMap_surjective x))

lemma isCohenMacaulayLocalRing_stalk_quotient_of_eq {X S : Scheme.{u}} (f : X ⟶ S)
    [IsLocallyNoetherian X] (s : S) (x : f.fiber s) [IsLocallyNoetherian (f.fiber s)]
    (h : IsCohenMacaulayLocalRing ((f.fiber s).presheaf.stalk x)) (y : X)
    (hy : f.fiberι s x = y) :
    letI := (f.stalkMap y).hom.toAlgebra
    haveI : IsLocalHom (algebraMap (S.presheaf.stalk (f y)) (X.presheaf.stalk y)) :=
      inferInstanceAs (IsLocalHom (f.stalkMap y).hom)
    IsCohenMacaulayLocalRing (X.presheaf.stalk y ⧸
      (maximalIdeal (S.presheaf.stalk (f y))).map (algebraMap _ (X.presheaf.stalk y))) := by
  subst hy
  let := (f.stalkMap (f.fiberι s x)).hom.toAlgebra
  have : IsLocalHom (algebraMap (S.presheaf.stalk (f (f.fiberι s x)))
      (X.presheaf.stalk (f.fiberι s x))) :=
    inferInstanceAs (IsLocalHom (f.stalkMap (f.fiberι s x)).hom)
  exact (isCohenMacaulayLocalRing_iff_of_ringEquiv (A := X.presheaf.stalk (f.fiberι s x) ⧸
    (maximalIdeal (S.presheaf.stalk (f (f.fiberι s x)))).map
      (algebraMap _ (X.presheaf.stalk (f.fiberι s x)))) (fiberStalkEquiv f s x)).2 h

/-- If `f` is Cohen–Macaulay at `x`, the closed fibre `𝒪_{X,x} / 𝔪_s 𝒪_{X,x}` of the local ring
is Cohen–Macaulay. -/
theorem isCohenMacaulayLocalRing_stalk_quotient {X S : Scheme.{u}} (f : X ⟶ S)
    [IsLocallyNoetherian X] (x : X) (hf : ∀ y, IsLocallyNoetherian (f.fiber y))
    (h : f.IsCohenMacaulayAt hf x) :
    letI := (f.stalkMap x).hom.toAlgebra
    haveI : IsLocalHom (algebraMap (S.presheaf.stalk (f x)) (X.presheaf.stalk x)) :=
      inferInstanceAs (IsLocalHom (f.stalkMap x).hom)
    IsCohenMacaulayLocalRing (X.presheaf.stalk x ⧸
      (maximalIdeal (S.presheaf.stalk (f x))).map (algebraMap _ (X.presheaf.stalk x))) :=
  have := hf (f x)
  isCohenMacaulayLocalRing_stalk_quotient_of_eq f (f x) (f.asFiber x) h.2 x (f.fiberι_asFiber x)

/-- The dimension of a noetherian local ring is a natural number. -/
lemma exists_nat_ringKrullDim_eq (C : Type*) [CommRing C] [IsNoetherianRing C] [IsLocalRing C] :
    ∃ d : ℕ, ringKrullDim C = d := by
  have h1 : ringKrullDim C ≠ ⊤ := ringKrullDim_ne_top
  have h2 : (0 : WithBot ℕ∞) ≤ ringKrullDim C := ringKrullDim_nonneg_of_nontrivial
  generalize ringKrullDim C = D at h1 h2 ⊢
  induction D using WithBot.recBotCoe with
  | bot => exact absurd h2 (by simp)
  | coe n =>
    induction n using ENat.recTopCoe with
    | top => exact absurd rfl h1
    | coe m => exact ⟨m, rfl⟩

/-- **VI_A 1.1.1** over an artinian local ring `A`: let `G` be a flat group scheme locally of finite
presentation over `Spec A`, and `x` a point of `G`. Then `B = 𝒪_{G,x}` has a system of parameters
`a₁, …, a_d` (`d = dim B`, `√(a) = 𝔪_B`) which is a regular sequence, with `B / (a)` flat over
`𝒪_{Spec A, s} = A`. -/
theorem exists_isRegular_flat_quotient_of_grp {A : Type u} [CommRing A] [IsLocalRing A]
    [IsArtinianRing A] (G : Over (Spec (.of A))) [GrpObj G] [Flat G.hom]
    [LocallyOfFinitePresentation G.hom] (x : G.left) :
    letI := (G.hom.stalkMap x).hom.toAlgebra
    ∃ d : ℕ, ringKrullDim (G.left.presheaf.stalk x) = d ∧
      ∃ a : Fin d → G.left.presheaf.stalk x, (∀ i, a i ∈ maximalIdeal _) ∧
        RingTheory.Sequence.IsRegular (G.left.presheaf.stalk x) (List.ofFn a) ∧
        (Ideal.ofList (List.ofFn a)).radical = maximalIdeal _ ∧
        Module.Flat ((Spec (.of A)).presheaf.stalk (G.hom x))
          (G.left.presheaf.stalk x ⧸ (Ideal.ofList (List.ofFn a) • ⊤ :
            Submodule (G.left.presheaf.stalk x) (G.left.presheaf.stalk x))) := by
  let R := (Spec (.of A)).presheaf.stalk (G.hom x)
  let B := G.left.presheaf.stalk x
  let := (G.hom.stalkMap x).hom.toAlgebra
  have : IsLocalHom (algebraMap R B) := inferInstanceAs (IsLocalHom (G.hom.stalkMap x).hom)
  have : IsLocallyNoetherian G.left := LocallyOfFiniteType.isLocallyNoetherian G.hom
  have : (G.hom x).asIdeal.IsPrime := (G.hom x).isPrime
  let k : Algebra A R := StructureSheaf.stalkAlgebra A (G.hom x)
  have : IsLocalization.AtPrime R (G.hom x).asIdeal := StructureSheaf.IsLocalization.to_stalk A _
  have : IsArtinianRing R := IsArtinianRing.localization_artinian (G.hom x).asIdeal.primeCompl R
  obtain ⟨hf, h⟩ := isCohenMacaulayAt_hom G x
  have hCM := isCohenMacaulayLocalRing_stalk_quotient G.hom x hf h
  have hflat : Module.Flat R B := h.1
  obtain ⟨d, hd⟩ := exists_nat_ringKrullDim_eq (B ⧸ (maximalIdeal R).map (algebraMap R B))
  obtain ⟨hdim, a, ha, hreg, hfl, hrad, -⟩ := exists_isRegular_flat_quotient hCM d hd
  exact ⟨d, hdim, a, ha, hreg, hrad, hfl⟩

/-- The ring map `A → κ(x)` for a scheme over `Spec A`. -/
noncomputable abbrev baseToResidue {A : Type u} [CommRing A] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of A)) (x : X) : CommRingCat.of A ⟶ X.residueField x :=
  (Scheme.ΓSpecIso (.of A)).inv ≫ f.appTop ≫ X.Γevaluation x

/-- The residue field at a closed point of a scheme locally of finite type over a Jacobson ring
`A` is finite over `A` (Nullstellensatz). -/
theorem finite_baseToResidue {A : Type u} [CommRing A] [IsJacobsonRing A] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of A)) [LocallyOfFiniteType f] (x : X) (hx : IsClosed ({x} : Set X)) :
    (baseToResidue f x).hom.Finite := by
  obtain ⟨U, hU, hxU, -⟩ := exists_isAffineOpen_mem_and_subset (X := X) (x := x) (U := ⊤) trivial
  have hle : U ≤ f ⁻¹ᵁ (⊤ : (Spec (CommRingCat.of A)).Opens) := by simp
  have e : baseToResidue f x = ((Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫ f.appLE ⊤ U hle) ≫
      X.evaluation U x hxU := by
    simp only [baseToResidue, Scheme.Γevaluation, Scheme.evaluation, Scheme.Hom.appLE,
      Category.assoc, X.presheaf.germ_res_assoc]
    rfl
  have hft : (baseToResidue f x).hom.FiniteType := by
    rw [e, CommRingCat.hom_comp]
    refine RingHom.FiniteType.comp_surjective ?_
      (Stacks.EtaleCohomology.evaluation_surjective hU x hxU hx)
    rw [CommRingCat.hom_comp]
    exact (LocallyOfFiniteType.finiteType_appLE f (isAffineOpen_top _) hU hle).comp
      (.of_surjective _ (ConcreteCategory.bijective_of_isIso _).surjective)
  let := (baseToResidue f x).hom.toAlgebra
  have : Algebra.FiniteType A (X.residueField x) := hft
  exact finite_of_finite_type_of_isJacobsonRing A (X.residueField x)


/-- **VI_A 1.1.1** at a closed point: `B / (a)` is moreover finite and free over the local ring of
`Spec A` (which is `A`). -/
theorem exists_isRegular_finite_free_quotient_of_grp {A : Type u} [CommRing A] [IsLocalRing A]
    [IsArtinianRing A] (G : Over (Spec (.of A))) [GrpObj G] [Flat G.hom]
    [LocallyOfFinitePresentation G.hom] (x : G.left) (hx : IsClosed ({x} : Set G.left)) :
    letI := (G.hom.stalkMap x).hom.toAlgebra
    ∃ d : ℕ, ringKrullDim (G.left.presheaf.stalk x) = d ∧
      ∃ a : Fin d → G.left.presheaf.stalk x, (∀ i, a i ∈ maximalIdeal _) ∧
        RingTheory.Sequence.IsRegular (G.left.presheaf.stalk x) (List.ofFn a) ∧
        (Ideal.ofList (List.ofFn a)).radical = maximalIdeal _ ∧
        Module.Finite ((Spec (.of A)).presheaf.stalk (G.hom x))
          (G.left.presheaf.stalk x ⧸ Ideal.ofList (List.ofFn a)) ∧
        Module.Free ((Spec (.of A)).presheaf.stalk (G.hom x))
          (G.left.presheaf.stalk x ⧸ Ideal.ofList (List.ofFn a)) := by
  let R := (Spec (.of A)).presheaf.stalk (G.hom x)
  let B := G.left.presheaf.stalk x
  let := (G.hom.stalkMap x).hom.toAlgebra
  have : IsLocalHom (algebraMap R B) := inferInstanceAs (IsLocalHom (G.hom.stalkMap x).hom)
  have : IsLocallyNoetherian G.left := LocallyOfFiniteType.isLocallyNoetherian G.hom
  have : (G.hom x).asIdeal.IsPrime := (G.hom x).isPrime
  let k : Algebra A R := StructureSheaf.stalkAlgebra A (G.hom x)
  have : IsLocalization.AtPrime R (G.hom x).asIdeal := StructureSheaf.IsLocalization.to_stalk A _
  have : IsArtinianRing R := IsArtinianRing.localization_artinian (G.hom x).asIdeal.primeCompl R
  -- the residue field of `B` is finite over `R`
  have hfin : Module.Finite R (IsLocalRing.ResidueField B) := by
    have h := finite_baseToResidue G.hom x hx
    let : Algebra A (IsLocalRing.ResidueField B) := (baseToResidue G.hom x).hom.toAlgebra
    have : Module.Finite A (IsLocalRing.ResidueField B) := h
    have : IsScalarTower A R (IsLocalRing.ResidueField B) := by
      refine IsScalarTower.of_algebraMap_eq fun r ↦ ?_
      have e1 : algebraMap A R r = (Spec (.of A)).presheaf.germ ⊤ (G.hom x) trivial
          ((Scheme.ΓSpecIso (.of A)).inv r) := by
        have := congrArg (fun φ ↦ φ.hom r) (Spec.algebraMap_stalkIso_inv (R := .of A) (G.hom x))
        simp only [CommRingCat.hom_comp, RingHom.comp_apply] at this
        rw [← this]
        exact ((IsLocalization.algEquiv (G.hom x).asIdeal.primeCompl R
          (Localization.AtPrime (G.hom x).asIdeal)).symm.commutes r).symm
      have e2 := congrArg (fun φ ↦ φ.hom ((Scheme.ΓSpecIso (.of A)).inv r))
        (Scheme.Hom.germ_stalkMap G.hom ⊤ x trivial)
      simp only [CommRingCat.comp_apply] at e2
      change (baseToResidue G.hom x) r =
        IsLocalRing.residue B ((G.hom.stalkMap x) (algebraMap A R r))
      rw [e1, e2]
      rfl
    exact Module.Finite.of_restrictScalars_finite A R _
  obtain ⟨hf, h⟩ := isCohenMacaulayAt_hom G x
  have hCM := isCohenMacaulayLocalRing_stalk_quotient G.hom x hf h
  have hflat : Module.Flat R B := h.1
  obtain ⟨d, hd⟩ := exists_nat_ringKrullDim_eq (B ⧸ (maximalIdeal R).map (algebraMap R B))
  obtain ⟨hdim, a, ha, hreg, hrad, hfin', hfree⟩ :=
    exists_isRegular_finite_free_quotient hCM d hd
  exact ⟨d, hdim, a, ha, hreg, hrad, hfin', hfree⟩

end SGA.SGA3.ExposeVIA
