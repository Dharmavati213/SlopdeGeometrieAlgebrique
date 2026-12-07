/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.TamePrimeToPTorsor
import SGA.SGA1.ExposeXIII.TameInverseImage
import SGA.SGA1.ExposeXIII.TameKummerSplitting

/-!
# SGA 1, Exposé XIII, 2.1.1: sheaves from the base are tame

Let `i : U ⟶ X` be an open immersion over `S`, and `B` a locally constant sheaf of finite sets on `S`.

* `isTameAlgebra_of_surjective_residueField`: an algebra over `K` whose residue fields are all equal to `K` is tame.
* `isTameOn_etalePullback_of_base`: the inverse image of `B` on `U` is tame.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry IsLocalRing TensorProduct
open AlgebraicGeometry.Scheme (etalePullback etaleYoneda IsLocallyConstantFiniteSheaf)

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA1.ExposeXIII

section Algebra

/-- If all the residue fields of `L` are equal to `K`, the `K`-algebra `L` is tame over every local ring with a map to `K`. -/
theorem isTameAlgebra_of_surjective_residueField {K R : Type u} [Field K] [CommRing R] [IsLocalRing R] [Algebra R K] {L : Type u} [CommRing L]
    [Algebra K L] [Algebra R L] [IsScalarTower R K L] (h : ∀ m : Ideal L, m.IsMaximal → Function.Surjective (algebraMap K (L ⧸ m))) :
    IsTameAlgebra R (K := K) L := by
  intro m hm
  let := Ideal.Quotient.field m
  have hbij : Function.Bijective (algebraMap K (L ⧸ m)) := ⟨(algebraMap K _).injective, h m hm⟩
  have hfr : Module.finrank K (L ⧸ m) = 1 :=
    (LinearEquiv.ofBijective (Algebra.linearMap K (L ⧸ m)) hbij).finrank_eq.symm.trans (Module.finrank_self K)
  have hfin : FiniteDimensional K (L ⧸ m) := Module.finite_of_finrank_pos (by rw [hfr]; exact Nat.one_pos)
  have hgal : IsGalois K (L ⧸ m) := IsGalois.of_algEquiv (AlgEquiv.ofBijective (Algebra.ofId K (L ⧸ m)) hbij)
  refine isTameExtension_of_isGalois R _ fun h ↦ ?_
  rw [hfr, Nat.dvd_one] at h
  have h₁ : ((1 : ℕ) : ResidueField R) = 0 := h ▸ ringChar.Nat.cast_ringChar
  rw [Nat.cast_one] at h₁
  exact one_ne_zero h₁

/-- Let `Ω ⊆ K` be fields, `Ω` algebraically closed, and `M` a finite étale algebra over `Ω`. Then all the residue fields of `K ⊗ M` are equal to `K`. -/
theorem surjective_residueField_tensorProduct_of_isAlgClosed {Ω K : Type u} [Field Ω] [IsAlgClosed Ω] [Field K] [Algebra Ω K]
    {M : Type u} [CommRing M] [Algebra Ω M] [Algebra.Etale Ω M] (m : Ideal (K ⊗[Ω] M)) (hm : m.IsMaximal) :
    Function.Surjective (algebraMap K ((K ⊗[Ω] M) ⧸ m)) := by
  let := Ideal.Quotient.field m
  have hMf : Module.Finite Ω M := Algebra.FormallyUnramified.finite_of_free Ω M
  let π : K ⊗[Ω] M →ₐ[K] (K ⊗[Ω] M) ⧸ m := Ideal.Quotient.mkₐ K m
  let φ : M →ₐ[Ω] (K ⊗[Ω] M) ⧸ m := (π.restrictScalars Ω).comp Algebra.TensorProduct.includeRight
  have hM (x : M) : ∃ c : Ω, algebraMap Ω _ c = φ x := by
    have h₁ : IsIntegral Ω (φ x) := (Algebra.IsIntegral.isIntegral (R := Ω) x).map φ
    have h₂ := IsAlgClosed.splits (minpoly Ω (φ x))
    have h₃ : (minpoly Ω (φ x)).degree = 1 := IsAlgClosed.degree_eq_one_of_irreducible Ω (minpoly.irreducible h₁)
    exact (minpoly.mem_range_of_degree_eq_one Ω (φ x) h₃)
  intro z
  obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective z
  induction w using TensorProduct.induction_on with
  | zero => exact ⟨0, by rw [map_zero, map_zero]⟩
  | tmul a x =>
    obtain ⟨c, hc⟩ := hM x
    refine ⟨a * algebraMap Ω K c, ?_⟩
    have h₁ : a ⊗ₜ[Ω] x = algebraMap K (K ⊗[Ω] M) a * (1 ⊗ₜ[Ω] x) := by
      rw [Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
      simp
    have h₂ : Ideal.Quotient.mk m (1 ⊗ₜ[Ω] x) = algebraMap Ω _ c := hc.symm
    rw [h₁, map_mul, map_mul, h₂, IsScalarTower.algebraMap_apply Ω K ((K ⊗[Ω] M) ⧸ m)]
    rfl
  | add a b ha hb =>
    obtain ⟨x, hx⟩ := ha
    obtain ⟨y, hy⟩ := hb
    exact ⟨x + y, by rw [map_add, map_add, hx, hy]⟩

end Algebra

section Sheaf

variable {X S U : Scheme.{u}} {p : X ⟶ S} {Y : Set X} {i : U ⟶ X} [IsOpenImmersion i]

/-- XIII 2.1.1: the inverse image on `U` of a sheaf on `S` is tame, if the sheaf on `S` is locally constant with finite values at the geometric points. -/
theorem isTameOn_etalePullback_of_base {B : Sheaf S.smallEtaleTopology (Type u)} (hB : ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (s : Spec (.of Ω) ⟶ S),
      IsLocallyConstantFiniteSheaf ((etalePullback s).obj B)) {A : Sheaf U.smallEtaleTopology (Type u)} (φ : (etalePullback (i ≫ p)).obj B ≅ A) :
    IsTameOn p Y i A := by
  refine IsTameOn.of_iso φ ?_
  intro Ω _ _ s y _ K _ _ _ κ hκ
  let R := (pullback p s).presheaf.stalk y
  -- the map from `Spec K` to `Spec Ω`
  let c₀ : Spec (.of K) ⟶ Spec (.of Ω) := Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ (pullback p s).fromSpecStalk y ≫ pullback.snd p s
  obtain ⟨a, ha⟩ := Spec.map_surjective c₀
  let : Algebra Ω K := a.hom.toAlgebra
  have hc₀ : c₀ = Spec.map (CommRingCat.ofHom (algebraMap Ω K)) := ha.symm
  have hcomp : κ ≫ i.isoOpensRange.inv ≫ i ≫ p = c₀ ≫ s := by
    have h₁ : i.isoOpensRange.inv ≫ i = i.opensRange.ι := by simp
    calc κ ≫ i.isoOpensRange.inv ≫ i ≫ p = (κ ≫ i.isoOpensRange.inv ≫ i) ≫ p := by simp only [Category.assoc]
      _ = (Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ (pullback p s).fromSpecStalk y ≫ pullback.fst p s) ≫ p := by rw [h₁, hκ]
      _ = Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ (pullback p s).fromSpecStalk y ≫ pullback.snd p s ≫ s := by
        simp only [Category.assoc, pullback.condition]
      _ = c₀ ≫ s := by simp only [c₀, Category.assoc]
  -- the sheaf on `Spec Ω`
  obtain ⟨V, ⟨eV⟩⟩ := exists_fEt_iso_of_isLocallyConstantFiniteSheaf (hB Ω s)
  have hV : IsFinite (fEtToEtale V).hom := V.prop.1
  obtain ⟨M, _, _, _, ⟨j⟩⟩ := exists_etaleSpec_iso (fEtToEtale V)
  let k : ((etalePullback s).obj B).obj ≅ yoneda.obj (etaleSpec Ω M) := (sheafToPresheaf _ _).mapIso (eV.symm ≪≫ (etaleYoneda _).mapIso j)
  obtain ⟨L, _, _, _, hL, ⟨l⟩⟩ : ∃ (L : Type u) (_ : CommRing L) (_ : Algebra K L) (_ : Algebra.Etale K L),
      (∀ m : Ideal L, m.IsMaximal → Function.Surjective (algebraMap K (L ⧸ m))) ∧
      Nonempty (((etalePullback (Spec.map (CommRingCat.ofHom (algebraMap Ω K)))).obj ((etalePullback s).obj B)).obj ≅ yoneda.obj (etaleSpec K L)) :=
    ⟨K ⊗[Ω] M, inferInstance, inferInstance, inferInstance, surjective_residueField_tensorProduct_of_isAlgClosed,
      nonempty_etalePullback_etaleSpec_iso (K' := K) k⟩
  let ψ : (etalePullback κ).obj ((etalePullback i.isoOpensRange.inv).obj ((etalePullback (i ≫ p)).obj B)) ≅
      (etalePullback (Spec.map (CommRingCat.ofHom (algebraMap Ω K)))).obj ((etalePullback s).obj B) :=
    (etalePullback κ).mapIso ((Scheme.etalePullbackComp i.isoOpensRange.inv (i ≫ p)).app B) ≪≫
      (Scheme.etalePullbackComp κ (i.isoOpensRange.inv ≫ i ≫ p)).app B ≪≫ eqToIso (by rw [hcomp, hc₀]) ≪≫
      ((Scheme.etalePullbackComp (Spec.map (CommRingCat.ofHom (algebraMap Ω K))) s).app B).symm
  let : Algebra R L := ((algebraMap K L).comp (algebraMap R K)).toAlgebra
  have : IsScalarTower R K L := .of_algebraMap_eq fun _ ↦ rfl
  exact ⟨L, _, _, inferInstance, inferInstance, inferInstance, isTameAlgebra_of_surjective_residueField hL, ⟨(sheafToPresheaf _ _).mapIso ψ ≪≫ l⟩⟩

end Sheaf

end SGA.SGA1.ExposeXIII
