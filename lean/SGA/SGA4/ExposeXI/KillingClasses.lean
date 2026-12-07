/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Topology.LocallyConstantCovering
import SGA.SGA4.ExposeXI.RiemannCovering

/-!
# SGA 4, Exposé XI, 4.5: classical cohomology classes die on étale neighbourhoods

`killsClasses`: let `C` be étale over `ℂ[x₁, …, xₙ]`, `M` a finite abelian group, `ξ ∈ H^q(C(ℂ), M)` with `q ≥ 1`
and `z` a point of `C(ℂ)`. Then there are an étale `C`-algebra and a point of it over `z` such that the inverse image of
`ξ` is zero.

Proof, by induction on `n`:

* `q = 1`: `ξ` dies on a finite covering, which is algebraic by the Riemann existence theorem (as in SGA);
* `q ≥ 2`: near `z` there is a curve fibration `f` over an open subset of `𝔸ⁿ⁻¹` (`exists_goodCoordinates`). The
  sheaves `f_* M` and `R¹ f_* M` are locally constant with finite stalks and `Rⁱ f_* M = 0` for `i ≥ 2`. By the
  induction hypothesis the classes in their cohomology die on étale neighbourhoods in the base
  (`exists_kill_locConst`), hence so does `ξ` (`TopCat.SheafH.exists_kill`). This is SGA's proof, with other
  fibrations.
-/

open CategoryTheory CategoryTheory.Limits Topology Set TopologicalSpace Abelian Opposite
open SGA.SGA1.ExposeXII
open TopCat.SheafCohomology TopCat.SheafH
open Stacks.Cohomology.AbelianColimit (sheafPullback)
open scoped TensorProduct

/-! ### Generalities, in any universe -/

namespace TopCat.SheafH

universe u

/-- A constant sheaf with finite values is locally constant with finite stalks. -/
theorem isFiniteLocConst_cst (S : TopCat.{u}) (A : AddCommGrpCat.{u}) [Finite A] :
    IsFiniteLocConst ((cst S).obj A) := by
  intro s
  refine ⟨⊤, Opens.mem_top s, A, inferInstance, ((constantSheafAdjunction S).unit.app A).hom, fun y hy => ?_⟩
  exact Weil.ConstantSheafSections.germ_constSection_top_bijective (X := S) A y

/-- Inverse images of locally constant sheaves are locally constant. -/
theorem IsFiniteLocConst.pullback {S E : TopCat.{u}} (p : E ⟶ S) {G : AbSh S} (hG : IsFiniteLocConst G) :
    IsFiniteLocConst ((sheafPullback p).obj G) := by
  intro e
  obtain ⟨D, hD, A, hA, σ, hσ⟩ := hG (p e)
  let W := (Opens.map p).obj D
  refine ⟨W, hD, A, hA, ((unitSec p G D).hom).comp σ, fun y hy => ?_⟩
  have h : (fun a : A => TopCat.Presheaf.germ (X := E) ((sheafPullback p).obj G).obj W y hy
      (((unitSec p G D).hom).comp σ a)) =
      (Stacks.Topology.ambientStalkHom p (C := AddCommGrpCat.{u}) G y) ∘
        fun a : A => TopCat.Presheaf.germ (X := S) G.obj D (p y) hy (σ a) := by
    funext a
    have h1 := Stacks.Topology.germ_ambientSection p (C := AddCommGrpCat.{u}) G
      (le_refl ((Opens.map p).obj D)) y hy (σ a)
    have h2 := ConcreteCategory.congr_hom
      (Stacks.Topology.ambientSection_eq_unit p (C := AddCommGrpCat.{u}) G D) (σ a)
    exact (congrArg _ h2.symm).trans h1
  rw [h]
  exact ((ConcreteCategory.isIso_iff_bijective _).1
    (Stacks.Topology.isIso_ambientStalkHom p (C := AddCommGrpCat.{u}) G y)).comp (hσ (p y) hy)

theorem constantCohomologyPullback_eq_zero_iff {X Y : TopCat.{u}} (p : X ⟶ Y) (A : AddCommGrpCat.{u})
    (q : ℕ) (x : CategoryTheory.Sheaf.H.{u} ((cst Y).obj A) q) :
    constantCohomologyPullback p A q x = 0 ↔ cohomologyPullback p _ q x = 0 := by
  rw [constantCohomologyPullback_apply]
  exact map_eq_zero_iff _ (sheafH_map_bijective ((constantSheafIsoPullback p).inv.app A) q).1

/-- If the inverse image of `G` is isomorphic to a constant sheaf, a class with values in `G` dies where the
corresponding class with constant coefficients dies. -/
theorem cohomologyPullback_eq_zero_of_iso {X Y : TopCat.{u}} (v : X ⟶ Y) {F G : AbSh Y} (φ : F ≅ G) (q : ℕ)
    (x : CategoryTheory.Sheaf.H.{u} F q)
    (h : cohomologyPullback v _ q (CategoryTheory.Sheaf.H.map φ.hom q x) = 0) :
    cohomologyPullback v _ q x = 0 := by
  rw [cohomologyPullback_map] at h
  exact (map_eq_zero_iff _ (sheafH_map_bijective ((sheafPullback v).map φ.hom) q).1).1 h

/-- A class of degree `1` with finite constant coefficients dies on a finite covering. -/
theorem exists_covering_kill_cst {S : TopCat.{u}} (A : AddCommGrpCat.{u}) [Finite A]
    (ξ : CategoryTheory.Sheaf.H.{u} ((cst S).obj A) 1) :
    ∃ (E : TopCat.{u}) (p : E ⟶ S), IsCoveringMap p ∧ (∀ x, (p ⁻¹' {x}).Finite) ∧
      Function.Surjective p ∧ cohomologyPullback p _ 1 ξ = 0 := by
  let I : InjectivePresentation ((cst S).obj A) := Classical.arbitrary _
  have : Mono I.f := I.mono
  let T := ShortComplex.mk _ _ (cokernel.condition I.f)
  have hT : T.ShortExact := { exact := ShortComplex.exact_cokernel I.f }
  have : Injective T.X₂ := I.injective
  exact exists_covering_kill hT (isFiniteLocConst_cst S A) ξ

/-- The Leray argument with two rows, for a constant sheaf and a curve fibration. -/
theorem IsCurveFibration.exists_kill {Z S : TopCat.{u}} {f : Z ⟶ S} {A : AddCommGrpCat.{u}}
    (hf : IsCurveFibration f A) (q : ℕ) (hq : 0 < q)
    (ξ : CategoryTheory.Sheaf.H.{u} ((cst Z).obj A) (q + 1)) :
    ∃ (G₀ G₁ : AbSh S) (_ : IsFiniteLocConst G₀) (_ : IsFiniteLocConst G₁)
      (η : CategoryTheory.Sheaf.H.{u} G₁ q),
      ∀ (S₁ : TopCat.{u}) (p₁ : S₁ ⟶ S), IsLocalHomeomorph p₁ → cohomologyPullback p₁ _ q η = 0 →
      ∃ θ : CategoryTheory.Sheaf.H.{u} ((sheafPullback p₁).obj G₀) (q + 1),
        ∀ (S₂ : TopCat.{u}) (p₂ : S₂ ⟶ S₁), IsLocalHomeomorph p₂ →
          cohomologyPullback p₂ _ (q + 1) θ = 0 →
        ∀ (Z' : TopCat.{u}) (h : Z' ⟶ Z) (f' : Z' ⟶ S₂), f' ≫ p₂ ≫ p₁ = h ≫ f →
          cohomologyPullback h _ (q + 1) ξ = 0 := by
  let I : InjectivePresentation ((cst Z).obj A) := Classical.arbitrary _
  have : Mono I.f := I.mono
  let T := ShortComplex.mk _ _ (cokernel.condition I.f)
  have hT : T.ShortExact := { exact := ShortComplex.exact_cokernel I.f }
  have : Injective T.X₂ := I.injective
  obtain ⟨η, hη⟩ := TopCat.SheafH.exists_kill f hT (fun n hn => hf.locallyZero n hn) q hq ξ
  refine ⟨_, _, hf.isFiniteLocConst_pushforward, isFiniteLocConst_firstImage f hT hf.exists_contractible
    (fun s => ?_), η, hη⟩
  obtain ⟨D₀, hs, h⟩ := hf.finite_ext s
  exact ⟨D₀, hs, fun D hD hc => ⟨(h D hD hc).1 1 one_lt_two, fun D' hD' hc' => (h D hD hc).2 D' hD' hc' 1⟩⟩

end TopCat.SheafH

namespace SGA.SGA4.ExposeXI

/-! ### Étale algebras -/

/-- An étale algebra over an étale algebra. -/
noncomputable def EtaleAlg.comp {A : Type} [CommRing A] [Algebra ℂ A] (B : EtaleAlg A) (B' : EtaleAlg B.B) :
    EtaleAlg A :=
  letI : Algebra A B'.B := ((algebraMap B.B B'.B).comp (algebraMap A B.B)).toAlgebra
  haveI : IsScalarTower A B.B B'.B := .of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower ℂ A B'.B := .of_algebraMap_eq fun c => by
    change _ = algebraMap B.B B'.B (algebraMap A B.B (algebraMap ℂ A c))
    rw [← IsScalarTower.algebraMap_apply ℂ A B.B, ← IsScalarTower.algebraMap_apply ℂ B.B B'.B]
  haveI : Algebra.Etale A B'.B := Algebra.Etale.comp A B.B B'.B
  { B := B'.B }

theorem EtaleAlg.anProj_comp {A : Type} [CommRing A] [Algebra ℂ A] (B : EtaleAlg A) (B' : EtaleAlg B.B) :
    anProj A (B.comp B').B = (anProj B.B B'.B : An B'.B ⟶ An B.B) ≫ anProj A B.B := rfl

/-- The base change of an étale algebra along a map of algebras. -/
noncomputable def EtaleAlg.baseChange {A N : Type} [CommRing A] [Algebra ℂ A] [CommRing N] [Algebra ℂ N]
    (φ : A →ₐ[ℂ] N) (B : EtaleAlg A) : EtaleAlg N :=
  letI : Algebra A N := φ.toRingHom.toAlgebra
  haveI : IsScalarTower ℂ A N := .of_algebraMap_eq fun c => (φ.commutes c).symm
  { B := N ⊗[A] B.B }

/-- A point of the base change. -/
theorem EtaleAlg.exists_baseChange {A N : Type} [CommRing A] [Algebra ℂ A] [CommRing N] [Algebra ℂ N]
    (φ : A →ₐ[ℂ] N) (B : EtaleAlg A) (z : Points ℂ N) (b : Points ℂ B.B)
    (h : Points.map φ z = Points.proj A B.B b) :
    ∃ (f' : An (B.baseChange φ).B ⟶ An B.B) (z' : Points ℂ (B.baseChange φ).B),
      f' ≫ anProj A B.B = anProj N (B.baseChange φ).B ≫ anMap φ ∧
      Points.proj N (B.baseChange φ).B z' = z := by
  let _ : Algebra A N := φ.toRingHom.toAlgebra
  have : IsScalarTower ℂ A N := .of_algebraMap_eq fun c => (φ.commutes c).symm
  let y : Points.FiberProduct ℂ A N B.B := ⟨(z, b), h⟩
  refine ⟨anMap (Points.inr (A := A) (B := N) (C := B.B)), Points.pair y, ?_, ?_⟩
  · exact ConcreteCategory.hom_ext _ _ fun χ => ULift.ext _ _
      (Points.proj_map_inl (A := A) (B := N) (C := B.B) χ.down).symm
  · exact Points.ext fun n => by
      change Points.pair y (n ⊗ₜ 1) = z n
      rw [Points.pair_tmul, map_one, mul_one]

theorem EtaleAlg.isLocalHomeomorph {A : Type} [CommRing A] [Algebra ℂ A] (B : EtaleAlg A) :
    IsLocalHomeomorph (anProj A B.B : An B.B ⟶ An A) := by
  have h : IsLocalHomeomorph (Points.proj (K := ℂ) A B.B) := Points.isLocalHomeomorph_proj_of_etale
  exact (Homeomorph.ulift.symm.isLocalHomeomorph.comp h).comp Homeomorph.ulift.isLocalHomeomorph

theorem EtaleAlg.finiteType {m : ℕ} (A : EtaleAlg (MvPolynomial (Fin m) ℂ)) : Algebra.FiniteType ℂ A.B :=
  Algebra.FiniteType.trans (S := MvPolynomial (Fin m) ℂ) inferInstance inferInstance

/-! ### The induction -/

/-- All classes of positive degree on `C(ℂ)` with finite constant coefficients die on étale neighbourhoods. -/
def KillsClasses (C : Type) [CommRing C] [Algebra ℂ C] : Prop :=
  ∀ (M : AddCommGrpCat.{1}) (_ : Finite M) (q : ℕ) (_ : 0 < q)
    (ξ : CategoryTheory.Sheaf.H.{1} ((cst.{1} (An C)).obj M) q) (z : Points ℂ C),
    ∃ (B : EtaleAlg C) (zB : Points ℂ B.B), Points.proj C B.B zB = z ∧
      cohomologyPullback (anProj C B.B) ((cst.{1} (An C)).obj M) q ξ = 0

/-- Classes with coefficients in a locally constant sheaf with finite stalks die on étale neighbourhoods, if this is
known for constant coefficients. -/
theorem exists_kill_locConst {m : ℕ} (hm : ∀ C : EtaleAlg (MvPolynomial (Fin m) ℂ), KillsClasses C.B)
    (A : EtaleAlg (MvPolynomial (Fin m) ℂ)) (G : AbSh.{1} (An A.B)) (hG : IsFiniteLocConst G) (q : ℕ)
    (hq : 0 < q) (θ : CategoryTheory.Sheaf.H.{1} G q) (a : Points ℂ A.B) :
    ∃ (A' : EtaleAlg A.B) (a' : Points ℂ A'.B), Points.proj A.B A'.B a' = a ∧
      cohomologyPullback (anProj A.B A'.B) G q θ = 0 := by
  have := A.finiteType
  obtain ⟨M, hM, E, p, hp, hfin, ⟨ε, hε⟩, ⟨φ⟩⟩ := exists_trivializing_covering G hG ⟨a⟩
  obtain ⟨B, e, he⟩ := exists_etale_of_covering A.B p hp hfin
  let b : Points ℂ B.B := (e.inv ε).down
  have hb : Points.proj A.B B.B b = a := by
    have h1 : (anProj A.B B.B : An B.B ⟶ An A.B) ⟨b⟩ = ⟨a⟩ := by
      rw [← he, ← hε]
      exact congrArg p (ConcreteCategory.congr_hom e.inv_hom_id ε)
    exact congrArg ULift.down h1
  -- the inverse image of `G` on `B` is constant
  let ψ : (sheafPullback (anProj A.B B.B : An B.B ⟶ An A.B)).obj G ≅ (cst.{1} (An B.B)).obj M :=
    (eqToIso (by rw [he]) : _ ≅ (sheafPullback (e.hom ≫ p)).obj G) ≪≫ (pullbackCompIso p e.hom).app G ≪≫
      (sheafPullback e.hom).mapIso φ.symm ≪≫ ((constantSheafIsoPullback e.hom).app M).symm
  have hkB : KillsClasses B.B := hm (A.comp B)
  obtain ⟨B', b', hb', hkill⟩ := hkB M hM q hq
    (CategoryTheory.Sheaf.H.map ψ.hom q (cohomologyPullback (anProj A.B B.B) G q θ)) b
  refine ⟨B.comp B', b', ?_, ?_⟩
  · rw [← hb, ← hb']
    rfl
  · have h1 := cohomologyPullback_eq_zero_of_iso (anProj B.B B'.B : An B'.B ⟶ An B.B) ψ q _ hkill
    exact (cohomologyPullback_comp_eq_zero_iff (anProj A.B B.B : An B.B ⟶ An A.B)
      (anProj B.B B'.B : An B'.B ⟶ An B.B) G q θ).2 h1

/-- Dimension `0`: the points form a discrete space. -/
theorem killsClasses_zero (C : EtaleAlg (MvPolynomial (Fin 0) ℂ)) : KillsClasses C.B := by
  intro M _ q hq ξ z
  have h1 : IsLocalHomeomorph (Points.homeomorphMvPolynomial (K := ℂ) (Fin 0) ∘
      Points.proj (K := ℂ) (MvPolynomial (Fin 0) ℂ) C.B) :=
    (Points.homeomorphMvPolynomial (Fin 0)).isLocalHomeomorph.comp Points.isLocalHomeomorph_proj_of_etale
  have hdisc : DiscreteTopology (Points ℂ C.B) := by
    refine discreteTopology_iff_isOpen_singleton.2 fun x => ?_
    obtain ⟨e, hxe, he⟩ := h1 x
    have h2 : e.source = {x} := by
      refine eq_singleton_iff_unique_mem.2 ⟨hxe, fun y hy => ?_⟩
      exact e.injOn hy hxe (Subsingleton.elim _ _)
    rw [← h2]
    exact e.open_source
  have : DiscreteTopology (An C.B) := (Homeomorph.ulift (X := Points ℂ C.B)).symm.discreteTopology
  have hsub := TopologicalSpace.ProperBaseChange.subsingleton_sheafH_of_discreteTopology
    (Z := An C.B) ((cst.{1} (An C.B)).obj M) q hq
  have hξ : ξ = 0 := hsub.elim _ _
  exact ⟨{ B := C.B }, z, rfl, by rw [hξ, map_zero]⟩

/-- Classes on the total space of a curve fibration die on étale neighbourhoods, if this is known for the base. -/
theorem exists_kill_of_fibration {m : ℕ} (hm : ∀ C : EtaleAlg (MvPolynomial (Fin m) ℂ), KillsClasses C.B)
    (A : EtaleAlg (MvPolynomial (Fin m) ℂ)) {N : Type} [CommRing N] [Algebra ℂ N] (φ : A.B →ₐ[ℂ] N)
    (M : AddCommGrpCat.{1}) (hf : IsCurveFibration (anMap φ) M) (q : ℕ) (hq : 0 < q)
    (ξ : CategoryTheory.Sheaf.H.{1} ((cst.{1} (An N)).obj M) (q + 1)) (z : Points ℂ N) :
    ∃ (N' : EtaleAlg N) (z' : Points ℂ N'.B), Points.proj N N'.B z' = z ∧
      cohomologyPullback (anProj N N'.B) ((cst.{1} (An N)).obj M) (q + 1) ξ = 0 := by
  obtain ⟨G₀, G₁, hG₀, hG₁, η, hη⟩ := hf.exists_kill q hq ξ
  let a : Points ℂ A.B := Points.map φ z
  obtain ⟨A₁, a₁, ha₁, hk₁⟩ := exists_kill_locConst hm A G₁ hG₁ q hq η a
  obtain ⟨θ, hθ⟩ := hη (An A₁.B) (anProj A.B A₁.B) A₁.isLocalHomeomorph hk₁
  have hkl : ∃ (A₂ : EtaleAlg A₁.B) (a₂ : Points ℂ A₂.B), Points.proj A₁.B A₂.B a₂ = a₁ ∧
      cohomologyPullback (anProj A₁.B A₂.B) _ (q + 1) θ = 0 :=
    exists_kill_locConst hm (A.comp A₁) _ (hG₀.pullback _) (q + 1) q.succ_pos θ a₁
  obtain ⟨A₂, a₂, ha₂, hk₂⟩ := hkl
  obtain ⟨f', z', hf', hz'⟩ := EtaleAlg.exists_baseChange φ (A₁.comp A₂) z a₂ (by
    change a = Points.proj A.B A₁.B (Points.proj A₁.B A₂.B a₂)
    rw [ha₂, ha₁])
  exact ⟨(A₁.comp A₂).baseChange φ, z', hz', hθ (An A₂.B) (anProj A₁.B A₂.B) A₂.isLocalHomeomorph hk₂ _
    (anProj N ((A₁.comp A₂).baseChange φ).B) f' hf'⟩

/-- The same for a class on `C` whose étale algebra `N` is the total space of a curve fibration. -/
theorem exists_kill_of_fibration' {m : ℕ} (hm : ∀ C : EtaleAlg (MvPolynomial (Fin m) ℂ), KillsClasses C.B)
    {A N C : Type} [CommRing A] [Algebra ℂ A] [Algebra (MvPolynomial (Fin m) ℂ) A]
    [IsScalarTower ℂ (MvPolynomial (Fin m) ℂ) A] [Algebra.Etale (MvPolynomial (Fin m) ℂ) A]
    [CommRing N] [Algebra ℂ N] [CommRing C] [Algebra ℂ C] [Algebra C N] [IsScalarTower ℂ C N]
    [Algebra.Etale C N] (φ : A →ₐ[ℂ] N) (M : AddCommGrpCat.{1}) (hf : IsCurveFibration (anMap φ) M) (q : ℕ)
    (hq : 0 < q) (ξ : CategoryTheory.Sheaf.H.{1} ((cst.{1} (An C)).obj M) (q + 1)) (z : Points ℂ N) :
    ∃ (B : EtaleAlg C) (zB : Points ℂ B.B), Points.proj C B.B zB = Points.proj C N z ∧
      cohomologyPullback (anProj C B.B) ((cst.{1} (An C)).obj M) (q + 1) ξ = 0 := by
  obtain ⟨N', z', hz', hzero⟩ := exists_kill_of_fibration hm { B := A } φ M hf q hq
    (constantCohomologyPullback (anProj C N) M (q + 1) ξ) z
  refine ⟨(EtaleAlg.mk (A := C) N).comp N', z', ?_, ?_⟩
  · rw [← hz']
    rfl
  · have h1 : cohomologyPullback (anProj N N'.B : An N'.B ⟶ An N) _ (q + 1)
        (cohomologyPullback (anProj C N) _ (q + 1) ξ) = 0 :=
      cohomologyPullback_eq_zero_of_iso _
        ((constantSheafIsoPullback (anProj C N)).app M).symm _ _ hzero
    exact (cohomologyPullback_comp_eq_zero_iff (anProj C N : An N ⟶ An C)
      (anProj N N'.B : An N'.B ⟶ An N) _ (q + 1) ξ).2 h1

/-- The induction step. -/
theorem killsClasses_succ {m : ℕ} (hm : ∀ C : EtaleAlg (MvPolynomial (Fin m) ℂ), KillsClasses C.B)
    (C : EtaleAlg (MvPolynomial (Fin (m + 1)) ℂ)) : KillsClasses C.B := by
  intro M _ q hq ξ z
  have := C.finiteType
  obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne'
  rcases Nat.eq_zero_or_pos q with rfl | hq'
  · -- degree one
    obtain ⟨E, p, hp, hfin, hsurj, hkill⟩ := exists_covering_kill_cst M ξ
    obtain ⟨B, e, he⟩ := exists_etale_of_covering C.B p hp hfin
    obtain ⟨ε, hε⟩ := hsurj ⟨z⟩
    refine ⟨B, (e.inv ε).down, ?_, ?_⟩
    · have h1 : (anProj C.B B.B : An B.B ⟶ An C.B) ⟨(e.inv ε).down⟩ = ⟨z⟩ := by
        rw [← he, ← hε]
        exact congrArg p (ConcreteCategory.congr_hom e.inv_hom_id ε)
      exact congrArg ULift.down h1
    · rw [← he]
      exact (cohomologyPullback_comp_eq_zero_iff p e.hom _ 1 ξ).2 (by rw [hkill, map_zero])
  · -- degree at least two
    obtain ⟨d, h₀, P, zB, hzB, hfib⟩ := exists_goodCoordinates (m := m) (C := C.B) z
    have : Algebra.Etale C.B (Localization.Away h₀) := Algebra.Etale.of_isLocalizationAway h₀
    have : Algebra.Etale (Localization.Away h₀) (d.NbhdRing P) :=
      Algebra.Etale.of_isLocalizationAway (d.cut P)
    have : Algebra.Etale C.B (d.NbhdRing P) := Algebra.Etale.comp C.B (Localization.Away h₀) (d.NbhdRing P)
    have hf : IsCurveFibration (anMap (d.baseHom P)) M := hfib M
    have key := exists_kill_of_fibration' (m := m) hm (A := d.BaseRing) (N := d.NbhdRing P) (C := C.B)
      (d.baseHom P) M hf q hq' ξ zB
    obtain ⟨B, b, hb, hzero⟩ := key
    exact ⟨B, b, hb.trans hzB, hzero⟩

/-- XI 4.5 for constant `F`, and `X` étale over affine space: let `C` be étale over `ℂ[x₁, …, xₙ]`, `M` a finite
abelian group, `q ≥ 1`, `ξ ∈ H^q(C(ℂ), M)` and `z ∈ C(ℂ)`. There are an étale `C`-algebra and a point of it over
`z` such that the inverse image of `ξ` vanishes. SGA has a locally constant `F` with finite fibres and any smooth
`X`. -/
theorem killsClasses (n : ℕ) (C : EtaleAlg (MvPolynomial (Fin n) ℂ)) : KillsClasses C.B := by
  induction n with
  | zero => exact killsClasses_zero C
  | succ m hm => exact killsClasses_succ hm C

end SGA.SGA4.ExposeXI
