/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.GroupScheme.HomDeformation
import SGA.SGA3.ExposeIX.Infinitesimal

/-!
# SGA 3, Exposé III, §§0 and 2: infinitesimal extensions of homomorphisms

The base is `S = Spec R`. SGA's ideals `𝓘 ⊇ 𝓙` with `𝓘 𝓙 = 0` are written as three ideals `J ⊇ 𝔞 ⊇ 𝔟` of `R` with `J 𝔞 ⊆ 𝔟`: the ring is
`R / 𝔟`, and `𝓘 = J / 𝔟`, `𝓙 = 𝔞 / 𝔟`. `X` is a functor `F` from `R`-algebras to groups which sends fibre products of rings (with one
surjective map) to fibre products, for example any group scheme over `S`. `Y` is the spectrum of a flat Hopf algebra `A`.

* 0.7 bis, 0.9, 0.10: the kernel of `X(C / 𝔟 C) → X(C / 𝔞 C)` is the Lie algebra of `X` with values in `𝔞 C / 𝔟 C`, and points of `X` act
  on it by the adjoint action (`infinitesimalPoints_bijective`, `conj_infinitesimalPoints`).
* 2.1: `liftingProblem`, `lie_cohomologyEquiv`.
* 2.6: `exists_hom_lift`, `exists_conj_lift`.

The module `L₀` of SGA is here the functor `D ↦ Lie(X)(D, D ⊗ V)`, with `V = 𝔞 / 𝔟`, on algebras `D` over `R / J`, i.e. on `R`-algebras
`D` with `J D = 0`.
-/

universe u

open CategoryTheory AlgebraicGeometry Limits GroupScheme GroupPoints Opposite TensorProduct AffOver
open SGA.SGA3.ExposeIX
open scoped MonObj

namespace SGA.SGA3.ExposeIII

variable {R : Type u} [CommRing R] {𝔟 𝔞 J : Ideal R} {V : Type u} [AddCommGroup V] [Module R V]

section Points

variable {F : CommAlgCat.{u} R ⥤ GrpCat.{u}} (hF : IsGluing F) (T : ThickeningModule 𝔟 𝔞 J V)

include hF in
/-- III.0.9 over an affine base, for flat affine test schemes: let `C` be a flat `R`-algebra. The kernel of `X(C / 𝔟 C) → X(C / 𝔞 C)` is
isomorphic to the kernel of `X(D ⊕ N) → X(D)`, where `D = C / J C`, and `N = D ⊗ 𝔞 / 𝔟` has square zero. The isomorphism is a
homomorphism of groups. -/
theorem infinitesimalPoints_bijective (C : Type u) [CommRing C] [Algebra R C] [Module.Flat R C] :
    Function.Bijective (T.lieToKer (F := F) hF C) := T.lieToKer_bijective hF C

/-- III.0.9: the isomorphism is functorial in `C`. -/
alias map_infinitesimalPoints := ThickeningModule.kerMap_lieToKer

/-- III.0.10: conjugation by a point `g ∈ X(C / 𝔟 C)` on the kernel of `X(C / 𝔟 C) → X(C / 𝔞 C)` is the adjoint action of the image of `g`
in `X(C / J C)` on the Lie algebra. -/
alias conj_infinitesimalPoints := ThickeningModule.kerConj_lieToKer

/-- III.0.7 bis, 0.9: the Lie algebra `ker (X(D ⊕ N) → X(D))` is commutative. -/
alias lieKer_comm := GroupPoints.lieKer_comm

/-- III.0.9: the points of `X` which are trivial modulo an ideal of square zero commute with each other. -/
alias commute_of_pt_eq_one := GroupPoints.commute_of_pt_eq_one

end Points

section Homomorphisms

variable {F : CommAlgCat.{u} R ⥤ GrpCat.{u}} (hF : IsGluing F) (T : ThickeningModule 𝔟 𝔞 J V)
  {A : Type u} [CommRing A] [HopfAlgebra R A] {u : Pt F (A ⧸ extIdeal 𝔟 A)} (hu : IsHomPoint F 𝔞 (pt F (trans A T.le) u))

/-- III.2.1: the lifting problem. A homomorphism `Y → X` over `R / 𝔞`, which lifts to a map `u` over `R / 𝔟`, is a lifting problem in the
sense of 1.2: the exact sequence is `1 → ker → X(C / 𝔟 C) → X(C / 𝔞 C)`. So the statements of 1.2.4 apply to it: the obstruction in `H²`,
and the two assertions (ii) and (iii) on the set of all liftings. -/
noncomputable def liftingProblem : HomLiftingData (groupFunctor R A) (quotFunctor F 𝔟) (quotFunctor F 𝔞) (T.kerModule hF hu) :=
  T.liftingData hF hu

/-- III.2.1: `Hⁿ(Y, L) ≃ Hⁿ(Y₀, L₀)` for `n > 0`, if `Y` is flat. Here `L` is the kernel of `X → X⁺`, and `L₀` is the Lie algebra of `X₀` with
values in `𝔞 / 𝔟`, on which `Y₀` acts by its homomorphism to `X₀` and the adjoint action. -/
noncomputable def lie_cohomologyEquiv [Module.Flat R A] (hu₀ : IsHomPoint F J (pt F (trans A (T.le.trans T.le')) u)) (n : ℕ) :
    (GModule.cohomology _ _ (n + 1)).obj (lieModule hF hu₀ V) ≃+ (GModule.cohomology _ _ (n + 1)).obj (T.kerModule hF hu) :=
  GModuleComparison.cohomologyEquiv (T.comparison_isGood hF hu hu₀) n

/-- III.2.1 (i): the homomorphism over `R / 𝔞` lifts to a homomorphism over `R / 𝔟` if and only if the obstruction in `H²(Y, L)` is zero. -/
theorem obstruction_eq_zero_iff_exists_isHomPoint :
    HomLiftingData.obstruction (T.mapLift hF hu) = 0 ↔
      ∃ u' : Pt F (A ⧸ extIdeal 𝔟 A), IsHomPoint F 𝔟 u' ∧ pt F (trans A T.le) u' = pt F (trans A T.le) u := by
  rw [HomLiftingData.obstruction_eq_zero_iff]
  constructor
  · rintro ⟨g, hg⟩
    exact ⟨_, isHomPoint_of_hom g, (congr((($hg).app (spec R A)).hom (idPoint A))).trans (value_idPoint _)⟩
  · rintro ⟨u', hu', h⟩
    refine ⟨valueHom hu', ?_⟩
    ext U x
    change pt F (trans (alg U) T.le) (value u' U x) = value (pt F (trans A T.le) u) U x
    rw [trans_value, h]

/-- III.2.1 (i) and 2.6 (i), one step: if `H²(Y₀, L₀) = 0`, a homomorphism over `R / 𝔞` which lifts to a map lifts to a homomorphism. -/
alias exists_isHomPoint := ThickeningModule.exists_isHomPoint

/-- III.2.1 (ii) and 2.6 (ii), one step: if `H¹(Y₀, L₀) = 0`, two homomorphisms over `R / 𝔟` which are equal over `R / 𝔞` are conjugate by a
point which is trivial over `R / 𝔞`. -/
alias exists_conj := ThickeningModule.exists_conj

end Homomorphisms

section Nilpotent

/-- The module `Jⁿ⁺¹ / Jⁿ⁺²`. -/
abbrev gradedPiece (J : Ideal R) (n : ℕ) : Type u :=
  ((J ^ (n + 1)).map (Ideal.Quotient.mk (J ^ (n + 2)))).restrictScalars R

/-- The thickening `R / Jⁿ⁺² → R / Jⁿ⁺¹`. -/
def powThickening (J : Ideal R) (n : ℕ) : ThickeningModule (J ^ (n + 2)) (J ^ (n + 1)) J (gradedPiece J n) :=
  ThickeningModule.of (Ideal.pow_le_pow_right (by omega)) (Ideal.pow_le_self (by omega)) (by rw [← pow_succ'])

variable {F : CommAlgCat.{u} R ⥤ GrpCat.{u}} (hF : IsGluing F) (hFs : IsSmoothPoints F) {A : Type u} [CommRing A]
  [HopfAlgebra R A] [Module.Flat R A] {u₀ : Pt F (A ⧸ extIdeal J A)} (hu₀ : IsHomPoint F J u₀)

include hF hFs in
/-- III.2.6 (i), in terms of points: the homomorphism `u₀` over `R / J` lifts to `R / Jⁿ` for all `n`. -/
theorem exists_isHomPoint_pow
    (h : ∀ n, IsZero ((GModule.cohomology _ _ 2).obj (lieModule hF hu₀ (gradedPiece J n)))) (n : ℕ) :
    ∃ u : Pt F (A ⧸ extIdeal (J ^ (n + 1)) A), IsHomPoint F (J ^ (n + 1)) u ∧
      pt F (trans A (Ideal.pow_le_self (Nat.succ_ne_zero n))) u = u₀ := by
  induction n with
  | zero =>
    have key : ∀ (𝔟 : Ideal R) (_ : 𝔟 = J) (hle : 𝔟 ≤ J), ∃ u : Pt F (A ⧸ extIdeal 𝔟 A), IsHomPoint F 𝔟 u ∧
        pt F (trans A hle) u = u₀ := by
      rintro _ rfl hle
      exact ⟨u₀, hu₀, by rw [trans_self, pt_id]⟩
    exact key _ (pow_one J) _
  | succ n ih =>
    obtain ⟨u, hu, hu'⟩ := ih
    let T := powThickening J n
    obtain ⟨w, hw⟩ := hFs (trans A T.le) (trans_surjective T.le)
      (ker_trans_sq T.le ((Ideal.mul_mono_left T.le').trans T.mul_le)) u
    have hw' : IsHomPoint F (J ^ (n + 1)) (pt F (trans A T.le) w) := by
      rw [hw]
      exact hu
    obtain ⟨u', hu'₁, hu'₂⟩ := T.exists_isHomPoint hF hu₀ (h n) hw' (by rw [← trans_comp_trans T.le T.le', ← pt_pt, hw, hu'])
    exact ⟨u', hu'₁, by rw [← trans_comp_trans T.le T.le', ← pt_pt, hu'₂, hw, hu']⟩

include hF hFs in
/-- III.2.6 (ii), in terms of points: two homomorphisms which lift `u₀` are conjugate modulo `Jⁿ`, for all `n`. -/
theorem exists_conj_pow (h : ∀ n, IsZero ((GModule.cohomology _ _ 1).obj (lieModule hF hu₀ (gradedPiece J n))))
    {u u' : Pt F (A ⧸ extIdeal (⊥ : Ideal R) A)} (hu : IsHomPoint F ⊥ u) (hu' : IsHomPoint F ⊥ u')
    (hu₁ : pt F (trans A bot_le) u = u₀) (hu₂ : pt F (trans A bot_le) u' = u₀) (n : ℕ) :
    ∃ g : Pt F (R ⧸ extIdeal (J ^ (n + 1)) R), pt F (trans R (Ideal.pow_le_self (Nat.succ_ne_zero n))) g = 1 ∧
      pt F (trans A bot_le) u' = pt F (redMap (J ^ (n + 1)) (Algebra.ofId R A)) g * pt F (trans A bot_le) u *
        (pt F (redMap (J ^ (n + 1)) (Algebra.ofId R A)) g)⁻¹ := by
  have hom {w : Pt F (A ⧸ extIdeal (⊥ : Ideal R) A)} (hw : IsHomPoint F ⊥ w) (𝔠 : Ideal R) :
      IsHomPoint F 𝔠 (pt F (trans A bot_le) w) := by
    have e := congrArg (pt F (trans (A ⊗[R] A) (bot_le (a := 𝔠)))) hw
    simp only [map_mul, pt_pt, trans_comp_redMap] at e
    simpa only [IsHomPoint, pt_pt] using e
  have conj {𝔠 : Ideal R} {w : Pt F (A ⧸ extIdeal 𝔠 A)} (hw : IsHomPoint F 𝔠 w) (g : Pt F (R ⧸ extIdeal 𝔠 R)) :
      IsHomPoint F 𝔠 (pt F (redMap 𝔠 (Algebra.ofId R A)) g * w * (pt F (redMap 𝔠 (Algebra.ofId R A)) g)⁻¹) := by
    have e (φ : A →ₐ[R] A ⊗[R] A) : pt F (redMap 𝔠 φ) (pt F (redMap 𝔠 (Algebra.ofId R A)) g) =
        pt F (redMap 𝔠 (Algebra.ofId R (A ⊗[R] A))) g := by
      rw [pt_pt, redMap_comp_redMap]
      congr 2
      exact congrArg _ (Subsingleton.elim _ _)
    rw [IsHomPoint] at hw ⊢
    simp only [map_mul, map_inv, e, hw]
    group
  induction n with
  | zero =>
    have key : ∀ (𝔟 : Ideal R) (_ : 𝔟 = J) (hle : 𝔟 ≤ J), ∃ g : Pt F (R ⧸ extIdeal 𝔟 R), pt F (trans R hle) g = 1 ∧
        pt F (trans A bot_le) u' = pt F (redMap 𝔟 (Algebra.ofId R A)) g * pt F (trans A bot_le) u *
          (pt F (redMap 𝔟 (Algebra.ofId R A)) g)⁻¹ := by
      rintro _ rfl hle
      exact ⟨1, map_one _, by rw [map_one, one_mul, inv_one, mul_one, hu₁, hu₂]⟩
    exact key _ (pow_one J) _
  | succ n ih =>
    obtain ⟨g, hg, hgu⟩ := ih
    let T := powThickening J n
    obtain ⟨g', hg'⟩ := hFs (trans R T.le) (trans_surjective T.le)
      (ker_trans_sq T.le ((Ideal.mul_mono_left T.le').trans T.mul_le)) g
    have hg₁ : pt F (trans R (T.le.trans T.le')) g' = 1 := by rw [← trans_comp_trans T.le T.le', ← pt_pt, hg', hg]
    have nat {𝔠 𝔡 : Ideal R} (hle : 𝔠 ≤ 𝔡) (y : Pt F (R ⧸ extIdeal 𝔠 R)) : pt F (trans A hle) (pt F (redMap 𝔠 (Algebra.ofId R A)) y) =
        pt F (redMap 𝔡 (Algebra.ofId R A)) (pt F (trans R hle) y) := by rw [pt_pt, pt_pt, trans_comp_redMap]
    have tr {𝔠 𝔡 : Ideal R} (hle : 𝔠 ≤ 𝔡) (w : Pt F (A ⧸ extIdeal (⊥ : Ideal R) A)) :
        pt F (trans A hle) (pt F (trans A bot_le) w) = pt F (trans A bot_le) w := by rw [pt_pt, trans_comp_trans]
    obtain ⟨k, hk, hku⟩ := T.exists_conj hF hu₀ (h n) (conj (hom hu _) g') (hom hu' _) (by
        rw [map_mul, map_mul, map_inv, nat, hg', tr, tr, hgu]) (by
        rw [map_mul, map_mul, map_inv, nat, hg₁, map_one, one_mul, inv_one, mul_one, tr, hu₁])
    refine ⟨k * g', ?_, ?_⟩
    · rw [map_mul, hg₁, mul_one, ← trans_comp_trans T.le T.le', ← pt_pt, hk, map_one]
    · rw [hku, map_mul]
      group

end Nilpotent

section Schemes

variable {A : Type u} [CommRing A] [HopfAlgebra R A] [Module.Flat R A] {G : Grp (Over (Spec (.of R)))} [Smooth G.X.hom]

/-- III.2.6 (i) over an affine base: let `J` be a nilpotent ideal of `R`, let `Y = Spec A` be a flat affine group over `S = Spec R`, let `X` be
a smooth group scheme over `S`, and `u₀ : Y₀ ⟶ X₀` a homomorphism over `S₀ = Spec (R / J)`. If `H²(Y₀, Lie(X₀)(-, Jⁿ⁺¹ / Jⁿ⁺²)) = 0` for all
`n`, then `u₀` lifts to a homomorphism `Y ⟶ X`. SGA writes `Lie(X₀) ⊗ Jⁿ⁺¹ / Jⁿ⁺²`; here the coefficients are the functor
`D ↦ Lie(X)(D, D ⊗ Jⁿ⁺¹ / Jⁿ⁺²)` on algebras over `R / J`. -/
theorem exists_hom_lift (hJ : IsNilpotent J) (u₀ : (GroupScheme.baseChange (specBase R (R ⧸ J))).obj (specGrp R A) ⟶
      (GroupScheme.baseChange (specBase R (R ⧸ J))).obj G)
    (h : ∀ n, IsZero ((GModule.cohomology _ _ 2).obj
      (lieModule (isGluing_algPoints G.X) (isHomPoint_pointsMap J u₀) (gradedPiece J n)))) :
    ∃ u : specGrp R A ⟶ G, (GroupScheme.baseChange (specBase R (R ⧸ J))).map u = u₀ := by
  obtain ⟨n, hn⟩ := hJ
  have hn' : J ^ (n + 1) = ⊥ := by rw [pow_succ, hn]; simp
  obtain ⟨u, hu, hu'⟩ : ∃ u : Pt (algPoints G.X) (A ⧸ extIdeal (⊥ : Ideal R) A), IsHomPoint (algPoints G.X) ⊥ u ∧
      pt (algPoints G.X) (trans A bot_le) u = pointsMap u₀ (A ⧸ extIdeal J A) (specPt (red J A)) := by
    have key := exists_isHomPoint_pow (isGluing_algPoints G.X) (isSmoothPoints_of_smooth G.X) (isHomPoint_pointsMap J u₀) h n
    have gen : ∀ (𝔟 : Ideal R) (hle : 𝔟 ≤ J) (_ : 𝔟 = ⊥), (∃ u : Pt (algPoints G.X) (A ⧸ extIdeal 𝔟 A),
        IsHomPoint (algPoints G.X) 𝔟 u ∧ pt (algPoints G.X) (trans A hle) u =
          pointsMap u₀ (A ⧸ extIdeal J A) (specPt (red J A))) →
        ∃ u : Pt (algPoints G.X) (A ⧸ extIdeal (⊥ : Ideal R) A), IsHomPoint (algPoints G.X) ⊥ u ∧
          pt (algPoints G.X) (trans A bot_le) u = pointsMap u₀ (A ⧸ extIdeal J A) (specPt (red J A)) := by
      rintro _ hle rfl hu
      exact hu
    exact gen _ _ hn' key
  obtain ⟨v, hv⟩ := exists_hom_of_isHomPoint u hu
  refine ⟨v, baseChange_map_eq_of_pt J u₀ v ?_⟩
  rw [hv, ← hu', pt_pt]
  congr 2
  refine AlgHom.ext fun x ↦ ?_
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  rfl

/-- III.2.6 (ii) over an affine base: let `J` be a nilpotent ideal of `R`, let `Y = Spec A` be a flat affine group over `S = Spec R`, and let
`X` be a smooth group scheme over `S`. Let `u, v : Y ⟶ X` be two homomorphisms with the same reduction `u₀` over `S₀ = Spec (R / J)`. If
`H¹(Y₀, Lie(X₀)(-, Jⁿ⁺¹ / Jⁿ⁺²)) = 0` for all `n`, there is a point `g ∈ X(S)`, trivial over `S₀`, with `v = int(g) ∘ u`. The coefficients are
written as in `exists_hom_lift`. -/
theorem exists_conj_lift (hJ : IsNilpotent J) (u v : specGrp R A ⟶ G)
    (huv : (GroupScheme.baseChange (specBase R (R ⧸ J))).map u = (GroupScheme.baseChange (specBase R (R ⧸ J))).map v)
    (h : ∀ n, IsZero ((GModule.cohomology _ _ 1).obj
      (lieModule (isGluing_algPoints G.X) (isHomPoint_homPt u J) (gradedPiece J n)))) :
    ∃ g : MonoidalCategoryStruct.tensorUnit (Over (Spec (.of R))) ⟶ G.X, restrictPt J g = 1 ∧ v.hom.hom = conjHom g u := by
  obtain ⟨n, hn⟩ := hJ
  have hn' : J ^ (n + 1) = ⊥ := by rw [pow_succ, hn]; simp
  have hred := pt_red_eq_of_baseChange_eq J huv
  have e (w : specGrp R A ⟶ G) : pt (algPoints G.X) (trans A (bot_le (a := J))) (pt (algPoints G.X) (red ⊥ A) (homPt w)) =
      pt (algPoints G.X) (red J A) (homPt w) := by rw [pt_pt, trans_comp_red]
  have key := exists_conj_pow (isGluing_algPoints G.X) (isSmoothPoints_of_smooth G.X) (isHomPoint_homPt u J) h
    (isHomPoint_homPt u ⊥) (isHomPoint_homPt v ⊥) (e u) ((e v).trans hred.symm) n
  have gen : ∀ (𝔟 : Ideal R) (hle : 𝔟 ≤ J) (_ : 𝔟 = ⊥), (∃ g : Pt (algPoints G.X) (R ⧸ extIdeal 𝔟 R),
      pt (algPoints G.X) (trans R hle) g = 1 ∧ pt (algPoints G.X) (trans A bot_le) (pt (algPoints G.X) (red ⊥ A) (homPt v)) =
        pt (algPoints G.X) (redMap 𝔟 (Algebra.ofId R A)) g *
          pt (algPoints G.X) (trans A bot_le) (pt (algPoints G.X) (red ⊥ A) (homPt u)) *
          (pt (algPoints G.X) (redMap 𝔟 (Algebra.ofId R A)) g)⁻¹) →
      ∃ g : Pt (algPoints G.X) (R ⧸ extIdeal (⊥ : Ideal R) R), pt (algPoints G.X) (trans R (bot_le (a := J))) g = 1 ∧
        pt (algPoints G.X) (red ⊥ A) (homPt v) = pt (algPoints G.X) (redMap ⊥ (Algebra.ofId R A)) g *
          pt (algPoints G.X) (red ⊥ A) (homPt u) * (pt (algPoints G.X) (redMap ⊥ (Algebra.ofId R A)) g)⁻¹ := by
    rintro _ hle rfl ⟨g, hg, hgv⟩
    rw [trans_self, pt_id, pt_id] at hgv
    exact ⟨g, hg, hgv⟩
  obtain ⟨g, hg, hgv⟩ := gen _ _ hn' key
  exact ⟨sectionOfPt g, restrictPt_sectionOfPt g hg, eq_conjHom_of_pt (Iso.refl _) u v g (by simpa using hgv)⟩

end Schemes

end SGA.SGA3.ExposeIII
