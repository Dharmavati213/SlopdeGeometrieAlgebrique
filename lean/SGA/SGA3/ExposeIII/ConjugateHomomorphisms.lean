/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeIII.HomomorphismLifting

/-!
# SGA 3, Exposé III, 2.10 and 2.11: the conjugates of a homomorphism

The base is `S = Spec R`, with ideals `J ⊇ 𝔞 ⊇ 𝔟` and `J 𝔞 ⊆ 𝔟`, as in `HomomorphismLifting`. Let `Y = Spec A`
be a flat affine group, and let `u : Y ⟶ X` be a homomorphism over `R / 𝔟`.

* 2.11: the conjugates of `u` by the points of `X(R / 𝔟)` that are trivial modulo `𝔞` are the elements of the
  Lie algebra `Lie(X)(R / J, V)`, up to the elements that are fixed by `Y₀` (`conj_eq_conj_iff_invariant`
  and `exists_lie_of_conj`).
* 2.10: if every homomorphism over `R / 𝔟` that agrees with `u` modulo `𝔞` is such a conjugate of `u`, then
  `H¹(Y₀, L₀) = 0` (`isZero_of_forall_conj`). SGA has the case where `X` is flat, `Y = X`, `u` is the
  identity and the base is the scheme of dual numbers.
-/

universe u

open CategoryTheory AlgebraicGeometry Limits GroupScheme GroupPoints Opposite TensorProduct AffOver

namespace SGA.SGA3.ExposeIII

variable {R : Type u} [CommRing R] {𝔟 𝔞 J : Ideal R} {V : Type u} [AddCommGroup V] [Module R V]
  {F : CommAlgCat.{u} R ⥤ GrpCat.{u}} (hF : IsGluing F) (T : ThickeningModule 𝔟 𝔞 J V)
  {A : Type u} [CommRing A] [HopfAlgebra R A]

/-- The conjugate of `u` by a point `g` of `X(R / 𝔟)`. -/
def conjPt (g : Pt F (R ⧸ extIdeal 𝔟 R)) (u : Pt F (A ⧸ extIdeal 𝔟 A)) : Pt F (A ⧸ extIdeal 𝔟 A) :=
  pt F (redMap 𝔟 (Algebra.ofId R A)) g * u * (pt F (redMap 𝔟 (Algebra.ofId R A)) g)⁻¹

variable (A) in
/-- The elements of the Lie algebra over `R / J`, as functions on `Y₀`. -/
noncomputable def lieOnGroup : lieKer F (R ⧸ extIdeal J R) ((R ⧸ extIdeal J R) ⊗[R] V) →*
    lieKer F (A ⧸ extIdeal J A) ((A ⧸ extIdeal J A) ⊗[R] V) :=
  lieMap (redMap J (Algebra.ofId R A))

lemma pt_lieToKer (m : lieKer F (R ⧸ extIdeal J R) ((R ⧸ extIdeal J R) ⊗[R] V)) :
    pt F (redMap 𝔟 (Algebra.ofId R A)) (T.lieToKer hF R m).1 =
      (T.lieToKer hF A (lieOnGroup A m)).1 :=
  congrArg Subtype.val (T.kerMap_lieToKer hF (Algebra.ofId R A) m)

omit [HopfAlgebra R A] in
private lemma conj_aux {Γ : Type*} [Group Γ] (g g' u : Γ) :
    g * u * g⁻¹ = g' * u * g'⁻¹ ↔ u * (g'⁻¹ * g) * u⁻¹ = g'⁻¹ * g := by
  constructor
  · intro h
    have h₁ : g'⁻¹ * (g * u * g⁻¹) * g = g'⁻¹ * (g' * u * g'⁻¹) * g := by rw [h]
    have h₂ : g'⁻¹ * g * u = u * (g'⁻¹ * g) := by simpa [mul_assoc] using h₁
    rw [← h₂, mul_inv_cancel_right]
  · intro h
    have h₂ : u * (g'⁻¹ * g) = g'⁻¹ * g * u := mul_inv_eq_iff_eq_mul.mp h
    have h₁ : g' * (u * (g'⁻¹ * g)) * g⁻¹ = g' * (g'⁻¹ * g * u) * g⁻¹ := by rw [h₂]
    simpa [mul_assoc] using h₁.symm

omit [HopfAlgebra R A] in
private lemma conj_aux' {Γ : Type*} [Group Γ] (g g' k u : Γ) (hk : k = g'⁻¹ * g) :
    g * u * g⁻¹ = g' * u * g'⁻¹ ↔ u * k * u⁻¹ = k := by
  rw [hk]
  exact conj_aux g g' u

variable (A) in
/-- The points over `A / 𝔟 A` defined by the elements of the Lie algebra over `R / J`. -/
noncomputable def kerPt : lieKer F (R ⧸ extIdeal J R) ((R ⧸ extIdeal J R) ⊗[R] V) →* T.kerTrans F A :=
  (T.lieToKer hF A).comp (lieOnGroup A)

lemma coe_kerPt (m : lieKer F (R ⧸ extIdeal J R) ((R ⧸ extIdeal J R) ⊗[R] V)) :
    (kerPt hF T A m).1 = pt F (redMap 𝔟 (Algebra.ofId R A)) (T.lieToKer hF R m).1 :=
  (pt_lieToKer hF T m).symm

lemma pt_kerPt (l l' : lieKer F (R ⧸ extIdeal J R) ((R ⧸ extIdeal J R) ⊗[R] V)) :
    (kerPt hF T A (l'⁻¹ * l)).1 = (pt F (redMap 𝔟 (Algebra.ofId R A)) (T.lieToKer hF R l').1)⁻¹ *
      pt F (redMap 𝔟 (Algebra.ofId R A)) (T.lieToKer hF R l).1 := by
  rw [← coe_kerPt, ← coe_kerPt]
  exact congrArg Subtype.val (((kerPt hF T A).map_mul l'⁻¹ l).trans
    (congrArg (· * kerPt hF T A l) ((kerPt hF T A).map_inv l')))

/-- III.2.11 over an affine base: let `l` and `l'` be elements of the Lie algebra of `X₀` with values in
`V = 𝔞 / 𝔟`. They define the same conjugate of `u` if and only if `l'⁻¹ l` is fixed by the adjoint action of
the generic point of `Y₀` (so by all points of `Y₀`). The Lie algebra is written multiplicatively. -/
theorem conj_eq_conj_iff_invariant [Module.Flat R A] (u : Pt F (A ⧸ extIdeal 𝔟 A))
    (l l' : lieKer F (R ⧸ extIdeal J R) ((R ⧸ extIdeal J R) ⊗[R] V)) :
    conjPt (T.lieToKer hF R l).1 u = conjPt (T.lieToKer hF R l').1 u ↔
      lieConj V (pt F (T.proj A) u) (lieOnGroup A (l'⁻¹ * l)) = lieOnGroup A (l'⁻¹ * l) := by
  have h₁ : conjPt (T.lieToKer hF R l).1 u = conjPt (T.lieToKer hF R l').1 u ↔
      u * (kerPt hF T A (l'⁻¹ * l)).1 * u⁻¹ = (kerPt hF T A (l'⁻¹ * l)).1 := by
    exact conj_aux' _ _ _ u (pt_kerPt hF T l l')
  have h₂ : T.kerConj u (kerPt hF T A (l'⁻¹ * l)) =
      T.lieToKer hF A (lieConj V (pt F (T.proj A) u) (lieOnGroup A (l'⁻¹ * l))) :=
    T.kerConj_lieToKer hF u (lieOnGroup A (l'⁻¹ * l))
  refine h₁.trans ⟨fun h ↦ (T.lieToKer_bijective hF A).injective (h₂.symm.trans (Subtype.ext h)),
    fun h ↦ congrArg Subtype.val (h₂.trans (congrArg (T.lieToKer hF A) h))⟩

omit [HopfAlgebra R A] in
/-- III.2.11 over an affine base: every point that is trivial modulo `𝔞` comes from exactly one element of the
Lie algebra. -/
theorem existsUnique_lie {g : Pt F (R ⧸ extIdeal 𝔟 R)} (hg : pt F (trans R T.le) g = 1) :
    ∃! l : lieKer F (R ⧸ extIdeal J R) ((R ⧸ extIdeal J R) ⊗[R] V), (T.lieToKer hF R l).1 = g := by
  obtain ⟨l, hl⟩ := (T.lieToKer_bijective hF R).surjective ⟨g, T.mem_kerTrans.mpr hg⟩
  exact ⟨l, congrArg Subtype.val hl, fun l' hl' ↦
    (T.lieToKer_bijective hF R).injective ((Subtype.ext hl').trans hl.symm)⟩

/-- The global section defined by a point of `X(R / 𝔟)` that is trivial modulo `𝔞`. -/
def kerSection {u : Pt F (A ⧸ extIdeal 𝔟 A)} (hua : IsHomPoint F 𝔞 (pt F (trans A T.le) u))
    {g : Pt F (R ⧸ extIdeal 𝔟 R)} (hg : pt F (trans R T.le) g = 1) :
    (T.kerModule hF hua).module.globalSectionsSubgroup :=
  ⟨fun U ↦ Additive.ofMul (T.kerMap (Algebra.ofId R (alg U)) ⟨g, T.mem_kerTrans.mpr hg⟩),
    fun U V φ ↦ congrArg Additive.ofMul (Subtype.ext (by
      change pt F (redMap 𝔟 (algHom φ)) (pt F (redMap 𝔟 (Algebra.ofId R (alg U))) g) =
        pt F (redMap 𝔟 (Algebra.ofId R (alg V))) g
      rw [pt_pt, redMap_comp_redMap]
      congr 2
      exact congrArg _ (Subsingleton.elim _ _)))⟩

/-- III.2.10 over an affine base: let `u` be a homomorphism over `R / 𝔟`. If every homomorphism that agrees with
`u` modulo `𝔞` is conjugate to `u` by a point that is trivial modulo `𝔞`, then `H¹(Y₀, L₀) = 0`. (This is the
converse of 2.1 (ii) in degree one.) -/
theorem isZero_of_forall_conj [Module.Flat R A] {u : Pt F (A ⧸ extIdeal 𝔟 A)} (hu : IsHomPoint F 𝔟 u)
    (hu₀ : IsHomPoint F J (pt F (trans A (T.le.trans T.le')) u))
    (h : ∀ u' : Pt F (A ⧸ extIdeal 𝔟 A), IsHomPoint F 𝔟 u' → pt F (trans A T.le) u' = pt F (trans A T.le) u →
      ∃ g : Pt F (R ⧸ extIdeal 𝔟 R), pt F (trans R T.le) g = 1 ∧ u' = conjPt g u) :
    IsZero ((GModule.cohomology _ _ 1).obj (lieModule hF hu₀ V)) := by
  have hua : IsHomPoint F 𝔞 (pt F (trans A T.le) u) := by
    have h := congrArg (pt F (trans (A ⊗[R] A) T.le)) hu
    simp only [map_mul, pt_pt, trans_comp_redMap] at h
    simpa only [IsHomPoint, pt_pt] using h
  let L := T.liftingData hF hua
  have hL : valueHom hu ≫ L.v = L.f := by
    ext U x
    change pt F (trans (alg U) T.le) (value u U x) = value (pt F (trans A T.le) u) U x
    rw [trans_value]
  let s := HomLiftingData.MapLift.ofHom (L := L) (valueHom hu) hL
  have hs : s.IsHom := HomLiftingData.MapLift.isHom_ofHom _ _
  have key : ∀ c : (GModule.cohomology _ _ 1).obj (T.kerModule hF hua), c = 0 := by
    intro c
    obtain ⟨s', hs', rfl⟩ := HomLiftingData.exists_toCohomology_diff hs c
    rw [HomLiftingData.toCohomology_diff_eq_zero_iff hs hs']
    -- the homomorphism defined by `s'`, and its value at the generic point
    have hgL : s'.toHom hs' ≫ L.v = L.f := s'.toHom_comp hs'
    let u' : Pt F (A ⧸ extIdeal 𝔟 A) := ((s'.toHom hs').app (spec R A)).hom (idPoint A)
    have hu' : IsHomPoint F 𝔟 u' := isHomPoint_of_hom (s'.toHom hs')
    have hval : ∀ (U : (AffOver R)ᵒᵖ) (x : (groupFunctor R A).obj U),
        ((s'.toHom hs').app U).hom x = value u' U x := fun U x ↦ by
      have h₁ := congr(($((s'.toHom hs').naturality (specMap (pointHom x)))).hom (idPoint A))
      exact h₁
    have hv : pt F (trans A T.le) u' = pt F (trans A T.le) u :=
      (congr((($hgL).app (spec R A)).hom (idPoint A))).trans (value_idPoint _)
    obtain ⟨g, hg, hgu⟩ := h u' hu' hv
    refine ⟨kerSection hF T hua hg, HomLiftingData.MapLift.ext (funext fun U ↦ funext fun x ↦ ?_)⟩
    have h₂ : pt F (redMap 𝔟 (pointHom x)) (pt F (redMap 𝔟 (Algebra.ofId R A)) g) =
        pt F (redMap 𝔟 (Algebra.ofId R (alg U))) g := by
      rw [pt_pt, redMap_comp_redMap]
      congr 2
      exact congrArg _ (Subsingleton.elim _ _)
    have h₃ : value u' U x = pt F (redMap 𝔟 (Algebra.ofId R (alg U))) g * value u U x *
        (pt F (redMap 𝔟 (Algebra.ofId R (alg U))) g)⁻¹ := by
      rw [hgu, value, conjPt, map_mul, map_mul, map_inv, h₂]
      rfl
    exact (h₃.symm.trans (hval U x).symm)
  have e := GModuleComparison.cohomologyEquiv (T.comparison_isGood hF hua hu₀) 0
  have : Subsingleton ((GModule.cohomology _ _ 1).obj (lieModule hF hu₀ V)) :=
    ⟨fun c c' ↦ e.injective ((key _).trans (key _).symm)⟩
  exact AddCommGrpCat.isZero_of_subsingleton _

end SGA.SGA3.ExposeIII
