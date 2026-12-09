/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeIX.TrivialActions

/-!
# SGA 3, Exposé IX, 3.8 and 3.9 over any base

SGA's `S₀` is the closed subscheme of a scheme `S` defined by a locally nilpotent ideal: a surjective closed immersion `i : S₀ ⟶ S`
(a thickening).

* `act_eq_snd_of_thickening`: 3.8. If a group of multiplicative type acts on an `S`-scheme `X` locally of finite type, and the action is
  trivial over `S₀`, it is trivial.
* `isCentralHom_of_thickening`: 3.9. A homomorphism `G ⟶ H`, `G` of multiplicative type, `H` locally of finite type, which is central over
  `S₀`, is central.

The question is local on `S`. Over `f : Spec R ⟶ S`, the base change of `i` is `Spec (R / J)` for an ideal `J` of nilpotent elements
(`exists_closedOver_factor`), and the affine case `act_eq_snd_of_locallyNilpotent` applies to the base-changed action
(`lift_act_eq_of_thickening`).
-/

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open MonObj SGA.SGA3.ExposeVIII GroupScheme SGA.SGA3.ExposeX

namespace SGA.SGA3.ExposeIX

section Thickening

variable {S S₀ : Scheme.{u}} (i : S₀ ⟶ S) [IsClosedImmersion i] [Surjective i]

/-- The base change of the thickening `i : S₀ ⟶ S` to `f : Spec R ⟶ S` is `Spec (R / J)` for an ideal `J` whose elements are
nilpotent. -/
lemma exists_closedOver_factor {R : Type u} [CommRing R] (f : Spec (.of R) ⟶ S) :
    ∃ (J : Ideal R) (e : Spec (.of (R ⧸ J)) ⟶ S₀), (∀ r ∈ J, IsNilpotent r) ∧
      e ≫ i = Spec.map (CommRingCat.ofHom (algebraMap R (R ⧸ J))) ≫ f := by
  let p : pullback i f ⟶ Spec (.of R) := pullback.snd i f
  obtain ⟨hY, hsurj⟩ := IsClosedImmersion.isAffine_surjective_of_isAffine p
  let φ : R →+* Γ(pullback i f, ⊤) := Scheme.Hom.toRingHom p
  have hφ : Function.Surjective φ := hsurj.comp (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of R)).inv).2
  let J : Ideal R := RingHom.ker φ
  let ψ : Γ(pullback i f, ⊤) →+* R ⧸ J := (RingHom.quotientKerEquivOfSurjective hφ).symm.toRingHom
  have hψ (r : R) : ψ (φ r) = Ideal.Quotient.mk J r :=
    (RingHom.quotientKerEquivOfSurjective hφ).symm_apply_eq.2 rfl
  let e : Spec (.of (R ⧸ J)) ⟶ pullback i f := Spec.map (CommRingCat.ofHom ψ) ≫ (pullback i f).isoSpec.inv
  have he : e ≫ p = Spec.map (CommRingCat.ofHom (algebraMap R (R ⧸ J))) := by
    have h1 : (pullback i f).isoSpec.hom ≫ Spec.map (CommRingCat.ofHom φ) = p := p.toSpecΓ_comp_toRingHom
    rw [← h1, Category.assoc, Iso.inv_hom_id_assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2
    exact RingHom.ext hψ
  refine ⟨J, e ≫ pullback.fst i f, fun r hr ↦ ?_, ?_⟩
  · -- `Spec (R / J) ⟶ Spec R` is surjective
    have hs : Surjective (Spec.map (CommRingCat.ofHom (algebraMap R (R ⧸ J)))) := by
      rw [← he]
      have : IsIso (CommRingCat.ofHom ψ) := (RingHom.quotientKerEquivOfSurjective hφ).symm.toCommRingCatIso.isIso_hom
      have : IsIso e := inferInstance
      infer_instance
    refine (mem_nilradical).1 ?_
    rw [nilradical, Ideal.radical_eq_sInf, Submodule.mem_sInf]
    rintro P ⟨-, hP⟩
    obtain ⟨q, hq⟩ := hs.surj ⟨P, hP⟩
    have h2 : (⟨P, hP⟩ : PrimeSpectrum R) = PrimeSpectrum.comap (Ideal.Quotient.mk J) q := hq.symm
    have h3 : r ∈ (PrimeSpectrum.comap (Ideal.Quotient.mk J) q).asIdeal := by
      change Ideal.Quotient.mk J r ∈ q.asIdeal
      rw [Ideal.Quotient.eq_zero_iff_mem.2 hr]
      exact zero_mem _
    rw [← h2] at h3
    exact h3
  · rw [Category.assoc, pullback.condition, ← Category.assoc, he]

end Thickening


section AnyBase

variable {S S₀ : Scheme.{u}} {G : Grp (Over S)} {X : Over S} (i : S₀ ⟶ S) [IsClosedImmersion i] [Surjective i]

/-- IX.3.8 over `Spec R ⟶ S`: if the action is trivial over the thickening `S₀` of `S`, it is trivial on the points of `X` over
`Spec R`. -/
lemma lift_act_eq_of_thickening (hG : IsMultiplicativeType G) [LocallyOfFiniteType X.hom] {act : G.X ⊗ X ⟶ X} (hact : IsAct act)
    (h : ∀ ⦃T : Over S⦄ (_ : T ⟶ Over.mk i) (g : T ⟶ G.X) (x : T ⟶ X), lift g x ≫ act = x)
    {R : Type u} [CommRing R] (f : Spec (.of R) ⟶ S) {Z : Over S} (c : Z ⟶ Over.mk f) (g : Z ⟶ G.X) (x : Z ⟶ X) :
    lift g x ≫ act = x := by
  obtain ⟨J, e, hJ, he⟩ := exists_closedOver_factor i f
  let P : Over S := Over.mk f
  let X' : Over (Spec (.of R)) := (Over.pullback P.hom).obj X
  have : LocallyOfFiniteType X'.hom := inferInstanceAs (LocallyOfFiniteType (pullback.snd X.hom f))
  have hact' : IsAct (actBase act P) := isAct_actBase hact P
  have hD := act_eq_snd_of_locallyNilpotent (hG.baseChange P.hom) hact' hJ fun Y t a b ↦ by
    let Z' : Over S := (Over.map P.hom).obj Y
    let c' : Z' ⟶ P := Over.homMk Y.hom rfl
    obtain ⟨y, hy⟩ := (bijective_lpt (X := X) c').2 b
    obtain ⟨g', hg'⟩ := (leftPoints G c').surjective a
    let m : Z' ⟶ Over.mk i := Over.homMk (t.left ≫ e) (by
      change (t.left ≫ e) ≫ i = Y.hom ≫ f
      rw [Category.assoc, he, ← Category.assoc]
      exact congrArg (· ≫ f) (Over.w t))
    have h5 := lift_actBase act c' g' y
    rw [h m, hg', hy] at h5
    exact h5
  have h6 := lift_actBase act c g x
  have h7 : lift (leftPoints G c g) (lpt c x) ≫ actBase act P = lpt c x := by
    rw [hD]
    exact lift_snd _ _
  exact (bijective_lpt (X := X) c).1 (h6.symm.trans h7)

/-- **IX.3.8**, as in SGA, over any base: let `G` be a group of multiplicative type over `S`, acting on an `S`-scheme `X` locally of finite
type, and let `S₀ ⟶ S` be a thickening (a surjective closed immersion: `S₀` is defined by a locally nilpotent ideal). If the action is
trivial over `S₀`, it is trivial. -/
theorem act_eq_snd_of_thickening (hG : IsMultiplicativeType G) [LocallyOfFiniteType X.hom] {act : G.X ⊗ X ⟶ X} (hact : IsAct act)
    (h : ∀ ⦃T : Over S⦄ (_ : T ⟶ Over.mk i) (g : T ⟶ G.X) (x : T ⟶ X), lift g x ≫ act = x) : act = snd G.X X := by
  ext1
  refine Scheme.hom_ext_of_forall _ _ fun w ↦ ?_
  let 𝒰 := S.affineOpenCover
  let j := 𝒰.idx ((G.X ⊗ X).hom w)
  let W : (G.X ⊗ X).left.Opens := (G.X ⊗ X).hom ⁻¹ᵁ (𝒰.f j).opensRange
  refine ⟨W, 𝒰.covers ((G.X ⊗ X).hom w), ?_⟩
  let Z : Over S := Over.mk (W.ι ≫ (G.X ⊗ X).hom)
  let k : Z ⟶ G.X ⊗ X := Over.homMk W.ι
  have hr : Set.range (W.ι ≫ (G.X ⊗ X).hom) ⊆ Set.range (𝒰.f j) := by
    rintro _ ⟨z, rfl⟩
    rw [Scheme.Hom.comp_apply]
    exact z.2
  let c : Z ⟶ Over.mk (𝒰.f j) := Over.homMk (IsOpenImmersion.lift (𝒰.f j) _ hr) (IsOpenImmersion.lift_fac _ _ _)
  have h1 := lift_act_eq_of_thickening i hG hact h (𝒰.f j) c (k ≫ fst _ _) (k ≫ snd _ _)
  rw [← comp_lift, lift_fst_snd, Category.comp_id] at h1
  exact congr(($h1).left)


/-- **IX.3.9**, as in SGA, over any base: let `u : G ⟶ H` be a homomorphism of group schemes over `S`, with `G` of multiplicative type and
`H` locally of finite type, and let `S₀ ⟶ S` be a thickening. If `u` is central over `S₀`, it is central. -/
theorem isCentralHom_of_thickening (hG : IsMultiplicativeType G) {H : Grp (Over S)} [LocallyOfFiniteType H.X.hom] (u : G ⟶ H)
    (h : ∀ ⦃T : Over S⦄ (_ : T ⟶ Over.mk i) (g : T ⟶ G.X) (x : T ⟶ H.X), Commute x (g ≫ u.hom.hom)) :
    IsCentralHom u := by
  let act : G.X ⊗ H.X ⟶ H.X := (fst G.X H.X ≫ u.hom.hom) * snd G.X H.X * (fst G.X H.X ≫ u.hom.hom)⁻¹
  have hpt {T : Over S} (g : T ⟶ G.X) (x : T ⟶ H.X) : lift g x ≫ act = (g ≫ u.hom.hom) * x * (g ≫ u.hom.hom)⁻¹ := by
    change lift g x ≫ ((fst G.X H.X ≫ u.hom.hom) * snd G.X H.X * (fst G.X H.X ≫ u.hom.hom)⁻¹) = _
    rw [MonObj.comp_mul, MonObj.comp_mul, GrpObj.comp_inv, lift_fst_assoc, lift_snd]
  have hact : IsAct act := by
    constructor
    · intro T x
      rw [hpt, MonObj.one_comp, _root_.one_mul, inv_one, _root_.mul_one]
    · intro T g g' x
      rw [hpt, hpt, hpt, MonObj.mul_comp, mul_inv_rev]
      simp only [_root_.mul_assoc]
  have h1 := act_eq_snd_of_thickening i hG hact fun T t g x ↦ by
    rw [hpt, ← (h t g x).eq, mul_inv_cancel_right]
  intro T g x
  have h2 := hpt g x
  rw [h1, lift_snd] at h2
  have h3 : x * (g ≫ u.hom.hom) = (g ≫ u.hom.hom) * x := by
    conv_lhs => rw [h2]
    rw [inv_mul_cancel_right]
  exact h3

end AnyBase

end SGA.SGA3.ExposeIX
