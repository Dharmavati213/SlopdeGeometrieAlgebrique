/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.GroupScheme.GroupCohomologyComparison
import SGA.Foundations.GroupScheme.HomLifting
import SGA.Foundations.GroupScheme.IntGModule
import SGA.Foundations.GroupScheme.LawLifting

/-!
# SGA 3, Exposé III, §1: extensions and cohomology

SGA starts from an exact sequence `1 → M → E → G` with `M` commutative and a section of `E → G`, and defines the action of `G` on `M` by
means of the section. We put the action into the data (`HomLiftingData`, `LawLiftingData`), and `M` is a `G`-`O`-module for any ring
functor `O`. The case of SGA is `O = ℤ`; then `GModuleData` writes the module out. `exists_homLiftingData` is the construction of the
action from a lift (1.2.1.1).

* 1.1.1, 1.1.2: `cohomology_eq_of_restriction`, `cohomology_restriction_of_scalars`.
* 1.2.2–1.2.4: `obstruction_eq_zero_iff`, `isHom_twist_iff`, `toCohomology_diff_eq_iff`, `exists_toCohomology_diff`,
  `conj_eq_conj_iff`. 1.2.2 is the case where `f` is the identity.
* 1.3.1–1.3.6: `fibreAutEquiv`, `isAdmissible_iff`, `fibreAut_transport_op`, `lawObstruction_eq_zero_iff`, …
-/

universe t w v u

open CategoryTheory Opposite CategoryTheory.GModule

namespace SGA.SGA3.ExposeIII

variable {C : Type u} [Category.{v} C] {O : Cᵒᵖ ⥤ RingCat.{w}}

section Comparison

variable {G : Cᵒᵖ ⥤ GrpCat.{w}}

/-- III.1.1.1: if the powers of `G` are representable, the cohomology of `G` depends only on the restriction of the module to the objects
which represent these powers. The statement says: a homomorphism `θ : L → M` of `G`-`O`-modules which is bijective on these objects
induces isomorphisms on cohomology. -/
noncomputable def cohomology_eq_of_restriction {M L : GModule.{t} O G} (θ : L ⟶ M)
    (h : ∀ n, ∃ (U : Cᵒᵖ) (x : (groupPower G n).obj U), IsUniversalPt (groupPower G n) x ∧
      Function.Bijective (θ.hom.app U).hom) (n : ℕ) :
    (cohomology.{t} O G (n + 1)).obj L ≃+ (cohomology.{t} O G (n + 1)).obj M :=
  GModuleComparison.cohomologyEquiv
    (Φ := { β := 𝟭 _
            α := fun _ ↦ MonoidHom.id _
            map_α := fun _ _ ↦ rfl
            θ := fun U ↦ (θ.hom.app U).hom.toAddMonoidHom
            map_θ := fun f l ↦ (PresheafOfModules.naturality_apply θ.hom f l).symm
            θ_smul := fun _ h l ↦ app_smul θ h l })
    (fun n ↦ by
      obtain ⟨U, x, hx, hθ⟩ := h n
      exact ⟨U, x, hx.isVersalPt, hx, hθ⟩) n

/-- III.1.1.2: cohomology and restriction of scalars. The functor `β` is `T' ↦ T ×_S T'`, the group `H'` is `H_T`, and `M` is the
restriction of scalars of `L`: its sections over `U` are those of `L` over `β(U)`. Here `C'` is the category of `T`-schemes, and only the
universal points of the powers of `H` matter. -/
noncomputable def cohomology_restriction_of_scalars {C' : Type*} [Category C'] {O' : C'ᵒᵖ ⥤ RingCat} {H : Cᵒᵖ ⥤ GrpCat.{w}}
    {H' : C'ᵒᵖ ⥤ GrpCat} {M : GModule.{t} O H} {L : GModule O' H'} (Φ : GModuleComparison M L)
    (h : ∀ n, ∃ (U : Cᵒᵖ) (x : (groupPower H n).obj U), IsUniversalPt (groupPower H n) x ∧
      IsUniversalPt (groupPower H' n) (U := Φ.β.obj U) (fun i ↦ Φ.α U (x i)) ∧ Function.Bijective (Φ.θ U)) (n : ℕ) :
    (cohomology O' H' (n + 1)).obj L ≃+ (cohomology.{t} O H (n + 1)).obj M :=
  GModuleComparison.cohomologyEquiv (fun n ↦ by
    obtain ⟨U, x, hx, hx', hθ⟩ := h n
    exact ⟨U, x, hx.isVersalPt, hx', hθ⟩) n

end Comparison

section Homomorphisms

/-- III.1.2.1.1: the action. Let `1 → M → E → Q` be an exact sequence of group functors with `M` commutative (here `M` is the kernel of
`v`), and `f : H ⟶ Q` a homomorphism with a lift `f' : H → E` to a map of functors. Then there is an action of `H` on `M` for which the
data form a lifting problem, i.e. `f'(h) m f'(h)⁻¹ = h • m`. -/
theorem exists_homLiftingData {H E Q : Cᵒᵖ ⥤ GrpCat.{w}} (v : E ⟶ Q) (f : H ⟶ Q)
    (hM : ∀ (U : Cᵒᵖ) (x y : E.obj U), (v.app U).hom x = 1 → (v.app U).hom y = 1 → x * y = y * x)
    (s : ∀ U : Cᵒᵖ, H.obj U → E.obj U) (hs : ∀ ⦃U V : Cᵒᵖ⦄ (φ : U ⟶ V) (h : H.obj U), (E.map φ).hom (s U h) = s V ((H.map φ).hom h))
    (hsv : ∀ (U : Cᵒᵖ) (h : H.obj U), (v.app U).hom (s U h) = (f.app U).hom h) :
    ∃ (M : GModule.{w} (intFunctor.{w} C) H) (L : HomLiftingData H E Q M) (t : L.MapLift), L.v = v ∧ L.f = f ∧ t.toFun = s := by
  have hconj (U : Cᵒᵖ) {e e' : E.obj U} (h : (v.app U).hom e = (v.app U).hom e') (m : E.obj U) (hm : (v.app U).hom m = 1) :
      e * m * e⁻¹ = e' * m * e'⁻¹ := by
    have h₁ : (v.app U).hom (e'⁻¹ * e) = 1 := by rw [map_mul, map_inv, h, inv_mul_cancel]
    have h₂ := hM U _ _ h₁ hm
    rw [show e = e' * (e'⁻¹ * e) from (mul_inv_cancel_left _ _).symm, mul_assoc e', h₂]
    simp only [mul_assoc, mul_inv_rev, inv_inv, mul_inv_cancel, mul_one]
  have hker {U V : Cᵒᵖ} (φ : U ⟶ V) {m : E.obj U} (hm : (v.app U).hom m = 1) : (v.app V).hom ((E.map φ).hom m) = 1 := by
    rw [HomLiftingData.map_map_hom, hm, map_one]
  have hconj' (U : Cᵒᵖ) (e : E.obj U) {m : E.obj U} (hm : (v.app U).hom m = 1) : (v.app U).hom (e * m * e⁻¹) = 1 := by
    rw [map_mul, map_mul, hm, mul_one, map_inv, mul_inv_cancel]
  let (U : Cᵒᵖ) : CommGroup ((v.app U).hom.ker) :=
    { (inferInstance : Group ((v.app U).hom.ker)) with
      mul_comm := fun x y ↦ Subtype.ext (hM U x.1 y.1 x.2 y.2) }
  let P : GModuleData.{w} H :=
    { obj := fun U ↦ Additive ((v.app U).hom.ker)
      res := fun {U V} φ ↦ MonoidHom.toAdditive
        { toFun := fun m ↦ ⟨(E.map φ).hom m.1, hker φ m.2⟩
          map_one' := Subtype.ext (map_one _)
          map_mul' := fun _ _ ↦ Subtype.ext (map_mul _ _ _) }
      res_id := fun U m ↦ congrArg Additive.ofMul (Subtype.ext congr(($(E.map_id U)).hom m.toMul.1))
      res_comp := fun φ ψ m ↦ congrArg Additive.ofMul (Subtype.ext congr(($(E.map_comp φ ψ)).hom m.toMul.1))
      act := fun U h ↦ MonoidHom.toAdditive
        { toFun := fun m ↦ ⟨s U h * m.1 * (s U h)⁻¹, hconj' U _ m.2⟩
          map_one' := Subtype.ext (by
            change s U h * 1 * (s U h)⁻¹ = 1
            rw [mul_one, mul_inv_cancel])
          map_mul' := fun x y ↦ Subtype.ext (by
            change s U h * (x.1 * y.1) * (s U h)⁻¹ = s U h * x.1 * (s U h)⁻¹ * (s U h * y.1 * (s U h)⁻¹)
            simp only [mul_assoc, inv_mul_cancel_left]) }
      act_one := fun U m ↦ congrArg Additive.ofMul (Subtype.ext (by
        refine (hconj U (e' := 1) ?_ m.toMul.1 m.toMul.2).trans (by rw [one_mul, inv_one, mul_one]; rfl)
        rw [hsv, map_one, map_one]))
      act_mul := fun U g h m ↦ congrArg Additive.ofMul (Subtype.ext (by
        refine (hconj U (e' := s U g * s U h) ?_ m.toMul.1 m.toMul.2).trans ?_
        · rw [hsv, map_mul, map_mul, hsv, hsv]
        · change s U g * s U h * m.toMul.1 * (s U g * s U h)⁻¹ = s U g * (s U h * m.toMul.1 * (s U h)⁻¹) * (s U g)⁻¹
          simp only [mul_assoc, mul_inv_rev]))
      res_act := fun {U V} φ g m ↦ congrArg Additive.ofMul (Subtype.ext (by
        change (E.map φ).hom (s U g * m.toMul.1 * (s U g)⁻¹) = s V ((H.map φ).hom g) * (E.map φ).hom m.toMul.1 * _
        rw [map_mul, map_mul, map_inv, hs])) }
  let val {U : Cᵒᵖ} (m : P.toGModule.module.obj U) : (v.app U).hom.ker := Additive.toMul (show Additive ((v.app U).hom.ker) from m)
  refine ⟨P.toGModule,
    { v := v
      f := f
      j := fun U m ↦ (val m).1
      map_j := fun _ _ ↦ rfl
      j_add := fun _ _ _ ↦ rfl
      j_injective := fun U m m' h ↦ congrArg Additive.ofMul (Subtype.ext h)
      v_eq_one_iff := fun U e ↦ ⟨fun h ↦ ⟨Additive.ofMul ⟨e, h⟩, rfl⟩, by
        rintro ⟨m, rfl⟩
        exact (val m).2⟩
      conj := fun U h e he m ↦ hconj U (he.trans (hsv U h).symm) _ (val m).2 },
    { toFun := s, map_toFun := fun φ h ↦ hs φ h, v_toFun := hsv }, rfl, rfl, rfl⟩

/-- III.1.2.2 (i) and 1.2.4 (i): the class `c(f) ∈ H²(H, M)`, defined by a lift of `f` to a map of functors. -/
alias obstruction := HomLiftingData.obstruction

/-- III.1.2.4 (i): the class `c(f)` does not depend on the lift. -/
alias obstruction_eq := HomLiftingData.obstruction_eq

/-- III.1.2.4 (i): the class `c(f)` is zero if and only if `f` lifts to a homomorphism. -/
alias obstruction_eq_zero_iff := HomLiftingData.obstruction_eq_zero_iff

/-- III.1.2.2 (ii), 1.2.4 (ii): the homomorphisms which lift `f` are a principal homogeneous set under `Z¹(H, M)`: if `s` is one, then
`c · s` is one if and only if `c` is a cocycle (and every lift is `c · s` for a unique `c`, see `lift_unique`). -/
alias isHom_twist_iff := HomLiftingData.isHom_twist_iff

/-- III.1.2.4 (ii): every lift of `f` to a map of functors is `c · s` for a unique cochain `c`, for a given lift `s`. -/
alias lift_unique := HomLiftingData.twist_eq_iff

/-- III.1.2.4 (ii): two homomorphisms which lift `f` have the same difference with a third one in `H¹(H, M)` if and only if they are
conjugate by a section of `M`. With `exists_toCohomology_diff`: the homomorphisms which lift `f`, modulo conjugation by `Γ(M)`, are a
principal homogeneous set under `H¹(H, M)`. -/
alias toCohomology_diff_eq_iff := HomLiftingData.toCohomology_diff_eq_iff

/-- III.1.2.4 (ii): every class in `H¹(H, M)` is the difference of two homomorphisms which lift `f`, one of them given. -/
alias exists_toCohomology_diff := HomLiftingData.exists_toCohomology_diff

/-- III.1.2.2 (iii), 1.2.4 (iii): the conjugates of a lift by `Γ(M)` are in bijection with `Γ(M) / H⁰(H, M)`: two sections of `M` give the
same conjugate if and only if their difference is invariant under `H`. -/
alias conj_eq_conj_iff := HomLiftingData.conj_eq_conj_iff

end Homomorphisms

section Laws

/-- III.1.3.1: the maps `h : Y → M` are the automorphisms `x ↦ h(p(x)) · x` of `X` over `Y` which commute with `M`. SGA's "automorphism" is
here a map of functors; it is an automorphism by `fibreAut_neg_fibreAut`. -/
noncomputable alias fibreAutEquiv := LawLiftingData.autEquiv

/-- III.1.3.1: the maps `x ↦ h(p(x)) · x` are automorphisms. -/
alias fibreAut_neg_fibreAut := LawLiftingData.fibreAut_neg_fibreAut

/-- III.1.3.3: a group law is admissible if and only if `p` is a homomorphism, `i(m) = m · e` is an isomorphism of `M` with the kernel of
`p`, `m · x = i(m) x`, and `x i(m) x⁻¹ = i(p(x) m)`. -/
alias isAdmissible_iff := LawLiftingData.GroupLaw.isAdmissible_iff

/-- III.1.3.4: the law deduced from `P` by the automorphism `u_h` is `∂¹h · P`, and `u_h` is a homomorphism from it to `P`. -/
alias fibreAut_transport_op := LawLiftingData.AdmissibleLaw.fibreAut_transport_op

/-- III.1.3.6 (i): the class in `H³(Y, M)` defined by an admissible law. -/
alias lawObstruction := LawLiftingData.AdmissibleLaw.obstruction

/-- III.1.3.6 (i): the class does not depend on the admissible law. -/
alias lawObstruction_eq := LawLiftingData.AdmissibleLaw.obstruction_eq

/-- III.1.3.6 (i): the class is zero if and only if there is an associative admissible law. -/
alias lawObstruction_eq_zero_iff := LawLiftingData.AdmissibleLaw.obstruction_eq_zero_iff

/-- III.1.3.6 (ii): the associative admissible laws are a principal homogeneous set under `Z²(Y, M)`. -/
alias isAssoc_twist_iff := LawLiftingData.AdmissibleLaw.isAssoc_twist_iff

/-- III.1.3.6 (ii): every admissible law is `c · P` for a unique cochain `c`, for a given law `P`. -/
alias law_unique := LawLiftingData.AdmissibleLaw.twist_eq_iff

/-- III.1.3.6 (ii): two associative admissible laws have the same difference with a third one in `H²(Y, M)` if and only if they are
equivalent. -/
alias law_toCohomology_diff_eq_iff := LawLiftingData.AdmissibleLaw.toCohomology_diff_eq_iff

/-- III.1.3.6 (ii): every class in `H²(Y, M)` is the difference of two associative admissible laws, one of them given. -/
alias law_exists_toCohomology_diff := LawLiftingData.AdmissibleLaw.exists_toCohomology_diff

end Laws

end SGA.SGA3.ExposeIII
