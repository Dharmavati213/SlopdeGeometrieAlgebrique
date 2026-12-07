/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import SGA.SGA1.ExposeXIII.RigidTorsor
import SGA.SGA4.ExposeXVI.FieldExtensionGroups

/-!
# The scheme `Spec (Ω ⊗ K)` is `1`-aspherical

Let `k` be an algebraically closed field, and `Ω`, `K` separably closed fields over `k`. Then `Spec Ω ×_k Spec K` is `1`-aspherical for the primes which are invertible in
`k` (`isOneAsphericalProducts_of_isAlgClosed`).

The case where `K` has transcendence degree at most one is in `FieldProductAspherical`. If `k ⊂ E ⊂ K`, the result for `E/k` and `K/E` gives the result for `K/k`: a torsor
on `Spec Ω ×_k Spec K` comes from `Spec Ω ×_k Spec E`. Adding one element at a time, we get every algebraically closed field of finite transcendence degree. Every `K` is a
union of such fields.
-/

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry
open AlgebraicGeometry.Scheme (SectionMap ConstantGroup locConstGroup isSheaf_locConstGroup locConstConstantGroup)
open SGA.SGA1
open SGA.SGA1.ExposeXIII hiding FundamentalGroup

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA4.ExposeXVI

/-- The primes which are invertible on the spectrum of a field. -/
lemma primesInvertibleOn_spec_field (k : Type u) [Field k] : primesInvertibleOn (Spec (.of k)) = {ℓ | ℓ.Prime ∧ ringChar k ≠ ℓ} := by
  have key (s : Spec (.of k)) : ringChar ((Spec (.of k)).residueField s) = ringChar k := by
    let φ : k →+* (Spec (.of k)).residueField s := (Scheme.Spec.residueFieldIso (.of k) s).inv.hom.comp (algebraMap k s.asIdeal.ResidueField)
    let _ : Algebra k ((Spec (.of k)).residueField s) := φ.toAlgebra
    exact (Algebra.ringChar_eq k ((Spec (.of k)).residueField s)).symm
  ext ℓ
  refine ⟨fun h ↦ ⟨h.1, ?_⟩, fun h ↦ ⟨h.1, fun s ↦ by rw [key]; exact h.2⟩⟩
  obtain ⟨s⟩ : Nonempty (Spec (.of k)) := inferInstance
  rw [← key s]
  exact h.2 s

/-- The same primes are invertible in `k` and in an extension of `k`. -/
lemma primesInvertibleOn_spec_extension (k E : Type u) [Field k] [Field E] [Algebra k E] : primesInvertibleOn (Spec (.of E)) = primesInvertibleOn (Spec (.of k)) := by
  rw [primesInvertibleOn_spec_field, primesInvertibleOn_spec_field, Algebra.ringChar_eq k E]

/-- A constant sheaf with values in an ind-`L`-group is a sheaf of ind-`L`-groups. -/
theorem isIndLGroupSheaf_of_constantGroup {X : Scheme.{u}} {L : Set ℕ} {G : X.Etaleᵒᵖ ⥤ GrpCat.{u}} (hG : Presieve.IsSheaf X.smallEtaleTopology (G ⋙ forget GrpCat))
    {C : Type u} [Group C] (γ : ConstantGroup G C) (hC : IsIndLGroup L C) : IsIndLGroupSheaf L G := by
  refine isIndLGroupSheaf_of_local hG fun U s hs u ↦ ?_
  have key : ∃ (N : X.Etale) (a : N ⟶ U), u ∈ Set.range a.left ∧ ∀ g ∈ s, ∃ c : C, G.map a.op g = γ.γ N c := by
    induction s, hs using Set.Finite.induction_on with
    | empty => exact ⟨U, 𝟙 U, ⟨u, rfl⟩, fun g hg ↦ absurd hg (Set.notMem_empty g)⟩
    | @insert g s _ _ ih =>
      obtain ⟨N, a, ⟨n, hn⟩, h⟩ := ih
      obtain ⟨N', a', c, ⟨n', hn'⟩, hc⟩ := γ.exists_local N (G.map a.op g) n
      have hstep : ∀ g', G.map (a' ≫ a).op g' = G.map a'.op (G.map a.op g') := fun g' ↦ by rw [op_comp, Functor.map_comp_apply]
      refine ⟨N', a' ≫ a, ⟨n', ?_⟩, ?_⟩
      · exact (Scheme.Hom.comp_apply a'.left a.left n').trans ((congrArg _ hn').trans hn)
      · rintro g' (rfl | hg')
        · exact ⟨c, (hstep _).trans hc⟩
        · obtain ⟨c', hc'⟩ := h g' hg'
          exact ⟨c', (hstep _).trans ((congrArg (G.map a'.op) hc').trans (γ.map_γ a' c'))⟩
  obtain ⟨N, a, ha, h⟩ := key
  refine ⟨N, a, ha, ?_⟩
  choose! c hc using h
  have himg : G.map a.op '' s = γ.γ N '' (c '' s) := by
    rw [← Set.image_comp]
    exact Set.image_congr fun g hg ↦ hc g hg
  rw [himg, ← MonoidHom.map_closure]
  exact (hC _ (hs.image c)).of_surjective ((γ.γ N).subgroupMap _) ((γ.γ N).subgroupMap_surjective _)

/-- The schemes `Spec Ω ×_k Spec K`, for separably closed extensions `Ω` of `k`, are `1`-aspherical for the primes which are invertible in `k`. -/
def IsOneAsphericalProducts (k K : Type u) [Field k] [Field K] [Algebra k K] : Prop :=
  ∀ (Ω : Type u) [Field Ω] [IsSepClosed Ω] [Algebra k Ω],
    IsOneAspherical (primesInvertibleOn (Spec (.of k))) (pullback (Spec.map (CommRingCat.ofHom (algebraMap k Ω))) (Spec.map (CommRingCat.ofHom (algebraMap k K))))

/-- The result for `E/k` and for `K/E` gives the result for `K/k`. -/
theorem IsOneAsphericalProducts.trans {k E K : Type u} [Field k] [IsAlgClosed k] [Field E] [IsAlgClosed E] [Field K] [Algebra k E] [Algebra k K] [Algebra E K]
    [IsScalarTower k E K] (h₁ : IsOneAsphericalProducts k E) (h₂ : IsOneAsphericalProducts E K) : IsOneAsphericalProducts k K := by
  intro Ω _ _ _
  let L := primesInvertibleOn (Spec (.of k))
  let sΩ : Spec (.of Ω) ⟶ Spec (.of k) := Spec.map (CommRingCat.ofHom (algebraMap k Ω))
  let rE : Spec (.of E) ⟶ Spec (.of k) := Spec.map (CommRingCat.ofHom (algebraMap k E))
  let rK : Spec (.of K) ⟶ Spec (.of k) := Spec.map (CommRingCat.ofHom (algebraMap k K))
  let t : Spec (.of K) ⟶ Spec (.of E) := Spec.map (CommRingCat.ofHom (algebraMap E K))
  have ht : t ≫ rE = rK := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq]
  have hsq := Scheme.isPullback_pullbackMap sΩ rK rE t ht
  let h : pullback sΩ rK ⟶ pullback sΩ rE := pullback.map sΩ rK sΩ rE (𝟙 _) t (𝟙 _) (by rw [Category.comp_id, Category.id_comp]) (by rw [Category.comp_id, ht])
  have hconn : ConnectedSpace ↥(pullback sΩ rK : Scheme.{u}) := connectedSpace_fieldProduct rK
  refine isOneAspherical_of_forall_torsor fun C _ hC P ↦ ?_
  have hP : ∀ (Ω' : Type u) [Field Ω'] [IsSepClosed Ω'] [Algebra E Ω'],
      IsOneAspherical L (pullback (Spec.map (CommRingCat.ofHom (algebraMap E Ω'))) (Spec.map (CommRingCat.ofHom (algebraMap E K)))) := fun Ω' _ _ _ ↦ by
    have := h₂ Ω'
    rwa [primesInvertibleOn_spec_extension k E] at this
  have hconn₁ : ConnectedSpace ↥(pullback sΩ rE : Scheme.{u}) := connectedSpace_fieldProduct rE
  have hcomp : CompactSpace ↥(pullback sΩ rE : Scheme.{u}) := inferInstance
  have hqs : QuasiSeparatedSpace ↥(pullback sΩ rE : Scheme.{u}) := inferInstance
  obtain ⟨P₁, Θ, -⟩ := exists_torsor_of_isOneAspherical_fieldProduct hsq (isSheaf_locConstGroup (pullback sΩ rE) C) (isSheaf_locConstGroup (pullback sΩ rK) C)
    (isInverseImage_lcMap (C := C) h) (isGroupMap_lcMap (C := C) h)
    (isIndLGroupSheaf_of_constantGroup (isSheaf_locConstGroup _ C) (locConstConstantGroup _ C) hC.isIndLGroup) hP P
  obtain ⟨x⟩ := nonempty_section_of_isOneAspherical (isSheaf_locConstGroup _ C) (locConstConstantGroup (pullback sΩ rE) C) hC (h₁ Ω) P₁
  exact ⟨Θ.app (W := Scheme.Etale.top _) (V := Scheme.Etale.top _) h ((Category.comp_id h).trans (Category.id_comp h).symm) x⟩

/-- If every finite subset of `K` lies in an extension `E` of `k` for which the result is known, then the result is true for `K`. -/
theorem isOneAsphericalProducts_of_forall_finset {k K : Type u} [Field k] [IsSepClosed k] [Field K] [Algebra k K]
    (H : ∀ s : Finset K, ∃ (E : Type u) (_ : Field E) (_ : Algebra k E) (φ : E →ₐ[k] K), (s : Set K) ⊆ Set.range φ ∧ IsOneAsphericalProducts k E) :
    IsOneAsphericalProducts k K := by
  intro Ω _ _ _
  let L := primesInvertibleOn (Spec (.of k))
  let sΩ : Spec (.of Ω) ⟶ Spec (.of k) := Spec.map (CommRingCat.ofHom (algebraMap k Ω))
  let ρ : CommRingCat.of k ⟶ CommRingCat.of K := CommRingCat.ofHom (algebraMap k K)
  let c := Scheme.pullbackSpecCone (ExposeX.fgSubalgebraAlgebraMap k K) sΩ (c := ExposeX.fgSubalgebraCocone k K) ρ (fun _ ↦ rfl)
  have hc : IsLimit c := Scheme.isLimitPullbackSpecCone _ _ _ _ (ExposeX.isColimitFgSubalgebraCocone k K)
  have hconn : ConnectedSpace c.pt := connectedSpace_fieldProduct (Spec.map ρ)
  have hconnE : ∀ i, ConnectedSpace ((Scheme.pullbackSpecDiagram (ExposeX.fgSubalgebraAlgebraMap k K) sΩ).obj i) := fun i ↦ by
    have : ConnectedSpace (Spec (.of i.unop.1)) := inferInstanceAs (ConnectedSpace (PrimeSpectrum i.unop.1))
    exact connectedSpace_fieldProduct (Spec.map (CommRingCat.ofHom (algebraMap k i.unop.1)))
  refine ⟨hconn, fun Ω' _ _ z ↦ ?_⟩
  have key : ∀ σ : SGA1.ExposeXIII.FundamentalGroup (X := c.pt) z, σ ∈ proLKernel L (SGA1.ExposeXIII.FundamentalGroup (X := c.pt) z) := fun σ ↦ by
    refine mem_proLKernel_of_isLimit hc z σ fun i ↦ ?_
    let A : Subalgebra k K := i.unop.1
    obtain ⟨s, hs⟩ := i.unop.2
    obtain ⟨E, _, _, φ, hsE, hE⟩ := H s
    have hle : A ≤ φ.range := by
      have h₁ : A = Algebra.adjoin k (s : Set K) := hs.symm
      rw [h₁, Algebra.adjoin_le_iff]
      exact fun x hx ↦ hsE hx
    obtain ⟨ψ, hψ⟩ : ∃ ψ : A →ₐ[k] E, φ.toRingHom.comp ψ.toRingHom = A.val.toRingHom :=
      ⟨((AlgEquiv.ofInjectiveField φ).symm : φ.range →ₐ[k] E).comp (Subalgebra.inclusion hle),
        RingHom.ext fun a ↦ congrArg Subtype.val ((AlgEquiv.ofInjectiveField φ).apply_symm_apply (Subalgebra.inclusion hle a))⟩
    let rE : Spec (.of E) ⟶ Spec (.of k) := Spec.map (CommRingCat.ofHom (algebraMap k E))
    let rA : Spec (.of A) ⟶ Spec (.of k) := Spec.map (CommRingCat.ofHom (algebraMap k A))
    let tφ : Spec (.of K) ⟶ Spec (.of E) := Spec.map (CommRingCat.ofHom φ.toRingHom)
    let tψ : Spec (.of E) ⟶ Spec (.of A) := Spec.map (CommRingCat.ofHom ψ.toRingHom)
    have hφ' : tφ ≫ rE = Spec.map ρ := by
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
      exact congrArg (fun r : k →+* K ↦ Spec.map (CommRingCat.ofHom r)) φ.comp_algebraMap
    have hψ' : tψ ≫ rA = rE := by
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
      exact congrArg (fun r : k →+* E ↦ Spec.map (CommRingCat.ofHom r)) ψ.comp_algebraMap
    have hcomp : tφ ≫ tψ = Spec.map (CommRingCat.ofHom A.val.toRingHom) := by
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, hψ]
    let u : pullback sΩ (Spec.map ρ) ⟶ pullback sΩ rE := pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ tφ) (by
      rw [Category.assoc, hφ']
      exact pullback.condition)
    let v : pullback sΩ rE ⟶ pullback sΩ rA := pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ tψ) (by
      rw [Category.assoc, hψ']
      exact pullback.condition)
    have huv : u ≫ v = c.π.app i := by
      refine pullback.hom_ext (f := sΩ) (g := rA) ?_ ?_
      · have h₁ : c.π.app i ≫ pullback.fst sΩ rA = pullback.fst sΩ (Spec.map ρ) := (pullback.lift_fst _ _ _).trans (Category.comp_id _)
        rw [h₁, Category.assoc, pullback.lift_fst, pullback.lift_fst]
      · have h₁ : c.π.app i ≫ pullback.snd sΩ rA = pullback.snd sΩ (Spec.map ρ) ≫ Spec.map (CommRingCat.ofHom A.val.toRingHom) := pullback.lift_snd _ _ _
        rw [h₁, Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc, Category.assoc, hcomp]
    refine ⟨_, u, v, huv, ?_⟩
    have hsub := (hE Ω).2 Ω' (z ≫ u)
    exact (QuotientGroup.eq_one_iff _).1 (Subsingleton.elim _ _)
  refine ⟨fun a b ↦ ?_⟩
  induction a using QuotientGroup.induction_on
  induction b using QuotientGroup.induction_on
  exact QuotientGroup.eq.2 (key _)

/-- If `A` is generated over `E` by one element, as a field, its transcendence degree is at most one. -/
lemma trdeg_adjoin_singleton_le_one {E K : Type u} [Field E] [Field K] [Algebra E K] (a : K) : Algebra.trdeg E (IntermediateField.adjoin E {a}) ≤ 1 := by
  open scoped IntermediateField.algebraAdjoinAdjoin in
  have h₁ : Algebra.trdeg E (Algebra.adjoin E {a}) + Algebra.trdeg (Algebra.adjoin E {a}) (IntermediateField.adjoin E {a}) =
      Algebra.trdeg E (IntermediateField.adjoin E {a}) := trdeg_add_eq E (Algebra.adjoin E {a})
  have h₂ : Algebra.trdeg (Algebra.adjoin E {a}) (IntermediateField.adjoin E {a}) = 0 := trdeg_eq_zero
  rw [h₂, add_zero] at h₁
  rw [← h₁, ← Polynomial.trdeg_of_isDomain (R := E)]
  let θ : Polynomial E →ₐ[E] Algebra.adjoin E {a} := (Polynomial.aeval a).codRestrict (Algebra.adjoin E {a}) fun p ↦ by
    rw [Algebra.adjoin_singleton_eq_range_aeval]
    exact ⟨p, rfl⟩
  refine trdeg_le_of_surjective θ fun x ↦ ?_
  have hx : x.1 ∈ (Polynomial.aeval a : Polynomial E →ₐ[E] K).range := Algebra.adjoin_singleton_eq_range_aeval E a ▸ x.2
  obtain ⟨p, hp⟩ := hx
  exact ⟨p, Subtype.ext hp⟩

/-- Every finite subset of an algebraically closed extension `K` of `k` lies in an algebraically closed extension of `k` for which the result is known. -/
theorem exists_isOneAsphericalProducts {k K : Type u} [Field k] [IsAlgClosed k] [Field K] [IsAlgClosed K] [Algebra k K] (s : Finset K) :
    ∃ (E : Type u) (_ : Field E) (_ : IsAlgClosed E) (_ : Algebra k E) (φ : E →ₐ[k] K), (s : Set K) ⊆ Set.range φ ∧ IsOneAsphericalProducts k E := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨k, inferInstance, inferInstance, inferInstance, Algebra.ofId k K, by simp, fun Ω _ _ _ ↦ ?_⟩
    exact isOneAspherical_fieldProduct_of_trdeg_le_one k k Ω (by rw [trdeg_eq_zero]; exact zero_le_one)
  | insert a s _ ih =>
    obtain ⟨E, _, _, _, φ, hs, hE⟩ := ih
    let _ : Algebra E K := φ.toRingHom.toAlgebra
    have : IsScalarTower k E K := .of_algebraMap_eq fun x ↦ (φ.commutes x).symm
    let A := IntermediateField.adjoin E {a}
    let E' := algebraicClosure A K
    have hcl : IsAlgClosed E' := (algebraicClosure.isAlgClosure A K).isAlgClosed
    let _ : Algebra E E' := ((algebraMap A E').comp (algebraMap E A)).toAlgebra
    have : IsScalarTower E A E' := .of_algebraMap_eq fun x ↦ rfl
    let _ : Algebra k E' := ((algebraMap E E').comp (algebraMap k E)).toAlgebra
    have : IsScalarTower k E E' := .of_algebraMap_eq fun x ↦ rfl
    have htr : Algebra.trdeg E E' ≤ 1 := by
      have h₁ : Algebra.trdeg A E' = 0 := trdeg_eq_zero
      rw [← trdeg_add_eq E A, h₁, add_zero]
      exact trdeg_adjoin_singleton_le_one a
    have hE' : IsOneAsphericalProducts E E' := fun Ω _ _ _ ↦ isOneAspherical_fieldProduct_of_trdeg_le_one E E' Ω htr
    let φ' : E' →ₐ[k] K := { (algebraMap E' K) with
      commutes' := fun x ↦ φ.commutes x }
    refine ⟨E', inferInstance, hcl, inferInstance, φ', ?_, hE.trans hE'⟩
    rw [Finset.coe_insert, Set.insert_subset_iff]
    refine ⟨⟨algebraMap A E' ⟨a, IntermediateField.mem_adjoin_simple_self E a⟩, rfl⟩, fun x hx ↦ ?_⟩
    obtain ⟨y, hy⟩ := hs hx
    exact ⟨algebraMap E E' y, hy⟩

/-- Let `k` be an algebraically closed field and `K` an algebraically closed extension of `k`. The schemes `Spec Ω ×_k Spec K`, for separably closed extensions `Ω` of `k`,
are `1`-aspherical for the primes which are invertible in `k`. -/
theorem isOneAsphericalProducts_of_isAlgClosed (k K : Type u) [Field k] [IsAlgClosed k] [Field K] [IsAlgClosed K] [Algebra k K] : IsOneAsphericalProducts k K :=
  isOneAsphericalProducts_of_forall_finset fun s ↦ by
    obtain ⟨E, _, _, _, φ, hs, hE⟩ := exists_isOneAsphericalProducts (k := k) s
    exact ⟨E, inferInstance, inferInstance, φ, hs, hE⟩

end SGA.SGA4.ExposeXVI
