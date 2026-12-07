/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.RingTheory.Unramified.Field
import SGA.Foundations.Etale.Points
import SGA.SGA4.ExposeVIII.ConservativePoints
import SGA.SGA4.ExposeVIII.GaloisCohomology
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.StalkEquivalence.SheafStalk

/-!
# SGA 4, Exposé VIII, 2.1 and 3.11–3.13

* 2.1: étale sheaves of sets on the spectrum of a field, on mathlib's site, are the same as continuous
  sets with an action of the Galois group (`sheafEquivContinuousGSet`, Stacks 03QT).
* 3.11: the inverse images `F ↦ F_x = i_x^* F` to the points of `X` form a conservative system
  (`jointlyReflectIsomorphisms_fibres`).
* 3.12: the Galois group acts on the stalk at a geometric point (`stalkGaloisAction`), and this action is
  continuous (`exists_fixing_stalk`).
* 3.13 b): if `X` is locally of finite type over `S`, the stalks at the points that are closed in their
  fibre over `S` form a conservative family (`isConservative_closedInFibres`).
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite

namespace SGA.SGA4.ExposeVIII

section Field

variable (B : BigEtaleSite.{u}) (K : Type u) [Field K] (hK : B.Contains (Spec (.of K)))
  (sbar : GeometricPoint (Spec (.of K)))

/-- VIII.2.1, on mathlib's site: for a field `K` with a geometric point `sbar`, sheaves of sets on the
étale site of `Spec K` are equivalent to sets with a continuous action of the Galois group
`Gal(K^sep/K)` (Stacks 03QT). The functor is the stalk at `sbar` with its Galois action. The sheaves
have values in the next universe. -/
noncomputable def sheafEquivContinuousGSet :
    Sheaf (Spec (.of K)).smallEtaleTopology (Type (u + 1)) ≌
      ContinuousGSet.{u, u + 1} (GeometricPoint.absoluteGaloisGroup sbar) :=
  (SmallEtale.sheafEquiv B (Spec (.of K)) hK (Type (u + 1))).symm.trans
    (etaleSheafStalkEquivalence.{u, u + 1} B K hK sbar).1

end Field

section Fibres

/-- VIII.3.11: the functors `F ↦ F_x`, where `F_x` is the inverse image of `F` on the spectrum of the
residue field of `x`, form a conservative system. They keep finite limits and all colimits, because
`Scheme.etalePullback` does. -/
theorem jointlyReflectIsomorphisms_fibres (X : Scheme.{u}) :
    JointlyReflectIsomorphisms fun x : X => Scheme.etalePullback (X.fromSpecResidueField x) := by
  refine ⟨fun {A B} φ hφ => ?_⟩
  rw [(Scheme.isConservativeFamilyOfPoints_pointSmallEtale X).jointlyReflectIsomorphisms_type.isIso_iff]
  rintro ⟨Φ, hΦ⟩
  obtain ⟨x, rfl⟩ := (ObjectProperty.ofObj_iff _ _).1 hΦ
  have e : (Scheme.SpecToEquivOfField (SeparableClosure (X.residueField x)) X).2
      ⟨x, CommRingCat.ofHom (algebraMap (X.residueField x) _)⟩ =
      Spec.map (CommRingCat.ofHom (algebraMap (X.residueField x)
        (SeparableClosure (X.residueField x)))) ≫ X.fromSpecResidueField x := rfl
  change IsIso ((Scheme.pointSmallEtale _).sheafFiber.map φ)
  rw [e]
  have i := Scheme.sheafFiberEtalePullbackIso (X.fromSpecResidueField x)
    (Spec.map (CommRingCat.ofHom (algebraMap (X.residueField x)
      (SeparableClosure (X.residueField x)))))
  refine (NatIso.isIso_map_iff i φ).2 ?_
  have := hφ x
  exact inferInstanceAs (IsIso ((Scheme.pointSmallEtale _).sheafFiber.map
    ((Scheme.etalePullback (X.fromSpecResidueField x)).map φ)))

end Fibres

section Action

variable {X : Scheme.{u}} {k Ω : Type u} [Field k] [Field Ω] [IsSepClosed Ω] [Algebra k Ω]
  (t : Spec (.of k) ⟶ X)

/-- The geometric point with values in `Ω` over a point `t` with values in a field `k`. -/
noncomputable abbrev geometricPointOver (Ω : Type u) [Field Ω] [Algebra k Ω] : Spec (.of Ω) ⟶ X :=
  Spec.map (CommRingCat.ofHom (algebraMap k Ω)) ≫ t

/-- The map of the geometric point to itself given by an automorphism of `Ω` over `k`. -/
noncomputable def galoisEndo (σ : Ω ≃ₐ[k] Ω) :
    Over.mk (geometricPointOver t Ω) ⟶ Over.mk (geometricPointOver t Ω) :=
  Over.homMk (Spec.map (CommRingCat.ofHom (σ : Ω →+* Ω))) (by
    change Spec.map _ ≫ Spec.map _ ≫ t = Spec.map _ ≫ t
    rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 3
    ext a
    exact σ.commutes a)

omit [IsSepClosed Ω] in
theorem galoisEndo_one :galoisEndo t (1 : Ω ≃ₐ[k] Ω) = 𝟙 _ := by
  refine Over.OverMorphism.ext ?_
  exact Spec.map_id _

omit [IsSepClosed Ω] in
theorem galoisEndo_mul (σ τ : Ω ≃ₐ[k] Ω) :
    galoisEndo t (σ * τ) = galoisEndo t σ ≫ galoisEndo t τ := by
  refine Over.OverMorphism.ext ?_
  exact Spec.map_comp (CommRingCat.ofHom (τ : Ω →+* Ω)) (CommRingCat.ofHom (σ : Ω →+* Ω))

/-- The map of points of the étale site given by an automorphism of `Ω` over `k`. -/
noncomputable def galoisPointHom (σ : Ω ≃ₐ[k] Ω) :
    Scheme.pointSmallEtale (geometricPointOver t Ω) ⟶ Scheme.pointSmallEtale (geometricPointOver t Ω) :=
  ⟨Functor.whiskerLeft (Scheme.Etale.forget X) (coyoneda.map (galoisEndo t σ).op)⟩

/-- VIII.3.12: the Galois group acts on the left on the stalk `F_x̄`, in a way that is natural in the
sheaf `F`. An automorphism `σ` sends the germ of a section `s` at a lift `a` of the geometric point to
an étale neighbourhood to the germ of `s` at the lift `σ ≫ a`. (For `t : Spec κ(x) → X` and `Ω` a
separable closure of `κ(x)`, this is SGA's action of `π_x`.) -/
noncomputable def stalkGaloisAction : (Ω ≃ₐ[k] Ω) →*
    End ((Scheme.pointSmallEtale (geometricPointOver t Ω)).sheafFiber (A := Type u)) where
  toFun σ := (galoisPointHom t σ).sheafFiber
  map_one' := by
    have h : galoisPointHom t (1 : Ω ≃ₐ[k] Ω) = 𝟙 _ := by
      refine GrothendieckTopology.Point.hom_ext (NatTrans.ext (funext fun W => ?_))
      ext a
      exact (congrArg (· ≫ a) (galoisEndo_one t)).trans (Category.id_comp a)
    rw [h, GrothendieckTopology.Point.Hom.sheafFiber_id]
    rfl
  map_mul' σ τ := by
    have h : galoisPointHom t (σ * τ) = galoisPointHom t σ ≫ galoisPointHom t τ := by
      refine GrothendieckTopology.Point.hom_ext (NatTrans.ext (funext fun W => ?_))
      ext a
      exact (congrArg (· ≫ a) (galoisEndo_mul t σ τ)).trans (Category.assoc _ _ a)
    rw [h, GrothendieckTopology.Point.Hom.sheafFiber_comp]
    rfl

omit [IsSepClosed Ω] in
/-- A lift of the geometric point to an étale scheme is fixed by the automorphisms of `Ω` over some
finite extension of `k`. -/
theorem exists_finite_fixing_lift (U : X.Etale)
    (a : Over.mk (geometricPointOver t Ω) ⟶ (Scheme.Etale.forget X).obj U) :
    ∃ E : IntermediateField k Ω, FiniteDimensional k E ∧
      ∀ σ : Ω ≃ₐ[k] Ω, (∀ e ∈ E, σ e = e) → galoisEndo t σ ≫ a = a := by
  let W := pullback U.hom t
  have hW : Etale (pullback.snd U.hom t) := by
    have : Etale U.hom := U.prop
    infer_instance
  let ω : Spec (.of Ω) ⟶ Spec (.of k) := Spec.map (CommRingCat.ofHom (algebraMap k Ω))
  let b : Spec (.of Ω) ⟶ W := pullback.lift a.left ω (Over.w a)
  obtain ⟨R, j, hj, hbj, -⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (x := b default) (U := ⊤) (by trivial)
  let b' : Spec (.of Ω) ⟶ Spec R := IsOpenImmersion.lift j b (by
    rintro _ ⟨y, rfl⟩
    obtain rfl : y = default := Subsingleton.elim _ _
    exact hbj)
  have hb' : b' ≫ j = b := IsOpenImmersion.lift_fac _ _ _
  -- the affine étale algebra
  let q : Spec R ⟶ Spec (.of k) := j ≫ pullback.snd U.hom t
  have hq : Etale q := inferInstance
  let φ : CommRingCat.of k ⟶ R := Spec.preimage q
  have hφ : Spec.map φ = q := Spec.map_preimage _
  let ψ : R ⟶ CommRingCat.of Ω := Spec.preimage b'
  have hψ : Spec.map ψ = b' := Spec.map_preimage _
  algebraize [φ.hom]
  have hE : Algebra.Etale k R := by
    have : Etale (Spec.map φ) := hφ ▸ hq
    exact (HasRingHomProperty.Spec_iff (P := @Etale)).1 this
  have hfin : Module.Finite k R := Algebra.FormallyUnramified.finite_of_free k R
  have hcomp : φ ≫ ψ = CommRingCat.ofHom (algebraMap k Ω) := by
    rw [← Spec.map_inj, Spec.map_comp, hψ, hφ]
    change b' ≫ j ≫ pullback.snd U.hom t = ω
    rw [← Category.assoc, hb']
    exact pullback.lift_snd _ _ _
  let ψ' : R →ₐ[k] Ω :=
    { ψ.hom with
      commutes' := fun c => congrArg (fun m : CommRingCat.of k ⟶ CommRingCat.of Ω => m.hom c) hcomp }
  obtain ⟨S, hS⟩ := hfin.fg_top
  refine ⟨IntermediateField.adjoin k (ψ' '' S), ?_, fun σ hσ => ?_⟩
  · refine IntermediateField.finiteDimensional_adjoin ?_
    rintro _ ⟨r, _, rfl⟩
    exact (Algebra.IsIntegral.isIntegral (R := k) r).map ψ'
  · have hfix : ∀ r : R, σ (ψ' r) = ψ' r := by
      intro r
      have hr : r ∈ Submodule.span k (S : Set R) := hS ▸ Submodule.mem_top
      induction hr using Submodule.span_induction with
      | mem r hr => exact hσ _ (IntermediateField.subset_adjoin _ _ ⟨r, hr, rfl⟩)
      | zero => simp
      | add r s _ _ hr hs => rw [map_add, map_add, hr, hs]
      | smul c r _ hr => rw [map_smul, map_smul, hr]
    have h₁ : Spec.map (CommRingCat.ofHom (σ : Ω →+* Ω)) ≫ b' = b' := by
      rw [← hψ, ← Spec.map_comp]
      congr 1
      ext r
      exact hfix r
    refine Over.OverMorphism.ext ?_
    change Spec.map (CommRingCat.ofHom (σ : Ω →+* Ω)) ≫ a.left = a.left
    have h₂ : a.left = b' ≫ j ≫ pullback.fst U.hom t := by
      rw [← Category.assoc, hb']
      exact (pullback.lift_fst _ _ _).symm
    rw [h₂]
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ j ≫ pullback.fst U.hom t) h₁)

/-- VIII.3.12: the action of the Galois group on a stalk is continuous: each element of the stalk is
fixed by the automorphisms of `Ω` over some finite extension of `k`. -/
theorem exists_fixing_stalk (F : Sheaf X.smallEtaleTopology (Type u))
    (y : (Scheme.pointSmallEtale (geometricPointOver t Ω)).sheafFiber.obj F) :
    ∃ E : IntermediateField k Ω, FiniteDimensional k E ∧
      ∀ σ : Ω ≃ₐ[k] Ω, (∀ e ∈ E, σ e = e) → (stalkGaloisAction t σ).app F y = y := by
  obtain ⟨U, a, s, rfl⟩ := (Scheme.pointSmallEtale
    (geometricPointOver t Ω)).toPresheafFiber_jointly_surjective (P := F.obj) y
  obtain ⟨E, hE, h⟩ := exists_finite_fixing_lift t U a
  refine ⟨E, hE, fun σ hσ => ?_⟩
  have h₁ : ((Scheme.pointSmallEtale (geometricPointOver t Ω)).toPresheafFiber U a F.obj) ≫
      (galoisPointHom t σ).presheafFiber.app F.obj =
      (Scheme.pointSmallEtale (geometricPointOver t Ω)).toPresheafFiber U
        ((galoisPointHom t σ).hom.app U a) F.obj := by
    simp only [GrothendieckTopology.Point.Hom.presheafFiber_app,
      GrothendieckTopology.Point.toPresheafFiber_presheafFiberDesc]
  have h₂ : (galoisPointHom t σ).hom.app U a = a := h σ hσ
  rw [h₂] at h₁
  exact ConcreteCategory.congr_hom h₁ s

end Action

section ClosedInFibres

variable {X S : Scheme.{u}} (f : X ⟶ S)

/-- The points of `X` that are closed in their fibre over `S`: the images of the closed points of the
fibres. -/
def closedInFibres : Set X :=
  {x | ∃ (s : S) (y : f.fiber s), y ∈ closedPoints (f.fiber s) ∧ f.fiberι s y = x}

/-- VIII.3.13 b): if `X` is locally of finite type over `S`, the points that are closed in their fibre
over `S` satisfy the condition of 3.13. -/
theorem isEtaleVeryDense_closedInFibres [LocallyOfFiniteType f] :
    IsEtaleVeryDense (closedInFibres f) := by
  intro W U hU
  let h : W.left ⟶ X := W.hom
  have hW : Etale h := W.prop
  have hft : LocallyOfFiniteType h := inferInstance
  by_contra hne
  obtain ⟨w, hw⟩ : ∃ w : W.left, w ∉ U := by
    by_contra hall
    push Not at hall
    exact hne (TopologicalSpace.Opens.ext (Set.eq_univ_of_forall hall))
  let g : W.left ⟶ S := h ≫ f
  let s : S := g w
  -- the part of the fibre of `W` that is not in `U`
  let Z : Set (g.fiber s) := (g.fiberι s) ⁻¹' (U : Set W.left)ᶜ
  have hZ : IsClosed Z := U.isOpen.isClosed_compl.preimage (g.fiberι s).continuous
  have hZe : (Z ∩ closedPoints (g.fiber s)).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have h1 : Z = ∅ := by
      rw [← closure_inter_closedPoints hZ, hemp, closure_empty]
    have h2 : g.asFiber w ∈ Z := by
      change g.fiberι s (g.asFiber w) ∉ (U : Set W.left)
      rw [g.fiberι_asFiber w]
      exact hw
    rw [h1] at h2
    exact h2
  obtain ⟨v, hvZ, hv⟩ := hZe
  -- the map from the fibre of `W` to the fibre of `X`
  let hs : g.fiber s ⟶ f.fiber s := pullback.map _ _ _ _ h (𝟙 _) (𝟙 _) (by simp [g]) (by simp)
  have sq : IsPullback hs (g.fiberι s) (f.fiberι s) h := by
    have h₁ : IsPullback (pullback.snd f (S.fromSpecResidueField s)) (pullback.fst f _)
        (S.fromSpecResidueField s) f := (IsPullback.of_hasPullback f _).flip
    have h₂ : IsPullback (hs ≫ pullback.snd f (S.fromSpecResidueField s)) (pullback.fst g _)
        (S.fromSpecResidueField s) (h ≫ f) := by
      have e : hs ≫ pullback.snd f (S.fromSpecResidueField s) = pullback.snd g _ :=
        (pullback.lift_snd _ _ _).trans (Category.comp_id _)
      rw [e]
      exact (IsPullback.of_hasPullback g _).flip
    exact IsPullback.of_right h₂ (pullback.lift_fst _ _ _) h₁
  have hsft : LocallyOfFiniteType hs := MorphismProperty.of_isPullback (P := @LocallyOfFiniteType)
    sq.flip hft
  refine hvZ (hU _ ⟨s, hs v, hs.closePoints_subset_preimage_closedPoints hv, ?_⟩)
  rw [← Scheme.Hom.comp_apply, sq.w, Scheme.Hom.comp_apply]

/-- VIII.3.13 b): if `X` is locally of finite type over `S`, the stalks at geometric points over the
points that are closed in their fibre over `S` form a conservative family. -/
theorem isConservative_closedInFibres [LocallyOfFiniteType f] {ι : Type*} {Ω : ι → Type u}
    [∀ i, Field (Ω i)] [∀ i, IsSepClosed (Ω i)] (s : ∀ i, Spec (.of (Ω i)) ⟶ X)
    (hs : closedInFibres f ⊆ ⋃ i, Set.range (s i)) :
    (ObjectProperty.ofObj (fun i => Scheme.pointSmallEtale (s i))).IsConservativeFamilyOfPoints :=
  isConservative_of_veryDense (isEtaleVeryDense_closedInFibres f) s hs

end ClosedInFibres

end SGA.SGA4.ExposeVIII
