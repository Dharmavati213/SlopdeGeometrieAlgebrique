/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXI.TwistedPrincipal
import SGA.SGA1.ExposeXIII.HomotopySequenceSemidirect

/-!
# SGA 1, Exposé XIII, 4.5.1: principal coverings with a trivialization along a section

SGA says: the classes of torsors `P` under `G`, with a trivialization along the section, are the homomorphisms from `π₁^L(X/S)` to `G`, modulo the inner
automorphisms of `G`. This is false (`RigidPrincipalCounterexample`). Two correct forms are proved here.

* `RigidPrincipalObject`: a principal object with a point of its fibre which is fixed by the image of `Γ` (here `Γ = π₁(S)`, and the point is the trivialization).
* `nonempty_rigidPrincipalEquivHom`: the classes of these objects are the equivariant homomorphisms. There is no quotient.
* `isIso_P_iff_exists_conj`: if the trivialization is not part of the data, the homomorphisms are taken modulo the elements of `G` which are fixed by `Γ`.
* `existsUnique_kerHom`: homomorphisms from the kernel of `π₁(X) → π₁(S)` to an `L`-group, and homomorphisms from `π₁(X_s)`.
* `exists_rigidPrincipalEquivHom`: the first form, for schemes.
-/

universe u₁ u₂ u

open CategoryTheory PreGaloisCategory MulOpposite
open SGA.SGA1.ExposeXI (TwistedPrincipalObject Z1 H1 IsPrincipalHomogeneous)

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA1.ExposeXIII

section Galois

variable {C : Type u₁} [Category.{u₂} C] (F : C ⥤ FintypeCat.{u}) (G : Type u) [Group G] [MulDistribMulAction (Aut F) G] {Γ : Type*} [Group Γ]
  (w : Γ →* Aut F)

/-- A principal object under the `π`-group `G`, with a point of its fibre which is fixed by the image of `w : Γ → π`. (If `w` is given by a section
`S ⟶ X`, such a point is the same as a trivialization along the section.) -/
structure RigidPrincipalObject where
  /-- The principal object. -/
  P : TwistedPrincipalObject F G
  /-- The point of the fibre. -/
  pt : F.obj P.X
  fixed (γ : Γ) : w γ • pt = pt

variable {F G w}

namespace RigidPrincipalObject

/-- Two rigid principal objects are isomorphic if there is an isomorphism of principal objects which respects the points. -/
def IsIso (A B : RigidPrincipalObject F G w) : Prop :=
  ∃ φ : A.P.X ≅ B.P.X, (∀ (g : G) (x : F.obj A.P.X), F.map φ.hom (A.P.smul g x) = B.P.smul g (F.map φ.hom x)) ∧ F.map φ.hom A.pt = B.pt

/-- The cocycle of the point. -/
noncomputable def cocycle (A : RigidPrincipalObject F G w) : Z1 (Aut F) G :=
  letI := A.P.act
  A.P.isPrincipalHomogeneous.cocycleAt A.pt

lemma continuous_cocycle [TopologicalSpace G] (A : RigidPrincipalObject F G w) : Continuous A.cocycle := A.P.continuous_cocycleAt A.pt

lemma cocycle_apply_eq_one (A : RigidPrincipalObject F G w) (γ : Γ) : A.cocycle (w γ) = 1 := by
  let _ := A.P.act
  refine A.P.isPrincipalHomogeneous.diff_eq ?_
  rw [A.fixed, op_one, one_smul]

/-- Two rigid principal objects are isomorphic if and only if they have the same cocycle. -/
theorem isIso_iff [GaloisCategory C] [FiberFunctor F] (A B : RigidPrincipalObject F G w) : A.IsIso B ↔ A.cocycle = B.cocycle := by
  let _ := A.P.act
  let _ := B.P.act
  constructor
  · rintro ⟨φ, hφ, hpt⟩
    have hinv (z : F.obj A.P.X) : F.map φ.inv (F.map φ.hom z) = z := by
      rw [← FintypeCat.comp_apply, ← F.map_comp, φ.hom_inv_id, F.map_id, FintypeCat.id_apply]
    have hhom (z : F.obj B.P.X) : F.map φ.hom (F.map φ.inv z) = z := by
      rw [← FintypeCat.comp_apply, ← F.map_comp, φ.inv_hom_id, F.map_id, FintypeCat.id_apply]
    exact (A.P.isPrincipalHomogeneous.exists_phIso_iff B.P.isPrincipalHomogeneous A.pt B.pt).1
      ⟨{ toFun := F.map φ.hom
         invFun := F.map φ.inv
         left_inv := hinv
         right_inv := hhom
         map_smul' := fun σ x ↦ (mulAction_naturality F σ φ.hom x).symm
         map_op_smul' := fun g x ↦ hφ g x }, hpt⟩
  · intro h
    obtain ⟨e, he⟩ := (A.P.isPrincipalHomogeneous.exists_phIso_iff B.P.isPrincipalHomogeneous A.pt B.pt).2 h
    let ψ : (functorToAction F).obj A.P.X ⟶ (functorToAction F).obj B.P.X :=
      { hom := FintypeCat.homMk e.toFun
        comm := fun σ ↦ by
          ext x
          exact e.map_smul' σ x }
    obtain ⟨φ, hφ⟩ := (functorToAction F).map_surjective ψ
    have hFφ (x : F.obj A.P.X) : F.map φ x = e.toFun x := congrArg (fun k ↦ k.hom x) hφ
    have : CategoryTheory.IsIso (F.map φ) := (ConcreteCategory.isIso_iff_bijective _).2 (by
      convert e.toEquiv.bijective using 1
      funext x
      exact hFφ x)
    have : CategoryTheory.IsIso φ := isIso_of_reflects_iso φ F
    refine ⟨asIso φ, fun g x ↦ ?_, (hFφ _).trans he⟩
    change F.map φ (op g • x) = op g • F.map φ x
    rw [hFφ, hFφ]
    exact e.map_op_smul' g x

/-- Every continuous cocycle which is trivial on the image of `w` is the cocycle of a rigid principal object. -/
theorem exists_cocycle_eq [GaloisCategory C] [FiberFunctor F] [Finite G] [TopologicalSpace G] [DiscreteTopology G] [ContinuousSMul (Aut F) G]
    (z : Z1 (Aut F) G) (hz : Continuous z) (hw : ∀ γ, z (w γ) = 1) : ∃ A : RigidPrincipalObject F G w, A.cocycle = z := by
  obtain ⟨P, hP⟩ := ExposeXI.exists_twistedPrincipalObject_classOf_eq z hz
  let _ := P.act
  obtain ⟨x⟩ := P.isPrincipalHomogeneous.nonempty
  have h₁ : H1.mk (P.isPrincipalHomogeneous.cocycleAt x) = H1.mk z := (P.isPrincipalHomogeneous.classOf_eq x).symm.trans hP
  obtain ⟨g, hg⟩ := H1.mk_eq_mk.1 h₁
  have h₂ : P.isPrincipalHomogeneous.cocycleAt (op g • x) = z := by
    ext s
    rw [P.isPrincipalHomogeneous.cocycleAt_op_smul, hg s]
  refine ⟨⟨P, op g • x, fun γ ↦ ?_⟩, h₂⟩
  rw [← P.isPrincipalHomogeneous.op_cocycleAt_smul (op g • x) (w γ), h₂, hw, op_one, one_smul]

/-- Two principal objects with points fixed by the image of `w` are isomorphic, without conditions on the points, if and only if their cocycles are conjugate by
an element of `G` fixed by the image of `w`. -/
theorem isIso_P_iff [GaloisCategory C] [FiberFunctor F] (A B : RigidPrincipalObject F G w) :
    A.P.IsIso B.P ↔ ∃ c : G, (∀ γ, w γ • c = c) ∧ ∀ σ, B.cocycle σ = c⁻¹ * A.cocycle σ * σ • c := by
  let _ := A.P.act
  let _ := B.P.act
  have key (c : G) (hc : ∀ γ, w γ • c = c) : ∃ A' : RigidPrincipalObject F G w, A'.P = A.P ∧ ∀ σ, A'.cocycle σ = c⁻¹ * A.cocycle σ * σ • c := by
    refine ⟨⟨A.P, op c • A.pt, fun γ ↦ ?_⟩, rfl, fun σ ↦ A.P.isPrincipalHomogeneous.cocycleAt_op_smul A.pt c σ⟩
    rw [A.P.isPrincipalHomogeneous.smul_op_smul, hc, A.fixed]
  constructor
  · rintro ⟨φ, hφ⟩
    -- the image of the point of `A`
    have hfix (γ : Γ) : w γ • F.map φ.hom A.pt = F.map φ.hom A.pt := by
      rw [mulAction_naturality, A.fixed]
    let B' : RigidPrincipalObject F G w := ⟨B.P, F.map φ.hom A.pt, hfix⟩
    have h₁ : A.cocycle = B'.cocycle := (isIso_iff A B').1 ⟨φ, hφ, rfl⟩
    let c := B.P.isPrincipalHomogeneous.diff (F.map φ.hom A.pt) B.pt
    have hc : op c • F.map φ.hom A.pt = B.pt := B.P.isPrincipalHomogeneous.op_diff_smul _ _
    refine ⟨c, fun γ ↦ ?_, fun σ ↦ ?_⟩
    · have h₂ : op (w γ • c) • F.map φ.hom A.pt = B.pt := by
        have h₃ := congrArg (w γ • ·) hc
        simp only [B.P.isPrincipalHomogeneous.smul_op_smul, hfix, B.fixed] at h₃
        exact h₃
      exact (B.P.isPrincipalHomogeneous.diff_eq h₂).symm
    · rw [h₁]
      have h₂ := B.P.isPrincipalHomogeneous.cocycleAt_op_smul (F.map φ.hom A.pt) c σ
      rw [hc] at h₂
      exact h₂
  · rintro ⟨c, hc, h⟩
    obtain ⟨⟨P', pt', hf⟩, hP, hc'⟩ := key c hc
    subst hP
    have h₁ : (⟨A.P, pt', hf⟩ : RigidPrincipalObject F G w).cocycle = B.cocycle := by
      ext σ
      rw [hc', h]
    obtain ⟨φ, hφ, -⟩ := (isIso_iff _ B).2 h₁
    exact ⟨φ, hφ⟩

lemma isIso_equivalence [GaloisCategory C] [FiberFunctor F] : Equivalence (@IsIso C _ F G _ _ Γ _ w) where
  refl A := (isIso_iff A A).2 rfl
  symm h := (isIso_iff _ _).2 ((isIso_iff _ _).1 h).symm
  trans h h' := (isIso_iff _ _).2 (((isIso_iff _ _).1 h).trans ((isIso_iff _ _).1 h'))

end RigidPrincipalObject

variable (F G w) in
/-- The set of classes of rigid principal objects. -/
def RigidPrincipalClasses [GaloisCategory C] [FiberFunctor F] : Type _ :=
  Quotient (⟨RigidPrincipalObject.IsIso, RigidPrincipalObject.isIso_equivalence⟩ : Setoid (RigidPrincipalObject F G w))

variable [GaloisCategory C] [FiberFunctor F] [Finite G] [TopologicalSpace G] [DiscreteTopology G] [ContinuousSMul (Aut F) G]

variable (F G w) in
/-- The classes of rigid principal objects are the continuous cocycles which are trivial on the image of `w`. -/
noncomputable def rigidPrincipalEquivCocycle : RigidPrincipalClasses F G w ≃ {z : Z1 (Aut F) G // Continuous z ∧ ∀ γ, z (w γ) = 1} :=
  Equiv.ofBijective
    (Quotient.lift (fun A : RigidPrincipalObject F G w ↦
        (⟨A.cocycle, A.continuous_cocycle, A.cocycle_apply_eq_one⟩ : {z : Z1 (Aut F) G // Continuous z ∧ ∀ γ, z (w γ) = 1}))
      fun _ _ h ↦ Subtype.ext ((RigidPrincipalObject.isIso_iff _ _).1 h))
    ⟨fun c c' h ↦ by
      induction c using Quotient.inductionOn with | h A => ?_
      induction c' using Quotient.inductionOn with | h B => ?_
      exact Quotient.sound ((RigidPrincipalObject.isIso_iff A B).2 (congrArg Subtype.val h)),
    fun ⟨z, hz, hw⟩ ↦ by
      obtain ⟨A, hA⟩ := RigidPrincipalObject.exists_cocycle_eq z hz hw
      exact ⟨Quotient.mk _ A, Subtype.ext hA⟩⟩

variable [TopologicalSpace Γ] {v : Aut F →* Γ} (hv : Continuous v) (hw : Continuous w) (hvw : v.comp w = MonoidHom.id Γ)
  (htriv : ∀ σ, v σ = 1 → ∀ g : G, σ • g = g)

/-- Continuous homomorphisms `ker v → G` which are compatible with the action of `Γ` (through `w`). -/
abbrev EquivariantKerHom (G : Type u) [Group G] [MulDistribMulAction (Aut F) G] [TopologicalSpace G] (w : Γ →* Aut F) (v : Aut F →* Γ) : Type _ :=
  {θ : v.ker →* G // Continuous θ ∧ ∀ (γ : Γ) (n n' : v.ker), n'.1 = w γ * n.1 * (w γ)⁻¹ → θ n' = w γ • θ n}

/-- The part of `σ` in the kernel. -/
def kerPart (hvw : v.comp w = MonoidHom.id Γ) (σ : Aut F) : v.ker := ⟨σ * (w (v σ))⁻¹, by
  have h : v (w (v σ)) = v σ := DFunLike.congr_fun hvw (v σ)
  rw [MonoidHom.mem_ker, map_mul, map_inv, h, mul_inv_cancel]⟩

omit [GaloisCategory C] [FiberFunctor F] [Finite G] [DiscreteTopology G] [ContinuousSMul (Aut F) G] in
include hv hw hvw htriv in
/-- **XIII 4.5.1**, corrected, the algebra: a cocycle which is trivial on the image of `Γ` is the same as an equivariant homomorphism on the kernel. -/
theorem exists_unique_cocycle (θ : EquivariantKerHom G w v) :
    ∃! z : {z : Z1 (Aut F) G // Continuous z ∧ ∀ γ, z (w γ) = 1}, ∀ n : v.ker, z.1 n.1 = θ.1 n := by
  have hσ (σ : Aut F) : σ = (kerPart hvw σ).1 * w (v σ) := (inv_mul_cancel_right σ (w (v σ))).symm
  have hwv (σ : Aut F) : v (w (v σ)) = v σ := DFunLike.congr_fun hvw (v σ)
  have hact (σ : Aut F) (g : G) : σ • g = w (v σ) • g := by
    conv_lhs => rw [hσ σ, mul_smul]
    exact htriv _ (kerPart hvw σ).2 _
  have hcont : Continuous (kerPart hvw) :=
    Continuous.subtype_mk (continuous_id.mul (hw.comp hv).inv) _
  let z : Z1 (Aut F) G :=
    { toFun := fun σ ↦ θ.1 (kerPart hvw σ)
      map_mul' := fun σ τ ↦ by
        let n' : v.ker := ⟨w (v σ) * (kerPart hvw τ).1 * (w (v σ))⁻¹, by
          have h : v (kerPart hvw τ).1 = 1 := (kerPart hvw τ).2
          rw [MonoidHom.mem_ker, map_mul, map_mul, map_inv, h, mul_one, mul_inv_cancel]⟩
        have h₁ : kerPart hvw (σ * τ) = kerPart hvw σ * n' := Subtype.ext (by
          change σ * τ * (w (v (σ * τ)))⁻¹ = σ * (w (v σ))⁻¹ * (w (v σ) * (τ * (w (v τ))⁻¹) * (w (v σ))⁻¹)
          rw [map_mul, map_mul]
          group)
        rw [h₁, map_mul, θ.2.2 (v σ) (kerPart hvw τ) n' rfl, hact σ] }
  have hz : Continuous z := θ.2.1.comp hcont
  have hzw (γ : Γ) : z (w γ) = 1 := by
    have h₁ : kerPart hvw (w γ) = 1 := Subtype.ext (by
      have h : v (w γ) = γ := DFunLike.congr_fun hvw γ
      change w γ * (w (v (w γ)))⁻¹ = 1
      rw [h, mul_inv_cancel])
    change θ.1 (kerPart hvw (w γ)) = 1
    rw [h₁, map_one]
  refine ⟨⟨z, hz, hzw⟩, fun n ↦ ?_, fun z' hz' ↦ Subtype.ext (ExposeXI.Z1.ext (funext fun σ ↦ ?_))⟩
  · have h₁ : kerPart hvw n.1 = n := Subtype.ext (by
      have h : v n.1 = 1 := n.2
      change n.1 * (w (v n.1))⁻¹ = n.1
      rw [h, map_one, inv_one, mul_one])
    change θ.1 (kerPart hvw n.1) = θ.1 n
    rw [h₁]
  · change z'.1 σ = θ.1 (kerPart hvw σ)
    rw [← hz' (kerPart hvw σ)]
    conv_lhs => rw [hσ σ]
    rw [ExposeXI.Z1.map_mul, z'.2.2, smul_one, mul_one]

omit [GaloisCategory C] [FiberFunctor F] [Finite G] [DiscreteTopology G] [ContinuousSMul (Aut F) G] [TopologicalSpace Γ] in
include htriv in
/-- The restriction of a cocycle to the kernel is an equivariant homomorphism. -/
theorem exists_equivariantKerHom (z : {z : Z1 (Aut F) G // Continuous z ∧ ∀ γ, z (w γ) = 1}) :
    ∃ θ : EquivariantKerHom G w v, ∀ n : v.ker, z.1 n.1 = θ.1 n := by
  refine ⟨⟨MonoidHom.mk' (fun n ↦ z.1 n.1) fun n n' ↦ ?_, z.2.1.comp continuous_subtype_val, fun γ n n' h ↦ ?_⟩, fun _ ↦ rfl⟩
  · change z.1 (n.1 * n'.1) = _
    rw [ExposeXI.Z1.map_mul, htriv n.1 n.2]
  · change z.1 n'.1 = w γ • z.1 n.1
    have h₁ : n'.1 * w γ = w γ * n.1 := by rw [h, inv_mul_cancel_right]
    have h₂ := congrArg z.1 h₁
    rwa [ExposeXI.Z1.map_mul, ExposeXI.Z1.map_mul, z.2.2, smul_one, mul_one, one_mul] at h₂

include hv hw hvw htriv in
/-- **XIII 4.5.1**, corrected, in a Galois category: the classes of rigid principal objects are the equivariant continuous homomorphisms on the kernel of `v`.
There is no quotient by inner automorphisms (SGA says that there is one). -/
theorem nonempty_rigidPrincipalEquivHom : ∃ e : RigidPrincipalClasses F G w ≃ EquivariantKerHom G w v,
    ∀ (A : RigidPrincipalObject F G w) (n : v.ker), (e (Quotient.mk _ A)).1 n = A.cocycle n.1 := by
  choose r hr using fun z ↦ exists_equivariantKerHom (w := w) (v := v) htriv z
  have hbij : Function.Bijective r := by
    refine ⟨fun z z' h ↦ ?_, fun θ ↦ ?_⟩
    · obtain ⟨y, -, hy⟩ := exists_unique_cocycle hv hw hvw htriv (r z)
      exact (hy z (hr z)).trans (hy z' fun n ↦ by rw [hr z', h]).symm
    · obtain ⟨y, hy, -⟩ := exists_unique_cocycle hv hw hvw htriv θ
      exact ⟨y, Subtype.ext (MonoidHom.ext fun n ↦ (hr y n).symm.trans (hy n))⟩
  exact ⟨(rigidPrincipalEquivCocycle F G w).trans (Equiv.ofBijective r hbij), fun A n ↦ (hr _ n).symm⟩

omit [Finite G] [TopologicalSpace G] [DiscreteTopology G] [ContinuousSMul (Aut F) G] [TopologicalSpace Γ] in
include hvw htriv in
/-- **XIII 4.5.1**, corrected, second form: for principal objects with no chosen point, the homomorphisms are taken up to the inner automorphisms given by the
elements of `G` which are fixed by `Γ`. (The elements of `G` which are not fixed do not act.) -/
theorem isIso_P_iff_exists_conj (A B : RigidPrincipalObject F G w) :
    A.P.IsIso B.P ↔ ∃ c : G, (∀ γ, w γ • c = c) ∧ ∀ n : v.ker, B.cocycle n.1 = c⁻¹ * A.cocycle n.1 * c := by
  rw [RigidPrincipalObject.isIso_P_iff]
  refine exists_congr fun c ↦ and_congr_right fun hc ↦ ⟨fun h n ↦ ?_, fun h σ ↦ ?_⟩
  · rw [h n.1, htriv n.1 n.2]
  · have hσ : σ = (kerPart hvw σ).1 * w (v σ) := (inv_mul_cancel_right σ (w (v σ))).symm
    have hact : σ • c = c := by
      conv_lhs => rw [hσ, mul_smul]
      rw [hc, htriv _ (kerPart hvw σ).2]
    have hval (D : RigidPrincipalObject F G w) : D.cocycle σ = D.cocycle (kerPart hvw σ).1 := by
      conv_lhs => rw [hσ]
      rw [ExposeXI.Z1.map_mul, D.cocycle_apply_eq_one, smul_one, mul_one]
    rw [hact, hval A, hval B, h]

end Galois

section Topology

open scoped Pointwise

variable {L : Set ℕ} {G'' G' Γ : Type*} [Group G''] [Group G'] [Group Γ] [TopologicalSpace G''] [TopologicalSpace G'] [IsTopologicalGroup G']
  [CompactSpace G''] [T2Space G'] [CompactSpace G'] {h' : G'' →* G'} {h : G' →* Γ} (hh' : Continuous h') (hk : IsClosed (h.ker : Set G'))
  (hex : IsProLShortExact L h' h) {G : Type*} [Group G] [TopologicalSpace G] [DiscreteTopology G] (hG : IsLGroup L G)

include hh' hk hex hG in
/-- If `1 → π₁^L(X_s) → π'₁(X) → π₁(S) → 1` is exact, a continuous homomorphism from the kernel of `π₁(X) → π₁(S)` to an `L`-group is the same as a continuous
homomorphism from `π₁(X_s)`. -/
theorem existsUnique_kerHom (Θ : G'' →* G) (hΘ : Continuous Θ) : ∃! θ : h.ker →* G, Continuous θ ∧ ∀ (x : G'') (n : h.ker), n.1 = h' x → θ n = Θ x := by
  have hcomp (x : G'') : h' x ∈ h.ker := DFunLike.congr_fun hex.1.1 x
  let k : G'' →* h.ker := h'.codRestrict h.ker hcomp
  have hkc : Continuous k := hh'.subtype_mk _
  have : CompactSpace h.ker := isCompact_iff_compactSpace.1 hk.isCompact
  let P := proLKernel L h.ker
  -- every element of the kernel is the image of an element of `G''`, up to `P`
  have hdec (n : h.ker) : ∃ x, (k x)⁻¹ * n ∈ P := by
    obtain ⟨_, ⟨x, rfl⟩, _, ⟨q, hq, rfl⟩, hn⟩ := (mem_sup_normal_iff _ _).1 (hex.1.2.2 n.2)
    refine ⟨x, ?_⟩
    have h₁ : (k x)⁻¹ * n = q := Subtype.ext (by
      change (h' x)⁻¹ * n.1 = q.1
      rw [← hn]
      exact inv_mul_cancel_left _ _)
    rw [h₁]
    exact hq
  have hker : proLKernel L G'' ≤ Θ.ker := proLKernel_le_ker hG Θ hΘ
  have hwd (x y : G'') (n : h.ker) (hx : (k x)⁻¹ * n ∈ P) (hy : (k y)⁻¹ * n ∈ P) : Θ x = Θ y := by
    have h₁ : k (y⁻¹ * x) ∈ P := by
      have h₂ := P.mul_mem hy (P.inv_mem hx)
      rw [map_mul, map_inv]
      convert h₂ using 1
      group
    have h₂ : y⁻¹ * x ∈ (primeKernel L h).comap h' := ⟨k (y⁻¹ * x), h₁, rfl⟩
    have h₃ : Θ (y⁻¹ * x) = 1 := hker (hex.2 h₂)
    rw [map_mul, map_inv, inv_mul_eq_one] at h₃
    exact h₃.symm
  choose x hx using hdec
  let θ : h.ker →* G := MonoidHom.mk' (fun n ↦ Θ (x n)) fun n n' ↦ by
    rw [← map_mul]
    refine hwd _ _ (n * n') (hx _) ?_
    have h₁ : (k (x n * x n'))⁻¹ * (n * n') = ((k (x n'))⁻¹ * ((k (x n))⁻¹ * n) * (k (x n'))) * ((k (x n'))⁻¹ * n') := by
      rw [map_mul]
      group
    rw [h₁]
    refine P.mul_mem ?_ (hx n')
    have h₂ := (inferInstance : P.Normal).conj_mem _ (hx n) (k (x n'))⁻¹
    rwa [inv_inv] at h₂
  have hθ (y : G'') (n : h.ker) (hn : (k y)⁻¹ * n ∈ P) : θ n = Θ y := hwd _ _ n (hx n) hn
  have hθ₁ (y : G'') (n : h.ker) (hn : n.1 = h' y) : θ n = Θ y := by
    have h₁ : n = k y := Subtype.ext hn
    refine hθ y n ?_
    rw [h₁, inv_mul_cancel]
    exact P.one_mem
  -- the kernel of `θ` is open
  have hclosed : IsClosed (θ.ker : Set h.ker) := by
    have h₁ : (θ.ker : Set h.ker) = (k '' (Θ.ker : Set G'')) * (P : Set h.ker) := by
      ext n
      constructor
      · intro hn
        refine ⟨k (x n), ⟨x n, hn, rfl⟩, (k (x n))⁻¹ * n, hx n, mul_inv_cancel_left _ _⟩
      · rintro ⟨_, ⟨y, hy, rfl⟩, q, hq, rfl⟩
        change θ (k y * q) = 1
        rw [hθ y (k y * q) (by rw [inv_mul_cancel_left]; exact hq)]
        exact hy
    rw [h₁]
    have hc₁ : IsClosed (Θ.ker : Set G'') := (isClosed_discrete ({1} : Set G)).preimage hΘ
    have hc₂ : IsClosed (P : Set h.ker) := isClosed_proLKernel
    exact ((hc₁.isCompact.image hkc).mul hc₂.isCompact).isClosed
  have : Finite G := hG.1
  have hfi : θ.ker.FiniteIndex := Subgroup.finiteIndex_ker θ
  have hopen : IsOpen (θ.ker : Set h.ker) := θ.ker.isOpen_of_isClosed_of_finiteIndex hclosed
  have hcont : Continuous θ := by
    refine continuous_discrete_rng.2 fun g ↦ isOpen_iff_mem_nhds.2 fun n hn ↦ ?_
    have h₁ : (fun q ↦ n⁻¹ * q) ⁻¹' (θ.ker : Set h.ker) ∈ nhds n :=
      (hopen.preimage (continuous_const.mul continuous_id)).mem_nhds (by
        change n⁻¹ * n ∈ θ.ker
        rw [inv_mul_cancel]
        exact θ.ker.one_mem)
    refine Filter.mem_of_superset h₁ fun q hq ↦ ?_
    have h₂ : θ (n⁻¹ * q) = 1 := hq
    rw [map_mul, map_inv, inv_mul_eq_one] at h₂
    exact h₂.symm.trans hn
  refine ⟨θ, ⟨hcont, fun y n hn ↦ hθ₁ y n hn⟩, fun θ' ⟨hc', h'θ⟩ ↦ MonoidHom.ext fun n ↦ ?_⟩
  have h₁ : θ' ((k (x n))⁻¹ * n) = 1 := proLKernel_le_ker hG θ' hc' (hx n)
  rw [map_mul, map_inv, inv_mul_eq_one] at h₁
  exact h₁.symm.trans (h'θ (x n) (k (x n)) rfl)

end Topology

section Scheme

open AlgebraicGeometry Limits

variable {X S : Scheme.{u}} {f : X ⟶ S} {o : S ⟶ X} {Ω : Type u} [Field Ω] [IsSepClosed Ω] [ConnectedSpace X] [ConnectedSpace S]

omit [IsSepClosed Ω] in
/-- The section of `π₁(X) → π₁(S)` given by a section of `f` is continuous. -/
theorem exists_continuous_section_fundamentalGroup (ho : o ≫ f = 𝟙 S) (x : Spec (.of Ω) ⟶ X) (hx : (x ≫ f) ≫ o = x) :
    ∃ w : FundamentalGroup (x ≫ f) →* FundamentalGroup x, Continuous w ∧ (FundamentalGroup.map f x).comp w = MonoidHom.id _ ∧
      w.range = ((ExposeV.FEt.fiberCongr Ω hx).conjAut.toMonoidHom.comp (FundamentalGroup.map o (x ≫ f))).range := by
  obtain ⟨w, hw, hr⟩ := exists_section_fundamentalGroup ho x hx
  refine ⟨w, ?_, hw, hr⟩
  let w₀ := (ExposeV.FEt.fiberCongr Ω hx).conjAut.toMonoidHom.comp (FundamentalGroup.map o (x ≫ f))
  have hw₀ : Continuous w₀ := (ExposeV.continuous_conjAut _).comp (FundamentalGroup.continuous_map o (x ≫ f))
  have hv := FundamentalGroup.continuous_map f x
  -- the image of the section is compact
  have hcpt : IsCompact (w.range : Set (FundamentalGroup x)) := by
    rw [hr]
    exact isCompact_range hw₀
  have : CompactSpace w.range := isCompact_iff_compactSpace.1 hcpt
  have hvw (γ : FundamentalGroup (x ≫ f)) : FundamentalGroup.map f x (w γ) = γ := DFunLike.congr_fun hw γ
  let r : w.range ≃ FundamentalGroup (x ≫ f) :=
    { toFun := fun σ ↦ FundamentalGroup.map f x σ.1
      invFun := fun γ ↦ ⟨w γ, γ, rfl⟩
      left_inv := by
        rintro ⟨_, γ, rfl⟩
        exact Subtype.ext (congrArg w (hvw γ))
      right_inv := hvw }
  have hrc : Continuous r := hv.comp continuous_subtype_val
  let e := hrc.homeoOfEquivCompactToT2
  exact continuous_subtype_val.comp e.symm.continuous

variable {L : Set ℕ} {Ω₀ : Type u} [Field Ω₀]

/-- **XIII 4.5.1**, corrected. Let `o` be a section of `f : X ⟶ S`, and `a` a geometric point of a fibre `X_s` which lies on the section. Suppose that
`1 → π₁^L(X_s) → π'₁(X) → π₁(S) → 1` is exact (XIII 4.3). Let `G` be a finite `L`-group with a continuous action of `π₁(S)`; this is a finite étale group scheme over
`S`. Then the classes of principal coverings of `X` under `G`, with a trivialization along the section, are the continuous homomorphisms `π₁(X_s) → G` which are
compatible with the action of `π₁(S)`. SGA takes the homomorphisms modulo inner automorphisms of `G`; this is false, see `RigidPrincipalCounterexample`.
(A trivialization along the section is given by a point of the fibre at `a` which is fixed by the image of `π₁(S)`. The homomorphisms from `π₁(X_s)` to the `L`-group
`G` are those from `π₁^L(X_s)`.) -/
theorem exists_rigidPrincipalEquivHom (ho : o ≫ f = 𝟙 S) (s : Spec (.of Ω₀) ⟶ S) (a : Spec (.of Ω) ⟶ pullback f s) [ConnectedSpace ↥(pullback f s)]
    (ha : ((a ≫ pullback.fst f s) ≫ f) ≫ o = a ≫ pullback.fst f s)
    (hex : IsProLShortExact L (FundamentalGroup.map (pullback.fst f s) a) (FundamentalGroup.map f (a ≫ pullback.fst f s)))
    (G : Type u) [Group G] [Finite G] [TopologicalSpace G] [DiscreteTopology G] (hG : IsLGroup L G)
    [MulDistribMulAction (FundamentalGroup ((a ≫ pullback.fst f s) ≫ f)) G] [ContinuousSMul (FundamentalGroup ((a ≫ pullback.fst f s) ≫ f)) G] :
    ∃ w : FundamentalGroup ((a ≫ pullback.fst f s) ≫ f) →* FundamentalGroup (a ≫ pullback.fst f s),
      (FundamentalGroup.map f (a ≫ pullback.fst f s)).comp w = MonoidHom.id _ ∧
      w.range = ((ExposeV.FEt.fiberCongr Ω ha).conjAut.toMonoidHom.comp (FundamentalGroup.map o ((a ≫ pullback.fst f s) ≫ f))).range ∧
      letI : MulDistribMulAction (FundamentalGroup (a ≫ pullback.fst f s)) G :=
        MulDistribMulAction.compHom G (FundamentalGroup.map f (a ≫ pullback.fst f s))
      ∃ e : RigidPrincipalClasses (ExposeV.FEt.fiber Ω (a ≫ pullback.fst f s)) G w ≃
        {Θ : FundamentalGroup a →* G // Continuous Θ ∧ ∀ (γ : FundamentalGroup ((a ≫ pullback.fst f s) ≫ f)) (y y' : FundamentalGroup a),
          (FundamentalGroup.map (pullback.fst f s) a y')⁻¹ * (w γ * FundamentalGroup.map (pullback.fst f s) a y * (w γ)⁻¹) ∈
            primeKernel L (FundamentalGroup.map f (a ≫ pullback.fst f s)) → Θ y' = γ • Θ y},
        ∀ (A : RigidPrincipalObject (ExposeV.FEt.fiber Ω (a ≫ pullback.fst f s)) G w) (y : FundamentalGroup a),
          (e (Quotient.mk _ A)).1 y = A.cocycle (FundamentalGroup.map (pullback.fst f s) a y) := by
  obtain ⟨w, hwc, hw, hr⟩ := exists_continuous_section_fundamentalGroup ho (a ≫ pullback.fst f s) ha
  refine ⟨w, hw, hr, ?_⟩
  let h' := FundamentalGroup.map (pullback.fst f s) a
  let v := FundamentalGroup.map f (a ≫ pullback.fst f s)
  have hh' : Continuous h' := FundamentalGroup.continuous_map _ _
  have hv : Continuous v := FundamentalGroup.continuous_map _ _
  let _ : MulDistribMulAction (FundamentalGroup (a ≫ pullback.fst f s)) G := MulDistribMulAction.compHom G v
  have hsmul (σ : FundamentalGroup (a ≫ pullback.fst f s)) (g : G) : σ • g = v σ • g := rfl
  have : ContinuousSMul (FundamentalGroup (a ≫ pullback.fst f s)) G :=
    ⟨(continuous_smul (M := FundamentalGroup ((a ≫ pullback.fst f s) ≫ f)) (X := G)).comp ((hv.comp continuous_fst).prodMk continuous_snd)⟩
  have htriv (σ : FundamentalGroup (a ≫ pullback.fst f s)) (hσ : v σ = 1) (g : G) : σ • g = g := by rw [hsmul, hσ, one_smul]
  have hvw (γ : FundamentalGroup ((a ≫ pullback.fst f s) ≫ f)) : v (w γ) = γ := DFunLike.congr_fun hw γ
  have hwsmul (γ : FundamentalGroup ((a ≫ pullback.fst f s) ≫ f)) (g : G) : w γ • g = γ • g := by rw [hsmul, hvw]
  obtain ⟨e, he⟩ := nonempty_rigidPrincipalEquivHom (F := ExposeV.FEt.fiber Ω (a ≫ pullback.fst f s)) (G := G) hv hwc hw htriv
  have hclosed : IsClosed (v.ker : Set (FundamentalGroup (a ≫ pullback.fst f s))) := (isClosed_singleton (x := (1 : FundamentalGroup _))).preimage hv
  have hmem (y : FundamentalGroup a) : h' y ∈ v.ker := DFunLike.congr_fun hex.1.1 y
  let k : FundamentalGroup a →* v.ker := h'.codRestrict v.ker hmem
  have hkc : Continuous k := hh'.subtype_mk _
  -- the restriction to the fundamental group of the fibre
  let R : EquivariantKerHom G w v → {Θ : FundamentalGroup a →* G // Continuous Θ ∧
      ∀ (γ : FundamentalGroup ((a ≫ pullback.fst f s) ≫ f)) (y y' : FundamentalGroup a),
        (h' y')⁻¹ * (w γ * h' y * (w γ)⁻¹) ∈ primeKernel L v → Θ y' = γ • Θ y} := fun θ ↦
    ⟨θ.1.comp k, θ.2.1.comp hkc, fun γ y y' ⟨q, hq, hqy⟩ ↦ by
      have h₁ : θ.1 q = 1 := proLKernel_le_ker hG θ.1 θ.2.1 hq
      have h₂ := θ.2.2 γ (k y) (k y' * q) (by
        change h' y' * q.1 = w γ * h' y * (w γ)⁻¹
        have hqy' : q.1 = (h' y')⁻¹ * (w γ * h' y * (w γ)⁻¹) := hqy
        rw [hqy', mul_inv_cancel_left])
      rw [map_mul, h₁, mul_one, hwsmul] at h₂
      exact h₂⟩
  have hR : Function.Bijective R := by
    refine ⟨fun θ θ' h ↦ Subtype.ext ?_, fun Θ ↦ ?_⟩
    · obtain ⟨_, -, hu⟩ := existsUnique_kerHom hh' hclosed hex hG (θ.1.comp k) (θ.2.1.comp hkc)
      have h₁ := hu θ.1 ⟨θ.2.1, fun y n hn ↦ congrArg θ.1 (Subtype.ext hn : n = k y)⟩
      have h₂ := hu θ'.1 ⟨θ'.2.1, fun y n hn ↦ by
        have h₃ : θ.1 (k y) = θ'.1 (k y) := DFunLike.congr_fun (congrArg Subtype.val h) y
        rw [show n = k y from Subtype.ext hn]
        exact h₃.symm⟩
      exact h₁.trans h₂.symm
    · obtain ⟨θ, ⟨hθ, hθ'⟩, -⟩ := existsUnique_kerHom hh' hclosed hex hG Θ.1 Θ.2.1
      have hdec (n : v.ker) : ∃ (y : FundamentalGroup a) (q : v.ker), q ∈ proLKernel L v.ker ∧ n = k y * q := by
        obtain ⟨_, ⟨y, rfl⟩, _, ⟨q, hq, rfl⟩, hn⟩ := (mem_sup_normal_iff _ _).1 (hex.1.2.2 n.2)
        exact ⟨y, q, hq, Subtype.ext hn.symm⟩
      have hval (y : FundamentalGroup a) (q : v.ker) (hq : q ∈ proLKernel L v.ker) : θ (k y * q) = Θ.1 y := by
        have h₁ : θ q = 1 := proLKernel_le_ker hG θ hθ hq
        rw [map_mul, h₁, mul_one]
        exact hθ' y (k y) rfl
      refine ⟨⟨θ, hθ, fun γ n n' hn ↦ ?_⟩, Subtype.ext (MonoidHom.ext fun y ↦ hθ' y (k y) rfl)⟩
      obtain ⟨y, q, hq, rfl⟩ := hdec n
      obtain ⟨y', q', hq', rfl⟩ := hdec n'
      rw [hval y q hq, hval y' q' hq', hwsmul]
      refine Θ.2.2 γ y y' ?_
      -- the difference is in the kernel of the pro-`L` quotient
      have hN : (primeKernel L v).Normal := inferInstance
      have hqm : q.1 ∈ primeKernel L v := ⟨q, hq, rfl⟩
      have hqm' : q'.1 ∈ primeKernel L v := ⟨q', hq', rfl⟩
      have hn' : h' y' * q'.1 = w γ * (h' y * q.1) * (w γ)⁻¹ := hn
      have h₁ : (h' y')⁻¹ * (w γ * h' y * (w γ)⁻¹) = q'.1 * (w γ * q.1 * (w γ)⁻¹)⁻¹ := by
        have h₂ : q'.1 = (h' y')⁻¹ * (w γ * (h' y * q.1) * (w γ)⁻¹) := by rw [← hn', inv_mul_cancel_left]
        rw [h₂]
        group
      rw [h₁]
      exact (primeKernel L v).mul_mem hqm' ((primeKernel L v).inv_mem (hN.conj_mem _ hqm _))
  exact ⟨e.trans (Equiv.ofBijective R hR), fun A y ↦ he A (k y)⟩

end Scheme

end SGA.SGA1.ExposeXIII
