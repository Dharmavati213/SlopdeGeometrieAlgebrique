/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.FundamentalGroupFibres
import SGA.SGA1.ExposeXIII.HomotopySequenceShortExact
import SGA.SGA1.ExposeXIII.RigidPrincipalCoverings

/-!
# SGA 1, Exposé XIII, 4.5.2: torsors under a constant group, and homomorphisms

Let `X` be a connected scheme, with a geometric point `a`, and `C` a finite group. A torsor under the constant sheaf `C` is represented by a covering `E` of `X`
(`TorsorModel`). At a point of the fibre of `E`, it gives a homomorphism `π₁(X, a) → C` (`IsMonodromyAt`).

* `exists_isMonodromyAt`: every point of the fibre gives a homomorphism.
* `TorsorModel.exists_conj_of_iso`, `TorsorModel.nonempty_iso`: two torsors are isomorphic if and only if their homomorphisms are conjugate.
* `exists_torsorModel_of_hom`: every continuous homomorphism comes from a torsor.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite PreGaloisCategory IsLocalRing
open AlgebraicGeometry.Scheme (ConstantGroup locConstGroup locConstConstantGroup isSheaf_locConstGroup)
open AlgebraicGeometry.Scheme.ConstantGroup (IsTorsorAction)

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA1.ExposeXIII

section Galois

variable {𝒞 : Type*} [Category 𝒞] {F : 𝒞 ⥤ FintypeCat.{u}} {C Γ : Type*} [Group C] [Group Γ] {Z : 𝒞} {act : C → (Z ⟶ Z)} {h : Γ →* Aut F}

/-- The homomorphism `Θ : Γ → C` gives the action of `Γ` on the point `z` of the fibre: `γ z = Θ(γ)⁻¹ z`. -/
def IsMonodromyAt (act : C → (Z ⟶ Z)) (h : Γ →* Aut F) (z : F.obj Z) (Θ : Γ →* C) : Prop := ∀ γ, h γ • z = F.map (act (Θ γ)⁻¹) z

/-- The group acts simply transitively on a fibre, and the action is compatible with the composition. -/
structure IsFibreTorsor (F : 𝒞 ⥤ FintypeCat.{u}) (act : C → (Z ⟶ Z)) : Prop where
  one : act 1 = 𝟙 Z
  mul (c d : C) : act (c * d) = act d ≫ act c
  exists_map_eq (z z' : F.obj Z) : ∃ c, F.map (act c) z = z'
  eq_one (z : F.obj Z) (c : C) (hc : F.map (act c) z = z) : c = 1

variable (H : IsFibreTorsor F act)

include H

lemma IsFibreTorsor.map_mul (c d : C) (z : F.obj Z) : F.map (act (c * d)) z = F.map (act c) (F.map (act d) z) := by
  rw [H.mul, F.map_comp, FintypeCat.comp_apply]

lemma IsFibreTorsor.map_one (z : F.obj Z) : F.map (act 1) z = z := by
  rw [H.one, F.map_id, FintypeCat.id_apply]

lemma IsFibreTorsor.eq {z : F.obj Z} {c d : C} (hc : F.map (act c) z = F.map (act d) z) : c = d := by
  have h₁ : F.map (act (d⁻¹ * c)) z = z := by rw [H.map_mul, hc, ← H.map_mul, inv_mul_cancel, H.map_one]
  exact (inv_mul_eq_one.1 (H.eq_one z _ h₁)).symm

/-- Every point of the fibre has a homomorphism. -/
lemma exists_isMonodromyAt (z : F.obj Z) : ∃ Θ : Γ →* C, IsMonodromyAt act h z Θ := by
  choose c hc using fun γ : Γ ↦ H.exists_map_eq z (h γ • z)
  have hcomm (γ : Γ) (d : C) (y : F.obj Z) : h γ • F.map (act d) y = F.map (act d) (h γ • y) := mulAction_naturality F (h γ) (act d) y
  refine ⟨{ toFun γ := (c γ)⁻¹, map_one' := ?_, map_mul' := fun γ δ ↦ ?_ }, fun γ ↦ ?_⟩
  · rw [inv_eq_one]
    refine H.eq_one z _ ?_
    rw [hc, _root_.map_one, one_smul]
  · have h₁ : c (γ * δ) = c δ * c γ := H.eq (z := z) (by rw [hc, _root_.map_mul, mul_smul, ← hc δ, hcomm, ← hc γ, ← H.map_mul])
    rw [h₁, mul_inv_rev]
  · change _ = F.map (act (c γ)⁻¹⁻¹) z
    rw [inv_inv, hc]

/-- The homomorphism at another point of the fibre is conjugate. -/
lemma IsMonodromyAt.conj {z : F.obj Z} {Θ : Γ →* C} (hz : IsMonodromyAt act h z Θ) (d : C) {Θ' : Γ →* C} (hΘ : ∀ γ, Θ' γ = d * Θ γ * d⁻¹) :
    IsMonodromyAt act h (F.map (act d) z) Θ' := fun γ ↦ by
  rw [mulAction_naturality, hz γ, hΘ, ← H.map_mul, ← H.map_mul]
  congr 3
  group

/-- A homomorphism given by a point of the fibre is continuous. -/
lemma IsMonodromyAt.continuous [GaloisCategory 𝒞] [FiberFunctor F] [TopologicalSpace C] [DiscreteTopology C] [TopologicalSpace Γ] [IsTopologicalGroup Γ] (hh : Continuous h)
    {z : F.obj Z} {Θ : Γ →* C} (hz : IsMonodromyAt act h z Θ) : Continuous Θ := by
  have h₁ : (Θ.ker : Set Γ) = h ⁻¹' (MulAction.stabilizer (Aut F) z : Set (Aut F)) := by
    ext γ
    change Θ γ = 1 ↔ h γ • z = z
    rw [hz γ]
    exact ⟨fun h₂ ↦ by rw [h₂, inv_one, H.map_one], fun h₂ ↦ inv_eq_one.1 (H.eq_one z _ h₂)⟩
  have h₂ : IsOpen (Θ.ker : Set Γ) := by
    rw [h₁]
    exact (stabilizer_isOpen (Aut F) z).preimage hh
  refine continuous_of_continuousAt_one Θ ?_
  rw [ContinuousAt, _root_.map_one]
  refine Filter.Tendsto.mono_right ?_ (pure_le_nhds _)
  rw [Filter.tendsto_pure]
  exact h₂.mem_nhds (one_mem _)

omit H in
/-- A map which respects the actions sends points to points with the same homomorphism. -/
lemma IsMonodromyAt.map {Z' : 𝒞} {act' : C → (Z' ⟶ Z')} (j : Z ⟶ Z') (hj : ∀ c, act c ≫ j = j ≫ act' c) {z : F.obj Z} {Θ : Γ →* C}
    (hz : IsMonodromyAt act h z Θ) : IsMonodromyAt act' h (F.map j z) Θ := fun γ ↦ by
  rw [mulAction_naturality, hz γ, ← FintypeCat.comp_apply, ← F.map_comp, hj, F.map_comp, FintypeCat.comp_apply]

/-- The homomorphisms of two points of a fibre are conjugate. -/
lemma IsMonodromyAt.exists_conj {z z' : F.obj Z} {Θ Θ' : Γ →* C} (hz : IsMonodromyAt act h z Θ) (hz' : IsMonodromyAt act h z' Θ') :
    ∃ d, ∀ γ, Θ' γ = d * Θ γ * d⁻¹ := by
  obtain ⟨d, hd⟩ := H.exists_map_eq z z'
  refine ⟨d, fun γ ↦ ?_⟩
  have h₁ := hz.conj H d (Θ' := (MulAut.conj d).toMonoidHom.comp Θ) fun _ ↦ rfl
  rw [hd] at h₁
  exact inv_injective (H.eq ((hz' γ).symm.trans (h₁ γ)))

/-- Two objects with points which have the same homomorphism: there is a map which respects the actions and the points. -/
lemma IsFibreTorsor.exists_hom [GaloisCategory 𝒞] [FiberFunctor F] {Z' : 𝒞} {act' : C → (Z' ⟶ Z')} (H' : IsFibreTorsor F act') {z : F.obj Z}
    {z' : F.obj Z'} {Θ : Aut F →* C} (hz : IsMonodromyAt act (MonoidHom.id _) z Θ) (hz' : IsMonodromyAt act' (MonoidHom.id _) z' Θ) :
    ∃ j : Z ⟶ Z', (∀ c, act c ≫ j = j ≫ act' c) ∧ F.map j z = z' := by
  choose c hc using H.exists_map_eq z
  have hcz (d : C) : c (F.map (act d) z) = d := H.eq (hc _)
  let φ : F.obj Z → F.obj Z' := fun y ↦ F.map (act' (c y)) z'
  have hφ (d : C) : φ (F.map (act d) z) = F.map (act' d) z' := by
    change F.map (act' (c _)) z' = _
    rw [hcz]
  let ψ : (functorToAction F).obj Z ⟶ (functorToAction F).obj Z' :=
    { hom := FintypeCat.homMk φ
      comm := fun σ ↦ by
        ext y
        change φ (σ • y) = σ • φ y
        obtain ⟨d, rfl⟩ : ∃ d, F.map (act d) z = y := ⟨c y, hc y⟩
        have h₁ : σ • z = F.map (act (Θ σ)⁻¹) z := hz σ
        have h₂ : σ • z' = F.map (act' (Θ σ)⁻¹) z' := hz' σ
        rw [mulAction_naturality, h₁, ← H.map_mul, hφ, hφ, mulAction_naturality, h₂, ← H'.map_mul] }
  obtain ⟨j, hj⟩ := (functorToAction F).map_surjective ψ
  have hj' (y : F.obj Z) : F.map j y = φ y := congrArg (fun k ↦ k.hom y) hj
  refine ⟨j, fun d ↦ F.map_injective ?_, ?_⟩
  · ext y
    obtain ⟨e, rfl⟩ : ∃ e, F.map (act e) z = y := ⟨c y, hc y⟩
    rw [F.map_comp, F.map_comp, FintypeCat.comp_apply, FintypeCat.comp_apply, hj', hj', ← H.map_mul, hφ, hφ, ← H'.map_mul]
  · have h₁ := hφ 1
    rw [H.map_one, H'.map_one] at h₁
    rw [hj', h₁]

omit H in
/-- Transport along an isomorphism of fibre functors. -/
lemma IsFibreTorsor.of_iso (H : IsFibreTorsor F act) {F' : 𝒞 ⥤ FintypeCat.{u}} (e : F ≅ F') : IsFibreTorsor F' act where
  one := H.one
  mul := H.mul
  exists_map_eq z z' := by
    obtain ⟨c, hc⟩ := H.exists_map_eq (e.inv.app Z z) (e.inv.app Z z')
    refine ⟨c, ?_⟩
    have h₁ := congrArg (e.hom.app Z) hc
    have h₂ (y : F'.obj Z) : e.hom.app Z (e.inv.app Z y) = y := by
      rw [← FintypeCat.comp_apply, e.inv_hom_id_app, FintypeCat.id_apply]
    rw [FunctorToFintypeCat.naturality, h₂, h₂] at h₁
    exact h₁
  eq_one z c hc := H.eq_one (e.inv.app Z z) c (by rw [← FunctorToFintypeCat.naturality, hc])

omit H in
/-- Transport along an isomorphism. -/
lemma IsFibreTorsor.of_objIso (H : IsFibreTorsor F act) {Z' : 𝒞} {act' : C → (Z' ⟶ Z')} (e : Z ≅ Z') (he : ∀ c, act c ≫ e.hom = e.hom ≫ act' c) :
    IsFibreTorsor F act' := by
  have he' (c : C) : act' c = e.inv ≫ act c ≫ e.hom := by rw [he, e.inv_hom_id_assoc]
  have hinv (y : F.obj Z') : F.map e.hom (F.map e.inv y) = y := by
    rw [← FintypeCat.comp_apply, ← F.map_comp, e.inv_hom_id, F.map_id, FintypeCat.id_apply]
  have hF (c : C) (y : F.obj Z') : F.map (act' c) y = F.map e.hom (F.map (act c) (F.map e.inv y)) := by
    rw [he', F.map_comp, F.map_comp, FintypeCat.comp_apply, FintypeCat.comp_apply]
  have hinj : Function.Injective (F.map e.hom) := fun x y h ↦ by
    have h₁ := congrArg (F.map e.inv) h
    rwa [← FintypeCat.comp_apply, ← FintypeCat.comp_apply, ← F.map_comp, e.hom_inv_id, F.map_id, FintypeCat.id_apply, FintypeCat.id_apply] at h₁
  refine ⟨?_, fun c d ↦ ?_, fun y y' ↦ ?_, fun y c hc ↦ ?_⟩
  · rw [he', H.one, Category.id_comp, e.inv_hom_id]
  · rw [he', he', he', H.mul]
    simp
  · obtain ⟨c, hc⟩ := H.exists_map_eq (F.map e.inv y) (F.map e.inv y')
    exact ⟨c, by rw [hF, hc, hinv]⟩
  · refine H.eq_one (F.map e.inv y) c (hinj ?_)
    rw [← hF, hc, hinv]

omit H in
/-- Every continuous homomorphism is given by an object on which the group acts. -/
theorem exists_isFibreTorsor [GaloisCategory 𝒞] [FiberFunctor F] {C : Type u} [Group C] [Finite C] [TopologicalSpace C] [DiscreteTopology C]
    (Θ : Aut F →* C) (hΘ : Continuous Θ) :
    ∃ (Z : 𝒞) (act : C → (Z ⟶ Z)) (z : F.obj Z), IsFibreTorsor F act ∧ IsMonodromyAt act (MonoidHom.id _) z Θ := by
  let _ : MulDistribMulAction (Aut F) C := MulDistribMulAction.compHom C (1 : Aut F →* MulAut C)
  have hsmul (σ : Aut F) (c : C) : σ • c = c := rfl
  have : ContinuousSMul (Aut F) C := ⟨continuous_snd⟩
  let φ : ExposeXI.Z1 (Aut F) C := ⟨Θ, fun σ τ ↦ map_mul Θ σ τ⟩
  obtain ⟨A, hA⟩ := RigidPrincipalObject.exists_cocycle_eq (F := F) (w := (1 : Unit →* Aut F)) φ hΘ fun _ ↦ map_one Θ
  let _ := A.P.act
  have hP := A.P.isPrincipalHomogeneous
  have hpt (σ : Aut F) : σ • A.pt = MulOpposite.op (Θ σ) • A.pt := by
    rw [← hP.op_cocycleAt_smul A.pt σ]
    have h₁ : A.cocycle σ = Θ σ := by
      rw [hA]
    exact congrArg (fun c : C ↦ MulOpposite.op c • A.pt) h₁
  -- the action of the group
  have hex (c : C) : ∃ j : A.P.X ⟶ A.P.X, ∀ x, F.map j x = MulOpposite.op c⁻¹ • x := by
    let ψ : (functorToAction F).obj A.P.X ⟶ (functorToAction F).obj A.P.X :=
      { hom := FintypeCat.homMk fun x : F.obj A.P.X ↦ MulOpposite.op c⁻¹ • x
        comm := fun σ ↦ by
          ext x
          change MulOpposite.op c⁻¹ • σ • (show F.obj A.P.X from x) = σ • MulOpposite.op c⁻¹ • (show F.obj A.P.X from x)
          rw [hP.smul_op_smul, hsmul] }
    obtain ⟨j, hj⟩ := (functorToAction F).map_surjective ψ
    exact ⟨j, fun x ↦ congrArg (fun k ↦ k.hom x) hj⟩
  choose act hact using hex
  have H : IsFibreTorsor F act :=
    { one := F.map_injective (by
        ext x
        refine (hact 1 x).trans ?_
        rw [inv_one, MulOpposite.op_one, one_smul, F.map_id]
        rfl)
      mul := fun c d ↦ F.map_injective (by
        ext x
        refine (hact (c * d) x).trans ?_
        rw [F.map_comp, FintypeCat.comp_apply]
        refine Eq.trans ?_ ((hact c _).trans (congrArg (MulOpposite.op c⁻¹ • ·) (hact d x))).symm
        rw [mul_inv_rev, MulOpposite.op_mul, mul_smul])
      exists_map_eq := fun x y ↦ by
        obtain ⟨c, hc, -⟩ := hP.existsUnique x y
        refine ⟨c⁻¹, (hact c⁻¹ x).trans ?_⟩
        rw [inv_inv]
        exact hc
      eq_one := fun x c hc ↦ by
        have h₁ : MulOpposite.op c⁻¹ • x = x := (hact c x).symm.trans hc
        obtain ⟨e, -, he⟩ := hP.existsUnique x x
        have h₂ : c⁻¹ = e := he _ h₁
        have h₃ : (1 : C) = e := he _ (by
          change MulOpposite.op (1 : C) • x = x
          rw [MulOpposite.op_one, one_smul])
        exact inv_eq_one.1 (h₂.trans h₃.symm) }
  refine ⟨_, act, A.pt, H, fun σ ↦ (hpt σ).trans ?_⟩
  refine Eq.trans ?_ (hact (Θ σ)⁻¹ A.pt).symm
  rw [inv_inv]

end Galois

section Scheme

variable {X : Scheme.{u}} {C : Type u} [Group C]

/-- A covering with an action of the group `C`, which represents a torsor under the constant sheaf `C`. -/
structure TorsorModel (Q : Torsor X.smallEtaleTopology (locConstGroup X C)) where
  /-- The covering. -/
  E : X.Etale
  [finite : IsFinite E.hom]
  /-- The action. -/
  ρ : C → (E ⟶ E)
  isTorsorAction : IsTorsorAction E ρ
  /-- The sections of the torsor. -/
  ε (U : X.Etale) : (U ⟶ E) ≃ Q.obj.obj (op U)
  map_ε ⦃U V : X.Etale⦄ (a : V ⟶ U) (x : U ⟶ E) : Q.obj.map a.op (ε U x) = ε V (a ≫ x)
  ε_rho (U : X.Etale) (x : U ⟶ E) (c : C) : ε U (x ≫ ρ c) = (locConstConstantGroup X C).γ U c • ε U x

attribute [instance] TorsorModel.finite

/-- Every torsor under a finite constant group has a model. -/
theorem nonempty_torsorModel [Finite C] (Q : Torsor X.smallEtaleTopology (locConstGroup X C)) : Nonempty (TorsorModel Q) := by
  obtain ⟨E, hE, ρ, hρ, ε, h₁, h₂⟩ := exists_isTorsorAction (locConstConstantGroup X C) (isSheaf_locConstGroup X C) Q
  exact ⟨⟨E, ρ, hρ, ε, h₁, h₂⟩⟩

/-- A map of finite étale schemes, as a map of coverings. -/
noncomputable def coveringHom {E E' : X.Etale} [IsFinite E.hom] [IsFinite E'.hom] (j : E ⟶ E') : coveringBase E ⟶ coveringBase E' :=
  MorphismProperty.Over.homMk j.left (MorphismProperty.Over.w j) trivial

/-- A map of coverings, as a map of étale schemes. -/
noncomputable def etaleOfCoveringHom {E E' : X.Etale} [IsFinite E.hom] [IsFinite E'.hom] (j : coveringBase E ⟶ coveringBase E') : E ⟶ E' :=
  MorphismProperty.Over.homMk j.left (MorphismProperty.Over.w j)

lemma coveringHom_injective {E E' : X.Etale} [IsFinite E.hom] [IsFinite E'.hom] {j j' : E ⟶ E'} (h : coveringHom j = coveringHom j') : j = j' :=
  MorphismProperty.Over.Hom.ext (congrArg (fun k ↦ k.left) h)

variable {Ω : Type u} [Field Ω] [IsSepClosed Ω] {Q Q' : Torsor X.smallEtaleTopology (locConstGroup X C)}

/-- The group acts simply transitively on the fibre. -/
lemma isFibreTorsor_coveringHom {E : X.Etale} [IsFinite E.hom] {ρ : C → (E ⟶ E)} (hρ : IsTorsorAction E ρ) (a : Spec (.of Ω) ⟶ X) :
    IsFibreTorsor (ExposeV.FEt.fiber Ω a) fun c ↦ coveringHom (ρ c) where
  one := by
    rw [hρ.one]
    rfl
  mul c d := by
    rw [hρ.mul]
    rfl
  exists_map_eq z z' := by
    obtain ⟨c, hc⟩ := exists_comp_rho_eq hρ (ExposeV.FEt.fiberPoint Ω z) (ExposeV.FEt.fiberPoint Ω z')
      ((ExposeV.FEt.fiberPoint_comp Ω z).trans (ExposeV.FEt.fiberPoint_comp Ω z').symm)
    exact ⟨c, ExposeV.FEt.fiber_ext_point Ω ((ExposeV.FEt.fiberPoint_map Ω _ z).trans hc)⟩
  eq_one z c hc := by
    have h₁ := congrArg (ExposeV.FEt.fiberPoint Ω) hc
    rw [ExposeV.FEt.fiberPoint_map] at h₁
    exact eq_one_of_comp_rho_eq hρ _ h₁

namespace TorsorModel

variable (M : TorsorModel Q) (M' : TorsorModel Q')

/-- An isomorphism of torsors gives a map of the models. -/
lemma exists_hom_of_iso (i : Q ≅ Q') : ∃ j : M.E ⟶ M'.E, ∀ c, M.ρ c ≫ j = j ≫ M'.ρ c := by
  let j : M.E ⟶ M'.E := (M'.ε M.E).symm (i.hom.hom.app (op M.E) (M.ε M.E (𝟙 M.E)))
  have hj : M'.ε M.E j = i.hom.hom.app (op M.E) (M.ε M.E (𝟙 M.E)) := Equiv.apply_symm_apply _ _
  refine ⟨j, fun c ↦ (M'.ε M.E).injective ?_⟩
  have h₁ : Q'.obj.map (M.ρ c).op (i.hom.hom.app (op M.E) (M.ε M.E (𝟙 M.E))) = i.hom.hom.app (op M.E) (Q.obj.map (M.ρ c).op (M.ε M.E (𝟙 M.E))) :=
    (NatTrans.naturality_apply i.hom.hom (M.ρ c).op _).symm
  have h₂ : M.ε M.E (M.ρ c) = (locConstConstantGroup X C).γ M.E c • M.ε M.E (𝟙 M.E) := by rw [← M.ε_rho, Category.id_comp]
  rw [M'.ε_rho, ← M'.map_ε, hj, h₁, M.map_ε, Category.comp_id, h₂]
  exact i.hom.map_smul _ _ _

/-- A map of the models which respects the actions gives an isomorphism of torsors. -/
theorem nonempty_iso_of_hom (j : M.E ⟶ M'.E) (hj : ∀ c, M.ρ c ≫ j = j ≫ M'.ρ c) : Nonempty (Q ≅ Q') := by
  let ψ (U : X.Etale) (x : Q.obj.obj (op U)) : Q'.obj.obj (op U) := M'.ε U ((M.ε U).symm x ≫ j)
  have hψ ⦃U V : X.Etale⦄ (a : V ⟶ U) (x : Q.obj.obj (op U)) : Q'.obj.map a.op (ψ U x) = ψ V (Q.obj.map a.op x) := by
    obtain ⟨y, rfl⟩ := (M.ε U).surjective x
    simp only [ψ]
    rw [M'.map_ε, M.map_ε, Equiv.symm_apply_apply, Equiv.symm_apply_apply, Category.assoc]
  have hψc (U : X.Etale) (c : C) (x : Q.obj.obj (op U)) : ψ U ((locConstConstantGroup X C).γ U c • x) = (locConstConstantGroup X C).γ U c • ψ U x := by
    obtain ⟨y, rfl⟩ := (M.ε U).surjective x
    simp only [ψ]
    rw [← M.ε_rho, Equiv.symm_apply_apply, Equiv.symm_apply_apply, Category.assoc, hj, ← Category.assoc, M'.ε_rho]
  let φ : Q ⟶ Q' :=
    { hom :=
        { app U := ↾ψ U.unop
          naturality U V a := by
            ext x
            exact (hψ a.unop x).symm }
      map_smul := by
        rintro ⟨U⟩ g x
        change ψ U (g • x) = g • ψ U x
        refine Scheme.eq_of_etaleAgreementLocus_eq_univ (F := Q'.toSheaf) fun u ↦ ?_
        obtain ⟨V, a, c, ⟨v, hv⟩, hc⟩ := (locConstConstantGroup X C).exists_local U g u
        refine ⟨V, a, v, ?_, hv⟩
        change Q'.obj.map a.op (ψ U (g • x)) = Q'.obj.map a.op (g • ψ U x)
        rw [hψ, Torsor.map_smul', Torsor.map_smul', hc, hψc, hψ] }
  exact ⟨asIso φ⟩

variable [ConnectedSpace X] {a : Spec (.of Ω) ⟶ X}

omit [ConnectedSpace X] in
/-- The homomorphisms of two isomorphic torsors are conjugate. -/
theorem exists_conj_of_iso (i : Q ≅ Q') {z : (ExposeV.FEt.fiber Ω a).obj (coveringBase M.E)} {z' : (ExposeV.FEt.fiber Ω a).obj (coveringBase M'.E)}
    {Γ : Type*} [Group Γ] {h : Γ →* FundamentalGroup a} {Θ Θ' : Γ →* C}
    (hz : IsMonodromyAt (fun c ↦ coveringHom (M.ρ c)) h z Θ) (hz' : IsMonodromyAt (fun c ↦ coveringHom (M'.ρ c)) h z' Θ') :
    ∃ d, ∀ γ, Θ' γ = d * Θ γ * d⁻¹ := by
  obtain ⟨j, hj⟩ := M.exists_hom_of_iso M' i
  have h₁ : IsMonodromyAt (fun c ↦ coveringHom (M'.ρ c)) h ((ExposeV.FEt.fiber Ω a).map (coveringHom j) z) Θ :=
    hz.map (coveringHom j) fun c ↦ congrArg coveringHom (hj c)
  exact h₁.exists_conj (isFibreTorsor_coveringHom M'.isTorsorAction a) hz'

/-- Two torsors whose homomorphisms are conjugate are isomorphic. -/
theorem nonempty_iso {z : (ExposeV.FEt.fiber Ω a).obj (coveringBase M.E)} {z' : (ExposeV.FEt.fiber Ω a).obj (coveringBase M'.E)}
    {Θ Θ' : FundamentalGroup a →* C} (hz : IsMonodromyAt (fun c ↦ coveringHom (M.ρ c)) (MonoidHom.id _) z Θ)
    (hz' : IsMonodromyAt (fun c ↦ coveringHom (M'.ρ c)) (MonoidHom.id _) z' Θ') (hΘ : ∃ d, ∀ γ, Θ' γ = d * Θ γ * d⁻¹) : Nonempty (Q ≅ Q') := by
  obtain ⟨d, hd⟩ := hΘ
  have hM := isFibreTorsor_coveringHom M.isTorsorAction a
  have h₁ := hz.conj hM d hd
  obtain ⟨j, hj, -⟩ := hM.exists_hom (isFibreTorsor_coveringHom M'.isTorsorAction a) h₁ hz'
  refine M.nonempty_iso_of_hom M' (etaleOfCoveringHom j) fun c ↦ coveringHom_injective ?_
  exact hj c

end TorsorModel

section Points

variable {V : X.Etale} [IsFinite V.hom] {ρ : C → (V ⟶ V)}

omit [IsSepClosed Ω] in
/-- The action on a fibre, on geometric points. -/
lemma IsFibreTorsor.exists_comp_eq {a : Spec (.of Ω) ⟶ X} (H : IsFibreTorsor (ExposeV.FEt.fiber Ω a) fun c ↦ coveringHom (ρ c))
    (t t' : Spec (.of Ω) ⟶ V.left) (ht : t ≫ V.hom = a) (ht' : t' ≫ V.hom = a) : ∃ c, t ≫ (ρ c).left = t' := by
  obtain ⟨z, hz⟩ := exists_fiberPoint_eq (E := coveringBase V) t ht
  obtain ⟨z', hz'⟩ := exists_fiberPoint_eq (E := coveringBase V) t' ht'
  obtain ⟨c, hc⟩ := H.exists_map_eq z z'
  have h₁ := congrArg (ExposeV.FEt.fiberPoint _) hc
  rw [ExposeV.FEt.fiberPoint_map, hz, hz'] at h₁
  exact ⟨c, h₁⟩

omit [IsSepClosed Ω] in
/-- The action on a fibre is free, on geometric points. -/
lemma IsFibreTorsor.eq_one_of_comp_eq {a : Spec (.of Ω) ⟶ X} (H : IsFibreTorsor (ExposeV.FEt.fiber Ω a) fun c ↦ coveringHom (ρ c))
    (t : Spec (.of Ω) ⟶ V.left) (ht : t ≫ V.hom = a) (c : C) (hc : t ≫ (ρ c).left = t) : c = 1 := by
  obtain ⟨z, hz⟩ := exists_fiberPoint_eq (E := coveringBase V) t ht
  refine H.eq_one z c (ExposeV.FEt.fiber_ext_point _ ?_)
  rw [ExposeV.FEt.fiberPoint_map, hz]
  exact hc

variable [ConnectedSpace X]

/-- If the group acts simply transitively on one fibre, then it acts so on all the fibres. -/
lemma IsFibreTorsor.change {a : Spec (.of Ω) ⟶ X} (H : IsFibreTorsor (ExposeV.FEt.fiber Ω a) fun c ↦ coveringHom (ρ c)) {Ω' : Type u} [Field Ω']
    [IsSepClosed Ω'] (w : Spec (.of Ω') ⟶ X) : IsFibreTorsor (ExposeV.FEt.fiber Ω' w) fun c ↦ coveringHom (ρ c) := by
  obtain ⟨e⟩ := nonempty_path a w
  exact H.of_iso e

/-- All the fibres of a covering have points, if one has. -/
lemma exists_point_of_fiber {a : Spec (.of Ω) ⟶ X} (z₀ : (ExposeV.FEt.fiber Ω a).obj (coveringBase V)) {Ω' : Type u} [Field Ω']
    [IsSepClosed Ω'] (w : Spec (.of Ω') ⟶ X) : ∃ t : Spec (.of Ω') ⟶ V.left, t ≫ V.hom = w := by
  obtain ⟨e⟩ := nonempty_path a w
  exact ⟨_, ExposeV.FEt.fiberPoint_comp Ω' (e.hom.app _ z₀)⟩

/-- If the group acts simply transitively on one fibre of a covering of a connected scheme, then the covering is a torsor. -/
theorem isTorsorAction_of_isFibreTorsor (a : Spec (.of Ω) ⟶ X) (H : IsFibreTorsor (ExposeV.FEt.fiber Ω a) fun c ↦ coveringHom (ρ c))
    (z₀ : (ExposeV.FEt.fiber Ω a).obj (coveringBase V)) : IsTorsorAction V ρ where
  one := coveringHom_injective H.one
  mul c d := coveringHom_injective (H.mul c d)
  exists_local {U} x y u := by
    let w : Spec (.of (AlgebraicClosure (U.left.residueField u))) ⟶ U.left := ExposeV.geometricPointAt U.left u
    have hx : x.left ≫ V.hom = U.hom := MorphismProperty.Over.w x
    have hy : y.left ≫ V.hom = U.hom := MorphismProperty.Over.w y
    obtain ⟨c, hc⟩ := (H.change (w ≫ U.hom)).exists_comp_eq (w ≫ x.left) (w ≫ y.left) (by rw [Category.assoc, hx]) (by rw [Category.assoc, hy])
    obtain ⟨V', b, ⟨v, hv⟩, hb⟩ := exists_comp_eq_of_agree y (x ≫ ρ c) w (hc.symm.trans (Category.assoc _ _ _)) (IsLocalRing.closedPoint _)
    exact ⟨V', b, c, ⟨v, hv.trans ((Scheme.Hom.comp_apply _ _ _).trans (Scheme.fromSpecResidueField_apply u _))⟩, hb⟩
  eq_one {U} u x c h := by
    let w : Spec (.of (AlgebraicClosure (U.left.residueField u))) ⟶ U.left := ExposeV.geometricPointAt U.left u
    have hx : x.left ≫ V.hom = U.hom := MorphismProperty.Over.w x
    have hc : x.left ≫ (ρ c).left = x.left := congrArg (fun k ↦ k.left) h
    exact (H.change (w ≫ U.hom)).eq_one_of_comp_eq (w ≫ x.left) (by rw [Category.assoc, hx]) c (by rw [Category.assoc, hc])
  surjective := ⟨fun x ↦ by
    obtain ⟨t, ht⟩ := exists_point_of_fiber z₀ (ExposeV.geometricPointAt X x)
    refine ⟨t (IsLocalRing.closedPoint _), ?_⟩
    refine (Scheme.Hom.comp_apply _ _ _).symm.trans ((congr($ht (IsLocalRing.closedPoint _))).trans ?_)
    exact (Scheme.Hom.comp_apply _ _ _).trans (Scheme.fromSpecResidueField_apply x _)⟩

end Points

omit [IsSepClosed Ω] in
/-- A covering with an action, as an étale scheme with an action. -/
lemma exists_etale_of_isFibreTorsor {a : Spec (.of Ω) ⟶ X} {V : FEt X} {act : C → (V ⟶ V)} (H : IsFibreTorsor (ExposeV.FEt.fiber Ω a) act)
    {z : (ExposeV.FEt.fiber Ω a).obj V} {Θ : FundamentalGroup a →* C} (hz : IsMonodromyAt act (MonoidHom.id _) z Θ) :
    ∃ (E : X.Etale) (_ : IsFinite E.hom) (ρ : C → (E ⟶ E)) (z' : (ExposeV.FEt.fiber Ω a).obj (coveringBase E)),
      IsFibreTorsor (ExposeV.FEt.fiber Ω a) (fun c ↦ coveringHom (ρ c)) ∧ IsMonodromyAt (fun c ↦ coveringHom (ρ c)) (MonoidHom.id _) z' Θ := by
  have hV : IsFinite (fEtObj V).hom := V.prop.1
  let ρ (c : C) : fEtObj V ⟶ fEtObj V := MorphismProperty.Over.homMk (act c).left (MorphismProperty.Over.w (act c))
  let e : V ≅ coveringBase (fEtObj V) := MorphismProperty.Over.isoMk (Iso.refl _) (Category.id_comp _)
  have he (c : C) : act c ≫ e.hom = e.hom ≫ coveringHom (ρ c) :=
    MorphismProperty.Over.Hom.ext ((Category.comp_id _).trans (Category.id_comp _).symm)
  exact ⟨fEtObj V, hV, ρ, (ExposeV.FEt.fiber Ω a).map e.hom z, H.of_objIso e he, hz.map e.hom he⟩

/-- The model of the torsor given by a covering with an action of the group. -/
noncomputable def torsorModelOfAction {E : X.Etale} [IsFinite E.hom] {ρ : C → (E ⟶ E)} (hρ : IsTorsorAction E ρ) :
    TorsorModel ((locConstConstantGroup X C).torsor hρ (isSheaf_locConstGroup X C)) where
  E := E
  ρ := ρ
  isTorsorAction := hρ
  ε _ := Equiv.refl _
  map_ε _ _ _ _ := rfl
  ε_rho U x c := by
    have h₁ := ConstantGroup.torsor_rel (γ := locConstConstantGroup X C) hρ (isSheaf_locConstGroup X C) ((locConstConstantGroup X C).γ U c) x
    refine ConstantGroup.Rel.unique_right (γ := locConstConstantGroup X C) (ρ := ρ) (y := x ≫ ρ c) (fun u ↦ ?_) h₁
    exact ⟨U, 𝟙 U, c, ⟨u, rfl⟩, by rw [op_id, CategoryTheory.Functor.map_id]; rfl, by rw [Category.id_comp]⟩

/-- Every continuous homomorphism `π₁(X, a) → C` comes from a torsor under the constant sheaf `C`. -/
theorem exists_torsorModel_of_hom [Finite C] [ConnectedSpace X] [TopologicalSpace C] [DiscreteTopology C] (a : Spec (.of Ω) ⟶ X)
    (Θ : FundamentalGroup a →* C) (hΘ : Continuous Θ) :
    ∃ (Q : Torsor X.smallEtaleTopology (locConstGroup X C)) (M : TorsorModel Q) (z : (ExposeV.FEt.fiber Ω a).obj (coveringBase M.E)),
      IsMonodromyAt (fun c ↦ coveringHom (M.ρ c)) (MonoidHom.id _) z Θ := by
  obtain ⟨V, act, z, H, hz⟩ := exists_isFibreTorsor Θ hΘ
  obtain ⟨E, hE, ρ, z', H', hz'⟩ := exists_etale_of_isFibreTorsor H hz
  exact ⟨_, torsorModelOfAction (isTorsorAction_of_isFibreTorsor a H' z'), z', hz'⟩

end Scheme

end SGA.SGA1.ExposeXIII
