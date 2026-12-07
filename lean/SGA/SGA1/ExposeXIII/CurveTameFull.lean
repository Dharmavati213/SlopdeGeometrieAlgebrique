/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeX.UniverseReduction
import SGA.SGA1.ExposeXIII.CurveTameCharP
import SGA.SGA1.ExposeXIII.TameKernelSpecialization

/-!
# SGA 1, XIII.2.12: the tame fundamental group of a curve, over a discrete valuation ring

Let `A` be a strictly henselian discrete valuation ring of characteristic `0`, `f : X ⟶ Spec A` a proper smooth relative curve with connected geometric fibres, and `U` the
complement of disjoint sections.

* `TameCurveFundamentalGroupConclusion`: the conclusion of XIII.2.12, as SGA states it, for one curve.
* `tameKernel_le_proLKernel`: coverings of `U` whose group has order prime to the residue characteristics are tame.
* `tameCurveFundamentalGroupConclusion_of_geometricFibre`: if the geometric generic fibre has a presentation as in XIII.2.12 ("in other words"), then the conclusion of XIII.2.12 for
  the tame fundamental group holds for the closed fibre.

Proof, as in SGA. The maps `π₁(U_η) → π₁^tame(U) ← π₁^tame(U_s)` are surjective, and bijective (XIII 2.10 for tame fundamental groups, `TameKernelSpecialization`). So the generators
of `π₁(U_η)` give generators of `π₁^tame(U_s)`. The rest is as for `π₁^{p'}` (`CurveTameLiftTransfer`).
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite IsLocalRing PreGaloisCategory
open AlgebraicGeometry.Scheme (locConstGroup isSheaf_locConstGroup)
open scoped Pointwise

namespace SGA.SGA1.ExposeXIII

open ExposeV AffineLineChart LoopInertia

section Groups

variable {Γ Γ₀ : Type*} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ] [T2Space Γ] [Group Γ₀] [TopologicalSpace Γ₀] [IsTopologicalGroup Γ₀]
  [CompactSpace Γ₀] {ψ : Γ₀ →* Γ} (hψ : Continuous ψ) {M : Subgroup Γ} [M.Normal] (hM : IsClosed (M : Set Γ))

include hψ hM in
omit [IsTopologicalGroup Γ₀] in
/-- The image of a closed subgroup, together with a closed normal subgroup, is closed. -/
lemma isClosed_map_sup {C : Subgroup Γ₀} (hC : IsClosed (C : Set Γ₀)) : IsClosed ((C.map ψ ⊔ M : Subgroup Γ) : Set Γ) := by
  have h₁ : ((C.map ψ ⊔ M : Subgroup Γ) : Set Γ) = (ψ '' (C : Set Γ₀)) * (M : Set Γ) := Subgroup.mul_normal _ _
  rw [h₁]
  exact ((hC.isCompact.image hψ).mul hM.isCompact).isClosed

include hψ hM in
/-- Two subgroups of `Γ₀` have the same closure modulo the inverse image of `M`, if their images have the same closure modulo `M`. -/
lemma topologicalClosure_sup_eq_of_map {N : Subgroup Γ₀} (hN : N = M.comap ψ) {B B' : Subgroup Γ₀}
    (h : (B.map ψ ⊔ M).topologicalClosure = (B'.map ψ ⊔ M).topologicalClosure) : (B ⊔ N).topologicalClosure = (B' ⊔ N).topologicalClosure := by
  have key (B : Subgroup Γ₀) (δ : Γ₀) : δ ∈ (B ⊔ N).topologicalClosure ↔ ψ δ ∈ (B.map ψ ⊔ M).topologicalClosure := by
    constructor
    · intro hδ
      have h₁ : (B ⊔ N).topologicalClosure ≤ ((B.map ψ ⊔ M).topologicalClosure).comap ψ := by
        refine Subgroup.topologicalClosure_minimal _ (sup_le ?_ ?_) ((Subgroup.isClosed_topologicalClosure _).preimage hψ)
        · exact fun b hb ↦ Subgroup.le_topologicalClosure _ (Subgroup.mem_sup_left ⟨b, hb, rfl⟩)
        · rw [hN]
          exact fun b hb ↦ Subgroup.le_topologicalClosure _ (Subgroup.mem_sup_right hb)
      exact h₁ hδ
    · intro hδ
      have h₁ : (B.map ψ ⊔ M).topologicalClosure ≤ (B ⊔ N).topologicalClosure.map ψ ⊔ M := by
        refine Subgroup.topologicalClosure_minimal _ (sup_le_sup_right (Subgroup.map_mono (le_sup_left.trans (Subgroup.le_topologicalClosure _))) M) ?_
        exact isClosed_map_sup hψ hM (Subgroup.isClosed_topologicalClosure _)
      obtain ⟨_, ⟨δ', hδ', rfl⟩, μ, hμ, hδμ⟩ := Subgroup.mem_sup_of_normal_right.1 (h₁ hδ)
      have h₂ : δ'⁻¹ * δ ∈ N := by
        rw [hN, Subgroup.mem_comap, map_mul, map_inv, ← hδμ, inv_mul_cancel_left]
        exact hμ
      have h₃ := mul_mem hδ' (Subgroup.le_topologicalClosure (B ⊔ N) (Subgroup.mem_sup_right h₂))
      rwa [mul_inv_cancel_left] at h₃
  ext δ
  rw [key, key, h]

omit [IsTopologicalGroup Γ₀] [CompactSpace Γ₀] [CompactSpace Γ] [T2Space Γ] [M.Normal] in
include hψ in
/-- The images of two subgroups with the same closure have the same closure modulo `M`. -/
lemma topologicalClosure_map_sup_eq [IsTopologicalGroup Γ₀] {B B' : Subgroup Γ₀} (h : B.topologicalClosure = B'.topologicalClosure) :
    (B.map ψ ⊔ M).topologicalClosure = (B'.map ψ ⊔ M).topologicalClosure := by
  have key (B B' : Subgroup Γ₀) (h : B.topologicalClosure = B'.topologicalClosure) : (B.map ψ ⊔ M).topologicalClosure ≤ (B'.map ψ ⊔ M).topologicalClosure := by
    refine Subgroup.topologicalClosure_minimal _ (sup_le ?_ (le_sup_right.trans (Subgroup.le_topologicalClosure _))) (Subgroup.isClosed_topologicalClosure _)
    rintro _ ⟨b, hb, rfl⟩
    have h₁ : B'.topologicalClosure ≤ ((B'.map ψ ⊔ M).topologicalClosure).comap ψ :=
      Subgroup.topologicalClosure_minimal _ (fun b hb ↦ Subgroup.le_topologicalClosure _ (Subgroup.mem_sup_left ⟨b, hb, rfl⟩))
        ((Subgroup.isClosed_topologicalClosure _).preimage hψ)
    exact h₁ (h ▸ Subgroup.le_topologicalClosure B hb)
  exact le_antisymm (key B B' h) (key B' B h.symm)

end Groups

section Kernel

variable {X S : Scheme.{u}} {p : X ⟶ S} {U : X.Opens} {Ω Ω' : Type u} [Field Ω] [IsSepClosed Ω] [Field Ω'] [IsSepClosed Ω']

/-- The kernel of `π₁(U) → π₁^tame(U)` does not depend on the base point. -/
lemma mem_tameKernel_path {ξ : Spec (.of Ω) ⟶ (U : Scheme.{u})} {ξ' : Spec (.of Ω') ⟶ (U : Scheme.{u})} (δ : etalePaths Ω Ω' ξ ξ') {γ : etaleFundamentalGroup Ω ξ}
    (hγ : γ ∈ tameKernel p U ξ) : etaleFundamentalGroup.continuousMulEquivOfPath Ω Ω' δ γ ∈ tameKernel p U ξ' := by
  rw [tameKernel]
  simp only [Subgroup.mem_iInf]
  intro E hE e
  have h₁ : γ • δ.inv.app E e = δ.inv.app E e := tameKernel_le_stabilizer p U ξ E hE _ hγ
  have h₂ : etaleFundamentalGroup.continuousMulEquivOfPath Ω Ω' δ γ • e = δ.hom.app E (γ • δ.inv.app E e) := rfl
  rw [MulAction.mem_stabilizer_iff, h₂, h₁]
  exact FintypeCat.inv_hom_id_apply (δ.app E) e

/-- The kernel of `π₁(U) → π₁^tame(U)` is a normal subgroup. -/
lemma normal_tameKernel_opens (p : X ⟶ S) (U : X.Opens) (ξ : Spec (.of Ω) ⟶ (U : Scheme.{u})) : (tameKernel p U ξ).Normal :=
  ⟨fun γ hγ g ↦ by
    rw [← continuousMulEquivOfPath_self_apply]
    exact mem_tameKernel_path (g : etalePaths Ω Ω ξ ξ) hγ⟩

/-- The kernel of `π₁(U) → π₁^tame(U)` is closed. -/
lemma isClosed_tameKernel_opens (p : X ⟶ S) (U : X.Opens) (ξ : Spec (.of Ω) ⟶ (U : Scheme.{u})) :
    IsClosed (tameKernel p U ξ : Set (etaleFundamentalGroup Ω ξ)) := by
  simp only [tameKernel, Subgroup.coe_iInf]
  refine isClosed_iInter fun E ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun s ↦ ?_
  exact Subgroup.isClosed_of_isOpen _ (stabilizer_isOpen (Aut (FEt.fiber Ω ξ)) s)

/-- XIII 2.3 b): coverings of `U` whose group has order prime to the residue characteristics of `S` are tame. -/
theorem tameKernel_le_proLKernel [ConnectedSpace U] (hY : IsNormalCrossingsSupport p (U : Set X)ᶜ) (ξ : Spec (.of Ω) ⟶ (U : Scheme.{u})) :
    tameKernel p U ξ ≤ proLKernel (primesInvertibleOn S) (etaleFundamentalGroup Ω ξ) := by
  intro γ hγ
  rw [mem_proLKernel]
  intro D hD hDo hDL
  obtain ⟨Q, hQ, hQL, hstab⟩ := exists_isGalois_stabilizer_eq ξ D hD hDo hDL
  have hfin : Finite (Aut Q) := hQL.1
  have hdvr (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (s : Spec (.of Ω) ⟶ S) (y : ↥(pullback p s)) (hy : IsMaximalPointOf ((pullback.fst p s) ⁻¹' (U : Set X)ᶜ) y) :=
    normalCrossingsLocalRingStatement p (U : Set X)ᶜ hY Ω s y hy.1 hy.2
  have hQt : IsTamelyRamifiedCovering p (U : Set X)ᶜ U (fEtObj Q) :=
    isTamelyRamifiedSheaf_of_torsor (isSheaf_locConstGroup (U : Scheme.{u}) (Aut Q)) hdvr (isTamelyRamifiedSheaf_locConstGroup hY (Aut Q))
      (isPrimeToResidueChars_locConstGroup (Aut Q) hQL) (galoisTorsor Q)
  obtain ⟨q⟩ := nonempty_fiber_of_isConnected (FEt.fiber Ω ξ) Q
  have h₁ : γ ∈ MulAction.stabilizer (etaleFundamentalGroup Ω ξ) q := tameKernel_le_stabilizer p U ξ Q hQt q hγ
  exact (hstab q).le h₁

end Kernel

section Conclusion

/-- The conclusion of XIII.2.12, as SGA states it, for one curve `f : X ⟶ Spec k`, a number `g`, points `a₁, …, aₙ`, and the open part `U`. It is the conclusion of
`TameCurveFundamentalGroupStatement`. -/
def TameCurveFundamentalGroupConclusion {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) (g n : ℕ) (a : Fin n → X) (U : X.Opens) (Ω : Type u) [Field Ω]
    [IsSepClosed Ω] (ξ : Spec (.of Ω) ⟶ (U : Scheme.{u})) : Prop :=
  ∃ (x y : Fin g → etaleFundamentalGroup Ω ξ) (σ : Fin n → etaleFundamentalGroup Ω ξ),
    surfaceWord x y σ ∈ tameKernel f U ξ ∧
    Dense ((Subgroup.closure (Set.range x ∪ Set.range y ∪ Set.range σ) ⊔ tameKernel f U ξ : Subgroup (etaleFundamentalGroup Ω ξ)) : Set (etaleFundamentalGroup Ω ξ)) ∧
    (∀ j, ∃ (Ω₀ : Type u) (_ : Field Ω₀) (_ : IsSepClosed Ω₀) (xb : Spec (.of Ω₀) ⟶ X) (H : Subgroup (etaleFundamentalGroup Ω ξ)),
      xb.imagePoint = a j ∧ IsInertiaSubgroupAt U xb ξ H ∧
      (H ⊔ tameKernel f U ξ).topologicalClosure = (Subgroup.zpowers (σ j) ⊔ tameKernel f U ξ).topologicalClosure) ∧
    ∀ (G : Type u) [Group G] [TopologicalSpace G] [DiscreteTopology G], IsLGroup (primesDifferentFrom (ringChar k)) G →
      ∀ (x' y' : Fin g → G) (σ' : Fin n → G), surfaceWord x' y' σ' = 1 → Subgroup.closure (Set.range x' ∪ Set.range y' ∪ Set.range σ') = ⊤ →
        ∃ φ : ContinuousMonoidHom (etaleFundamentalGroup Ω ξ) G, tameKernel f U ξ ≤ (φ : etaleFundamentalGroup Ω ξ →* G).ker ∧ ⇑φ ∘ x = x' ∧ ⇑φ ∘ y = y' ∧ ⇑φ ∘ σ = σ'

end Conclusion

section Transfer

variable {A : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [HenselianLocalRing A] [IsSepClosed (ResidueField A)] [CharZero A] {X : Scheme.{u}}
  {f : X ⟶ Spec (.of A)} [IsProper f] [SmoothOfRelativeDimension 1 f] [GeometricallyConnected f] {n : ℕ} {s : Fin n → (Spec (.of A) ⟶ X)}
  (hs : ∀ j, s j ≫ f = 𝟙 _) (hinj : Function.Injective fun j ↦ s j (closedPoint A)) {U : X.Opens} (hU : (U : Set X) = (⋃ j, Set.range (s j))ᶜ)
  -- the closed fibre
  {k : Type u} [Field k] [IsAlgClosed k] {φ₀ : A →+* k} [IsLocalHom φ₀] {X₀ : Scheme.{u}} {e₀ : X₀ ⟶ X} {f₀ : X₀ ⟶ Spec (.of k)}
  (sq₀ : IsPullback e₀ f₀ f (Spec.map (CommRingCat.ofHom φ₀))) {x₀ : Fin n → (Spec (.of k) ⟶ X₀)} (hx₀ : ∀ j, x₀ j ≫ f₀ = 𝟙 _)
  (hxe₀ : ∀ j, x₀ j ≫ e₀ = Spec.map (CommRingCat.ofHom φ₀) ≫ s j)
  -- the geometric generic fibre
  {K : Type u} [Field K] [IsAlgClosed K] [CharZero K] {φ₁ : A →+* K} {X₁ : Scheme.{u}} {e₁ : X₁ ⟶ X} {f₁ : X₁ ⟶ Spec (.of K)}
  (sq₁ : IsPullback e₁ f₁ f (Spec.map (CommRingCat.ofHom φ₁))) {x₁ : Fin n → (Spec (.of K) ⟶ X₁)} (hx₁ : ∀ j, x₁ j ≫ f₁ = 𝟙 _)
  (hxe₁ : ∀ j, x₁ j ≫ e₁ = Spec.map (CommRingCat.ofHom φ₁) ≫ s j)

include hs hinj hU sq₀ hx₀ hxe₀ sq₁ hx₁ hxe₁ in
/-- **XIII.2.12, from the generic fibre to the closed fibre, for the tame fundamental group.** Let `A` be a strictly henselian discrete valuation ring of characteristic `0`,
`f : X ⟶ Spec A` a proper smooth relative curve with connected geometric fibres, and `U` the complement of disjoint sections. If the conclusion of XIII.2.12 holds for the geometric
generic fibre of `U` (which has characteristic `0`, so all coverings are tame), then it holds for the closed fibre. -/
theorem tameCurveFundamentalGroupConclusion_of_geometricFibre {g : ℕ} {Ω₁ : Type u} [Field Ω₁] [IsSepClosed Ω₁] {ξ₁ : Spec (.of Ω₁) ⟶ (e₁ ⁻¹ᵁ U : Scheme.{u})}
    (h : TameCurvePrimeToPConclusion K X₁ g n (fun j ↦ x₁ j (closedPoint K)) (e₁ ⁻¹ᵁ U) Ω₁ ξ₁) {Ω₀ : Type u} [Field Ω₀] [IsSepClosed Ω₀]
    (ξ₀ : Spec (.of Ω₀) ⟶ (e₀ ⁻¹ᵁ U : Scheme.{u})) :
    TameCurveFundamentalGroupConclusion f₀ g n (fun j ↦ x₀ j (closedPoint k)) (e₀ ⁻¹ᵁ U) Ω₀ ξ₀ := by
  have hsm : Smooth f := SmoothOfRelativeDimension.smooth 1 f
  have hstrict : IsStrictlyHenselian (CommRingCat.of A) := { toHenselianLocalRing := ‹HenselianLocalRing A›, isSepClosed_residueField := inferInstance }
  have hY : IsNormalCrossingsSupport f (U : Set X)ᶜ := isNormalCrossingsSupport_sections f hs hinj hU
  have hX : (U : Set X) = ((U : Set X)ᶜ)ᶜ := (compl_compl _).symm
  have hnoeth : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have hconn : GeometricallyConnected (U.ι ≫ f) := geometricallyConnected_of_isNormalCrossingsSupport hY hX
  have hsq₀ : IsPullback (e₀ ∣_ U) ((e₀ ⁻¹ᵁ U).ι ≫ f₀) (U.ι ≫ f) (Spec.map (CommRingCat.ofHom φ₀)) := (isPullback_morphismRestrict e₀ U).paste_vert sq₀
  have hsq₁ : IsPullback (e₁ ∣_ U) ((e₁ ⁻¹ᵁ U).ι ≫ f₁) (U.ι ≫ f) (Spec.map (CommRingCat.ofHom φ₁)) := (isPullback_morphismRestrict e₁ U).paste_vert sq₁
  have hc₀ : ConnectedSpace (e₀ ⁻¹ᵁ U : Scheme.{u}) := GeometricallyConnected.geometrically_connectedSpace (f := U.ι ≫ f) _ _ _ hsq₀
  have hc₁ : ConnectedSpace (e₁ ⁻¹ᵁ U : Scheme.{u}) := GeometricallyConnected.geometrically_connectedSpace (f := U.ι ≫ f) _ _ _ hsq₁
  have hconnA : ConnectedSpace ↥(Spec (.of A)) := inferInstanceAs (ConnectedSpace (PrimeSpectrum A))
  have hsmU : Smooth (U.ι ≫ f) := inferInstance
  have hopen : UniversallyOpen (U.ι ≫ f) := inferInstance
  have hcU : ConnectedSpace (U : Scheme.{u}) := GeometricallyConnected.connectedSpace (U.ι ≫ f) (U.ι ≫ f).isOpenMap
  have hloc : IsLocalHom (CommRingCat.ofHom φ₀).hom := ‹IsLocalHom φ₀›
  choose W hW hsW τ hUW hτ using fun j ↦ exists_chart_compl_sections f hs hinj hU j
  have hL : primesInvertibleOn (Spec (.of A)) = primesDifferentFrom (ringChar k) := primesInvertibleOn_spec_eq A φ₀
  set L := primesDifferentFrom (ringChar k) with hLdef
  have hLK : L ⊆ primesDifferentFrom (ringChar K) := fun ℓ hℓ ↦ ⟨hℓ.1, by rw [ringChar.eq_zero]; exact hℓ.1.ne_zero⟩
  -- the maps of fundamental groups
  obtain ⟨δ⟩ := etalePaths.nonempty Ω₁ Ω₀ (ξ₁ ≫ e₁ ∣_ U) (ξ₀ ≫ e₀ ∣_ U)
  let E : etaleFundamentalGroup Ω₁ (ξ₁ ≫ e₁ ∣_ U) ≃ₜ* etaleFundamentalGroup Ω₀ (ξ₀ ≫ e₀ ∣_ U) := etaleFundamentalGroup.continuousMulEquivOfPath Ω₁ Ω₀ δ
  let ψ₁ : etaleFundamentalGroup Ω₁ ξ₁ →* etaleFundamentalGroup Ω₀ (ξ₀ ≫ e₀ ∣_ U) := E.toMulEquiv.toMonoidHom.comp (etaleFundamentalGroup.map Ω₁ (e₁ ∣_ U) ξ₁)
  have hψ₁ : Continuous ψ₁ := E.continuous.comp (etaleFundamentalGroup.continuous_map Ω₁ (e₁ ∣_ U) ξ₁)
  have hb₁ : Function.Bijective (proLMap L ψ₁ hψ₁) := by
    have h₁ := bijective_proLMap_geometricFibre_compl_sections hs hinj hU sq₁ ξ₁
    rw [hL] at h₁
    exact bijective_proLMap_comp h₁ (bijective_proLMap_of_continuousMulEquiv (L := L) E E.continuous) hψ₁ fun _ ↦ rfl
  let ψ₂ := etaleFundamentalGroup.map Ω₀ (e₀ ∣_ U) ξ₀
  have hψ₂ : Continuous ψ₂ := etaleFundamentalGroup.continuous_map Ω₀ (e₀ ∣_ U) ξ₀
  have hb₂ : Function.Bijective (proLMap L ψ₂ hψ₂) := by
    have h₁ := bijective_proLMap_closedFibre_compl_sections hs hinj hU sq₀ ξ₀
    rw [hL] at h₁
    exact h₁
  -- the kernels of the maps to the tame fundamental groups
  let M := tameKernel f U (ξ₀ ≫ e₀ ∣_ U)
  let N₀ := tameKernel f₀ (e₀ ⁻¹ᵁ U) ξ₀
  have hMc : IsClosed (M : Set (etaleFundamentalGroup Ω₀ (ξ₀ ≫ e₀ ∣_ U))) := isClosed_tameKernel_opens f U (ξ₀ ≫ e₀ ∣_ U)
  have hMn : M.Normal := normal_tameKernel_opens f U (ξ₀ ≫ e₀ ∣_ U)
  have hN₀ : N₀ = M.comap ψ₂ := le_antisymm (tameKernel_le_comap hY sq₀ ξ₀)
    (comap_tameKernel_le (α := CommRingCat.ofHom φ₀) hY sq₀ ξ₀)
  have hML : M ≤ proLKernel L (etaleFundamentalGroup Ω₀ (ξ₀ ≫ e₀ ∣_ U)) := by
    rw [← hL]
    exact tameKernel_le_proLKernel hY _
  have hsurj₂ (γ : etaleFundamentalGroup Ω₀ (ξ₀ ≫ e₀ ∣_ U)) : ∃ ε, (ψ₂ ε)⁻¹ * γ ∈ M :=
    exists_inv_mul_mem_tameKernel hY ξ₀ (fun E' hE' ⟨σ, hσ⟩ ↦ exists_section_of_tame hY hE' hsq₀ σ hσ) γ
  have hsurj₁ (γ : etaleFundamentalGroup Ω₀ (ξ₀ ≫ e₀ ∣_ U)) : ∃ ε, (ψ₁ ε)⁻¹ * γ ∈ M := by
    obtain ⟨ε, hε⟩ := exists_inv_mul_mem_tameKernel hY ξ₁ (fun E' hE' ⟨σ, hσ⟩ ↦ exists_section_of_tame hY hE' hsq₁ σ hσ) (E.symm γ)
    refine ⟨ε, ?_⟩
    have h₁ : E ((etaleFundamentalGroup.map Ω₁ (e₁ ∣_ U) ξ₁ ε)⁻¹ * E.symm γ) ∈ M := mem_tameKernel_path δ hε
    rwa [map_mul, map_inv, ContinuousMulEquiv.apply_symm_apply] at h₁
  -- the generic fibre, where all primes are allowed
  obtain ⟨x, y, σ, hxyσ, hin⟩ := h
  have hLall : ∀ p : ℕ, p.Prime → p ∈ primesDifferentFrom (ringChar K) := fun p hp ↦ ⟨hp, by rw [ringChar.eq_zero]; exact hp.ne_zero⟩
  have hbot : proLKernel (primesDifferentFrom (ringChar K)) (etaleFundamentalGroup Ω₁ ξ₁) = ⊥ := proLKernel_eq_bot hLall
  have hrel : surfaceWord x y σ = 1 := by
    have h₁ := hxyσ.1
    rw [hbot, Subgroup.mem_bot] at h₁
    exact h₁
  choose Ω' hΩ' hΩ's xb H hxb hH hHσ using hin
  choose x' hx' using fun i ↦ hsurj₂ (ψ₁ (x i))
  choose y' hy' using fun i ↦ hsurj₂ (ψ₁ (y i))
  choose σ' hσ' using fun i ↦ hsurj₂ (ψ₁ (σ i))
  have hmk {a b : etaleFundamentalGroup Ω₀ (ξ₀ ≫ e₀ ∣_ U)} (hab : a⁻¹ * b ∈ M) : (QuotientGroup.mk a : _ ⧸ M) = QuotientGroup.mk b := QuotientGroup.eq.2 hab
  have hpres : IsProLSurfaceGroup.{u} L x' y' σ' :=
    (hxyσ.mono hLK).of_inv_mul_mem_proLKernel hb₁ hb₂ (fun i ↦ hML (hx' i)) (fun i ↦ hML (hy' i)) (fun i ↦ hML (hσ' i))
  -- inertia groups of the closed fibre
  have hf₀ : SmoothOfRelativeDimension 1 f₀ := ExposeX.smoothOfRelativeDimension_baseChange 1 sq₀ ‹_›
  have hp₀ : IsProper f₀ := MorphismProperty.of_isPullback sq₀ ‹IsProper f›
  have hsm₀ : Smooth f₀ := SmoothOfRelativeDimension.smooth 1 f₀
  have hcX₀ : ConnectedSpace X₀ := GeometricallyConnected.geometrically_connectedSpace (f := f) _ _ _ sq₀
  obtain ⟨hint₀, -⟩ := isIntegral_and_isNormalScheme_of_smooth_field f₀
  have hne₀ : ((e₀ ⁻¹ᵁ U : X₀.Opens) : Set X₀).Nonempty := ⟨_, (ξ₀ (closedPoint Ω₀)).2⟩
  choose H₀ hH₀ using fun j ↦ exists_isInertiaSubgroupAt (e₀ ⁻¹ᵁ U) hne₀ (x₀ j) ξ₀
  have hpt₀ (j) : (x₀ j).imagePoint = x₀ j (closedPoint k) := ((x₀ j).apply_eq_imagePoint _).symm
  have hconj (j) : ∃ γ : etaleFundamentalGroup Ω₀ (ξ₀ ≫ e₀ ∣_ U), MulAut.conj γ • (H₀ j).map ψ₂ = (H j).map ψ₁ := by
    have hT := connectedSpace_pullback_sectionClosedPoint (hs j) (hW j) (hsW j) (hτ j) (hUW j)
    have h₁ : IsInertiaSubgroupAt U (sectionClosedPoint (s j)) (ξ₀ ≫ e₀ ∣_ U) ((H₀ j).map ψ₂) :=
      isInertiaSubgroupAt_map_of_section (hs j) sq₀ (hx₀ j) (hxe₀ j) (hW j) (hsW j) (hτ j) (hUW j) (hpt₀ j) (hH₀ j)
    have h₂ : IsInertiaSubgroupAt U (sectionClosedPoint (s j)) (ξ₁ ≫ e₁ ∣_ U) ((H j).map (etaleFundamentalGroup.map Ω₁ (e₁ ∣_ U) ξ₁)) :=
      isInertiaSubgroupAt_map_of_section (hs j) sq₁ (hx₁ j) (hxe₁ j) (hW j) (hsW j) (hτ j) (hUW j) (hxb j) (hH j)
    have h₃ := h₂.map_path δ
    have h₄ : ((H j).map (etaleFundamentalGroup.map Ω₁ (e₁ ∣_ U) ξ₁)).map (etaleFundamentalGroup.continuousMulEquivOfPath Ω₁ Ω₀ δ).toMonoidHom = (H j).map ψ₁ :=
      Subgroup.map_map _ _ _
    rw [h₄] at h₃
    exact h₁.exists_conj_eq h₃
  have hgen₁ : (Subgroup.closure (Set.range x ∪ Set.range y ∪ Set.range σ)).topologicalClosure = ⊤ := by
    have h₁ : Dense (Subgroup.closure (Set.range x ∪ Set.range y ∪ Set.range σ) : Set (etaleFundamentalGroup Ω₁ ξ₁)) :=
      ExposeX.dense_closure_of_forall_hom fun G _ _ _ _ φ χ hφ ↦
        ((ExposeX.IsProLSurfaceGroup.changeUniverse hxyσ : IsProLSurfaceGroup.{0} _ x y σ).2 G ⟨inferInstance, fun p hp _ ↦ hLall p hp⟩).1 φ χ
          (funext fun i ↦ hφ _ (Or.inl (Or.inl ⟨i, rfl⟩))) (funext fun i ↦ hφ _ (Or.inl (Or.inr ⟨i, rfl⟩))) (funext fun i ↦ hφ _ (Or.inr ⟨i, rfl⟩))
    exact SetLike.coe_injective h₁.closure_eq
  refine ⟨x', y', σ', ?_, ?_, fun j ↦ ?_, fun G _ _ _ hG a b c hw _ ↦ ?_⟩
  · -- the relation
    change surfaceWord x' y' σ' ∈ N₀
    rw [hN₀, Subgroup.mem_comap, ← QuotientGroup.eq_one_iff, map_surfaceWord]
    have h₁ : (QuotientGroup.mk (ψ₁ (surfaceWord x y σ)) : _ ⧸ M) = 1 := by rw [hrel, map_one]; rfl
    rw [map_surfaceWord] at h₁
    refine Eq.trans ?_ h₁
    change QuotientGroup.mk' M _ = QuotientGroup.mk' M _
    rw [map_surfaceWord, map_surfaceWord]
    exact congr (congr (congrArg surfaceWord (funext fun i ↦ hmk (hx' i))) (funext fun i ↦ hmk (hy' i))) (funext fun i ↦ hmk (hσ' i))
  · -- the generators
    let B := Subgroup.closure (Set.range x' ∪ Set.range y' ∪ Set.range σ')
    let C : Subgroup (etaleFundamentalGroup Ω₀ ξ₀) := (B ⊔ N₀).topologicalClosure
    have hCc : IsClosed (C : Set (etaleFundamentalGroup Ω₀ ξ₀)) := Subgroup.isClosed_topologicalClosure _
    have hBC : B ≤ C := le_sup_left.trans (Subgroup.le_topologicalClosure _)
    let D : Subgroup (etaleFundamentalGroup Ω₁ ξ₁) := (C.map ψ₂ ⊔ M).comap ψ₁
    have hDc : IsClosed (D : Set (etaleFundamentalGroup Ω₁ ξ₁)) := (isClosed_map_sup hψ₂ hMc hCc).preimage hψ₁
    have hmem {a : etaleFundamentalGroup Ω₁ ξ₁} {b : etaleFundamentalGroup Ω₀ ξ₀} (hb : b ∈ B) (hab : (ψ₂ b)⁻¹ * ψ₁ a ∈ M) : a ∈ D := by
      rw [Subgroup.mem_comap, ← mul_inv_cancel_left (ψ₂ b) (ψ₁ a)]
      exact mul_mem (Subgroup.mem_sup_left ⟨b, hBC hb, rfl⟩) (Subgroup.mem_sup_right hab)
    have hDtop : D = ⊤ := by
      rw [eq_top_iff, ← hgen₁]
      refine Subgroup.topologicalClosure_minimal _ ((Subgroup.closure_le _).2 ?_) hDc
      rintro _ ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩)
      · exact hmem (Subgroup.subset_closure (Or.inl (Or.inl ⟨i, rfl⟩))) (hx' i)
      · exact hmem (Subgroup.subset_closure (Or.inl (Or.inr ⟨i, rfl⟩))) (hy' i)
      · exact hmem (Subgroup.subset_closure (Or.inr ⟨i, rfl⟩)) (hσ' i)
    have hCtop : C = ⊤ := by
      refine eq_top_iff.2 fun ε _ ↦ ?_
      obtain ⟨ε₁, hε₁⟩ := hsurj₁ (ψ₂ ε)
      have h₁ : ψ₂ ε ∈ C.map ψ₂ ⊔ M := by
        rw [← mul_inv_cancel_left (ψ₁ ε₁) (ψ₂ ε)]
        have h₂ : ε₁ ∈ D := hDtop ▸ Subgroup.mem_top ε₁
        exact mul_mem h₂ (Subgroup.mem_sup_right hε₁)
      obtain ⟨_, ⟨ε', hε', rfl⟩, μ, hμ, hεμ⟩ := Subgroup.mem_sup_of_normal_right.1 h₁
      have h₂ : ε'⁻¹ * ε ∈ N₀ := by
        rw [hN₀, Subgroup.mem_comap, map_mul, map_inv, ← hεμ, inv_mul_cancel_left]
        exact hμ
      have h₃ := mul_mem hε' (Subgroup.le_topologicalClosure (B ⊔ N₀) (Subgroup.mem_sup_right h₂))
      rwa [mul_inv_cancel_left] at h₃
    change Dense ((B ⊔ N₀ : Subgroup (etaleFundamentalGroup Ω₀ ξ₀)) : Set (etaleFundamentalGroup Ω₀ ξ₀))
    rw [dense_iff_closure_eq, ← Subgroup.topologicalClosure_coe]
    exact congrArg SetLike.coe hCtop
  · -- inertia
    obtain ⟨γ, hγ⟩ := hconj j
    obtain ⟨γ₂, hγ₂⟩ := hsurj₂ γ
    refine ⟨k, inferInstance, inferInstance, x₀ j, _, hpt₀ j, (hH₀ j).conj γ₂, topologicalClosure_sup_eq_of_map hψ₂ hMc hN₀ ?_⟩
    have e₁ : (MulAut.conj γ₂ • H₀ j).map ψ₂ = MulAut.conj (ψ₂ γ₂) • (H₀ j).map ψ₂ := by
      ext z
      constructor
      · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
        exact ⟨ψ₂ a, ⟨a, ha, rfl⟩, by simp⟩
      · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
        exact ⟨_, ⟨a, ha, rfl⟩, by simp⟩
    have e₂ : MulAut.conj (ψ₂ γ₂) • (H₀ j).map ψ₂ ⊔ M = (H j).map ψ₁ ⊔ M := by
      rw [← hγ, ← conj_mul_sup_eq _ _ _ hγ₂, mul_inv_cancel_left]
    have e₃ : (Subgroup.zpowers (σ' j)).map ψ₂ ⊔ M = (Subgroup.zpowers (σ j)).map ψ₁ ⊔ M := by
      rw [MonoidHom.map_zpowers, MonoidHom.map_zpowers]
      refine le_antisymm (sup_le ?_ le_sup_right) (sup_le ?_ le_sup_right)
      · rw [Subgroup.zpowers_le]
        have h₃ : ψ₂ (σ' j) = ψ₁ (σ j) * ((ψ₂ (σ' j))⁻¹ * ψ₁ (σ j))⁻¹ := by group
        rw [h₃]
        exact mul_mem (Subgroup.mem_sup_left (Subgroup.mem_zpowers _)) (Subgroup.mem_sup_right (inv_mem (hσ' j)))
      · rw [Subgroup.zpowers_le, ← mul_inv_cancel_left (ψ₂ (σ' j)) (ψ₁ (σ j))]
        exact mul_mem (Subgroup.mem_sup_left (Subgroup.mem_zpowers _)) (Subgroup.mem_sup_right (hσ' j))
    rw [e₁, e₂, e₃]
    refine topologicalClosure_map_sup_eq hψ₁ ?_
    have h₁ := hHσ j
    rwa [hbot, sup_bot_eq, sup_bot_eq] at h₁
  · -- the finite groups of order prime to `p`
    obtain ⟨φ, h₁, h₂, h₃⟩ := (hpres.2 G hG).2 a b c hw
    refine ⟨φ, ?_, h₁, h₂, h₃⟩
    refine le_trans ?_ (proLKernel_le_ker hG φ.toMonoidHom φ.continuous_toFun)
    have h₄ : N₀ ≤ proLKernel L (etaleFundamentalGroup Ω₀ ξ₀) := by
      have h₅ := tameKernel_le_proLKernel (p := f₀) (U := e₀ ⁻¹ᵁ U) (hY.of_isPullback sq₀) ξ₀
      have h₆ : primesInvertibleOn (Spec (.of k)) = L := primesInvertibleOn_spec_eq k (RingHom.id k)
      rwa [h₆] at h₅
    exact h₄

end Transfer

section Main

/-- XIII.2.12, as SGA states it, over the residue field of a complete discrete valuation ring `A` of characteristic `0`, if it is algebraically closed. Universe `0`. -/
theorem tameCurveFundamentalGroupConclusion_of_isAdicComplete (A : Type) [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [CharZero A]
    [IsAdicComplete (maximalIdeal A) A] [IsAlgClosed (ResidueField A)] {X₀ : Scheme.{0}} (f₀ : X₀ ⟶ Spec (.of (ResidueField A))) [SmoothOfRelativeDimension 1 f₀]
    [IsProper f₀] [ConnectedSpace X₀] {n : ℕ} (x₀ : Fin n → (Spec (.of (ResidueField A)) ⟶ X₀)) (hx₀ : ∀ j, x₀ j ≫ f₀ = 𝟙 _)
    (hinj : Function.Injective fun j ↦ x₀ j (closedPoint (ResidueField A))) {U₀ : X₀.Opens}
    (hU₀ : (U₀ : Set X₀) = (Set.range fun j ↦ x₀ j (closedPoint (ResidueField A)))ᶜ) (Ω : Type) [Field Ω] [IsSepClosed Ω] (ξ : Spec (.of Ω) ⟶ (U₀ : Scheme.{0})) :
    IsNormalCrossingsSupport f₀ (U₀ : Set X₀)ᶜ ∧
      TameCurveFundamentalGroupConclusion f₀ (AlgebraicGeometry.genus f₀) n (fun j ↦ x₀ j (closedPoint (ResidueField A))) U₀ Ω ξ := by
  obtain ⟨X, f, _, _, _, e₀, sq₀, s, hs, hxe₀, hinjs, U, hU, rfl, K, _, _, _, φ₁, X₁, e₁, f₁, sq₁, x₁, hx₁, hxe₁, Ω₁, _, _, ξ₁, h⟩ :=
    exists_lift_curve_with_points A f₀ x₀ hx₀ hinj hU₀
  have : HenselianLocalRing A := ExposeIX.henselianLocalRing_of_isAdicComplete A
  have hloc : IsLocalHom (residue A) := inferInstance
  exact ⟨(isNormalCrossingsSupport_sections f hs hinjs hU).of_isPullback sq₀,
    tameCurveFundamentalGroupConclusion_of_geometricFibre hs hinjs hU sq₀ hx₀ hxe₀ sq₁ hx₁ hxe₁ h ξ⟩

/-- The kernel of `π₁(U) → π₁^tame(U)` does not change if the base is replaced by an isomorphic one. -/
lemma tameKernel_comp_isIso {X S S' : Scheme.{u}} {p : X ⟶ S} {U : X.Opens} (hY : IsNormalCrossingsSupport p (U : Set X)ᶜ) (i : S ⟶ S') [IsIso i] {Ω : Type u}
    [Field Ω] [IsSepClosed Ω] (ξ : Spec (.of Ω) ⟶ (U : Scheme.{u})) : tameKernel (p ≫ i) U ξ = tameKernel p U ξ := by
  have hY' : IsNormalCrossingsSupport (p ≫ i) (U : Set X)ᶜ := by
    have h₁ : IsPullback (𝟙 X) (p ≫ i) p (inv i) := IsPullback.of_horiz_isIso ⟨by rw [Category.id_comp, Category.assoc, IsIso.hom_inv_id, Category.comp_id]⟩
    have h₂ := hY.of_isPullback h₁
    exact h₂
  have key {S S' : Scheme.{u}} {p : X ⟶ S} {p' : X ⟶ S'} (hY : IsNormalCrossingsSupport p (U : Set X)ᶜ) (hY' : IsNormalCrossingsSupport p' (U : Set X)ᶜ) (t : S' ⟶ S)
      (h₁ : IsPullback (𝟙 X) p' p t) (E : FEt (U : Scheme.{u})) (hE : IsTamelyRamifiedCovering p (U : Set X)ᶜ U (fEtObj E)) :
      IsTamelyRamifiedCovering p' (U : Set X)ᶜ U (fEtObj E) := by
    have h₂ : IsTameOn p (U : Set X)ᶜ U.ι ((Scheme.etaleYoneda _).obj (fEtObj E)) := (isTameOn_ι_iff hY).2 hE
    have h₃ := IsTameOn.of_isPullback_of_etale hY h₂ h₁ (𝟙 X) (𝟙 (U : Scheme.{u})) (i' := U.ι) (by rw [Category.id_comp, Category.id_comp, Category.comp_id])
    have h₄ : IsTameOn p' (U : Set X)ᶜ U.ι ((Scheme.etalePullback (𝟙 (U : Scheme.{u}))).obj ((Scheme.etaleYoneda _).obj (fEtObj E))) :=
      IsTamelyRamifiedSheaf.congr (Category.id_comp p') (by ext; rfl) h₃
    exact ((isTameOn_ι_iff hY').1 h₄).of_iso (etalePullbackIdIso _)
  have h₁ : IsPullback (𝟙 X) (p ≫ i) p (inv i) := IsPullback.of_horiz_isIso ⟨by rw [Category.id_comp, Category.assoc, IsIso.hom_inv_id, Category.comp_id]⟩
  have h₂ : IsPullback (𝟙 X) p (p ≫ i) i := IsPullback.of_horiz_isIso ⟨by rw [Category.id_comp]⟩
  refine le_antisymm ?_ ?_
  · refine le_iInf₂ fun E hE ↦ le_iInf fun e ↦ tameKernel_le_stabilizer (p ≫ i) U ξ E (key hY hY' _ h₁ E hE) e
  · refine le_iInf₂ fun E hE ↦ le_iInf fun e ↦ tameKernel_le_stabilizer p U ξ E (key hY' hY _ h₂ E hE) e

/-- XIII.2.12, as SGA states it, over an algebraically closed field of characteristic `p > 0`, together with the fact that the removed points are the support of a divisor with normal
crossings. Universe `0`. -/
theorem isNormalCrossingsSupport_and_tameCurveFundamentalGroupConclusion (k : Type) [Field k] [IsAlgClosed k] (p : ℕ) [CharP k p] (hp : p.Prime) (X : Scheme.{0}) (f : X ⟶ Spec (.of k)) [IsProper f]
    [SmoothOfRelativeDimension 1 f] [ConnectedSpace X] (g n : ℕ) (hg : f.genus = g) (a : Fin n → X) (ha : Function.Injective a) (hac : ∀ j, IsClosed {a j})
    (U : X.Opens) (hU : (U : Set X) = (Set.range a)ᶜ) (Ω : Type) [Field Ω] [IsSepClosed Ω] (ξ : Spec (.of Ω) ⟶ (U : Scheme.{0})) :
    IsNormalCrossingsSupport f (U : Set X)ᶜ ∧ TameCurveFundamentalGroupConclusion f g n a U Ω ξ := by
  have : Fact p.Prime := ⟨hp⟩
  have : PerfectRing k p := inferInstance
  let A := WittVector p k
  let ψ : ResidueField A ≃+* k := ExposeX.wittVectorResidueFieldEquiv p k
  have : IsAlgClosed (ResidueField A) := IsAlgClosed.of_ringEquiv k _ ψ.symm
  choose x hxf hxa using fun j ↦ exists_section_of_isClosed f (a j) (hac j)
  obtain rfl : a = fun j ↦ x j (closedPoint k) := funext fun j ↦ (hxa j).symm
  let i : Spec (.of k) ⟶ Spec (.of (ResidueField A)) := Spec.map ψ.toCommRingCatIso.hom
  let f₀ : X ⟶ Spec (.of (ResidueField A)) := f ≫ i
  have : SmoothOfRelativeDimension 1 f₀ := (inferInstance : SmoothOfRelativeDimension (1 + 0) f₀)
  let x₀ (j) : Spec (.of (ResidueField A)) ⟶ X := Spec.map ψ.toCommRingCatIso.inv ≫ x j
  have hx₀ (j) : x₀ j ≫ f₀ = 𝟙 _ := by
    rw [Category.assoc, reassoc_of% (hxf j), ← Spec.map_comp, Iso.hom_inv_id, Spec.map_id]
  have hpt (j) : x₀ j (closedPoint (ResidueField A)) = x j (closedPoint k) :=
    (Scheme.Hom.comp_apply _ (x j) _).trans (congrArg (x j) (Subsingleton.elim (α := PrimeSpectrum k) _ _))
  have hfun : (fun j ↦ x₀ j (closedPoint (ResidueField A))) = fun j ↦ x j (closedPoint k) := funext hpt
  obtain ⟨hY, h⟩ := tameCurveFundamentalGroupConclusion_of_isAdicComplete A f₀ x₀ hx₀ (hfun ▸ ha) (hfun ▸ hU) Ω ξ
  have hgen : AlgebraicGeometry.genus f₀ = g := by
    let _ : Algebra (ResidueField A) k := ψ.toRingHom.toAlgebra
    rw [← hg, Scheme.Hom.genus_eq_stacks]
    refine (AlgebraicGeometry.genus_baseChange (ResidueField A) k (𝟙 X) f f₀ ?_).symm
    have hiso : IsIso (Spec.map (CommRingCat.ofHom (algebraMap (ResidueField A) k))) := inferInstanceAs (IsIso i)
    exact IsPullback.of_horiz_isIso ⟨by rw [Category.id_comp]; rfl⟩
  have hchar : ringChar (ResidueField A) = ringChar k := by
    let _ : Algebra (ResidueField A) k := ψ.toRingHom.toAlgebra
    exact Algebra.ringChar_eq (ResidueField A) k
  have hker : tameKernel f₀ U ξ = tameKernel f U ξ := by
    have hf : f₀ ≫ inv i = f := by rw [Category.assoc, IsIso.hom_inv_id, Category.comp_id]
    rw [← hf, tameKernel_comp_isIso hY]
  rw [hgen, hfun] at h
  unfold TameCurveFundamentalGroupConclusion at h ⊢
  rw [hchar, hker] at h
  refine ⟨?_, h⟩
  have hf : IsPullback (𝟙 X) f f₀ i := IsPullback.of_horiz_isIso ⟨by rw [Category.id_comp]⟩
  exact hY.of_isPullback hf

/-- **XIII.2.12, as SGA states it, over an algebraically closed field**: let `X` be a proper smooth connected curve of genus `g` over an algebraically closed field `k` of
characteristic `p ≥ 0`, let `a₁, …, aₙ` be distinct closed points, and `U = X ∖ {a₁, …, aₙ}`. The tame fundamental group of `U` is topologically generated by elements `xᵢ, yᵢ, σⱼ`
with the relation `∏ [xᵢ, yᵢ] ∏ σⱼ = 1`, such that `σⱼ` generates an inertia group at `aⱼ`. Elements `x'ᵢ, y'ᵢ, σ'ⱼ` with this relation in a finite group of order prime to `p` are the
images of `xᵢ, yᵢ, σⱼ` by a homomorphism of the tame fundamental group.

This is the conclusion of `TameCurveFundamentalGroupStatement`. Difference from SGA: `k` is algebraically closed, not only separably closed; universe `0`. -/
theorem tameCurveFundamentalGroupConclusion_of_isAlgClosed (k : Type) [Field k] [IsAlgClosed k] (X : Scheme.{0}) (f : X ⟶ Spec (.of k)) [IsProper f]
    [SmoothOfRelativeDimension 1 f] [ConnectedSpace X] (g n : ℕ) (hg : f.genus = g) (a : Fin n → X) (ha : Function.Injective a) (hac : ∀ j, IsClosed {a j})
    (U : X.Opens) (hU : (U : Set X) = (Set.range a)ᶜ) (Ω : Type) [Field Ω] [IsSepClosed Ω] (ξ : Spec (.of Ω) ⟶ (U : Scheme.{0})) :
    TameCurveFundamentalGroupConclusion f g n a U Ω ξ := by
  obtain ⟨p, hpk⟩ := CharP.exists k
  rcases CharP.char_is_prime_or_zero k p with hp | rfl
  · exact (isNormalCrossingsSupport_and_tameCurveFundamentalGroupConclusion k p hp X f g n hg a ha hac U hU Ω ξ).2
  · have : CharZero k := CharP.charP_to_charZero k
    exact tameCurveFundamentalGroup_charZero k X f g n hg a ha hac U hU Ω ξ

end Main

end SGA.SGA1.ExposeXIII
