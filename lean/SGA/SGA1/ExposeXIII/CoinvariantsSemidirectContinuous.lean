/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.ProLFinitePresentation

/-!
# SGA 1, Exposé XIII, 4.7.4: the isomorphism is a homeomorphism

* `continuous_of_rightInverse`: a section of a map of compact groups is continuous if its image is compact.
* `exists_coinvariants_semidirectProduct_isHomeomorph`: the isomorphism of 4.7.4 between the semidirect product and `π'₁(X)` is a homeomorphism.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA1.ExposeXIII

section Topology

/-- A section of a continuous map of Hausdorff spaces is continuous if its image is compact. -/
lemma continuous_of_rightInverse {G B : Type*} [TopologicalSpace G] [TopologicalSpace B] [T2Space B] {p : G → B} (hp : Continuous p) {w : B → G}
    (hw : Function.LeftInverse p w) (hc : IsCompact (Set.range w)) : Continuous w := by
  have : CompactSpace (Set.range w) := isCompact_iff_compactSpace.1 hc
  let e : Set.range w ≃ B :=
    { toFun := fun x ↦ p x.1
      invFun := fun b ↦ ⟨w b, b, rfl⟩
      left_inv := by
        rintro ⟨_, b, rfl⟩
        exact Subtype.ext (congrArg w (hw b))
      right_inv := hw }
  have he : Continuous e := hp.comp continuous_subtype_val
  exact continuous_subtype_val.comp (he.homeoOfEquivCompactToT2 (f := e)).symm.continuous

/-- The quotient of the semidirect product by a compatible map is continuous, if it is continuous on the two factors. -/
lemma continuous_semidirectProduct {N G B : Type*} [Group N] [Group G] [Group B] [TopologicalSpace N] [TopologicalSpace G] [TopologicalSpace B] [IsTopologicalGroup B]
    {ψ : G →* MulAut N} (E : N ⋊[ψ] G ≃* B) (h₁ : Continuous fun n : N ↦ E (SemidirectProduct.inl n)) (h₂ : Continuous fun g : G ↦ E (SemidirectProduct.inr g)) :
    Continuous fun x : N × G ↦ E ⟨x.1, x.2⟩ := by
  have h₃ : (fun x : N × G ↦ E ⟨x.1, x.2⟩) = fun x ↦ E (SemidirectProduct.inl x.1) * E (SemidirectProduct.inr x.2) := by
    funext x
    rw [← map_mul, SemidirectProduct.mk_eq_inl_mul_inr]
  rw [h₃]
  exact (h₁.comp continuous_fst).mul (h₂.comp continuous_snd)

end Topology

section Geometric

variable {X S U XU : Scheme.{u}} {f : X ⟶ S} {i : U ⟶ S} {j : XU ⟶ X} {fU : XU ⟶ U} (hsq : IsPullback fU j i f) {g : S ⟶ X} (hg : g ≫ f = 𝟙 S)
  {gU : U ⟶ XU} (hgU : gU ≫ fU = 𝟙 U) (hgj : gU ≫ j = i ≫ g) {L : Set ℕ} {Ω : Type u} [Field Ω] [IsSepClosed Ω]

include hsq hg hgU hgj in
/-- **XIII 4.7.4**: in the situation of `exists_coinvariants_semidirectProduct`, the isomorphism from the semidirect product of `π₁^L(X_s)_K` by `π₁(U)/K` to `π'₁(X)` is a homeomorphism,
for the product topology on the semidirect product. (The hypotheses are those of `exists_coinvariants_semidirectProduct`; see there for the differences from SGA.) -/
theorem exists_coinvariants_semidirectProduct_isHomeomorph [ConnectedSpace S] [ConnectedSpace X] [ConnectedSpace U] [ConnectedSpace XU] [IsOpenImmersion i] [QuasiCompact i] [Flat f]
    (hf : f.IsLocallyZeroAcyclic) (hc : ExtendsConstantSections i) (hd : ∀ t ∉ Set.range i, IsLocallyOneAsphericalAt L f (g t))
    (he₁ : ∀ x : X, f x ∉ Set.range i → (∀ y, f y = f x → y ⤳ x → y = x) → x ⤳ g (f x))
    (he₂ : ∀ x : X, f x ∉ Set.range i → x ≠ g (f x) → ¬ (∀ y, f y = f x → y ⤳ x → y = x) → IsPureAt x)
    {Ω₀ : Type u} [Field Ω₀] [IsSepClosed Ω₀] (s : Spec (.of Ω₀) ⟶ U) [ConnectedSpace ↥(pullback fU s)] (a : Spec (.of Ω) ⟶ pullback fU s)
    (ha : ((a ≫ pullback.fst fU s) ≫ fU) ≫ gU = a ≫ pullback.fst fU s)
    (hex : IsProLShortExact L (FundamentalGroup.map (pullback.fst fU s) a) (FundamentalGroup.map fU (a ≫ pullback.fst fU s))) :
    ∃ w : FundamentalGroup ((a ≫ pullback.fst fU s) ≫ fU) →* FundamentalGroup (a ≫ pullback.fst fU s),
      (FundamentalGroup.map fU (a ≫ pullback.fst fU s)).comp w = MonoidHom.id _ ∧
      w.range = ((nameChange ha).toMonoidHom.comp (FundamentalGroup.map gU ((a ≫ pullback.fst fU s) ≫ fU))).range ∧ Continuous w ∧
      ∃ φ : FundamentalGroup ((a ≫ pullback.fst fU s) ≫ fU) →* MulAut (ProLQuotient L (FundamentalGroup a)),
        (∀ c y, proLToPrimeQuotient L (FundamentalGroup.map (pullback.fst fU s) a) (FundamentalGroup.map fU _) (FundamentalGroup.continuous_map _ _) hex.1.1 (φ c y) =
          (w c : PrimeQuotient L (FundamentalGroup.map fU (a ≫ pullback.fst fU s))) *
            proLToPrimeQuotient L (FundamentalGroup.map (pullback.fst fU s) a) (FundamentalGroup.map fU _) (FundamentalGroup.continuous_map _ _) hex.1.1 y *
              (w c : PrimeQuotient L (FundamentalGroup.map fU (a ≫ pullback.fst fU s)))⁻¹) ∧
        ∃ (ψ : FundamentalGroup ((a ≫ pullback.fst fU s) ≫ fU) ⧸ (baseMap hsq.w.symm (a ≫ pullback.fst fU s)).ker →*
            MulAut (ClosedCoinvariants (actingGroup φ (baseMap hsq.w.symm (a ≫ pullback.fst fU s)).ker)))
          (E : ClosedCoinvariants (actingGroup φ (baseMap hsq.w.symm (a ≫ pullback.fst fU s)).ker) ⋊[ψ]
            (FundamentalGroup ((a ≫ pullback.fst fU s) ≫ fU) ⧸ (baseMap hsq.w.symm (a ≫ pullback.fst fU s)).ker) ≃*
              PrimeQuotient L (FundamentalGroup.map f ((a ≫ pullback.fst fU s) ≫ j))),
          (∀ y : FundamentalGroup a, E (SemidirectProduct.inl (QuotientGroup.mk (QuotientGroup.mk y))) =
            QuotientGroup.mk (FundamentalGroup.map j _ (FundamentalGroup.map (pullback.fst fU s) a y))) ∧
          (∀ c, E (SemidirectProduct.inr (QuotientGroup.mk c)) = QuotientGroup.mk (FundamentalGroup.map j _ (w c))) ∧
          IsHomeomorph fun x : ClosedCoinvariants (actingGroup φ (baseMap hsq.w.symm (a ≫ pullback.fst fU s)).ker) ×
            (FundamentalGroup ((a ≫ pullback.fst fU s) ≫ fU) ⧸ (baseMap hsq.w.symm (a ≫ pullback.fst fU s)).ker) ↦ E ⟨x.1, x.2⟩ := by
  obtain ⟨-, w, hw, hwr, φ, hφ, ψ, E, hE₁, hE₂⟩ := exists_coinvariants_semidirectProduct hsq hg hgU hgj hf hc hd he₁ he₂ s a ha hex
  -- the section is continuous
  have hrange : Set.range w = Set.range fun x ↦ nameChange ha (FundamentalGroup.map gU ((a ≫ pullback.fst fU s) ≫ fU) x) := by
    have h₁ := congrArg (fun H : Subgroup _ ↦ (H : Set (FundamentalGroup (a ≫ pullback.fst fU s)))) hwr
    simp only [MonoidHom.coe_range] at h₁
    exact h₁
  have hwc : Continuous w := by
    refine continuous_of_rightInverse (FundamentalGroup.continuous_map fU _) (fun c ↦ DFunLike.congr_fun hw c) ?_
    rw [hrange]
    exact isCompact_range ((ExposeIX.continuous_conjAut _).comp (FundamentalGroup.continuous_map gU _))
  have h₁ := continuous_of_comp_mk (actingGroup φ (baseMap hsq.w.symm (a ≫ pullback.fst fU s)).ker) (fun x ↦ E (SemidirectProduct.inl x))
    (fun y ↦ QuotientGroup.mk (FundamentalGroup.map j _ (FundamentalGroup.map (pullback.fst fU s) a y)))
    (QuotientGroup.continuous_mk.comp ((FundamentalGroup.continuous_map _ _).comp (FundamentalGroup.continuous_map _ _))) hE₁
  have h₂ : Continuous fun c : FundamentalGroup ((a ≫ pullback.fst fU s) ≫ fU) ⧸ (baseMap hsq.w.symm (a ≫ pullback.fst fU s)).ker ↦ E (SemidirectProduct.inr c) := by
    rw [(QuotientGroup.isQuotientMap_mk _).continuous_iff]
    exact (QuotientGroup.continuous_mk.comp ((FundamentalGroup.continuous_map j _).comp hwc)).congr fun c ↦ (hE₂ c).symm
  have hcont := continuous_semidirectProduct E h₁ h₂
  have hcl : IsClosed (primeKernel L (FundamentalGroup.map f ((a ≫ pullback.fst fU s) ≫ j)) : Set (FundamentalGroup ((a ≫ pullback.fst fU s) ≫ j))) :=
    isClosed_primeKernel L _ (FundamentalGroup.continuous_map _ _)
  have hT2 : T2Space (PrimeQuotient L (FundamentalGroup.map f ((a ≫ pullback.fst fU s) ≫ j))) := by
    have h₃ : T3Space (PrimeQuotient L (FundamentalGroup.map f ((a ≫ pullback.fst fU s) ≫ j))) := inferInstance
    infer_instance
  refine ⟨w, hw, hwr, hwc, φ, hφ, ψ, E, hE₁, hE₂, isHomeomorph_iff_continuous_bijective.2 ⟨hcont, ?_⟩⟩
  exact E.bijective.comp (SemidirectProduct.equivProd (φ := ψ)).symm.bijective

end Geometric

end SGA.SGA1.ExposeXIII
