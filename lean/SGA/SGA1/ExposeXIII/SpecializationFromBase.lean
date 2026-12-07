/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.CohomologicalPropernessBaseChange
import SGA.SGA1.ExposeXIII.SpecializationProL

/-!
# SGA 1, Exposé XIII, 2.10: the specialization map, starting from the base `S`

Let `f : X ⟶ S` be a morphism such that the constant `L`-groups are cohomologically proper in dimension `≤ 1` relative to `S`. Let `A` be a
strictly henselian local ring and `Spec A ⟶ S` a morphism (for example, `A` is the strict localization of `S` at a geometric point `s₂`). Let
`X̄ = X ×_S Spec A`, and let `X_s` be the geometric closed fibre of `X̄`.

* `connectedSpace_of_closedFibre`: if `X_s` is connected and `L` contains a prime number, then `X̄` is connected.
* `bijective_proLMap_of_base`: the map `π₁^L(X_s) → π₁^L(X̄)` is an isomorphism.
* `specializationMapOfBase`: the specialization map. It exists for every path (`nonempty_path`), and another path changes it by an inner automorphism
  (`exists_specializationMapOfBase_eq_conj`).
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite PreGaloisCategory IsLocalRing
open AlgebraicGeometry.Scheme (SectionMap locConstGroup isSheaf_locConstGroup RestrictsBijectively)

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA1.ExposeXIII

section Connected

variable {A : CommRingCat.{u}} [IsStrictlyHenselian A] {X Xs : Scheme.{u}} {f : X ⟶ Spec A} {Ω₀ : Type u} [Field Ω₀] [IsSepClosed Ω₀]
  {α : A ⟶ .of Ω₀} [IsLocalHom α.hom] {m : Xs ⟶ X} {fs : Xs ⟶ Spec (.of Ω₀)} (hXs : IsPullback m fs f (Spec.map α))

include hXs in
/-- If a constant group is cohomologically proper in dimension `≤ 0`, the locally constant functions on `X` and on its closed fibre are the same. -/
theorem bijective_lcMap_of_closedFibre {C : Type u} [Group C] (hC : IsCohomologicallyProperLEZero (𝟙 (Spec A)) f (groupSheaf (isSheaf_locConstGroup X C)))
    (hm : m ≫ (Scheme.Etale.top X).hom = (Scheme.Etale.top Xs).hom ≫ m) :
    Function.Bijective ((lcMap C m).app (W := Scheme.Etale.top X) (V := Scheme.Etale.top Xs) m hm) := by
  have hΩ : IsStrictlyHenselian (CommRingCat.of Ω₀) := isStrictlyHenselian_of_isSepClosed Ω₀
  have hiso := hC.isIso_etaleBaseChangeMap hXs
  have hb : RestrictsBijectively m (groupSheaf (isSheaf_locConstGroup X C)) :=
    RestrictsBijectively.of_isIso_etaleBaseChangeMap hXs.w _ (RestrictsBijectively.of_isLocalHom α _)
  exact (SectionMap.bijective_app_top_iff (A := groupSheaf (isSheaf_locConstGroup X C)) (A' := groupSheaf (isSheaf_locConstGroup Xs C)) (Θ := lcMap C m)
    (isInverseImage_lcMap C m) hm).2 hb

include hXs in
/-- **XIII 2.10**: over a strictly henselian base, `X` is connected if its closed fibre is connected and some constant group `C ≠ 1` is cohomologically proper. -/
theorem connectedSpace_of_closedFibre [ConnectedSpace Xs] {C : Type u} [Group C] [Nontrivial C]
    (hC : IsCohomologicallyProperLEZero (𝟙 (Spec A)) f (groupSheaf (isSheaf_locConstGroup X C))) : ConnectedSpace X := by
  have hm : m ≫ (Scheme.Etale.top X).hom = (Scheme.Etale.top Xs).hom ≫ m := (Category.comp_id m).trans (Category.id_comp m).symm
  have hinj := (bijective_lcMap_of_closedFibre hXs hC hm).1
  obtain ⟨z⟩ := ConnectedSpace.toNonempty (α := ↥Xs)
  obtain ⟨c, c', hcc⟩ := exists_pair_ne C
  have hpre : PreconnectedSpace X := by
    rw [preconnectedSpace_iff_clopen]
    intro T hT
    classical
    let d : LocallyConstant X C := (LocallyConstant.ofIsClopen hT).map ![c, c']
    have hd₁ (x : X) (hx : x ∈ T) : d x = c := by
      change (![c, c']) (if x ∈ T then 0 else 1) = c
      simp [hx]
    have hd₂ (x : X) (hx : x ∉ T) : d x = c' := by
      change (![c, c']) (if x ∈ T then 0 else 1) = c'
      simp [hx]
    -- the restriction to the closed fibre is constant
    have hconst : d = LocallyConstant.const X (d (m z)) := by
      refine hinj (LocallyConstant.ext fun y ↦ ?_)
      exact (LocallyConstant.comap ⟨m, m.continuous⟩ d).isLocallyConstant.apply_eq_of_preconnectedSpace y z
    by_cases hz : m z ∈ T
    · right
      refine Set.eq_univ_of_forall fun x ↦ ?_
      by_contra hx
      have h₁ : d x = d (m z) := congrArg (fun r : LocallyConstant X C ↦ r x) hconst
      rw [hd₂ x hx, hd₁ _ hz] at h₁
      exact hcc h₁.symm
    · left
      refine Set.eq_empty_of_forall_notMem fun x hx ↦ ?_
      have h₁ : d x = d (m z) := congrArg (fun r : LocallyConstant X C ↦ r x) hconst
      rw [hd₁ x hx, hd₂ _ hz] at h₁
      exact hcc h₁
  exact { toPreconnectedSpace := hpre, toNonempty := ⟨m z⟩ }

/-- If `L` contains a prime number, there is an `L`-group `C ≠ 1`. -/
lemma exists_nontrivial_isLGroup {L : Set ℕ} {p : ℕ} (hp : p.Prime) (hpL : p ∈ L) : ∃ (C : Type u) (_ : Group C), Nontrivial C ∧ IsLGroup L C := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : Fact (1 < p) := ⟨hp.one_lt⟩
  refine ⟨ULift.{u} (Multiplicative (ZMod p)), inferInstance, inferInstance, inferInstance, fun q hq hd ↦ ?_⟩
  have h₁ : Nat.card (ULift.{u} (Multiplicative (ZMod p))) = p := by
    rw [Nat.card_congr Equiv.ulift]
    exact Nat.card_zmod p
  rw [h₁] at hd
  rwa [(Nat.prime_dvd_prime_iff_eq hq hp).1 hd]

end Connected

section Base

variable {S X : Scheme.{u}} {f : X ⟶ S} {L : Set ℕ}
  (hF : ∀ (C : Type u) [Group C], IsLGroup L C → IsCohomologicallyProperLEOneGroup (𝟙 S) f (isSheaf_locConstGroup X C))
  {A : CommRingCat.{u}} [IsStrictlyHenselian A] {j : Spec A ⟶ S} {XA Xs : Scheme.{u}} {q : XA ⟶ X} {fA : XA ⟶ Spec A} (hA : IsPullback q fA f j)

include hF hA in
omit [IsStrictlyHenselian A] in
/-- XIII 2.10: the hypothesis of cohomological properness passes from the base `S` to `Spec A`. -/
theorem isCohomologicallyProperLEOneGroup_of_base (C : Type u) [Group C] (hC : IsLGroup L C) :
    IsCohomologicallyProperLEOneGroup (𝟙 (Spec A)) fA (isSheaf_locConstGroup XA C) :=
  have hj : IsPullback j (𝟙 (Spec A)) (𝟙 S) j := IsPullback.of_vert_isIso ⟨by simp⟩
  (hF C hC).locConstGroup_baseChange hj hA

variable {Ω₀ : Type u} [Field Ω₀] [IsSepClosed Ω₀] {α : A ⟶ .of Ω₀} [IsLocalHom α.hom] {m : Xs ⟶ XA} {fs : Xs ⟶ Spec (.of Ω₀)}
  (hXs : IsPullback m fs fA (Spec.map α))

include hF hA hXs in
/-- **XIII 2.10**: the scheme `X̄ = X ×_S Spec A` is connected, if its closed fibre is connected. (SGA does not ask that `L` contains a prime number. Without it
this is false: take for `X` the sum of the two points of a discrete valuation ring.) -/
theorem connectedSpace_of_base [ConnectedSpace Xs] {p : ℕ} (hp : p.Prime) (hpL : p ∈ L) : ConnectedSpace XA := by
  obtain ⟨C, _, _, hC⟩ := exists_nontrivial_isLGroup.{u} hp hpL
  exact connectedSpace_of_closedFibre hXs (isCohomologicallyProperLEOneGroup_of_base hF hA C hC).1.isCohomologicallyProperLEZero

variable [ConnectedSpace XA] [ConnectedSpace Xs] {Ω : Type u} [Field Ω] [IsSepClosed Ω] (a : Spec (.of Ω) ⟶ Xs)

include hF hA hXs in
/-- **XIII 2.10, the isomorphism `π₂ : π₁^L(X_{s₂}) ≅ π₁^L(X̄)`**: the constant `L`-groups are cohomologically proper in dimension `≤ 1` over `S`, as in SGA. Here `A` is any
strictly henselian local ring over `S`. (SGA: the strict localization of `S` at `s₂`.) Only the closed fibre and `X̄` are asked to be connected, and `f` need not be coherent. -/
theorem bijective_proLMap_of_base :
    Function.Bijective (proLMap L (FundamentalGroup.map m a) (FundamentalGroup.continuous_map m a)) :=
  bijective_proLMap_of_isStrictlyHenselian hXs (isCohomologicallyProperLEOneGroup_of_base hF hA) a

variable {X₁ : Scheme.{u}} {Ω₁ : Type u} [Field Ω₁] [IsSepClosed Ω₁] (m₁ : X₁ ⟶ XA) (a₁ : Spec (.of Ω₁) ⟶ X₁)
  (φ : ExposeV.FEt.fiber Ω₁ (a₁ ≫ m₁) ≅ ExposeV.FEt.fiber Ω (a ≫ m))

/-- **XIII 2.10, the specialization map** `π = π₂⁻¹ π₁₂ π₁ : π₁^L(X_{s₁}, a₁) → π₁^L(X_{s₂}, a)`, for `f : X ⟶ S` as in SGA: the constant `L`-groups are cohomologically
proper in dimension `≤ 1` over `S`. Here `X₁` is any scheme over `X̄` (in SGA, the fibre at `s₁`). A path `φ` exists, by `nonempty_path`. -/
noncomputable def specializationMapOfBase : ProLQuotient L (FundamentalGroup a₁) →* ProLQuotient L (FundamentalGroup a) :=
  specializationMap hXs (isCohomologicallyProperLEOneGroup_of_base hF hA) a m₁ a₁ φ

omit [IsSepClosed Ω₁] in
/-- The specialization map is the only map that gives `π₁₂ π₁` after the isomorphism `π₂`. -/
theorem proLMap_specializationMapOfBase (x : ProLQuotient L (FundamentalGroup a₁)) :
    proLMap L (FundamentalGroup.map m a) (FundamentalGroup.continuous_map m a) (specializationMapOfBase hF hA hXs a m₁ a₁ φ x) = pathMap L a m₁ a₁ φ x :=
  proLMap_specializationMap hXs (isCohomologicallyProperLEOneGroup_of_base hF hA) a m₁ a₁ φ x

omit [IsSepClosed Ω₁] in
/-- XIII 2.10: another path changes the specialization map by an inner automorphism of `π₁^L(X_{s₂})`. -/
theorem exists_specializationMapOfBase_eq_conj (ψ : ExposeV.FEt.fiber Ω₁ (a₁ ≫ m₁) ≅ ExposeV.FEt.fiber Ω (a ≫ m)) :
    ∃ c : ProLQuotient L (FundamentalGroup a), ∀ x,
      specializationMapOfBase hF hA hXs a m₁ a₁ ψ x = c * specializationMapOfBase hF hA hXs a m₁ a₁ φ x * c⁻¹ :=
  exists_specializationMap_eq_conj hXs (isCohomologicallyProperLEOneGroup_of_base hF hA) a m₁ a₁ φ ψ

end Base

end SGA.SGA1.ExposeXIII
