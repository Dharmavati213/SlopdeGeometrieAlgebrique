/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeIX.ExactSequence
import SGA.SGA1.ExposeIX.FundamentalGroupDescent
import SGA.SGA1.ExposeIX.QuasiAffineDescent

/-!
# SGA 1, IX.6.4: splitting by a point whose residue field is radicial

Let `X` be a scheme over a field `k`, and let `x` be a point of `X` whose residue field is radicial (purely
inseparable) over `k`. IX.6.4 says that `π₁(X, a) → π₁(Spec k, b)` has a section, if the geometric point `a` lies
over `x`. `ExactSequence` proves this if `x` is rational over `k`. Here is the general case.

* `bijective_map_comp_map_of_universally_isHomeomorph`: if `T ⟶ X ⟶ S` is a universal homeomorphism that lifts
  étale coverings, then `π₁(T) → π₁(X) → π₁(S)` is bijective.
* `exists_section_etaleFundamentalGroup_map_of_isPurelyInseparable`: IX.6.4.
-/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MorphismProperty PreGaloisCategory

namespace SGA.SGA1.ExposeIX

open SGA.SGA1.ExposeV (etaleFundamentalGroup)

local notation "FEt" => (SGA.SGA1.ExposeV.finiteEtaleHom : MorphismProperty Scheme)

-- `@Etale` as a morphism property needs this option (as in IX.4.10).
set_option backward.isDefEq.respectTransparency.types false in
/-- Let `g : T ⟶ S` be faithfully flat, quasi-compact, radicial and universally closed. Then every étale covering
of `T` comes from an étale covering of `S` (IX.4.11). -/
theorem essSurj_fetPullback_of_flat {T S : Scheme.{u}} (g : T ⟶ S) [Flat g] [QuasiCompact g] [Surjective g]
    [UniversallyInjective g] [UniversallyClosed g] : (Over.pullback FEt ⊤ g).EssSurj where
  mem_essImage Y' := by
    have := isEquivalence_pullback_etale_of_flat g
    obtain ⟨Xe, ⟨e⟩⟩ := Functor.EssSurj.mem_essImage
      (MorphismProperty.Over.pullback @Etale ⊤ g) (MorphismProperty.Over.mk ⊤ Y'.hom Y'.prop.2)
    have : Etale Xe.hom := Xe.prop
    exact mem_essImage_fetPullback_of_etale g Y' Xe.hom
      ⟨e.hom.left, e.inv.left, congrArg (fun φ ↦ φ.left) e.hom_inv_id,
        congrArg (fun φ ↦ φ.left) e.inv_hom_id⟩
      (Over.w e.hom)

/-- Let `T ⟶ X ⟶ S` be such that the composite is a universal homeomorphism along which every étale covering comes
from `S`. Then the composite `π₁(T, b) → π₁(X) → π₁(S)` is bijective. -/
theorem bijective_map_comp_map_of_universally_isHomeomorph {T X S : Scheme.{u}} [ConnectedSpace T]
    [ConnectedSpace S] (σ : T ⟶ X) (f : X ⟶ S) (hg : (topologically IsHomeomorph).universally (σ ≫ f))
    (hess : (Over.pullback FEt ⊤ (σ ≫ f)).EssSurj) (Ω : Type u) [Field Ω] [IsSepClosed Ω]
    (b : Spec (.of Ω) ⟶ T) :
    Function.Bijective ((etaleFundamentalGroup.map Ω f (b ≫ σ)).comp (etaleFundamentalGroup.map Ω σ b)) := by
  let H : SGA.SGA1.ExposeV.FEt S ⥤ SGA.SGA1.ExposeV.FEt T :=
    SGA.SGA1.ExposeV.FEt.pullback f ⋙ SGA.SGA1.ExposeV.FEt.pullback σ
  let E : H ⋙ SGA.SGA1.ExposeV.FEt.fiber Ω b ≅ SGA.SGA1.ExposeV.FEt.fiber Ω ((b ≫ σ) ≫ f) :=
    Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft (SGA.SGA1.ExposeV.FEt.pullback f)
        (SGA.SGA1.ExposeV.FEt.pullbackFiberIso Ω σ b) ≪≫
      SGA.SGA1.ExposeV.FEt.pullbackFiberIso Ω f (b ≫ σ)
  have hcomp : (etaleFundamentalGroup.map Ω f (b ≫ σ)).comp (etaleFundamentalGroup.map Ω σ b) =
      SGA.SGA1.ExposeV.autMap H E :=
    SGA.SGA1.ExposeV.autMap_comp (SGA.SGA1.ExposeV.FEt.pullback σ)
      (SGA.SGA1.ExposeV.FEt.pullbackFiberIso Ω σ b) (SGA.SGA1.ExposeV.FEt.pullback f)
      (SGA.SGA1.ExposeV.FEt.pullbackFiberIso Ω f (b ≫ σ))
  -- `H` is isomorphic to the inverse image along the composite, which is an equivalence
  let ρ : SGA.SGA1.ExposeV.FEt.pullback (σ ≫ f) ≅ H := Over.pullbackComp σ f
  have hq := universally_isQuotientMap_of_universally_isHomeomorph (σ ≫ f) hg
  have hfun : FiberFunctor (SGA.SGA1.ExposeV.FEt.pullback (σ ≫ f) ⋙ SGA.SGA1.ExposeV.FEt.fiber Ω b) :=
    SGA.SGA1.ExposeV.fiberFunctor_of_iso (SGA.SGA1.ExposeV.FEt.pullbackFiberIso Ω (σ ≫ f) b).symm
  have hgeom := geometricallyConnected_of_universally_isHomeomorph (σ ≫ f) hg
  have hfull := full_etalePullback (σ ≫ f) hq
  have hfaith := faithful_of_fiberFunctor (SGA.SGA1.ExposeV.FEt.pullback (σ ≫ f))
    (SGA.SGA1.ExposeV.FEt.fiber Ω b)
  have hequiv : (SGA.SGA1.ExposeV.FEt.pullback (σ ≫ f)).IsEquivalence :=
    { full := hfull, faithful := hfaith, essSurj := hess }
  have hH : H.IsEquivalence := Functor.isEquivalence_of_iso ρ
  have hfun' : FiberFunctor (H ⋙ SGA.SGA1.ExposeV.FEt.fiber Ω b) :=
    SGA.SGA1.ExposeV.fiberFunctor_of_iso E.symm
  rw [hcomp, autMap_eq_conjAut_comp, MonoidHom.coe_comp, MulEquiv.coe_toMonoidHom,
    Function.Bijective.of_comp_iff' (MulEquiv.bijective _), bijective_autMap_iff]
  exact hH

/-- Let `T ⟶ X ⟶ S` be as in `bijective_map_comp_map_of_universally_isHomeomorph`. Then `π₁(X) → π₁(S)` has a
continuous section. -/
theorem exists_section_of_universally_isHomeomorph {T X S : Scheme.{u}} [ConnectedSpace T]
    [ConnectedSpace S] (σ : T ⟶ X) (f : X ⟶ S) (hg : (topologically IsHomeomorph).universally (σ ≫ f))
    (hess : (Over.pullback FEt ⊤ (σ ≫ f)).EssSurj) (Ω : Type u) [Field Ω] [IsSepClosed Ω]
    (b : Spec (.of Ω) ⟶ T) :
    ∃ s : etaleFundamentalGroup Ω ((b ≫ σ) ≫ f) →* etaleFundamentalGroup Ω (b ≫ σ),
      Continuous s ∧ (etaleFundamentalGroup.map Ω f (b ≫ σ)).comp s = MonoidHom.id _ := by
  let φ := (etaleFundamentalGroup.map Ω f (b ≫ σ)).comp (etaleFundamentalGroup.map Ω σ b)
  have hbij : Function.Bijective φ := bijective_map_comp_map_of_universally_isHomeomorph σ f hg hess Ω b
  have hcont : Continuous φ := (etaleFundamentalGroup.continuous_map Ω f (b ≫ σ)).comp
    (etaleFundamentalGroup.continuous_map Ω σ b)
  let e := MulEquiv.ofBijective φ hbij
  have hsymm : Continuous e.symm :=
    (Continuous.homeoOfEquivCompactToT2 (f := e.toEquiv) hcont).symm.continuous
  refine ⟨(etaleFundamentalGroup.map Ω σ b).comp e.symm.toMonoidHom,
    (etaleFundamentalGroup.continuous_map Ω σ b).comp hsymm, MonoidHom.ext fun τ ↦ ?_⟩
  exact e.apply_symm_apply τ

/-- **IX.6.4**: let `S` be the spectrum of an Artin local ring with residue field `k` (here: there is a surjective
closed immersion `i : Spec k ⟶ S`), let `X` be a scheme over `S`, and let `x : Spec K ⟶ X` be a `K`-point over `k`,
where `K` is a purely inseparable extension of `k` (for example, `x` is a point of `X` whose residue field `K` is
radicial over `k`). Then `π₁(X, a) → π₁(S)` has a continuous section, for every geometric point `a` of `X` over `x`.
So the exact sequence of IX.6.1 is split. -/
theorem exists_section_etaleFundamentalGroup_map_of_isPurelyInseparable (k K : Type u) [Field k] [Field K]
    [Algebra k K] [IsPurelyInseparable k K] {X S : Scheme.{u}} (i : Spec (.of k) ⟶ S) [IsClosedImmersion i]
    [Surjective i] (f : X ⟶ S) (x : Spec (.of K) ⟶ X)
    (hx : x ≫ f = Spec.map (CommRingCat.ofHom (algebraMap k K)) ≫ i) (Ω : Type u) [Field Ω] [IsSepClosed Ω]
    (b : Spec (.of Ω) ⟶ Spec (.of K)) :
    ∃ s : etaleFundamentalGroup Ω ((b ≫ x) ≫ f) →* etaleFundamentalGroup Ω (b ≫ x),
      Continuous s ∧ (etaleFundamentalGroup.map Ω f (b ≫ x)).comp s = MonoidHom.id _ := by
  let g : Spec (.of K) ⟶ Spec (.of k) := Spec.map (CommRingCat.ofHom (algebraMap k K))
  have hflat : Flat g := by
    rw [HasRingHomProperty.Spec_iff (P := @Flat)]
    exact RingHom.flat_algebraMap_iff.mpr inferInstance
  have hsurj : Surjective g := ⟨fun y ↦ ⟨Classical.arbitrary _, Subsingleton.elim _ _⟩⟩
  have hinj : UniversallyInjective g := universallyInjective_specMap_of_isPurelyInseparable k K
  have hint : IsIntegralHom g := by
    rw [IsIntegralHom.SpecMap_iff]
    exact algebraMap_isIntegral_iff.mpr inferInstance
  have : ConnectedSpace S := i.surjective.connectedSpace i.continuous
  have hinj' : UniversallyInjective (x ≫ f) := by
    rw [hx]
    exact MorphismProperty.comp_mem _ g i hinj inferInstance
  have hclosed : UniversallyClosed (x ≫ f) := by
    rw [hx]
    exact inferInstanceAs (UniversallyClosed (g ≫ i))
  have hsurj' : Surjective (x ≫ f) := by
    rw [hx]
    exact inferInstanceAs (Surjective (g ≫ i))
  -- every étale covering of `Spec K` comes from `Spec k`, and then from `S`
  have hess : (MorphismProperty.Over.pullback FEt ⊤ (x ≫ f)).EssSurj := by
    have h1 : (MorphismProperty.Over.pullback FEt ⊤ g).EssSurj := essSurj_fetPullback_of_flat g
    have h2 : (MorphismProperty.Over.pullback FEt ⊤ i).EssSurj := essSurj_fetPullback_of_isClosedImmersion i
    have h3 : (MorphismProperty.Over.pullback FEt ⊤ i ⋙ MorphismProperty.Over.pullback FEt ⊤ g).EssSurj :=
      Functor.essSurj_comp _ _
    exact Functor.essSurj_of_iso ((MorphismProperty.Over.pullbackComp g i).symm ≪≫
      MorphismProperty.Over.pullbackCongr hx.symm)
  exact exists_section_of_universally_isHomeomorph x f
    (universally_isHomeomorph_of_universallyClosed (x ≫ f)) hess Ω b

end SGA.SGA1.ExposeIX
