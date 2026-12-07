/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXII.LocalRingsScheme
import SGA.SGA1.ExposeXII.MorphismComparisonGlobal

/-!
# SGA 1, Exposé XII, 3.1 (v), (vi): the fibres of `f` and of `f^an` at a point

SGA proves XII.3.1 (v) (`f` normal iff `f^an` normal) and (vi) (`f` reduced iff `f^an` reduced)
in two steps: by XII.2.1 (vi), (vii), the fibres of `f^an` at the points of `Y^an` are normal
(resp. reduced) iff the fibres of `f` at the closed points of `Y` are; then `f` is flat iff
`f^an` is (XII.3.1 (i)), and the set of points where `f` is normal (resp. reduced) is open
(EGA IV 12.1.6), so that the closed points suffice.

This file has the first step, at each point `x` of `X^an`: the local ring
`𝒪_{X, φ(x)}/𝔪_{f(φ(x))} 𝒪_{X, φ(x)}` of the fibre of `f` through the closed point `φ(x)` is
reduced (resp. a normal domain) iff the local ring `𝒪_{X^an, x}/𝔪_{f^an(x)} 𝒪_{X^an, x}` of the
fibre of `f^an` is.

* `IsComparisonHom.quotientMap`: a comparison homomorphism `B₀ → B₁` induces a comparison
  homomorphism `B₀/I → B₁/I B₁`;
* `isComparisonHom_closedFibreMap`: in a square of local homomorphisms whose vertical maps are
  comparison homomorphisms, so is the induced map of closed fibres;
* `LocallyRingedSpaceComparison.isReduced_fibre_iff`,
  `LocallyRingedSpaceComparison.isDomain_and_isIntegrallyClosed_fibre_iff`: for an abstract
  comparison square;
* `AnalyticGluing.isReduced_fibre_analyticMap_iff`,
  `AnalyticGluing.isDomain_and_isIntegrallyClosed_fibre_analyticMap_iff`: for `f^an`, `X` and `Y`
  separated;
* `AnalyticGluing.flat_and_forall_isReduced_fibre_iff_forall_analyticMap`,
  `AnalyticGluing.flat_and_forall_isIntegrallyClosed_fibre_iff_forall_analyticMap`: `f` is flat
  with reduced (resp. normal) fibre local rings at all closed points of `X` iff `f^an` is flat
  with reduced (resp. normal) fibre local rings at all points.

Not formalized, hence XII.3.1 (v), (vi) are not proved in SGA's form: that a flat `f` whose fibres
are reduced (resp. normal) at the closed points of `X` is a reduced (resp. normal) morphism, i.e.
has geometrically reduced (resp. normal) fibres over every point of `Y` (EGA IV 12.1.6), and the
identification of `𝒪_{X, x}/𝔪_{f(x)} 𝒪_{X, x}` with the local ring of the fibre `X_{f(x)}` at `x`.
(Over a closed point of `Y` the residue field is `ℂ`, so reduced and geometrically reduced
agree.)
-/

universe u

noncomputable section

open CategoryTheory AlgebraicGeometry AnalyticGeometry IsLocalRing

namespace SGA.SGA1.ExposeXII

namespace IsComparisonHom

variable {B₀ B₁ : Type u} [CommRing B₀] [CommRing B₁] [IsLocalRing B₀] [IsLocalRing B₁]
  {b : B₀ →+* B₁} [IsLocalHom b] {I : Ideal B₀} {J : Ideal B₁}

omit [IsLocalRing B₀] in
/-- The map `B₀/I → B₁/J` induced by a local homomorphism is local. -/
lemma isLocalHom_quotientMap (h : I ≤ J.comap b) [IsLocalRing (B₀ ⧸ I)] [IsLocalRing (B₁ ⧸ J)] :
    IsLocalHom (Ideal.quotientMap J b h) := by
  refine ⟨fun x hx ↦ ?_⟩
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [Ideal.quotientMap_mk] at hx
  have hbx : IsUnit (b x) := by
    by_contra hb
    have h₁ : Ideal.Quotient.mk J (b x) ∈ (maximalIdeal B₁).map (Ideal.Quotient.mk J) :=
      Ideal.mem_map_of_mem _ hb
    rw [map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective] at h₁
    exact h₁ hx
  exact ((isUnit_map_iff b x).mp hbx).map _

/-- A comparison homomorphism `b : B₀ → B₁` induces a comparison homomorphism
`B₀/I → B₁/I B₁` for every proper ideal `I` (the local rings at a point of a closed subspace). -/
theorem quotientMap (hb : IsComparisonHom b) (h : I ≤ J.comap b) (hIJ : I.map b = J)
    [IsLocalRing (B₀ ⧸ I)] [IsLocalRing (B₁ ⧸ J)] :
    haveI := isLocalHom_quotientMap (b := b) h
    IsComparisonHom (Ideal.quotientMap J b h) := by
  subst hIJ
  have := isLocalHom_quotientMap (b := b) h
  refine ⟨hb.flat.quotientMap I, ?_, (ResidueField.map _).injective, fun z ↦ ?_⟩
  · have h₁ := map_maximalIdeal_of_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
    have h₂ := map_maximalIdeal_of_surjective (Ideal.Quotient.mk (I.map b))
      Ideal.Quotient.mk_surjective
    rw [← h₁, ← h₂, ← hb.map_maximalIdeal, Ideal.map_map (Ideal.Quotient.mk I),
      Ideal.map_map b (Ideal.Quotient.mk (I.map b))]
    rfl
  · obtain ⟨z, rfl⟩ := residue_surjective z
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨w, hw⟩ := hb.bijective_residueFieldMap.2 (residue B₁ z)
    obtain ⟨w, rfl⟩ := residue_surjective w
    refine ⟨residue _ (Ideal.Quotient.mk I w), ?_⟩
    rw [ResidueField.map_residue, Ideal.quotientMap_mk, ← sub_eq_zero, ← map_sub, ← map_sub,
      residue_eq_zero_iff, ← map_maximalIdeal_of_surjective (Ideal.Quotient.mk (I.map b))
        Ideal.Quotient.mk_surjective]
    refine Ideal.mem_map_of_mem _ ?_
    rwa [← residue_eq_zero_iff, map_sub, sub_eq_zero, ← ResidueField.map_residue]

end IsComparisonHom

section Square

variable {A₀ B₀ A₁ B₁ : Type u} [CommRing A₀] [CommRing B₀] [CommRing A₁] [CommRing B₁]
  [IsLocalRing A₀] [IsLocalRing B₀] [IsLocalRing A₁] [IsLocalRing B₁]
  (u : A₀ →+* B₀) (v : A₁ →+* B₁) (a : A₀ →+* A₁) (b : B₀ →+* B₁)
  [IsLocalHom u] [IsLocalHom v] [IsLocalHom a] [IsLocalHom b]

omit [IsLocalRing B₀] [IsLocalRing B₁] [IsLocalHom u] [IsLocalHom v] [IsLocalHom b] in
lemma map_maximalIdeal_le_comap_of_square (hsq : v.comp a = b.comp u) :
    (maximalIdeal A₀).map u ≤ ((maximalIdeal A₁).map v).comap b := by
  rw [← Ideal.map_le_iff_le_comap, Ideal.map_map, ← hsq, ← Ideal.map_map]
  exact Ideal.map_mono (map_maximalIdeal_le a)

/-- The map of closed fibres `B₀/𝔪_{A₀} B₀ → B₁/𝔪_{A₁} B₁` of a commutative square of local
homomorphisms. -/
def closedFibreMap (hsq : v.comp a = b.comp u) :
    B₀ ⧸ (maximalIdeal A₀).map u →+* B₁ ⧸ (maximalIdeal A₁).map v :=
  Ideal.quotientMap _ b (map_maximalIdeal_le_comap_of_square u v a b hsq)

/-- In a commutative square of local homomorphisms whose vertical maps are comparison
homomorphisms, the map of closed fibres `B₀/𝔪_{A₀} B₀ → B₁/𝔪_{A₁} B₁` is a comparison
homomorphism. -/
theorem isComparisonHom_closedFibreMap (hsq : v.comp a = b.comp u) (ha : IsComparisonHom a)
    (hb : IsComparisonHom b) :
    haveI := isLocalRing_fibre u
    haveI := isLocalRing_fibre v
    haveI : IsLocalHom (closedFibreMap u v a b hsq) := IsComparisonHom.isLocalHom_quotientMap _
    IsComparisonHom (closedFibreMap u v a b hsq) := by
  have := isLocalRing_fibre u
  have := isLocalRing_fibre v
  refine hb.quotientMap _ ?_
  rw [← ha.map_maximalIdeal, Ideal.map_map, Ideal.map_map, hsq]

variable [IsNoetherianRing B₀] [IsNoetherianRing B₁]

/-- A quotient of an excellent ring is excellent. -/
lemma isExcellent_quotient {R : Type u} [CommRing R] (hR : IsExcellent R) (I : Ideal R) :
    IsExcellent (R ⧸ I) :=
  (isExcellent_of_standard_classes_and_finiteType.{u, u}).2.2.2.2 R (R ⧸ I) hR

/-- XII.3.1 (vi), local form: in a commutative square of local homomorphisms of noetherian local
rings whose vertical maps are comparison homomorphisms, with `B₀` excellent, the closed fibres
`B₀/𝔪_{A₀}B₀` and `B₁/𝔪_{A₁}B₁` are reduced together. -/
theorem isReduced_fibre_iff_of_comparison (hsq : v.comp a = b.comp u) (ha : IsComparisonHom a)
    (hb : IsComparisonHom b) (hB₀ : IsExcellent B₀) :
    IsReduced (B₀ ⧸ (maximalIdeal A₀).map u) ↔ IsReduced (B₁ ⧸ (maximalIdeal A₁).map v) :=
  haveI := isLocalRing_fibre u
  haveI := isLocalRing_fibre v
  haveI : IsLocalHom (closedFibreMap u v a b hsq) := IsComparisonHom.isLocalHom_quotientMap _
  (isComparisonHom_closedFibreMap u v a b hsq ha hb).isReduced_iff (isExcellent_quotient hB₀ _)

/-- XII.3.1 (v), local form: in a commutative square of local homomorphisms of noetherian local
rings whose vertical maps are comparison homomorphisms, with `B₀` excellent, the closed fibres
`B₀/𝔪_{A₀}B₀` and `B₁/𝔪_{A₁}B₁` are normal domains together. -/
theorem isDomain_and_isIntegrallyClosed_fibre_iff_of_comparison (hsq : v.comp a = b.comp u)
    (ha : IsComparisonHom a) (hb : IsComparisonHom b) (hB₀ : IsExcellent B₀) :
    IsDomain (B₀ ⧸ (maximalIdeal A₀).map u) ∧
        IsIntegrallyClosed (B₀ ⧸ (maximalIdeal A₀).map u) ↔
      IsDomain (B₁ ⧸ (maximalIdeal A₁).map v) ∧
        IsIntegrallyClosed (B₁ ⧸ (maximalIdeal A₁).map v) :=
  haveI := isLocalRing_fibre u
  haveI := isLocalRing_fibre v
  haveI : IsLocalHom (closedFibreMap u v a b hsq) := IsComparisonHom.isLocalHom_quotientMap _
  (isComparisonHom_closedFibreMap u v a b hsq ha hb).isDomain_and_isIntegrallyClosed_iff
    (isExcellent_quotient hB₀ _)

end Square

namespace LocallyRingedSpaceComparison

variable {K : Type u} [Field K] {X Y : Scheme.{u}} (sX : X ⟶ Spec (.of K))
  [LocallyOfFiniteType sX] {X' Y' : LocallyRingedSpace.{u}} {f : X ⟶ Y} {f' : X' ⟶ Y'}
  {φX : X' ⟶ X.toLocallyRingedSpace} {φY : Y' ⟶ Y.toLocallyRingedSpace}

include sX

/-- XII.3.1 (vi), pointwise: in a commutative square of locally ringed spaces over a morphism
`f : X → Y` of schemes, `X` locally of finite type over a field, whose horizontal maps `φX`, `φY`
are comparison morphisms, the closed fibre `𝒪_{X, φX x'}/𝔪_{f(φX x')}𝒪_{X, φX x'}` of `f` is
reduced iff the closed fibre `𝒪_{X', x'}/𝔪_{f'(x')}𝒪_{X', x'}` of `f'` is. -/
theorem isReduced_fibre_iff (hsq : f' ≫ φY = φX ≫ f.toLRSHom) (hX : IsComparison φX)
    (hY : IsComparison φY) (x' : X') :
    IsReduced (X.presheaf.stalk (φX.base x') ⧸
        (maximalIdeal _).map (f.stalkMap (φX.base x')).hom) ↔
      IsReduced (X'.presheaf.stalk x' ⧸ (maximalIdeal _).map (f'.stalkMap x').hom) := by
  have := hX.isNoetherianRing_stalk x'
  have := hX.isNoetherianRing_stalk_base x'
  have e : (X.presheaf.stalk (φX.base x') ⧸
      (maximalIdeal _).map (algStalkMap f.toLRSHom f' φX φY hsq x')) ≃+*
      (X.presheaf.stalk (φX.base x') ⧸ (maximalIdeal _).map (f.stalkMap (φX.base x')).hom) :=
    Ideal.quotEquivOfEq (map_maximalIdeal_algStalkMap hsq x')
  rw [← isReduced_fibre_iff_of_comparison (algStalkMap f.toLRSHom f' φX φY hsq x') _ _ _
    (stalkMap_comp_eq f.toLRSHom f' φX φY hsq x') (hY.isComparisonHom _) (hX.isComparisonHom x')
    (isExcellent_stalk_of_field sX (φX.base x'))]
  exact ⟨fun _ ↦ isReduced_of_injective e.toRingHom e.injective,
    fun _ ↦ isReduced_of_injective e.symm.toRingHom e.symm.injective⟩

/-- XII.3.1 (v), pointwise: in a commutative square of locally ringed spaces over a morphism
`f : X → Y` of schemes, `X` locally of finite type over a field, whose horizontal maps `φX`, `φY`
are comparison morphisms, the closed fibre `𝒪_{X, φX x'}/𝔪_{f(φX x')}𝒪_{X, φX x'}` of `f` is a
normal domain iff the closed fibre `𝒪_{X', x'}/𝔪_{f'(x')}𝒪_{X', x'}` of `f'` is. -/
theorem isDomain_and_isIntegrallyClosed_fibre_iff (hsq : f' ≫ φY = φX ≫ f.toLRSHom)
    (hX : IsComparison φX) (hY : IsComparison φY) (x' : X') :
    IsDomain (X.presheaf.stalk (φX.base x') ⧸
          (maximalIdeal _).map (f.stalkMap (φX.base x')).hom) ∧
        IsIntegrallyClosed (X.presheaf.stalk (φX.base x') ⧸
          (maximalIdeal _).map (f.stalkMap (φX.base x')).hom) ↔
      IsDomain (X'.presheaf.stalk x' ⧸ (maximalIdeal _).map (f'.stalkMap x').hom) ∧
        IsIntegrallyClosed
          (X'.presheaf.stalk x' ⧸ (maximalIdeal _).map (f'.stalkMap x').hom) := by
  have := hX.isNoetherianRing_stalk x'
  have := hX.isNoetherianRing_stalk_base x'
  have e : (X.presheaf.stalk (φX.base x') ⧸
      (maximalIdeal _).map (algStalkMap f.toLRSHom f' φX φY hsq x')) ≃+*
      (X.presheaf.stalk (φX.base x') ⧸ (maximalIdeal _).map (f.stalkMap (φX.base x')).hom) :=
    Ideal.quotEquivOfEq (map_maximalIdeal_algStalkMap hsq x')
  rw [← isDomain_and_isIntegrallyClosed_fibre_iff_of_comparison
    (algStalkMap f.toLRSHom f' φX φY hsq x') _ _ _
    (stalkMap_comp_eq f.toLRSHom f' φX φY hsq x') (hY.isComparisonHom _) (hX.isComparisonHom x')
    (isExcellent_stalk_of_field sX (φX.base x'))]
  exact ⟨fun ⟨_, _⟩ ↦ ⟨e.toMulEquiv.isDomain _, .of_equiv e.symm⟩,
    fun ⟨_, _⟩ ↦ ⟨e.symm.toMulEquiv.isDomain _, .of_equiv e⟩⟩

end LocallyRingedSpaceComparison

namespace AnalyticGluing

open LocallyRingedSpaceComparison

variable {X Y : Scheme.{0}} [X.Over (Spec (.of ℂ))] [LocallyOfFiniteType (X ↘ Spec (.of ℂ))]
  [Y.Over (Spec (.of ℂ))] [LocallyOfFiniteType (Y ↘ Spec (.of ℂ))]
  [IsSeparated (X ↘ Spec (.of ℂ))] [IsSeparated (Y ↘ Spec (.of ℂ))]
  (f : X ⟶ Y) [f.IsOver (Spec (.of ℂ))]

/-- XII.3.1 (vi), comparison of the fibres at a point: for a morphism `f : X → Y` of separated
`ℂ`-schemes locally of finite type and `x ∈ X^an`, the local ring
`𝒪_{X, φ(x)}/𝔪_{f(φ(x))} 𝒪_{X, φ(x)}` of the fibre of `f` at `φ(x)` is reduced iff the local ring
`𝒪_{X^an, x}/𝔪_{f^an(x)} 𝒪_{X^an, x}` of the fibre of `f^an` at `x` is. -/
theorem isReduced_fibre_analyticMap_iff (x : analyticSpace X) :
    IsReduced (X.presheaf.stalk ((toScheme X).base x) ⧸
        (maximalIdeal _).map (f.stalkMap ((toScheme X).base x)).hom) ↔
      IsReduced ((analyticSpace X).presheaf.stalk x ⧸
        (maximalIdeal _).map ((analyticMap f).stalkMap x).hom) :=
  isReduced_fibre_iff (X ↘ Spec (.of ℂ)) (analyticMap_toScheme f) isComparison_toScheme
    isComparison_toScheme x

/-- XII.3.1 (v), comparison of the fibres at a point: for a morphism `f : X → Y` of separated
`ℂ`-schemes locally of finite type and `x ∈ X^an`, the local ring
`𝒪_{X, φ(x)}/𝔪_{f(φ(x))} 𝒪_{X, φ(x)}` of the fibre of `f` at `φ(x)` is a normal domain iff the
local ring `𝒪_{X^an, x}/𝔪_{f^an(x)} 𝒪_{X^an, x}` of the fibre of `f^an` at `x` is. -/
theorem isDomain_and_isIntegrallyClosed_fibre_analyticMap_iff (x : analyticSpace X) :
    IsDomain (X.presheaf.stalk ((toScheme X).base x) ⧸
          (maximalIdeal _).map (f.stalkMap ((toScheme X).base x)).hom) ∧
        IsIntegrallyClosed (X.presheaf.stalk ((toScheme X).base x) ⧸
          (maximalIdeal _).map (f.stalkMap ((toScheme X).base x)).hom) ↔
      IsDomain ((analyticSpace X).presheaf.stalk x ⧸
          (maximalIdeal _).map ((analyticMap f).stalkMap x).hom) ∧
        IsIntegrallyClosed ((analyticSpace X).presheaf.stalk x ⧸
          (maximalIdeal _).map ((analyticMap f).stalkMap x).hom) :=
  isDomain_and_isIntegrallyClosed_fibre_iff (X ↘ Spec (.of ℂ)) (analyticMap_toScheme f)
    isComparison_toScheme isComparison_toScheme x

/-- XII.3.1 (vi), at the closed points: a morphism `f : X → Y` of separated `ℂ`-schemes locally
of finite type is flat with reduced fibre local rings `𝒪_{X, x}/𝔪_{f(x)} 𝒪_{X, x}` at all closed
points `x` of `X` iff `f^an` is flat with reduced fibre local rings at all points.

SGA's statement is that `f` is a reduced morphism (flat with geometrically reduced fibres over
every point of `Y`) iff `f^an` is; the passage from the closed points of `X` to all fibres
(EGA IV 12.1.6) is not formalized. -/
theorem flat_and_forall_isReduced_fibre_iff_forall_analyticMap :
    (Flat f ∧ ∀ x ∈ closedPoints X,
        IsReduced (X.presheaf.stalk x ⧸ (maximalIdeal _).map (f.stalkMap x).hom)) ↔
      ∀ x, ((analyticMap f).stalkMap x).hom.Flat ∧
        IsReduced ((analyticSpace X).presheaf.stalk x ⧸
          (maximalIdeal _).map ((analyticMap f).stalkMap x).hom) := by
  rw [forall_and, ← flat_iff_forall_flat_stalkMap_analyticMap]
  refine and_congr_right fun _ ↦ ⟨fun h x ↦ (isReduced_fibre_analyticMap_iff f x).mp
    (h _ (range_toScheme_base.subset ⟨x, rfl⟩)), fun h y hy ↦ ?_⟩
  obtain ⟨x, rfl⟩ := range_toScheme_base.symm.subset hy
  exact (isReduced_fibre_analyticMap_iff f x).mpr (h x)

/-- XII.3.1 (v), at the closed points: a morphism `f : X → Y` of separated `ℂ`-schemes locally
of finite type is flat with normal fibre local rings `𝒪_{X, x}/𝔪_{f(x)} 𝒪_{X, x}` at all closed
points `x` of `X` iff `f^an` is flat with normal fibre local rings at all points.

SGA's statement is that `f` is a normal morphism (flat with geometrically normal fibres over
every point of `Y`) iff `f^an` is; the passage from the closed points of `X` to all fibres
(EGA IV 12.1.6) is not formalized. -/
theorem flat_and_forall_isIntegrallyClosed_fibre_iff_forall_analyticMap :
    (Flat f ∧ ∀ x ∈ closedPoints X,
        IsDomain (X.presheaf.stalk x ⧸ (maximalIdeal _).map (f.stalkMap x).hom) ∧
          IsIntegrallyClosed (X.presheaf.stalk x ⧸ (maximalIdeal _).map (f.stalkMap x).hom)) ↔
      ∀ x, ((analyticMap f).stalkMap x).hom.Flat ∧
        IsDomain ((analyticSpace X).presheaf.stalk x ⧸
          (maximalIdeal _).map ((analyticMap f).stalkMap x).hom) ∧
        IsIntegrallyClosed ((analyticSpace X).presheaf.stalk x ⧸
          (maximalIdeal _).map ((analyticMap f).stalkMap x).hom) := by
  rw [forall_and, ← flat_iff_forall_flat_stalkMap_analyticMap]
  refine and_congr_right fun _ ↦ ⟨fun h x ↦
    (isDomain_and_isIntegrallyClosed_fibre_analyticMap_iff f x).mp
      (h _ (range_toScheme_base.subset ⟨x, rfl⟩)), fun h y hy ↦ ?_⟩
  obtain ⟨x, rfl⟩ := range_toScheme_base.symm.subset hy
  exact (isDomain_and_isIntegrallyClosed_fibre_analyticMap_iff f x).mpr (h x)

end AnalyticGluing

end SGA.SGA1.ExposeXII
