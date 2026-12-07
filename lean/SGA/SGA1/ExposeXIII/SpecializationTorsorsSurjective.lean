/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.SpecializationSections
import SGA.SGA1.ExposeXIII.SpecializationTorsorsGeneric
import SGA.SGA1.ExposeXIII.SpecializationTorsorsLocal
import SGA.SGA1.ExposeXIII.TameHomSheaf
import SGA.SGA1.ExposeXIII.TorsorSpreadPoint

/-!
# SGA 1, Exposé XIII, 1.14, for sheaves of groups: the map `a₁` is bijective

Let `f : X ⟶ S` be universally locally `1`-aspherical for a set `L` of primes, and `F` a locally constant sheaf of `L`-groups on `X`, such that
`(F, f)` is cohomologically proper in dimension `≤ 1`. Let `T = Spec A ⟶ S` with `A` strictly henselian, and `t : Spec K ⟶ T` with `K` separably
closed.

* `exists_torsor_specialization`: every torsor under `F` on the geometric fibre `X ×_S Spec K` comes from a torsor on `X ×_S T`.
* `nonempty_iso_specialization`: this torsor is unique. This needs less: dimension `≤ 0`, `0`-acyclicity, and finite values.

If `T` is the strict localization of `S` at `s̄₂`, and `t` gives a specialization `s̄₁ → s̄₂`, then `H¹(X ×_S T, F)` is the stalk of `R¹f_* F` at
`s̄₂` and `H¹(X ×_S Spec K, F)` is the stalk at `s̄₁`. So this is the bijectivity of `a₁ : (R¹f_* F)_{s̄₂} ⟶ (R¹f_* F)_{s̄₁}`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite IsLocalRing
open AlgebraicGeometry.Scheme (SectionMap etalePullback etalePullbackTorsor RestrictsBijectively)

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA1.ExposeXIII

variable {X S : Scheme.{u}} {f : X ⟶ S} {F : X.Etaleᵒᵖ ⥤ GrpCat.{u}} {hF : Presieve.IsSheaf X.smallEtaleTopology (F ⋙ forget GrpCat)}
  {A : CommRingCat.{u}} [IsStrictlyHenselian A] {a : Spec A ⟶ S} {K : Type u} [Field K] [IsSepClosed K] {t : Spec (.of K) ⟶ Spec A}
  {XA XK : Scheme.{u}} {gA : XA ⟶ X} {fA : XA ⟶ Spec A} (hA : IsPullback gA fA f a) {m : XK ⟶ XA} {fK : XK ⟶ Spec (.of K)}
  (hK : IsPullback m fK fA t) {FA : XA.Etaleᵒᵖ ⥤ GrpCat.{u}} (hFA : Presieve.IsSheaf XA.smallEtaleTopology (FA ⋙ forget GrpCat))
  {FK : XK.Etaleᵒᵖ ⥤ GrpCat.{u}} (hFK : Presieve.IsSheaf XK.smallEtaleTopology (FK ⋙ forget GrpCat))
  {ΦA : SectionMap gA (F ⋙ forget GrpCat) (FA ⋙ forget GrpCat)} (HΦA : ΦA.IsInverseImage) (hΦA : ΦA.IsGroupMap)
  {ΦK : SectionMap m (FA ⋙ forget GrpCat) (FK ⋙ forget GrpCat)} (HΦK : ΦK.IsInverseImage) (hΦK : ΦK.IsGroupMap)

include hA hK hFA hFK HΦA hΦA HΦK hΦK in
/-- **XIII 1.14, the map `a₁` is surjective**: let `f : X ⟶ S` be universally locally `1`-aspherical for a set `L` of primes, and `F` a locally
constant sheaf of `L`-groups on `X`, such that `(F, f)` is cohomologically proper in dimension `≤ 1`. (Only the surjectivity in this condition is
used.) Let `Spec A ⟶ S` with `A` strictly henselian, and `Spec K ⟶ Spec A` with `K` separably closed. Every torsor under `F` on `X ×_S Spec K`
comes from a torsor on `X ×_S Spec A`.

Differences from SGA: `F` has finite values (SGA: ind-`L`-groups), `f` is locally `1`-aspherical after every change of base (SGA: locally
`1`-aspherical), and the stalks of `R¹f_* F` are replaced by the classes of torsors on `X ×_S Spec A` and on the geometric fibre. -/
theorem exists_torsor_specialization {L : Set ℕ} (hL : IsLocallyConstantLGroup L F) (H : IsSurjectiveBaseChangeR1 (𝟙 S) f hF)
    (hf : IsUniversallyLocallyOneAspherical L f) (P' : Torsor XK.smallEtaleTopology FK) :
    ∃ (P : Torsor XA.smallEtaleTopology FA) (Θ : SectionMap m P.obj P'.obj), ΦK.IsEquivariant Θ := by
  obtain ⟨A', _, _, _, _, φ, _, u, hu⟩ := exists_normal_strictlyHenselian t
  -- the base change to `A'`
  let XA' := pullback fA (Spec.map φ)
  let b : XA' ⟶ XA := pullback.fst fA (Spec.map φ)
  let fA' : XA' ⟶ Spec A' := pullback.snd fA (Spec.map φ)
  have hb : IsPullback b fA' fA (Spec.map φ) := IsPullback.of_hasPullback fA (Spec.map φ)
  have hacyc : IsLocallyOneAspherical L fA' := hf _ _ _ (hb.paste_horiz hA)
  have hFA' := Scheme.isSheaf_etalePullbackGroup b hFA
  have HΦb := SectionMap.isInverseImage_unitGroup (m := b) hFA
  have hΦb := SectionMap.isGroupMap_unitGroup (m := b) hFA
  -- the generic fibre
  let η := (Spec A').fromSpecStalk (genericPoint (Spec A'))
  let Xη := pullback fA' η
  let j : Xη ⟶ XA' := pullback.fst fA' η
  let fη : Xη ⟶ Spec (Spec A').functionField := pullback.snd fA' η
  have hj : IsPullback j fη fA' η := IsPullback.of_hasPullback fA' η
  have hFη := Scheme.isSheaf_etalePullbackGroup j hFA'
  have HΦj := SectionMap.isInverseImage_unitGroup (m := j) hFA'
  have hΦj := SectionMap.isGroupMap_unitGroup (m := j) hFA'
  -- the geometric fibre
  have hKs := isStrictlyHenselian_of_isSepClosed K
  have hηs : IsStrictlyHenselian (Spec A').functionField := isStrictlyHenselian_of_isSepClosed (Spec A').functionField
  let ψ : (Spec A').functionField ⟶ .of K := Spec.preimage u
  have hψ : Spec.map ψ = u := Spec.map_preimage u
  have hψl : IsLocalHom ψ.hom := ⟨fun c hc ↦ by
    by_contra hn
    have h0 : c = 0 := by
      by_contra hne
      exact hn (isUnit_iff_ne_zero.2 hne)
    rw [h0, map_zero] at hc
    exact not_isUnit_zero hc⟩
  have hbj : IsPullback (j ≫ b) fη fA (η ≫ Spec.map φ) := hj.paste_horiz hb
  let c : XK ⟶ Xη := hbj.lift m (fK ≫ u) (by rw [hK.w, Category.assoc, ← hu])
  have hc₁ : c ≫ j ≫ b = m := hbj.lift_fst _ _ _
  have hc₂ : c ≫ fη = fK ≫ u := hbj.lift_snd _ _ _
  have hc : IsPullback c fK fη (Spec.map ψ) := by
    refine IsPullback.of_right (h₁₂ := j ≫ b) (h₂₂ := η ≫ Spec.map φ) (v₁₃ := fA) ?_ (by rw [hc₂, hψ]) hbj
    rw [hc₁, hψ, hu]
    exact hK
  -- the groups
  let Φη := (SectionMap.unitGroup b hFA).comp (SectionMap.unitGroup j hFA') (j ≫ b) rfl
  have HΦη : Φη.IsInverseImage := HΦb.comp HΦj (j ≫ b) rfl
  have hΦη : Φη.IsGroupMap := hΦb.comp hΦj (j ≫ b) rfl
  obtain ⟨Φc, HΦc, hΦc, hcomp⟩ := exists_sectionMap_comp_eq hFA hFη hFK HΦη hΦη m hc₁ HΦK hΦK
  have HΦA' := HΦA.comp HΦb (b ≫ gA) rfl
  have hΦA' := hΦA.comp hΦb (b ≫ gA) rfl
  have HΦAη := HΦA.comp HΦη ((j ≫ b) ≫ gA) rfl
  have hΦAη := hΦA.comp hΦη ((j ≫ b) ≫ gA) rfl
  -- from the geometric fibre to the generic fibre, to `X ×_S Spec A'`, to `X ×_S Spec A`
  obtain ⟨Pη, Θη, hΘη⟩ := exists_torsor_of_isLocalHom (hbj.paste_horiz hA) hc hFη hFK HΦAη hΦAη HΦc hΦc H P'
  obtain ⟨PA', ΘA', hΘA'⟩ := exists_torsor_generic hacyc hj hFA' (hL.inverseImage HΦA' hΦA') hFη HΦj hΦj Pη
  obtain ⟨P, Θ, hΘ⟩ := exists_torsor_of_isLocalHom hA hb hFA hFA' HΦA hΦA HΦb hΦb H PA'
  refine ⟨P, (Θ.comp ΘA' (j ≫ b) rfl).comp Θη m hc₁, fun W V k hk g x ↦ ?_⟩
  exact ((hΘ.comp hΘA' (j ≫ b) rfl).comp hΘη m hc₁ k hk g x).trans (congrArg (· • _) (hcomp k hk g))

end SGA.SGA1.ExposeXIII
