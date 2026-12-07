/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.TorsorSpreadPoint
import SGA.SGA4.ExposeXVI.SmoothBaseChangeGroups

/-!
# SGA 4 XVI 1.1, 1.2 and 1.4 for sheaves of groups: the form with étale neighbourhoods

Let `X' = X ×_Y Y'`, where `f : X → Y` is quasi-compact and quasi-separated, and `g : Y' → Y` is flat and universally locally `0`-acyclic. Let `F` be a sheaf of groups on
`X`, and `F'` its inverse image on `X'`. Let `ξ'` be a geometric point of `Y'`.

* `exists_torsor_near`: suppose that `g` is also locally `1`-aspherical for a set `L` of primes which are invertible on `Y`, and that `F` is a sheaf of ind-`L`-groups. Near
  `ξ'`, a torsor on `X'` under `F'` is the inverse image of a torsor on `X ×_Y V` under `F`, for an étale neighbourhood `V` of `g(ξ')`.
* `exists_iso_near`: two torsors on `X` with isomorphic inverse images on `X'` are isomorphic on `X ×_Y V`, for an étale neighbourhood `V` of `g(ξ')`.
* `exists_torsor_near_of_smooth`: the case of a smooth `g`.

An element of a stalk of `R¹f_* F` is the class of a torsor on some `X ×_Y V`. So these two facts say that the stalk of the base change map `g^*(R¹f_* F) → R¹f'_* F'` at
`ξ'` is surjective and injective.
-/

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry
open AlgebraicGeometry.Scheme (SectionMap etalePullbackGroup isSheaf_etalePullbackGroup etaleRestrictTorsor etalePullbackTorsor)
open SGA.SGA1
open SGA.SGA1.ExposeXIII hiding FundamentalGroup

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA4.ExposeXVI

variable {X Y X' Y' : Scheme.{u}} {f : X ⟶ Y} {g : Y' ⟶ Y} {h : X' ⟶ X} {f' : X' ⟶ Y'} [QuasiCompact f] [QuasiSeparated f]
  (hsq : IsPullback h f' f g) {Ω : Type u} [Field Ω] [IsSepClosed Ω] (ξ' : Spec (.of Ω) ⟶ Y') {F : X.Etaleᵒᵖ ⥤ GrpCat.{u}}
  (hF : Presieve.IsSheaf X.smallEtaleTopology (F ⋙ forget GrpCat)) {F' : X'.Etaleᵒᵖ ⥤ GrpCat.{u}}
  (hF' : Presieve.IsSheaf X'.smallEtaleTopology (F' ⋙ forget GrpCat)) {Φ : SectionMap h (F ⋙ forget GrpCat) (F' ⋙ forget GrpCat)} (H : Φ.IsInverseImage)
  (hΦ : Φ.IsGroupMap)

include hsq hF hF' H hΦ in
/-- **XVI.1.1 for sheaves of groups, `q = 1`**, surjectivity near a geometric point: let `g` be flat, universally locally `0`-acyclic, and locally `1`-aspherical for a set
`L` of primes which are invertible on `Y`, and `F` a sheaf of ind-`L`-groups. Near `ξ'`, every torsor `P'` on `X'` under `F'` is the inverse image of a torsor `P` on
`X ×_Y V` under `F`, where `V` is an étale neighbourhood of `g(ξ')`. (SGA does not suppose that `g` is flat, or that the primes of `L` are invertible. It supposes that `g` is
universally locally `1`-aspherical.) -/
theorem exists_torsor_near [Flat g] (hg₀ : g.IsUniversallyLocallyZeroAcyclic) {L : Set ℕ} (hLY : L ⊆ primesInvertibleOn Y) (hg₁ : IsLocallyOneAspherical L g)
    (hL : IsIndLGroupSheaf L F) (P' : Torsor X'.smallEtaleTopology F') :
    ∃ (k : (ξ' ≫ g).AffineEtaleNbhd)
      (P : Torsor (((ξ' ≫ g).affineEtaleNbhdPullbackDiagram f).obj k).smallEtaleTopology (restrictGroup F (nbhdSnd f k)))
      (l : ξ'.AffineEtaleNbhd) (b : l.nbhd.left ⟶ k.nbhd.left)
      (m : (ξ'.affineEtaleNbhdPullbackDiagram f').obj l ⟶ ((ξ' ≫ g).affineEtaleNbhdPullbackDiagram f).obj k)
      (hm : m ≫ nbhdSnd f k = nbhdSnd f' l ≫ h)
      (Θ : SectionMap m P.obj (etaleRestrictTorsor (nbhdSnd f' l) P').obj),
      b ≫ k.nbhd.hom = l.nbhd.hom ≫ g ∧ m ≫ nbhdFst f k = nbhdFst f' l ≫ b ∧ l.point.left ≫ b = k.point.left ∧
      SectionMap.IsEquivariant (G := restrictGroup F (nbhdSnd f k)) (G' := restrictGroup F' (nbhdSnd f' l))
        (Φ.restrict (nbhdSnd f k) (nbhdSnd f' l) m hm) (P := P) (P' := etaleRestrictTorsor (nbhdSnd f' l) P') Θ := by
  have hqc' : QuasiCompact f' := MorphismProperty.of_isPullback hsq ‹_›
  have hqs' : QuasiSeparated f' := MorphismProperty.of_isPullback hsq ‹_›
  let q := pullback.snd (ξ' ≫ g).fromSpecStrictLocalization f
  let q' := pullback.snd ξ'.fromSpecStrictLocalization f'
  let r := Scheme.strictLocalizationPullbackMap hsq.w ξ'
  have hrq : r ≫ q = q' ≫ h := Scheme.strictLocalizationPullbackMap_snd _ _
  have hA := isSheaf_etalePullbackGroup q hF
  have hA' := isSheaf_etalePullbackGroup r hA
  have Hq := SectionMap.isInverseImage_unitGroup (m := q) hF
  have hΦq := SectionMap.isGroupMap_unitGroup (m := q) hF
  have Hr := SectionMap.isInverseImage_unitGroup (m := r) hA
  have hΦr := SectionMap.isGroupMap_unitGroup (m := r) hA
  obtain ⟨Φq', Hq', hΦq', hcomp⟩ := exists_sectionMap_comp_eq hF hF' hA' H hΦ (q' ≫ h) rfl (Hq.comp Hr (q' ≫ h) hrq) (hΦq.comp hΦr (q' ≫ h) hrq)
  obtain ⟨Q', Θ', hΘ'⟩ := SectionMap.exists_torsor hF' hA' Hq' hΦq' P'
  have hcK : CompactSpace ↥(pullback (ξ' ≫ g).fromSpecStrictLocalization f : Scheme.{u}) :=
    QuasiCompact.compactSpace_of_compactSpace (pullback.fst (ξ' ≫ g).fromSpecStrictLocalization f)
  have hsK : QuasiSeparatedSpace ↥(pullback (ξ' ≫ g).fromSpecStrictLocalization f : Scheme.{u}) :=
    quasiSeparatedSpace_of_quasiSeparated (pullback.fst (ξ' ≫ g).fromSpecStrictLocalization f)
  obtain ⟨Q, Ψ, hΨ⟩ := exists_torsor_strictLocalization ξ' (L := L)
    (fun ℓ hℓ ↦ ⟨(hLY hℓ).1, isUnit_natCast_strictLocalization (𝟙 Y) (ξ' ≫ g) (hLY hℓ)⟩) (Scheme.isPullback_strictLocalizationPullbackMap ξ' hsq) hA hA' Hr hΦr
    hg₀ hg₁ (hL.inverseImage hA Hq hΦq) Q'
  obtain ⟨k, P, l, b, m, hm, Θ, -, hb, hmb, hbp, hΘ, -⟩ := exists_torsor_sectionMap_of_strictLocalization hsq.w ξ' hF hF' H hΦ
    (𝟙 _) (𝟙 _) (r := r) (by rw [Category.comp_id, Category.id_comp]) (q := q) (Category.id_comp _) (q' := q') (Category.id_comp _) hrq hA hA'
    Hq hΦq hΦr Hq' hΦq' hcomp P' hΘ' hΨ
  exact ⟨k, P, l, b, m, hm, Θ, hb, hmb, hbp, hΘ⟩

include hsq hF hF' H hΦ in
/-- **XVI.1.2 for sheaves of groups, `q = 1`**, surjectivity near a geometric point: let `g` be smooth, and `F` a sheaf of ind-`L`-groups, where `L` is the set of the primes
which are invertible on `Y`. Near `ξ'`, every torsor `P'` on `X'` under `F'` is the inverse image of a torsor `P` on `X ×_Y V` under `F`, where `V` is an étale neighbourhood
of `g(ξ')`. The injectivity is `exists_iso_near`. -/
theorem exists_torsor_near_of_smooth [Smooth g] (hL : IsIndLGroupSheaf (primesInvertibleOn Y) F) (P' : Torsor X'.smallEtaleTopology F') :
    ∃ (k : (ξ' ≫ g).AffineEtaleNbhd)
      (P : Torsor (((ξ' ≫ g).affineEtaleNbhdPullbackDiagram f).obj k).smallEtaleTopology (restrictGroup F (nbhdSnd f k)))
      (l : ξ'.AffineEtaleNbhd) (b : l.nbhd.left ⟶ k.nbhd.left)
      (m : (ξ'.affineEtaleNbhdPullbackDiagram f').obj l ⟶ ((ξ' ≫ g).affineEtaleNbhdPullbackDiagram f).obj k)
      (hm : m ≫ nbhdSnd f k = nbhdSnd f' l ≫ h)
      (Θ : SectionMap m P.obj (etaleRestrictTorsor (nbhdSnd f' l) P').obj),
      b ≫ k.nbhd.hom = l.nbhd.hom ≫ g ∧ m ≫ nbhdFst f k = nbhdFst f' l ≫ b ∧ l.point.left ≫ b = k.point.left ∧
      SectionMap.IsEquivariant (G := restrictGroup F (nbhdSnd f k)) (G' := restrictGroup F' (nbhdSnd f' l))
        (Φ.restrict (nbhdSnd f k) (nbhdSnd f' l) m hm) (P := P) (P' := etaleRestrictTorsor (nbhdSnd f' l) P') Θ :=
  exists_torsor_near hsq ξ' hF hF' H hΦ (isUniversallyLocallyZeroAcyclic_of_smooth g) subset_rfl isLocallyOneAspherical_of_smooth_of_invertible hL P'

include hsq hF hF' H hΦ in
/-- **XVI.1.4 a)** for sheaves of groups, near a geometric point: let `g` be flat and universally locally `0`-acyclic. Two torsors on `X` under `F` which have the same inverse
image on `X'` are isomorphic on `X ×_Y V`, for an étale neighbourhood `V` of `g(ξ')`. Here `F` is any sheaf of groups. (To see that the stalk of the base change map at `ξ'`
is injective, apply this to étale neighbourhoods of `ξ'` and of `g(ξ')` in place of `Y'` and `Y`. SGA does not suppose that `g` is flat.) -/
theorem exists_iso_near [Flat g] (hg₀ : g.IsUniversallyLocallyZeroAcyclic) (R₁ R₂ : Torsor X.smallEtaleTopology F) {P' : Torsor X'.smallEtaleTopology F'}
    {Θ₁ : SectionMap h R₁.obj P'.obj} (hΘ₁ : Φ.IsEquivariant Θ₁) {Θ₂ : SectionMap h R₂.obj P'.obj} (hΘ₂ : Φ.IsEquivariant Θ₂) :
    ∃ k : (ξ' ≫ g).AffineEtaleNbhd, Nonempty (etaleRestrictTorsor (nbhdSnd f k) R₁ ≅ etaleRestrictTorsor (nbhdSnd f k) R₂) := by
  let q := pullback.snd (ξ' ≫ g).fromSpecStrictLocalization f
  let q' := pullback.snd ξ'.fromSpecStrictLocalization f'
  let r := Scheme.strictLocalizationPullbackMap hsq.w ξ'
  have hrq : r ≫ q = q' ≫ h := Scheme.strictLocalizationPullbackMap_snd _ _
  have hA := isSheaf_etalePullbackGroup q hF
  have hA' := isSheaf_etalePullbackGroup r hA
  have Hq := SectionMap.isInverseImage_unitGroup (m := q) hF
  have hΦq := SectionMap.isGroupMap_unitGroup (m := q) hF
  have Hr := SectionMap.isInverseImage_unitGroup (m := r) hA
  have hΦr := SectionMap.isGroupMap_unitGroup (m := r) hA
  obtain ⟨Φq', Hq', hΦq', hcomp⟩ := exists_sectionMap_comp_eq hF hF' hA' H hΦ (q' ≫ h) rfl (Hq.comp Hr (q' ≫ h) hrq) (hΦq.comp hΦr (q' ≫ h) hrq)
  obtain ⟨Q', Θ', hΘ'⟩ := SectionMap.exists_torsor hF' hA' Hq' hΦq' P'
  -- the two torsors on the strict localization
  let Q₁ := etalePullbackTorsor q hF R₁
  let Q₂ := etalePullbackTorsor q hF R₂
  have key {R : Torsor X.smallEtaleTopology F} {Θ : SectionMap h R.obj P'.obj} (hΘ : Φ.IsEquivariant Θ) :
      ∃ Ψ : SectionMap r (etalePullbackTorsor q hF R).obj Q'.obj, (SectionMap.unitGroup r hA).IsEquivariant Ψ := by
    have h₁ : (Φ.comp Φq' (q' ≫ h) rfl).IsEquivariant (Θ.comp Θ' (q' ≫ h) rfl) := hΘ.comp hΘ' (q' ≫ h) rfl
    have h₂ : ((SectionMap.unitGroup q hF).comp (SectionMap.unitGroup r hA) (q' ≫ h) hrq).IsEquivariant (Θ.comp Θ' (q' ≫ h) rfl) := fun W V k hk x p ↦ by
      refine (h₁ k hk x p).trans ?_
      exact congrArg (· • (Θ.comp Θ' (q' ≫ h) rfl).app k hk p) (hcomp k hk x)
    exact SectionMap.exists_desc hA hA' Hq hΦq Hr hΦr (q' ≫ h) hrq (SectionMap.isEquivariant_unitTorsor hF R) h₂
  obtain ⟨Ψ₁, hΨ₁⟩ := key hΘ₁
  obtain ⟨Ψ₂, hΨ₂⟩ := key hΘ₂
  have hK' : Q₁.class = Q₂.class := by
    refine ExposeXII.injective_H1_etalePullback r hA
      (restrictsBijectively_strictLocalization ξ' (Scheme.isPullback_strictLocalizationPullbackMap ξ' hsq) hg₀) ?_
    change (etalePullbackTorsor r hA Q₁).class = (etalePullbackTorsor r hA Q₂).class
    obtain ⟨i₁⟩ := SectionMap.nonempty_torsorIso Hr hΦr (SectionMap.isEquivariant_unitTorsor hA Q₁) hΨ₁
    obtain ⟨i₂⟩ := SectionMap.nonempty_torsorIso Hr hΦr (SectionMap.isEquivariant_unitTorsor hA Q₂) hΨ₂
    exact (Torsor.class_eq_class_iff _ _).2 ⟨i₁ ≪≫ i₂.symm⟩
  obtain ⟨φ⟩ := (Torsor.class_eq_class_iff _ _).1 hK'
  exact exists_iso_of_strictLocalization_iso hF (𝟙 _) (Category.id_comp _) R₁ R₂ φ

end SGA.SGA4.ExposeXVI
