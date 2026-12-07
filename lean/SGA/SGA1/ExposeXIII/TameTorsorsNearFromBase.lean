/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.TameTorsorsFromBase
import SGA.SGA1.ExposeXIII.TameTorsorsNear

/-!
# SGA 1, Exposé XIII, 2.4.3, case a), near a point

Let `D` be a divisor of `X` with strictly normal crossings relative to `S`, `U` its complement, and `F` the inverse image on `U` of a sheaf
of groups `G` on `S`. Let `X' ⟶ X` be a map over `S' ⟶ S` that keeps the crossings normal, `ξ'` a geometric point of `X'` over the
divisor, `U'` the inverse image of `U`, and `F'` that of `F`. Suppose that `G` is constructible on the strict localization of `S`.

* `exists_torsor_near_fromBase`: a torsor under `F'` which is tame near `ξ'` is, near `ξ'`, the inverse image of a torsor under `F`, defined
  near `g(ξ')`, whose inverse image on `Ū` is tame.
* `exists_iso_near_fromBase`: two torsors under `F`, tame near `g(ξ')`, with the same inverse image, are isomorphic near `g(ξ')`.

The proofs are those of case b) (`SGA.SGA1.ExposeXIII.TameTorsorsNear`), with another bijection on strict localizations.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite TopologicalSpace
open AlgebraicGeometry.Scheme (SectionMap etalePullback etalePullbackTorsor etaleRestrictTorsor IsConstructibleSheaf)

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA1.ExposeXIII

variable {X X' S S' : Scheme.{u}} {Ω : Type u} [Field Ω] [IsAlgClosed Ω] {g : X' ⟶ X} {t : S' ⟶ S} {p : X ⟶ S} {p' : X' ⟶ S'}
  (wS : g ≫ p = p' ≫ t) (ξ' : Spec (.of Ω) ⟶ X') {ι : Type} [Finite ι] {f : ι → Γ(X, ⊤)}
  (hf : IsStrictNormalCrossings p f) (hf' : IsStrictNormalCrossings p' (pullbackFunctions g f))
  (hξ : (ξ' ≫ g).imagePoint ∈ ⋃ i, X.zeroLocus {f i})
  {U U' : Scheme.{u}} {i : U ⟶ X} [IsOpenImmersion i] (hi : Set.range i = (⨅ j, X.basicOpen (f j) : X.Opens))
  {i' : U' ⟶ X'} [IsOpenImmersion i'] (hi' : Set.range i' = (⨅ j, X'.basicOpen (pullbackFunctions g f j) : X'.Opens))
  {h : U' ⟶ U} (w : h ≫ i = i' ≫ g)
  {G : S.Etaleᵒᵖ ⥤ GrpCat.{u}} (hG : Presieve.IsSheaf S.smallEtaleTopology (G ⋙ forget GrpCat))
  {F : U.Etaleᵒᵖ ⥤ GrpCat.{u}} (hF : Presieve.IsSheaf U.smallEtaleTopology (F ⋙ forget GrpCat))
  {F' : U'.Etaleᵒᵖ ⥤ GrpCat.{u}} (hF' : Presieve.IsSheaf U'.smallEtaleTopology (F' ⋙ forget GrpCat))
  {Φ₀ : SectionMap (i ≫ p) (G ⋙ forget GrpCat) (F ⋙ forget GrpCat)} (H₀ : Φ₀.IsInverseImage) (hΦ₀ : Φ₀.IsGroupMap)
  {Φ : SectionMap h (F ⋙ forget GrpCat) (F' ⋙ forget GrpCat)} (H : Φ.IsInverseImage) (hΦ : Φ.IsGroupMap)
  (hGc : IsConstructibleSheaf (groupSheaf (Scheme.isSheaf_etalePullbackGroup ((ξ' ≫ g) ≫ p).fromSpecStrictLocalization hG)))

omit [IsAlgClosed Ω] [Finite ι] [IsOpenImmersion i'] in
lemma complementToOpen_comp_comp [IsSepClosed Ω] (ξ : Spec (.of Ω) ⟶ X) (p : X ⟶ S) :
    complementToOpen ξ hi ≫ i ≫ p = (complementOpens ξ f).ι ≫ ξ.fromSpecStrictLocalization ≫ p := by
  rw [← Category.assoc, complementToOpen_comp, Category.assoc]

section Complement

variable {A : (complementOpens (ξ' ≫ g) f : Scheme.{u}).Etaleᵒᵖ ⥤ GrpCat.{u}}
  (hA : Presieve.IsSheaf (complementOpens (ξ' ≫ g) f : Scheme.{u}).smallEtaleTopology (A ⋙ forget GrpCat))
  {A' : (complementOpens ξ' (pullbackFunctions g f) : Scheme.{u}).Etaleᵒᵖ ⥤ GrpCat.{u}}
  (hA' : Presieve.IsSheaf (complementOpens ξ' (pullbackFunctions g f) : Scheme.{u}).smallEtaleTopology (A' ⋙ forget GrpCat))
  {Φq : SectionMap (complementToOpen (ξ' ≫ g) hi) (F ⋙ forget GrpCat) (A ⋙ forget GrpCat)} (Hq : Φq.IsInverseImage)
  (hΦq : Φq.IsGroupMap) {Φr : SectionMap (complementMap g ξ' f) (A ⋙ forget GrpCat) (A' ⋙ forget GrpCat)} (Hr : Φr.IsInverseImage)
  (hΦr : Φr.IsGroupMap)

include wS hf hf' hξ hG hA hA' H₀ hΦ₀ Hq hΦq Hr hΦr hGc in
/-- `exists_torsor_of_isTamelyRamifiedSheaf_fromBase`, for the inverse image on `Ū` of the group `F` on `U`. -/
lemma exists_torsor_complement_fromBase
    (Q' : Torsor (complementOpens ξ' (pullbackFunctions g f) : Scheme.{u}).smallEtaleTopology A')
    (hQ' : IsTamelyRamifiedSheaf (ξ'.fromSpecStrictLocalization ≫ p')
      (ξ'.fromSpecStrictLocalization ⁻¹' ⋃ i, X'.zeroLocus {pullbackFunctions g f i}) (complementOpens ξ' (pullbackFunctions g f))
      Q'.toSheaf) :
    ∃ (Q : Torsor (complementOpens (ξ' ≫ g) f : Scheme.{u}).smallEtaleTopology A) (Ψ : SectionMap (complementMap g ξ' f) Q.obj Q'.obj),
      Φr.IsEquivariant Ψ ∧ IsTamelyRamifiedSheaf ((ξ' ≫ g).fromSpecStrictLocalization ≫ p)
        ((ξ' ≫ g).fromSpecStrictLocalization ⁻¹' ⋃ i, X.zeroLocus {f i}) (complementOpens (ξ' ≫ g) f) Q.toSheaf :=
  exists_torsor_of_isTamelyRamifiedSheaf_fromBase wS ξ' hf hf' hξ hG hA hA' (H₀.comp Hq _ (complementToOpen_comp_comp hi (ξ' ≫ g) p))
    (hΦ₀.comp hΦq _ (complementToOpen_comp_comp hi (ξ' ≫ g) p)) Hr hΦr hGc Q' hQ'

end Complement

section Spread

variable {A : (complementOpens (ξ' ≫ g) f : Scheme.{u}).Etaleᵒᵖ ⥤ GrpCat.{u}}
  (hA : Presieve.IsSheaf (complementOpens (ξ' ≫ g) f : Scheme.{u}).smallEtaleTopology (A ⋙ forget GrpCat))
  {A' : (complementOpens ξ' (pullbackFunctions g f) : Scheme.{u}).Etaleᵒᵖ ⥤ GrpCat.{u}}
  (hA' : Presieve.IsSheaf (complementOpens ξ' (pullbackFunctions g f) : Scheme.{u}).smallEtaleTopology (A' ⋙ forget GrpCat))
  {Φq : SectionMap (complementToOpen (ξ' ≫ g) hi) (F ⋙ forget GrpCat) (A ⋙ forget GrpCat)} (Hq : Φq.IsInverseImage)
  (hΦq : Φq.IsGroupMap) {Φr : SectionMap (complementMap g ξ' f) (A ⋙ forget GrpCat) (A' ⋙ forget GrpCat)}
  (hΦr : Φr.IsGroupMap) {Φq' : SectionMap (complementToOpen ξ' hi') (F' ⋙ forget GrpCat) (A' ⋙ forget GrpCat)}
  (Hq' : Φq'.IsInverseImage) (hΦq' : Φq'.IsGroupMap)
  (hrq : complementMap g ξ' f ≫ complementToOpen (ξ' ≫ g) hi = complementToOpen ξ' hi' ≫ h)
  (hcomp : ∀ ⦃W : U.Etale⦄ ⦃N : (complementOpens ξ' (pullbackFunctions g f) : Scheme.{u}).Etale⦄ (j : N.left ⟶ W.left)
    (hj : j ≫ W.hom = N.hom ≫ complementToOpen ξ' hi' ≫ h) (x : F.obj (op W)),
      (Φ.comp Φq' (complementToOpen ξ' hi' ≫ h) rfl).app j hj x = (Φq.comp Φr (complementToOpen ξ' hi' ≫ h) hrq).app j hj x)

include hF hF' H hΦ w hA hA' Hq hΦq hΦr Hq' hΦq' hcomp in
omit [IsAlgClosed Ω] in
/-- If the inverse image of `P'` on `Ū'` comes from a tame torsor `Q` on `Ū`, then `P'` comes, near the point, from a torsor whose
inverse image on `Ū` is tame. -/
lemma exists_torsor_near_of_complement [IsSepClosed Ω] (P' : Torsor U'.smallEtaleTopology F')
    {Q' : Torsor (complementOpens ξ' (pullbackFunctions g f) : Scheme.{u}).smallEtaleTopology A'}
    {Θ' : SectionMap (complementToOpen ξ' hi') P'.obj Q'.obj} (hΘ' : Φq'.IsEquivariant Θ')
    {Q : Torsor (complementOpens (ξ' ≫ g) f : Scheme.{u}).smallEtaleTopology A} {Ψ : SectionMap (complementMap g ξ' f) Q.obj Q'.obj}
    (hΨ : Φr.IsEquivariant Ψ) (hQ : IsTamelyRamifiedSheaf ((ξ' ≫ g).fromSpecStrictLocalization ≫ p)
      ((ξ' ≫ g).fromSpecStrictLocalization ⁻¹' ⋃ i, X.zeroLocus {f i}) (complementOpens (ξ' ≫ g) f) Q.toSheaf) :
    ∃ (k : (ξ' ≫ g).AffineEtaleNbhd)
      (P : Torsor (((ξ' ≫ g).affineEtaleNbhdPullbackDiagram i).obj k).smallEtaleTopology (restrictGroup F (nbhdSnd i k)))
      (l : ξ'.AffineEtaleNbhd) (b : l.nbhd.left ⟶ k.nbhd.left)
      (m : (ξ'.affineEtaleNbhdPullbackDiagram i').obj l ⟶ ((ξ' ≫ g).affineEtaleNbhdPullbackDiagram i).obj k)
      (hm : m ≫ nbhdSnd i k = nbhdSnd i' l ≫ h)
      (Θ : SectionMap m P.obj (etaleRestrictTorsor (nbhdSnd i' l) P').obj),
      b ≫ k.nbhd.hom = l.nbhd.hom ≫ g ∧ m ≫ nbhdFst i k = nbhdFst i' l ≫ b ∧ l.point.left ≫ b = k.point.left ∧
      SectionMap.IsEquivariant (G := restrictGroup F (nbhdSnd i k)) (G' := restrictGroup F' (nbhdSnd i' l))
        (Φ.restrict (nbhdSnd i k) (nbhdSnd i' l) m hm) (P := P) (P' := etaleRestrictTorsor (nbhdSnd i' l) P') Θ ∧
      IsTamelyRamifiedSheaf ((ξ' ≫ g).fromSpecStrictLocalization ≫ p)
        ((ξ' ≫ g).fromSpecStrictLocalization ⁻¹' ⋃ j, X.zeroLocus {f j}) (complementOpens (ξ' ≫ g) f)
        ((etalePullback (nbhdProj (complementIso (ξ' ≫ g) hi).hom k)).obj P.toSheaf) := by
  have hqi := quasiCompact_of_range_eq hi
  have hqi' := quasiCompact_of_range_eq hi'
  obtain ⟨k, P, l, b, m, hm, Θ, ΘP, hb, hmb, hbp, hΘ, hΘP⟩ := exists_torsor_sectionMap_of_strictLocalization w ξ' hF hF' H hΦ
    (complementIso (ξ' ≫ g) hi).hom (complementIso ξ' hi').hom (complementMap_comp_complementIso g ξ' hi hi' w) rfl rfl hrq hA hA'
    Hq hΦq hΦr Hq' hΦq' hcomp P' hΘ' hΨ
  obtain ⟨eP⟩ := SectionMap.nonempty_toSheaf_iso (G := restrictGroup F (nbhdSnd i k))
    (Hq.restrictSource (nbhdSnd i k) _ (nbhdProj_nbhdSnd _ rfl k)) (hΦq.restrictSource (nbhdSnd i k) _ (nbhdProj_nbhdSnd _ rfl k)) hΘP
  exact ⟨k, P, l, b, m, hm, Θ, hb, hmb, hbp, hΘ, hQ.of_iso eP.symm⟩

end Spread

include wS hf hf' hξ hG hF hF' H₀ hΦ₀ H hΦ hGc w in
/-- XIII 2.4.3, case a), surjectivity near a point: every torsor `P'` under `F'` which is tame near `ξ'` is, near `ξ'`, the inverse image
of a torsor `P` under `F`, defined near `g(ξ')`. The inverse image of `P` on `Ū` is tame. -/
theorem exists_torsor_near_fromBase (P' : Torsor U'.smallEtaleTopology F') (hP' : IsTameNear ξ' p' hi' P'.toSheaf) :
    ∃ (k : (ξ' ≫ g).AffineEtaleNbhd)
      (P : Torsor (((ξ' ≫ g).affineEtaleNbhdPullbackDiagram i).obj k).smallEtaleTopology (restrictGroup F (nbhdSnd i k)))
      (l : ξ'.AffineEtaleNbhd) (b : l.nbhd.left ⟶ k.nbhd.left)
      (m : (ξ'.affineEtaleNbhdPullbackDiagram i').obj l ⟶ ((ξ' ≫ g).affineEtaleNbhdPullbackDiagram i).obj k)
      (hm : m ≫ nbhdSnd i k = nbhdSnd i' l ≫ h)
      (Θ : SectionMap m P.obj (etaleRestrictTorsor (nbhdSnd i' l) P').obj),
      b ≫ k.nbhd.hom = l.nbhd.hom ≫ g ∧ m ≫ nbhdFst i k = nbhdFst i' l ≫ b ∧ l.point.left ≫ b = k.point.left ∧
      SectionMap.IsEquivariant (G := restrictGroup F (nbhdSnd i k)) (G' := restrictGroup F' (nbhdSnd i' l))
        (Φ.restrict (nbhdSnd i k) (nbhdSnd i' l) m hm) (P := P) (P' := etaleRestrictTorsor (nbhdSnd i' l) P') Θ ∧
      IsTamelyRamifiedSheaf ((ξ' ≫ g).fromSpecStrictLocalization ≫ p)
        ((ξ' ≫ g).fromSpecStrictLocalization ⁻¹' ⋃ j, X.zeroLocus {f j}) (complementOpens (ξ' ≫ g) f)
        ((etalePullback (nbhdProj (complementIso (ξ' ≫ g) hi).hom k)).obj P.toSheaf) := by
  have hrq := complementMap_comp_complementToOpen g ξ' hi hi' w
  have hA := Scheme.isSheaf_etalePullbackGroup (complementToOpen (ξ' ≫ g) hi) hF
  have hA' := Scheme.isSheaf_etalePullbackGroup (complementMap g ξ' f) hA
  have Hq := SectionMap.isInverseImage_unitGroup (m := complementToOpen (ξ' ≫ g) hi) hF
  have hΦq := SectionMap.isGroupMap_unitGroup (m := complementToOpen (ξ' ≫ g) hi) hF
  have Hr := SectionMap.isInverseImage_unitGroup (m := complementMap g ξ' f) hA
  have hΦr := SectionMap.isGroupMap_unitGroup (m := complementMap g ξ' f) hA
  obtain ⟨Φq', Hq', hΦq', hcomp⟩ := exists_sectionMap_comp_eq hF hF' hA' H hΦ (complementToOpen ξ' hi' ≫ h) rfl
    (Hq.comp Hr (complementToOpen ξ' hi' ≫ h) hrq) (hΦq.comp hΦr (complementToOpen ξ' hi' ≫ h) hrq)
  obtain ⟨Q', Θ', hΘ'⟩ := SectionMap.exists_torsor hF' hA' Hq' hΦq' P'
  obtain ⟨eQ'⟩ := SectionMap.nonempty_toSheaf_iso Hq' hΦq' hΘ'
  have hQ't : IsTamelyRamifiedSheaf (ξ'.fromSpecStrictLocalization ≫ p')
      (ξ'.fromSpecStrictLocalization ⁻¹' ⋃ i, X'.zeroLocus {pullbackFunctions g f i}) (complementOpens ξ' (pullbackFunctions g f))
      Q'.toSheaf := IsTamelyRamifiedSheaf.of_iso eQ' hP'
  have hQ := exists_torsor_complement_fromBase wS ξ' hf hf' hξ hi hG H₀ hΦ₀ hGc hA hA' Hq hΦq Hr hΦr Q' hQ't
  obtain ⟨Q, Ψ, hΨ, hQ⟩ := hQ
  exact exists_torsor_near_of_complement ξ' hi hi' w hF hF' H hΦ hA hA' Hq hΦq hΦr Hq' hΦq' hrq hcomp P' hΘ' hΨ hQ

include wS hf hf' hξ hG hF hF' H₀ hΦ₀ H hΦ hGc w hi' in
/-- XIII 2.4.3, case a), injectivity near a point: two torsors under `F`, tame near `g(ξ')`, with the same inverse image on `U'`, are
isomorphic near `g(ξ')`. -/
theorem exists_iso_near_fromBase (R₁ R₂ : Torsor U.smallEtaleTopology F) (hR₁ : IsTameNear (ξ' ≫ g) p hi R₁.toSheaf)
    (hR₂ : IsTameNear (ξ' ≫ g) p hi R₂.toSheaf) {P' : Torsor U'.smallEtaleTopology F'} {Θ₁ : SectionMap h R₁.obj P'.obj}
    (hΘ₁ : Φ.IsEquivariant Θ₁) {Θ₂ : SectionMap h R₂.obj P'.obj} (hΘ₂ : Φ.IsEquivariant Θ₂) :
    ∃ k : (ξ' ≫ g).AffineEtaleNbhd, Nonempty (etaleRestrictTorsor (nbhdSnd i k) R₁ ≅ etaleRestrictTorsor (nbhdSnd i k) R₂) := by
  have hqi := quasiCompact_of_range_eq hi
  let q := complementToOpen (ξ' ≫ g) hi
  let q' := complementToOpen ξ' hi'
  let r := complementMap g ξ' f
  have hrq : r ≫ q = q' ≫ h := complementMap_comp_complementToOpen g ξ' hi hi' w
  have hA := Scheme.isSheaf_etalePullbackGroup q hF
  have hA' := Scheme.isSheaf_etalePullbackGroup r hA
  have Hq := SectionMap.isInverseImage_unitGroup (m := q) hF
  have hΦq := SectionMap.isGroupMap_unitGroup (m := q) hF
  have Hr := SectionMap.isInverseImage_unitGroup (m := r) hA
  have hΦr := SectionMap.isGroupMap_unitGroup (m := r) hA
  obtain ⟨Φq', Hq', hΦq', hcomp⟩ := exists_sectionMap_comp_eq hF hF' hA' H hΦ (q' ≫ h) rfl (Hq.comp Hr (q' ≫ h) hrq)
    (hΦq.comp hΦr (q' ≫ h) hrq)
  obtain ⟨Q', Θ', hΘ'⟩ := SectionMap.exists_torsor hF' hA' Hq' hΦq' P'
  have key {R : Torsor U.smallEtaleTopology F} {Θ : SectionMap h R.obj P'.obj} (hΘ : Φ.IsEquivariant Θ) :
      ∃ Ψ : SectionMap r (etalePullbackTorsor q hF R).obj Q'.obj, (SectionMap.unitGroup r hA).IsEquivariant Ψ := by
    refine SectionMap.exists_desc hA hA' Hq hΦq Hr hΦr (q' ≫ h) hrq (SectionMap.isEquivariant_unitTorsor (m := q) hF R)
      (Θ'' := Θ.comp Θ' (q' ≫ h) rfl) fun W N j hj g x ↦ ?_
    refine (hΘ.comp hΘ' (q' ≫ h) rfl j hj g x).trans ?_
    exact congrArg (· • _) (hcomp j hj g)
  obtain ⟨Ψ₁, hΨ₁⟩ := key hΘ₁
  obtain ⟨Ψ₂, hΨ₂⟩ := key hΘ₂
  have hqp := complementToOpen_comp_comp hi (ξ' ≫ g) p
  obtain ⟨ψ⟩ := nonempty_iso_of_isTamelyRamifiedSheaf_fromBase wS ξ' hf hf' hξ hG hA hA' (H₀.comp Hq _ hqp) (hΦ₀.comp hΦq _ hqp) Hr hGc
    (P := etalePullbackTorsor q hF R₁) (Q := etalePullbackTorsor q hF R₂) hR₁ hR₂ hΨ₁ hΨ₂
  exact exists_iso_of_strictLocalization_iso hF (complementIso (ξ' ≫ g) hi).hom rfl R₁ R₂ ψ

end SGA.SGA1.ExposeXIII
