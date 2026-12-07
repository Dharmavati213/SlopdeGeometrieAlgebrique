/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.TameTorsorsBaseChange
import SGA.SGA1.ExposeXIII.TorsorSpreadPoint

/-!
# SGA 1, Exposé XIII, 2.4 1) for sheaves of groups, case b), near a point

Let `D` be a divisor of `X` with strictly normal crossings relative to `S`, `U` its complement, and `g : X' ⟶ X` a morphism such that
the inverse image of `D` has strictly normal crossings relative to some `S'`. Let `F` be a sheaf of groups on `U`, locally constant
with finite values and tamely ramified, and `F'` its inverse image on `U'`.

* `exists_torsor_near_of_isTamelyRamifiedSheaf`: near a point of `X'` over `D`, every tame torsor under `F'` is the inverse image of
  a torsor under `F`.
* `exists_iso_near_of_isTamelyRamifiedSheaf`: two tame torsors under `F` with the same inverse image are isomorphic near the image
  of the point.

These are the surjectivity and the injectivity of `Ψ` on the stalks (SGA 1 XIII 2.4.3). Both follow from `bijOn_h1Tame`, which is
about the strict localizations.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite
open AlgebraicGeometry.Scheme (SectionMap etalePullback etalePullbackTorsor etaleRestrictTorsor)

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA1.ExposeXIII

section Complement

variable {X U : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω] (ξ : Spec (.of Ω) ⟶ X) {ι : Type} [Finite ι] {f : ι → Γ(X, ⊤)}
  {i : U ⟶ X} [IsOpenImmersion i] (hi : Set.range i = (⨅ j, X.basicOpen (f j) : X.Opens))

omit [Finite ι] [IsSepClosed Ω] [IsOpenImmersion i] in
include hi in
lemma range_complementOpens_ι :
    Set.range (complementOpens ξ f).ι = Set.range (pullback.fst ξ.fromSpecStrictLocalization i) := by
  rw [Scheme.Opens.range_ι, Scheme.Pullback.range_fst, hi]
  rfl

/-- `Ū` is `U ×_X Spec 𝒪^{sh}`. -/
noncomputable def complementIso : (complementOpens ξ f : Scheme.{u}) ≅ pullback ξ.fromSpecStrictLocalization i :=
  IsOpenImmersion.isoOfRangeEq (complementOpens ξ f).ι (pullback.fst _ _) (range_complementOpens_ι ξ hi)

omit [Finite ι] in
lemma complementIso_hom_fst : (complementIso ξ hi).hom ≫ pullback.fst _ _ = (complementOpens ξ f).ι :=
  IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _

/-- The map `Ū ⟶ U`. -/
noncomputable def complementToOpen : (complementOpens ξ f : Scheme.{u}) ⟶ U :=
  (complementIso ξ hi).hom ≫ pullback.snd _ _

omit [Finite ι] in
lemma complementToOpen_comp : complementToOpen ξ hi ≫ i = (complementOpens ξ f).ι ≫ ξ.fromSpecStrictLocalization := by
  rw [complementToOpen, Category.assoc, ← pullback.condition, ← Category.assoc, complementIso_hom_fst]

include hi in
lemma quasiCompact_of_range_eq : QuasiCompact i := by
  have := quasiCompact_ι_iInf_basicOpen f
  have hc := IsOpenImmersion.isoOfRangeEq_hom_fac i (⨅ j, X.basicOpen (f j) : X.Opens).ι (by
    rw [hi, Scheme.Opens.range_ι])
  rw [← hc]
  infer_instance

end Complement

section Tame

variable {X X' S S' : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω] (g : X' ⟶ X)
  (ξ' : Spec (.of Ω) ⟶ X') {ι : Type} [Finite ι] {f : ι → Γ(X, ⊤)} {p : X ⟶ S} {p' : X' ⟶ S'}
  (hf : IsStrictNormalCrossings p f) (hf' : IsStrictNormalCrossings p' (pullbackFunctions g f))
  (hξ : (ξ' ≫ g).imagePoint ∈ ⋃ i, X.zeroLocus {f i})
  {U U' : Scheme.{u}} {i : U ⟶ X} [IsOpenImmersion i] (hi : Set.range i = (⨅ j, X.basicOpen (f j) : X.Opens))
  {i' : U' ⟶ X'} [IsOpenImmersion i'] (hi' : Set.range i' = (⨅ j, X'.basicOpen (pullbackFunctions g f j) : X'.Opens))
  {h : U' ⟶ U} (w : h ≫ i = i' ≫ g)

include w in
lemma complementMap_comp_complementIso : complementMap g ξ' f ≫ (complementIso (ξ' ≫ g) hi).hom =
    (complementIso ξ' hi').hom ≫ Scheme.strictLocalizationPullbackMap w ξ' := by
  rw [← cancel_mono (pullback.fst (ξ' ≫ g).fromSpecStrictLocalization i), Category.assoc, Category.assoc,
    complementIso_hom_fst, Scheme.strictLocalizationPullbackMap_fst, complementMap_ι, ← Category.assoc, complementIso_hom_fst]

include w in
lemma complementMap_comp_complementToOpen : complementMap g ξ' f ≫ complementToOpen (ξ' ≫ g) hi = complementToOpen ξ' hi' ≫ h := by
  rw [complementToOpen, ← Category.assoc, complementMap_comp_complementIso g ξ' hi hi' w, Category.assoc,
    Scheme.strictLocalizationPullbackMap_snd, complementToOpen, Category.assoc]

/-- A sheaf on `U` is tamely ramified near a geometric point, relative to `S`: its inverse image on `Ū` is tamely ramified. -/
def IsTameNear {X S U : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω] (ξ : Spec (.of Ω) ⟶ X) {ι : Type} {f : ι → Γ(X, ⊤)}
    (p : X ⟶ S) {i : U ⟶ X} [IsOpenImmersion i] (hi : Set.range i = (⨅ j, X.basicOpen (f j) : X.Opens))
    (A : Sheaf U.smallEtaleTopology (Type u)) : Prop :=
  IsTamelyRamifiedSheaf (ξ.fromSpecStrictLocalization ≫ p) (ξ.fromSpecStrictLocalization ⁻¹' ⋃ j, X.zeroLocus {f j})
    (complementOpens ξ f) ((etalePullback (complementToOpen ξ hi)).obj A)

variable {F : U.Etaleᵒᵖ ⥤ GrpCat.{u}} (hF : Presieve.IsSheaf U.smallEtaleTopology (F ⋙ forget GrpCat))
  {F' : U'.Etaleᵒᵖ ⥤ GrpCat.{u}} (hF' : Presieve.IsSheaf U'.smallEtaleTopology (F' ⋙ forget GrpCat))
  {Φ : SectionMap h (F ⋙ forget GrpCat) (F' ⋙ forget GrpCat)} (H : Φ.IsInverseImage) (hΦ : Φ.IsGroupMap)
  (hfin : IsLocallyConstantConstructible (groupSheaf hF)) (htame : IsTameNear (ξ' ≫ g) p hi (groupSheaf hF))

include hf hf' hξ hF hF' H hΦ hfin htame w in
/-- XIII 2.4.3, case b), surjectivity near a point: every torsor `P'` under `F'` which is tame near `ξ'` is, near `ξ'`, the inverse
image of a torsor `P` under `F`, defined near `g(ξ')`. The inverse image of `P` on `Ū` is tame. -/
theorem exists_torsor_near_of_isTamelyRamifiedSheaf (P' : Torsor U'.smallEtaleTopology F')
    (hP' : IsTameNear ξ' p' hi' P'.toSheaf) :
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
  obtain ⟨eQ'⟩ := SectionMap.nonempty_toSheaf_iso Hq' hΦq' hΘ'
  obtain ⟨_, ⟨Q, rfl, hQ⟩, hQQ'⟩ := (bijOn_h1Tame g ξ' hf hf' hξ hA (Scheme.IsLocallyConstantFiniteSheaf.etalePullback hfin q)
    htame).surjOn ⟨Q', rfl, hP'.of_iso eQ'⟩
  obtain ⟨φ⟩ := (Torsor.class_eq_class_iff _ _).mp hQQ'
  have hΨ := (SectionMap.isEquivariant_unitTorsor (m := r) hA Q).postcomp φ.hom
  obtain ⟨k, P, l, b, m, hm, Θ, ΘP, hb, hmb, hbp, hΘ, hΘP⟩ := exists_torsor_sectionMap_of_strictLocalization w ξ' hF hF' H hΦ
    (complementIso (ξ' ≫ g) hi).hom (complementIso ξ' hi').hom (complementMap_comp_complementIso g ξ' hi hi' w) rfl rfl hrq hA hA'
    Hq hΦq hΦr Hq' hΦq' hcomp P' hΘ' hΨ
  obtain ⟨eP⟩ := SectionMap.nonempty_toSheaf_iso (G := restrictGroup F (nbhdSnd i k))
    (Hq.restrictSource (nbhdSnd i k) _ (nbhdProj_nbhdSnd _ rfl k)) (hΦq.restrictSource (nbhdSnd i k) _ (nbhdProj_nbhdSnd _ rfl k)) hΘP
  exact ⟨k, P, l, b, m, hm, Θ, hb, hmb, hbp, hΘ, hQ.of_iso eP.symm⟩

include hf hf' hξ hF' H hΦ hfin htame w hi' in
/-- XIII 2.4.3, case b), injectivity near a point: two torsors under `F`, tame near `g(ξ')`, with the same inverse image on `U'`,
are isomorphic near `g(ξ')`. -/
theorem exists_iso_near_of_isTamelyRamifiedSheaf (R₁ R₂ : Torsor U.smallEtaleTopology F) (hR₁ : IsTameNear (ξ' ≫ g) p hi R₁.toSheaf)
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
  obtain ⟨φ⟩ := SectionMap.nonempty_etalePullbackTorsor_iso hA hA' Hr hΦr hΨ₁ hΨ₂
  have hinj := (bijOn_h1Tame g ξ' hf hf' hξ hA (Scheme.IsLocallyConstantFiniteSheaf.etalePullback hfin q) htame).injOn
    ⟨etalePullbackTorsor q hF R₁, rfl, hR₁⟩ ⟨etalePullbackTorsor q hF R₂, rfl, hR₂⟩ ((Torsor.class_eq_class_iff _ _).mpr ⟨φ⟩)
  obtain ⟨ψ⟩ := (Torsor.class_eq_class_iff _ _).mp hinj
  exact exists_iso_of_strictLocalization_iso hF (complementIso (ξ' ≫ g) hi).hom rfl R₁ R₂ ψ

end Tame

end SGA.SGA1.ExposeXIII
