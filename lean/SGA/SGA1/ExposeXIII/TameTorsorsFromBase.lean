/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.TameTorsorsConstructible

/-!
# SGA 1, Exposé XIII, 2.4.3, case a): tame torsors on `Ū` and on `Ū'`

Let `X' ⟶ X` be a map over `S' ⟶ S` that keeps the crossings normal, and `Ū' ⟶ Ū` the complements of the divisors in the strict
localizations. Let `G` be a sheaf of groups on `S` whose inverse image on the strict localization `S̄` is constructible, `F` its inverse
image on `Ū` and `F'` the one on `Ū'`. Then the tame torsors under `F` and under `F'` are the same:

* `exists_torsor_of_isTamelyRamifiedSheaf_fromBase`: a tame torsor under `F'` comes from a tame torsor under `F`.
* `nonempty_iso_of_isTamelyRamifiedSheaf_fromBase`: this torsor under `F` is unique.

This is SGA's bijection `H¹_tame(Ū, F) ≅ H¹_tame(Ū', F')`. The proof: tame torsors have sections over Kummer coverings (XIII 5.7).
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite IsLocalRing TopologicalSpace
open AlgebraicGeometry.Scheme (SectionMap IsConstructibleSheaf)

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA1.ExposeXIII

/-- A sheaf of groups that embeds in one that embeds in a constant group does so too. -/
lemma EmbedsInConstant.of_injective {X : Scheme.{u}} {E E' : X.Etaleᵒᵖ ⥤ GrpCat.{u}} (h : EmbedsInConstant E') (ψ : E ⟶ E')
    (hψ : ∀ W, Function.Injective (ψ.app W)) : EmbedsInConstant E := by
  obtain ⟨Z, p, hp, K, hK, C, hC, hCf, φ, hγ, hφ⟩ := h
  exact ⟨Z, p, hp, K, hK, C, hC, hCf, ψ ≫ φ, hγ, fun W ↦ (hφ W).comp (hψ W)⟩

variable {X X' S S' : Scheme.{u}} {Ω : Type u} [Field Ω] [IsAlgClosed Ω] {g : X' ⟶ X} {t : S' ⟶ S} {p : X ⟶ S} {p' : X' ⟶ S'}
  (w : g ≫ p = p' ≫ t) (ξ' : Spec (.of Ω) ⟶ X') {ι : Type} [Finite ι] {f : ι → Γ(X, ⊤)} (hf : IsStrictNormalCrossings p f)
  (hf' : IsStrictNormalCrossings p' (pullbackFunctions g f)) (hξ : (ξ' ≫ g).imagePoint ∈ ⋃ i, X.zeroLocus {f i})
  {G : S.Etaleᵒᵖ ⥤ GrpCat.{u}} (hG : Presieve.IsSheaf S.smallEtaleTopology (G ⋙ forget GrpCat))
  {F : (complementOpens (ξ' ≫ g) f : Scheme.{u}).Etaleᵒᵖ ⥤ GrpCat.{u}}
  (hF : Presieve.IsSheaf (complementOpens (ξ' ≫ g) f : Scheme.{u}).smallEtaleTopology (F ⋙ forget GrpCat))
  {F' : (complementOpens ξ' (pullbackFunctions g f) : Scheme.{u}).Etaleᵒᵖ ⥤ GrpCat.{u}}
  (hF' : Presieve.IsSheaf (complementOpens ξ' (pullbackFunctions g f) : Scheme.{u}).smallEtaleTopology (F' ⋙ forget GrpCat))
  {Φ : SectionMap ((complementOpens (ξ' ≫ g) f).ι ≫ (ξ' ≫ g).fromSpecStrictLocalization ≫ p) (G ⋙ forget GrpCat) (F ⋙ forget GrpCat)}
  (HΦ : Φ.IsInverseImage) (hΦ : Φ.IsGroupMap) {Θ : SectionMap (complementMap g ξ' f) (F ⋙ forget GrpCat) (F' ⋙ forget GrpCat)}
  (HΘ : Θ.IsInverseImage) (hΘ : Θ.IsGroupMap)
  (hGc : IsConstructibleSheaf (groupSheaf (Scheme.isSheaf_etalePullbackGroup ((ξ' ≫ g) ≫ p).fromSpecStrictLocalization hG)))

omit [IsAlgClosed Ω] [Finite ι] in
include hF HΦ hΦ in
/-- `F` is the inverse image of the group on the strict localization of `S`. -/
lemma exists_sectionMap_complementToStrict :
    ∃ Φ₁ : SectionMap (complementToStrict (ξ' ≫ g) f p)
      (Scheme.etalePullbackGroup ((ξ' ≫ g) ≫ p).fromSpecStrictLocalization hG ⋙ forget GrpCat) (F ⋙ forget GrpCat),
      Φ₁.IsInverseImage ∧ Φ₁.IsGroupMap := by
  have e : complementToStrict (ξ' ≫ g) f p ≫ ((ξ' ≫ g) ≫ p).fromSpecStrictLocalization =
      (complementOpens (ξ' ≫ g) f).ι ≫ (ξ' ≫ g).fromSpecStrictLocalization ≫ p := by
    rw [Category.assoc, Scheme.Hom.strictLocalizationMap_fromSpecStrictLocalization]
  obtain ⟨Φ₁, h₁, h₂, -⟩ := exists_sectionMap_comp_eq hG
    (Scheme.isSheaf_etalePullbackGroup ((ξ' ≫ g) ≫ p).fromSpecStrictLocalization hG) hF
    (SectionMap.isInverseImage_unitGroup hG) (SectionMap.isGroupMap_unitGroup hG) _ e HΦ hΦ
  exact ⟨Φ₁, h₁, h₂⟩

include w hf' hξ hG hF' HΦ hΦ HΘ hΘ hGc in
/-- XIII 5.7 on `Ū'`: a tame torsor under `F'` has a section over a Kummer covering of `Ū'`. -/
lemma exists_nonempty_kummer_fromBase (P' : Torsor (complementOpens ξ' (pullbackFunctions g f) : Scheme.{u}).smallEtaleTopology F')
    (hP' : IsTamelyRamifiedSheaf (ξ'.fromSpecStrictLocalization ≫ p')
      (ξ'.fromSpecStrictLocalization ⁻¹' ⋃ i, X'.zeroLocus {pullbackFunctions g f i}) (complementOpens ξ' (pullbackFunctions g f))
      P'.toSheaf) :
    ∃ (k : ℕ) (hk : IsUnit (k : ξ'.strictLocalization)), 0 < k ∧
      Nonempty (P'.obj.obj (op (kummerEtale ξ' (pullbackFunctions g f) (fun _ ↦ k) fun _ ↦ hk))) := by
  let x := (ξ' ≫ g) ≫ p
  let x' := ξ' ≫ p'
  have hx : x' ≫ t = x := (Category.assoc _ _ _).trans ((congrArg (ξ' ≫ ·) w.symm).trans (Category.assoc _ _ _).symm)
  -- the map of strict localizations of the bases
  let σ : Spec x'.strictLocalization ⟶ Spec x.strictLocalization :=
    t.strictLocalizationMap x' ≫ (Scheme.Hom.strictLocalizationIsoOfEq hx).hom
  have hσ : σ ≫ x.fromSpecStrictLocalization = x'.fromSpecStrictLocalization ≫ t := by
    rw [Category.assoc, Scheme.Hom.strictLocalizationIsoOfEq_hom_fromSpecStrictLocalization,
      Scheme.Hom.strictLocalizationMap_fromSpecStrictLocalization]
  -- the group on `S̄'`
  have hG₁ := Scheme.isSheaf_etalePullbackGroup x.fromSpecStrictLocalization hG
  have hG₂ := Scheme.isSheaf_etalePullbackGroup σ hG₁
  have hemb := (embedsInConstant_of_isConstructibleSheaf hG₁ hGc).etalePullbackGroup σ hG₁
  have hc : (complementMap g ξ' f ≫ (complementOpens (ξ' ≫ g) f).ι ≫ (ξ' ≫ g).fromSpecStrictLocalization ≫ p) =
      complementToStrict ξ' (pullbackFunctions g f) p' ≫ x'.fromSpecStrictLocalization ≫ t := by
    have h₁ := Scheme.Hom.strictLocalizationMap_fromSpecStrictLocalization ξ' g
    have h₂ := Scheme.Hom.strictLocalizationMap_fromSpecStrictLocalization ξ' p'
    rw [← Category.assoc, complementMap_ι, Category.assoc, reassoc_of% h₁, w, Category.assoc, reassoc_of% h₂]
  have hc' : complementToStrict ξ' (pullbackFunctions g f) p' ≫ σ ≫ x.fromSpecStrictLocalization =
      complementMap g ξ' f ≫ (complementOpens (ξ' ≫ g) f).ι ≫ (ξ' ≫ g).fromSpecStrictLocalization ≫ p := by rw [hσ, hc]
  have H₁ := (SectionMap.isInverseImage_unitGroup (m := x.fromSpecStrictLocalization) hG).comp
    (SectionMap.isInverseImage_unitGroup (m := σ) hG₁) (σ ≫ x.fromSpecStrictLocalization) rfl
  have h₁ := (SectionMap.isGroupMap_unitGroup (m := x.fromSpecStrictLocalization) hG).comp
    (SectionMap.isGroupMap_unitGroup (m := σ) hG₁) (σ ≫ x.fromSpecStrictLocalization) rfl
  obtain ⟨Φ', HΦ', hΦ', -⟩ := exists_sectionMap_comp_eq hG hG₂ hF' H₁ h₁ _ hc' (HΦ.comp HΘ _ rfl) (hΦ.comp hΘ _ rfl)
  exact exists_nonempty_kummer_of_embedsInConstant ξ' hf' (mem_iUnion_zeroLocus_pullbackFunctions g ξ' f hξ) hG₂ hF' HΦ' hΦ' hemb hP'

include w hf hf' hξ hG hF hF' HΦ hΦ HΘ hΘ hGc

/-- **XIII 2.4.3, case a), `Ψ̄` is surjective**: a tame torsor under `F'` on `Ū'` is the inverse image of a tame torsor under `F` on `Ū`. SGA
assumes that `F` comes from a constructible sheaf of groups on the strict localization of `S`; here that sheaf comes from `S`. The map
`X' ⟶ X` need not be a change of base. -/
theorem exists_torsor_of_isTamelyRamifiedSheaf_fromBase
    (P' : Torsor (complementOpens ξ' (pullbackFunctions g f) : Scheme.{u}).smallEtaleTopology F')
    (hP' : IsTamelyRamifiedSheaf (ξ'.fromSpecStrictLocalization ≫ p')
      (ξ'.fromSpecStrictLocalization ⁻¹' ⋃ i, X'.zeroLocus {pullbackFunctions g f i}) (complementOpens ξ' (pullbackFunctions g f))
      P'.toSheaf) :
    ∃ (P : Torsor (complementOpens (ξ' ≫ g) f : Scheme.{u}).smallEtaleTopology F) (Λ : SectionMap (complementMap g ξ' f) P.obj P'.obj),
      Θ.IsEquivariant Λ ∧ IsTamelyRamifiedSheaf ((ξ' ≫ g).fromSpecStrictLocalization ≫ p)
        ((ξ' ≫ g).fromSpecStrictLocalization ⁻¹' ⋃ i, X.zeroLocus {f i}) (complementOpens (ξ' ≫ g) f) P.toSheaf := by
  obtain ⟨k, hk', -, ⟨x⟩⟩ := exists_nonempty_kummer_fromBase w ξ' hf' hξ hG hF' HΦ hΦ HΘ hΘ hGc P' hP'
  have hk := (isUnit_natCast_tameComparisonHom_iff g ξ' k).1 hk'
  obtain ⟨P, Λ, hΛ, hP⟩ := exists_torsor_of_kummer w ξ' hf hf' hξ hk hk' hG hF hF' HΦ HΘ hΘ P' x
  obtain ⟨Φ₁, h₁, h₂⟩ := exists_sectionMap_complementToStrict ξ' hG hF HΦ hΦ
  exact ⟨P, Λ, hΛ, (isTamelyRamifiedSheaf_torsor_iff_kummer_of_isConstructibleSheaf (ξ' ≫ g) hf hξ _ hF h₁ h₂ hGc P).2 ⟨k, hk, hP⟩⟩

omit hΘ in
/-- **XIII 2.4.3, case a), `Ψ̄` is injective**: two tame torsors under `F` on `Ū` with the same inverse image on `Ū'` are isomorphic. -/
theorem nonempty_iso_of_isTamelyRamifiedSheaf_fromBase {P Q : Torsor (complementOpens (ξ' ≫ g) f : Scheme.{u}).smallEtaleTopology F}
    (hP : IsTamelyRamifiedSheaf ((ξ' ≫ g).fromSpecStrictLocalization ≫ p)
      ((ξ' ≫ g).fromSpecStrictLocalization ⁻¹' ⋃ i, X.zeroLocus {f i}) (complementOpens (ξ' ≫ g) f) P.toSheaf)
    (hQ : IsTamelyRamifiedSheaf ((ξ' ≫ g).fromSpecStrictLocalization ≫ p)
      ((ξ' ≫ g).fromSpecStrictLocalization ⁻¹' ⋃ i, X.zeroLocus {f i}) (complementOpens (ξ' ≫ g) f) Q.toSheaf)
    {P' : Torsor (complementOpens ξ' (pullbackFunctions g f) : Scheme.{u}).smallEtaleTopology F'}
    {Λ : SectionMap (complementMap g ξ' f) P.obj P'.obj} (hΛ : Θ.IsEquivariant Λ)
    {Λ₁ : SectionMap (complementMap g ξ' f) Q.obj P'.obj} (hΛ₁ : Θ.IsEquivariant Λ₁) : Nonempty (P ≅ Q) := by
  obtain ⟨Φ₁, h₁, h₂⟩ := exists_sectionMap_complementToStrict ξ' hG hF HΦ hΦ
  obtain ⟨k, hk, ⟨x⟩⟩ := (isTamelyRamifiedSheaf_torsor_iff_kummer_of_isConstructibleSheaf (ξ' ≫ g) hf hξ _ hF h₁ h₂ hGc P).1 hP
  obtain ⟨l, hl, ⟨y⟩⟩ := (isTamelyRamifiedSheaf_torsor_iff_kummer_of_isConstructibleSheaf (ξ' ≫ g) hf hξ _ hF h₁ h₂ hGc Q).1 hQ
  -- a common Kummer covering
  have hkl : IsUnit ((k * l : ℕ) : (ξ' ≫ g).strictLocalization) := by
    rw [Nat.cast_mul]
    exact hk.mul hl
  have key {m : ℕ} (hm : IsUnit (m : (ξ' ≫ g).strictLocalization)) (hd : m ∣ k * l) :
      Nonempty (kummerEtale (ξ' ≫ g) f (fun _ ↦ k * l) (fun _ ↦ hkl) ⟶ kummerEtale (ξ' ≫ g) f (fun _ ↦ m) fun _ ↦ hm) :=
    ⟨MorphismProperty.Over.homMk (kummerOpenHom (ξ' ≫ g) (kummerPow (ξ' ≫ g) fun _ ↦ hd)) (kummerOpenHom_kummerRestrict _ _)⟩
  obtain ⟨a⟩ := key hk (dvd_mul_right k l)
  obtain ⟨b⟩ := key hl (dvd_mul_left l k)
  exact nonempty_iso_of_kummer w ξ' hf hf' hξ hkl hG hF hF' HΦ HΘ (P.obj.map a.op x) (Q.obj.map b.op y) hΛ hΛ₁

end SGA.SGA1.ExposeXIII
