/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeV.EtaleCoveringAutomorphisms
import SGA.SGA1.ExposeXIII.ConstructibleGroupEmbedding
import SGA.SGA1.ExposeXIII.TameKummerConverse
import SGA.SGA1.ExposeXIII.TameKummerTorsors
import SGA.SGA1.ExposeXIII.TameTorsorsEmbedded

/-!
# SGA 1, Exposé XIII, 5.7: tame torsors under a constructible group

Notation of `SGA.SGA1.ExposeXIII.TameStrictlyLocal`. Let `S̄` be the strict localization of `S`, `G` a constructible sheaf of groups on
`S̄`, `F` its inverse image on `Ū`, and `P` a torsor under `F`.

* `isTamelyRamifiedSheaf_torsor_iff_kummer_of_isConstructibleSheaf`: `P` is tamely ramified relative to `S` if and only if it has a section
  over some Kummer covering of `Ū`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite IsLocalRing TopologicalSpace
open AlgebraicGeometry.Scheme (etalePullback etaleYoneda SectionMap IsConstructibleSheaf IsLocallyConstantFiniteSheaf)

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA1.ExposeXIII

open SGA.SGA1.ExposeV

/-- The stalks of a constructible sheaf are finite. -/
lemma isLocallyConstantFiniteSheaf_etalePullback_of_isConstructibleSheaf {S : Scheme.{u}} {A : Sheaf S.smallEtaleTopology (Type u)}
    (hA : IsConstructibleSheaf A) (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (s : Spec (.of Ω) ⟶ S) :
    IsLocallyConstantFiniteSheaf ((etalePullback s).obj A) := by
  obtain ⟨n, Z, i, hi, -, -, hcov, hlc⟩ := hA
  obtain ⟨j, z, hz⟩ : ∃ j, ∃ z, i j z = s (closedPoint Ω) := by
    have h₁ : s (closedPoint Ω) ∈ ⋃ j, Set.range (i j) := hcov ▸ Set.mem_univ _
    simpa using h₁
  have := hi j
  obtain ⟨s', hs', -⟩ := exists_geometricPoint_lift (i j) s z hz
  refine ((hlc j).etalePullback s').of_iso ((Scheme.etalePullbackComp s' (i j)).app A ≪≫ eqToIso (by rw [hs']))

variable {X S : Scheme.{u}} {p : X ⟶ S} {Ω : Type u} [Field Ω] (ξ : Spec (.of Ω) ⟶ X) {ι : Type} [Finite ι]
  {f : ι → Γ(X, ⊤)} (hf : IsStrictNormalCrossings p f) (hξ : ξ.imagePoint ∈ ⋃ i, X.zeroLocus {f i})

include hf hξ in
/-- A Kummer covering of `Ū` is tame. -/
theorem isTamelyRamifiedSheaf_kummerEtale [IsSepClosed Ω] {n : {i | ξ.imagePoint ∈ X.zeroLocus {f i}} → ℕ}
    (hn : ∀ i, IsUnit (n i : ξ.strictLocalization)) :
    IsTamelyRamifiedSheaf (ξ.fromSpecStrictLocalization ≫ p) (ξ.fromSpecStrictLocalization ⁻¹' ⋃ i, X.zeroLocus {f i})
      (complementOpens ξ f) ((etaleYoneda _).obj (kummerEtale ξ f n hn)) := by
  refine (isTamelyRamifiedCovering_iff_exists_kummer ξ hf hξ (kummerFEt ξ f n hn)).2
    ⟨n, fun i ↦ Nat.pos_of_ne_zero (IsStrictlyHenselian.natCast_ne_zero (hn i)), hn, fun z ↦ ?_⟩
  let K := kummerEtale ξ f n hn
  let κ := (pullback K.hom K.hom).residueField z
  let ζ₀ : Spec κ ⟶ pullback K.hom K.hom := (pullback K.hom K.hom).fromSpecResidueField z
  let p₁ : pullback K.hom K.hom ⟶ kummerOpen ξ n := pullback.fst K.hom K.hom
  let p₂ : pullback K.hom K.hom ⟶ kummerOpen ξ n := pullback.snd K.hom K.hom
  have hp : p₁ ≫ kummerRestrict ξ n = p₂ ≫ kummerRestrict ξ n := pullback.condition
  obtain ⟨ζ, hζ, -⟩ := exists_kummerCoord_eq ξ hn (K := κ) (b := ζ₀ ≫ p₂) (b' := ζ₀ ≫ p₁) rfl
    (by rw [Category.assoc, Category.assoc, hp])
  let σ : kummerOpen ξ (f := f) n ⟶ kummerOpen ξ n := kummerOpenHom ξ (kummerScale ξ ζ)
  let s : kummerOpen ξ (f := f) n ⟶ pullback K.hom K.hom := pullback.lift σ (𝟙 _)
    ((kummerOpenHom_kummerRestrict ξ _).trans (Category.id_comp _).symm)
  have hs₁ : s ≫ p₁ = σ := pullback.lift_fst _ _ _
  have hs₂ : s ≫ p₂ = 𝟙 _ := pullback.lift_snd _ _ _
  have hs : (ζ₀ ≫ p₂) ≫ s = ζ₀ := by
    refine pullback.hom_ext ?_ ?_
    · refine (Category.assoc _ _ _).trans ((congrArg ((ζ₀ ≫ p₂) ≫ ·) hs₁).trans hζ.symm)
    · refine (Category.assoc _ _ _).trans ((congrArg ((ζ₀ ≫ p₂) ≫ ·) hs₂).trans (Category.comp_id _))
  refine ⟨s, hs₂, (ζ₀ ≫ p₂) (closedPoint κ), ?_⟩
  refine (Scheme.Hom.comp_apply (ζ₀ ≫ p₂) s _).symm.trans (congr($hs (closedPoint κ)).trans ?_)
  exact Scheme.fromSpecResidueField_apply _ _

variable [IsAlgClosed Ω]
  {G : (Spec (ξ ≫ p).strictLocalization).Etaleᵒᵖ ⥤ GrpCat.{u}}
  (hG : Presieve.IsSheaf (Spec (ξ ≫ p).strictLocalization).smallEtaleTopology (G ⋙ forget GrpCat))
  {F : (complementOpens ξ f : Scheme.{u}).Etaleᵒᵖ ⥤ GrpCat.{u}}
  (hF : Presieve.IsSheaf (complementOpens ξ f : Scheme.{u}).smallEtaleTopology (F ⋙ forget GrpCat))
  {Φ : SectionMap (complementToStrict ξ f p) (G ⋙ forget GrpCat) (F ⋙ forget GrpCat)} (HΦ : Φ.IsInverseImage) (hΦ : Φ.IsGroupMap)

include hf hξ hG hF HΦ hΦ in
/-- **XIII 5.7**: let `G` be a constructible sheaf of groups on the strict localization `S̄`, `F` its inverse image on `Ū`, and `P` a torsor
under `F`. Then `P` is tamely ramified relative to `S` if and only if it has a section over some Kummer covering `Ū[Tᵢ]/(Tᵢᵏ - fᵢ)`, with
`k` invertible in `𝒪^{sh}_{X,x̄}`. SGA says: if and only if the inverse image of `P` on the limit `Ũ` of these coverings is trivial. As in
SGA, the geometric point has an algebraically closed field of values; the point of `X` lies on the divisor. -/
theorem isTamelyRamifiedSheaf_torsor_iff_kummer_of_isConstructibleSheaf (hGc : IsConstructibleSheaf (groupSheaf hG))
    (P : Torsor (complementOpens ξ f : Scheme.{u}).smallEtaleTopology F) :
    IsTamelyRamifiedSheaf (ξ.fromSpecStrictLocalization ≫ p) (ξ.fromSpecStrictLocalization ⁻¹' ⋃ i, X.zeroLocus {f i})
        (complementOpens ξ f) P.toSheaf ↔
      ∃ (k : ℕ) (hk : IsUnit (k : ξ.strictLocalization)), Nonempty (P.obj.obj (op (kummerEtale ξ f (fun _ ↦ k) fun _ ↦ hk))) := by
  constructor
  · intro hP
    obtain ⟨k, hk, -, hne⟩ := exists_nonempty_kummer_of_embedsInConstant ξ hf hξ hG hF HΦ hΦ
      (embedsInConstant_of_isConstructibleSheaf hG hGc) hP
    exact ⟨k, hk, hne⟩
  · rintro ⟨k, hk, ⟨x⟩⟩
    refine isTamelyRamifiedSheaf_of_nonempty (fun Ω' _ _ s y hy ↦ exists_isDiscreteValuationRing_strictLocalization ξ hf Ω' s y hy)
      (q := complementToStrict ξ f p) (fun K _ κ Ω' _ _ s c₀ h ↦ ?_) hG
      (fun Ω' _ _ s' ↦ isLocallyConstantFiniteSheaf_etalePullback_of_isConstructibleSheaf hGc Ω' s') hF HΦ hΦ
      (N := kummerEtale ξ f (fun _ ↦ k) fun _ ↦ hk)
      (surjective_kummerRestrict ξ fun _ ↦ Nat.pos_of_ne_zero (IsStrictlyHenselian.natCast_ne_zero hk))
      (isTamelyRamifiedSheaf_kummerEtale ξ hf hξ _) x
    obtain ⟨s', hs'⟩ := exists_factor_point_of_weaklyEtale (ξ ≫ p).fromSpecStrictLocalization (κ ≫ complementToStrict ξ f p) c₀ s (by
      rw [← h, Category.assoc, Category.assoc, Scheme.Hom.strictLocalizationMap_fromSpecStrictLocalization])
    exact ⟨c₀, s', hs'⟩

end SGA.SGA1.ExposeXIII
