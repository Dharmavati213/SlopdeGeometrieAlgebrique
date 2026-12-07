/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Etale.IndFiniteGroupStalks
import SGA.SGA1.ExposeXIII.ConstantAlongSpecializations
import SGA.SGA1.ExposeXIII.ProperComposition
import SGA.SGA1.ExposeXIII.TamePrimeToPProper
import SGA.SGA1.ExposeXIII.TameTorsorsFromBaseLEOne

/-!
# SGA 1, Exposé XIII, 2.6, 2.7 1) and 2.9 for sheaves of groups

Let `p : X ⟶ S`, `Y` the support of a divisor of `X` with normal crossings relative to `S`, and `U = X - Y`.

* `isIndFiniteGroup_of_isLocallyConstantFiniteSheaf`: a locally constant sheaf of groups with finite values is ind-finite.
* `isTamelyRamifiedSheaf_of_charZero`, `isPrimeToResidueChars_of_charZero`: if the characteristic is `0` at the points of the image of `Y`, then every locally constant
  sheaf of finite groups is tamely ramified, and prime to the residue characteristics.
* `isCohomologicallyProperLEOneGroup_of_charZero_of_isNormalCrossingsSupport`: XIII 2.6.
* `isCohomologicallyProperLEOneGroup_comp_of_isPrimeToResidueChars`, `isCohomologicallyProperLEOneGroup_comp_fromBase`: XIII 2.7 1) for sheaves of groups which are
  prime to the residue characteristics, in dimension `≤ 1`.
* `isCohomologicallyProperLEOneGroup_restrict_of_isProper`: XIII 2.9, the cohomological properness.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite
open AlgebraicGeometry.Scheme (etalePullback etaleYoneda IsLocallyConstantFiniteSheaf IsIndFiniteGroup)

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA1.ExposeXIII

section IndFinite

/-- A locally constant sheaf of groups with finite values is ind-finite. -/
theorem isIndFiniteGroup_of_isLocallyConstantFiniteSheaf {T : Scheme.{u}} {G : T.Etaleᵒᵖ ⥤ GrpCat.{u}}
    (hG : Presieve.IsSheaf T.smallEtaleTopology (G ⋙ forget GrpCat)) (h : IsLocallyConstantFiniteSheaf (groupSheaf hG)) : IsIndFiniteGroup G := by
  rw [Scheme.isIndFiniteGroup_iff_stalks hG]
  intro Ω _ _ x s _
  have h₁ : Finite (Scheme.stalkGroup hG x) := finite_sections_of_isLocallyConstantFiniteSheaf (h.etalePullback x)
  infer_instance

end IndFinite

variable {X S T : Scheme.{u}} {p : X ⟶ S} {Y : Set X} {U : X.Opens}

section CharZero

/-- The characteristic at a geometric point below a point of `Y`. -/
lemma ringChar_eq_zero_of_mem (hchar : ∀ y ∈ Y, ringChar (S.residueField (p y)) = 0) {Ω : Type u} [Field Ω] (s : Spec (.of Ω) ⟶ S)
    (y : ↥(pullback p s)) (hy : y ∈ (pullback.fst p s) ⁻¹' Y) : ringChar Ω = 0 := by
  have h₁ : p (pullback.fst p s y) = s.imagePoint := by
    rw [← Scheme.Hom.comp_apply, pullback.condition, Scheme.Hom.comp_apply, Scheme.Hom.apply_eq_imagePoint]
  have h₂ := hchar _ hy
  rw [h₁] at h₂
  rw [ringChar_eq_of_ringHom s.residueFieldEmbedding.hom, h₂]

/-- If the characteristic is `0` at the points of the image of `Y`, every locally constant sheaf with finite values on `U` is tamely ramified along `Y`. -/
theorem isTamelyRamifiedSheaf_of_charZero (hchar : ∀ y ∈ Y, ringChar (S.residueField (p y)) = 0) {F : Sheaf (U : Scheme.{u}).smallEtaleTopology (Type u)}
    (hF : IsLocallyConstantConstructible F) : IsTamelyRamifiedSheaf p Y U F := by
  intro Ω _ _ s y hy K _ _ _ κ _
  let R := (pullback p s).presheaf.stalk y
  obtain ⟨V, hV, ⟨e⟩⟩ := exists_etaleYoneda_iso (IsLocallyConstantFiniteSheaf.etalePullback hF κ)
  obtain ⟨L, _, _, _, ⟨j⟩⟩ := exists_etaleSpec_iso V
  let _ : Algebra R L := ((algebraMap K L).comp (algebraMap R K)).toAlgebra
  have : IsScalarTower R K L := .of_algebraMap_eq fun _ ↦ rfl
  refine ⟨L, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, fun m hm ↦ ?_,
    ⟨(sheafToPresheaf _ _).mapIso (e.symm ≪≫ (etaleYoneda _).mapIso j)⟩⟩
  let := Ideal.Quotient.field m
  have : Module.Finite K L := Algebra.FormallyUnramified.finite_of_free K L
  refine isTameExtension_of_ringChar_eq_zero R ?_ (L ⧸ m)
  obtain ⟨a, -⟩ := Spec.map_surjective ((pullback p s).fromSpecStalk y ≫ pullback.snd p s)
  rw [ringChar_eq_of_ringHom ((IsLocalRing.residue R).comp a.hom)]
  exact ringChar_eq_zero_of_mem hchar s y hy.1

/-- If the characteristic is `0` at the points of the image of `Y`, every sheaf of groups on `U` is prime to the residue characteristics. -/
theorem isPrimeToResidueChars_of_charZero (hchar : ∀ y ∈ Y, ringChar (S.residueField (p y)) = 0) {F : (U : Scheme.{u}).Etaleᵒᵖ ⥤ GrpCat.{u}}
    (hF : Presieve.IsSheaf (U : Scheme.{u}).smallEtaleTopology (F ⋙ forget GrpCat)) : IsPrimeToResidueChars p Y U (groupSheaf hF) := by
  intro Ω _ _ s y hy K _ _ _ κ _ L _ _ _ ⟨i⟩ hdvd
  rw [ringChar_eq_zero_of_mem hchar s y hy.1, zero_dvd_iff] at hdvd
  -- the unit of the group is a point of `L`
  let top := Scheme.Etale.top (Spec (.of K))
  let σ := (sheafUnitMap κ (groupSheaf hF)).app (W := Scheme.Etale.top (U : Scheme.{u})) (V := top) κ
    ((Category.comp_id κ).trans (Category.id_comp κ).symm) (1 : F.obj (op (Scheme.Etale.top (U : Scheme.{u}))))
  let t : top ⟶ etaleSpec K L := i.hom.app (op top) σ
  have ht : t.left ≫ Spec.map (CommRingCat.ofHom (algebraMap K L)) = 𝟙 (Spec (.of K)) := MorphismProperty.Over.w t
  obtain ⟨z⟩ : Nonempty ↥(Spec (.of K)) := inferInstanceAs (Nonempty (PrimeSpectrum K))
  have hne : Nonempty ↥(Spec (.of L)) := ⟨t.left z⟩
  have hL : Nontrivial L := PrimeSpectrum.nonempty_iff_nontrivial.1 hne
  have : Module.Finite K L := Algebra.FormallyUnramified.finite_of_free K L
  exact (Module.finrank_pos (R := K) (M := L)).ne' hdvd

/-- **XIII 2.6** for locally constant sheaves of finite groups: let `Y` be the support of a divisor of `X` with normal crossings relative to `S`, and `U = X - Y`. Suppose
that the characteristic is `0` at every point of `S` in the image of `Y`. Then every locally constant sheaf of finite groups `F` on `U` is cohomologically proper
relative to `S` in dimension `≤ 1`, for `U ⟶ X`. (SGA also has a statement for stacks.) -/
theorem isCohomologicallyProperLEOneGroup_of_charZero_of_isNormalCrossingsSupport (hU : (U : Set X) = Yᶜ) (hY : IsNormalCrossingsSupport p Y)
    (hchar : ∀ y ∈ Y, ringChar (S.residueField (p y)) = 0) {F : (U : Scheme.{u}).Etaleᵒᵖ ⥤ GrpCat.{u}}
    (hF : Presieve.IsSheaf (U : Scheme.{u}).smallEtaleTopology (F ⋙ forget GrpCat)) (hfin : IsLocallyConstantConstructible (groupSheaf hF)) :
    IsCohomologicallyProperLEOneGroup p U.ι hF :=
  isCohomologicallyProperLEOneGroup_of_isPrimeToResidueChars hU hY hF hfin (isTamelyRamifiedSheaf_of_charZero hchar hfin)
    (isPrimeToResidueChars_of_charZero hchar hF)

end CharZero

section Composition

variable (sT : T ⟶ S) (g : X ⟶ T) [IsProper g] [QuasiCompact U.ι] (hU : (U : Set X) = Yᶜ) {F : (U : Scheme.{u}).Etaleᵒᵖ ⥤ GrpCat.{u}}
  (hF : Presieve.IsSheaf (U : Scheme.{u}).smallEtaleTopology (F ⋙ forget GrpCat))

include hU in
/-- **XIII 2.7 1)** for sheaves of groups, case b), in dimension `≤ 1`: let `Y` be the support of a divisor of `X` with normal crossings relative to `S`, `U = X - Y`,
`g : X ⟶ T` a proper `S`-morphism, and `F` a sheaf of groups on `U`, locally constant with finite values, tamely ramified along `Y` relative to `S`, and prime to the
residue characteristics of `S`. Then `F` is cohomologically proper for `U ⟶ T` relative to `S` in dimension `≤ 1`. (In SGA, `F` need not be prime to the residue
characteristics; the conclusion is then about the torsors which are tamely ramified. SGA assumes that `X` and `T` are of finite presentation over `S`; here it is only
asked that `U ⟶ X` is quasi-compact.) -/
theorem isCohomologicallyProperLEOneGroup_comp_of_isPrimeToResidueChars (hY : IsNormalCrossingsSupport (g ≫ sT) Y)
    (hfin : IsLocallyConstantConstructible (groupSheaf hF)) (htame : IsTamelyRamifiedSheaf (g ≫ sT) Y U (groupSheaf hF))
    (hprime : IsPrimeToResidueChars (g ≫ sT) Y U (groupSheaf hF)) : IsCohomologicallyProperLEOneGroup sT (U.ι ≫ g) hF :=
  IsCohomologicallyProperLEOneGroup.comp_of_isProper sT U.ι g (isIndFiniteGroup_of_isLocallyConstantFiniteSheaf hF hfin)
    (isCohomologicallyProperLEOneGroup_of_isPrimeToResidueChars hU hY hF hfin htame hprime)

include hU in
/-- **XIII 2.7 1)** for sheaves of groups, case a), in dimension `≤ 1`: as `isCohomologicallyProperLEOneGroup_comp_of_isPrimeToResidueChars`, for a sheaf of groups which
is, locally for the étale topology on `X` and on `S`, the inverse image of a constructible sheaf of groups on `S`, and which is ind-finite. -/
theorem isCohomologicallyProperLEOneGroup_comp_fromBase (hY : IsNormalCrossingsSupport (g ≫ sT) Y)
    (hloc : IsLocallyInverseImageOfConstructibleGroup (g ≫ sT) U F) (hind : IsIndFiniteGroup F)
    (hprime : IsPrimeToResidueChars (g ≫ sT) Y U (groupSheaf hF)) : IsCohomologicallyProperLEOneGroup sT (U.ι ≫ g) hF :=
  IsCohomologicallyProperLEOneGroup.comp_of_isProper sT U.ι g hind (isCohomologicallyProperLEOneGroup_fromBase hU hY hF hloc hprime)

end Composition

/-- **XIII 2.9**, the cohomological properness: let `f : X ⟶ S` be proper, `Y` the support of a divisor of `X` with normal crossings relative to `S`, and `U = X - Y`, with
`U ⟶ X` quasi-compact. Let `F` be a sheaf of groups on `U`, locally constant with finite values, tamely ramified along `Y` relative to `S`, and prime to the residue
characteristics of `S`. Then `F` is cohomologically proper for `U ⟶ S` in dimension `≤ 1`. (In SGA, `f` is also smooth and of finite presentation; this is not needed. The
other assertion of 2.9, that `R¹f_* F` is locally constant, is not here.) -/
theorem isCohomologicallyProperLEOneGroup_restrict_of_isProper (f : X ⟶ S) [IsProper f] [QuasiCompact U.ι] (hU : (U : Set X) = Yᶜ)
    (hY : IsNormalCrossingsSupport f Y) {F : (U : Scheme.{u}).Etaleᵒᵖ ⥤ GrpCat.{u}}
    (hF : Presieve.IsSheaf (U : Scheme.{u}).smallEtaleTopology (F ⋙ forget GrpCat)) (hfin : IsLocallyConstantConstructible (groupSheaf hF))
    (htame : IsTamelyRamifiedSheaf f Y U (groupSheaf hF)) (hprime : IsPrimeToResidueChars f Y U (groupSheaf hF)) :
    IsCohomologicallyProperLEOneGroup (𝟙 S) (U.ι ≫ f) hF := by
  have e : f ≫ 𝟙 S = f := Category.comp_id f
  refine isCohomologicallyProperLEOneGroup_comp_of_isPrimeToResidueChars (𝟙 S) f hU hF ?_ hfin ?_ ?_
  · rw [e]; exact hY
  · rw [e]; exact htame
  · rw [e]; exact hprime

end SGA.SGA1.ExposeXIII
