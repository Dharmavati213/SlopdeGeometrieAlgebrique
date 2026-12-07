/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA4.ExposeXVI.MilnorFibresAllPoints

/-!
# SGA 4 XVI 1.1 and 1.2 for sheaves of groups: base change for `R¹`, on the stalks

Let `g : Y' → Y` be flat, universally locally `0`-acyclic, and locally `1`-aspherical for `L`. (Smooth morphisms are, if the primes of `L` are invertible on `Y`.) Let `y` be
a geometric point of `Y'`, and `Ỹ' → Ỹ` the map of strict localizations at `y` and at `g(y)`. Let `T` be a quasi-compact and quasi-separated scheme over `Ỹ`, and
`T' = T ×_Ỹ Ỹ'`. Let `F` be a sheaf of ind-`L`-groups on `T`, where the primes of `L` are invertible on `Ỹ`. Then `H¹(T, F) → H¹(T', F')` is bijective
(`bijective_H1_strictLocalization`, `bijective_H1_strictLocalization_of_smooth`).

For `T = X ×_Y Ỹ`, where `f : X → Y` is quasi-compact and quasi-separated, this says that the base change map `g^*(R¹f_* F) → R¹f'_* F'` is bijective on the stalks at `y`:
by SGA 4 VIII 5.3, `H¹(T, F)` and `H¹(T', F')` are the two stalks.
-/

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry
open AlgebraicGeometry.Scheme (SectionMap etalePullback etalePullbackGroup isSheaf_etalePullbackGroup)
open SGA.SGA1
open SGA.SGA1.ExposeXIII hiding FundamentalGroup

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA4.ExposeXVI

/-- An affine morphism is quasi-compact. -/
lemma quasiCompact_of_isAffineHom {T T' : Scheme.{u}} (h : T' ⟶ T) [IsAffineHom h] : QuasiCompact h :=
  inferInstance

/-- An affine morphism is quasi-separated. -/
lemma quasiSeparated_of_isAffineHom {T T' : Scheme.{u}} (h : T' ⟶ T) [IsAffineHom h] : QuasiSeparated h := by
  have h₁ : IsSeparated h := inferInstance
  have h₂ : IsClosedImmersion (pullback.diagonal h) := inferInstance
  have h₃ : IsAffineHom (pullback.diagonal h) := inferInstance
  exact ⟨quasiCompact_of_isAffineHom (pullback.diagonal h)⟩

variable {Y Y' : Scheme.{u}} {g : Y' ⟶ Y} {Ω : Type u} [Field Ω] [IsSepClosed Ω] (y : Spec (.of Ω) ⟶ Y') {L : Set ℕ}
  (hL : ∀ ℓ ∈ L, ℓ.Prime ∧ IsUnit (ℓ : (y ≫ g).strictLocalization))

/-- A smooth morphism is locally `1`-aspherical for the primes which are invertible on the target. -/
theorem isLocallyOneAspherical_of_smooth_of_invertible [Smooth g] : IsLocallyOneAspherical (primesInvertibleOn Y) g :=
  (localAsphericitySmoothStatement g).isLocallyAcyclicFor

section Stalk

variable {T T' : Scheme.{u}} {q : T ⟶ Spec (y ≫ g).strictLocalization} {h : T' ⟶ T} {q' : T' ⟶ Spec y.strictLocalization}
  (hsq : IsPullback h q' q (g.strictLocalizationMap y)) {F : T.Etaleᵒᵖ ⥤ GrpCat.{u}} (hF : Presieve.IsSheaf T.smallEtaleTopology (F ⋙ forget GrpCat))
  {F' : T'.Etaleᵒᵖ ⥤ GrpCat.{u}} (hF' : Presieve.IsSheaf T'.smallEtaleTopology (F' ⋙ forget GrpCat)) {Φ : SectionMap h (F ⋙ forget GrpCat) (F' ⋙ forget GrpCat)}
  (HΦ : Φ.IsInverseImage) (hΦ : Φ.IsGroupMap) [Flat g] (hg₀ : g.IsUniversallyLocallyZeroAcyclic) (hg₁ : IsLocallyOneAspherical L g)

include hsq hF hF' HΦ hΦ hL hg₀ hg₁ in
/-- **XVI.1.1 for sheaves of groups**, surjectivity on the stalks: let `g : Y' ⟶ Y` be flat, universally locally `0`-acyclic, and locally `1`-aspherical for `L`, let
`Ỹ' ⟶ Ỹ` be the map of strict localizations at a geometric point of `Y'`, and `T` a quasi-compact and quasi-separated scheme over `Ỹ`. Let `F` be a sheaf of ind-`L`-groups
on `T`, and suppose that the primes of `L` are invertible on `Ỹ`. Every torsor on `T ×_Ỹ Ỹ'` under the inverse image of `F` is the inverse image of a torsor under `F`. (SGA
does not suppose that `g` is flat, or that the primes of `L` are invertible. It supposes that `g` is universally locally `1`-aspherical.) -/
theorem exists_torsor_strictLocalization [CompactSpace T] [QuasiSeparatedSpace T] (hLF : IsIndLGroupSheaf L F) (P' : Torsor T'.smallEtaleTopology F') :
    ∃ (P : Torsor T.smallEtaleTopology F) (Θ : SectionMap h P.obj P'.obj), Φ.IsEquivariant Θ := by
  have hfl₀ : Flat (g.strictLocalizationMap y) := Scheme.Hom.flat_strictLocalizationMap y g
  have hfl : Flat h := MorphismProperty.of_isPullback hsq.flip hfl₀
  have haff₀ : IsAffineHom (g.strictLocalizationMap y) := isAffineHom_of_isAffine _
  have haff : IsAffineHom h := MorphismProperty.of_isPullback hsq.flip haff₀
  have hqc : QuasiCompact h := quasiCompact_of_isAffineHom h
  have hqs : QuasiSeparated h := quasiSeparated_of_isAffineHom h
  refine exists_torsor_of_isOneAspherical_fibres hF hF' HΦ hΦ (isUniversallyLocallyZeroAcyclic_strictLocalizationMap hg₀ y q q' h hsq.flip)
    (fun K _ _ s ↦ ?_) hLF P'
  have h₁ : IsPullback (pullback.snd h s) (pullback.fst h s ≫ q') (s ≫ q) (g.strictLocalizationMap y) := (IsPullback.of_hasPullback h s).flip.paste_vert hsq
  exact ObjectProperty.prop_of_iso (IsOneAspherical L) h₁.flip.isoPullback.symm (isOneAspherical_milnorFibre_of_isLocallyOneAspherical hg₁ y hL K (s ≫ q))

include hsq hg₀ in
/-- **XVI.1.1 for sheaves of sets**, on the stalks: in the situation of `exists_torsor_strictLocalization`, a sheaf of sets on `T` has the same sections on `T` and on
`T ×_Ỹ Ỹ'`. (Here `T` is any scheme over `Ỹ`.) -/
theorem restrictsBijectively_strictLocalization (A : Sheaf T.smallEtaleTopology (Type u)) : Scheme.RestrictsBijectively h A := by
  have hfl₀ : Flat (g.strictLocalizationMap y) := Scheme.Hom.flat_strictLocalizationMap y g
  have hgc₀ : GeometricallyConnected (g.strictLocalizationMap y) := Scheme.Hom.geometricallyConnected_strictLocalizationMap hg₀.isLocallyAcyclicFor y
  have hfl : Flat h := MorphismProperty.of_isPullback hsq.flip hfl₀
  have hqc : QuasiCompact h := MorphismProperty.of_isPullback hsq.flip inferInstance
  have hgc : GeometricallyConnected h := MorphismProperty.of_isPullback hsq.flip hgc₀
  exact Scheme.RestrictsBijectively.of_geometricallyConnected h A

include hsq hL hg₀ hg₁ in
/-- **XVI.1.1 for sheaves of groups, `q = 1`**, on the stalks: in the situation of `exists_torsor_strictLocalization`, the map `H¹(T, F) → H¹(T ×_Ỹ Ỹ', F')` is bijective.
SGA takes `T = X ×_Y Ỹ`, for a quasi-compact and quasi-separated `f : X ⟶ Y`. By VIII.5.3 the two sides are then the stalks of `g^*(R¹f_* F)` and of `R¹f'_* F'` at `y`. -/
theorem bijective_H1_strictLocalization [CompactSpace T] [QuasiSeparatedSpace T] (hLF : IsIndLGroupSheaf L F) : Function.Bijective (Scheme.H1.etalePullback h hF) := by
  refine ⟨ExposeXII.injective_H1_etalePullback h hF (restrictsBijectively_strictLocalization y hsq hg₀), fun c ↦ ?_⟩
  obtain ⟨P', rfl⟩ := H1.mk_surjective c
  obtain ⟨P, Θ, hΘ⟩ := exists_torsor_strictLocalization y hL hsq hF (isSheaf_etalePullbackGroup h hF) (SectionMap.isInverseImage_unitGroup hF)
    (SectionMap.isGroupMap_unitGroup hF) hg₀ hg₁ hLF P'
  refine ⟨P.class, ?_⟩
  change (Scheme.etalePullbackTorsor h hF P).class = _
  exact (Torsor.class_eq_class_iff _ _).2 (SectionMap.nonempty_torsorIso (SectionMap.isInverseImage_unitGroup hF) (SectionMap.isGroupMap_unitGroup hF)
    (SectionMap.isEquivariant_unitTorsor hF P) hΘ)

omit [Flat g] in
include hsq in
/-- **XVI.1.2 for sheaves of groups, `q = 1`**, on the stalks: let `g : Y' ⟶ Y` be smooth, `Ỹ' ⟶ Ỹ` the map of strict localizations at a geometric point of `Y'`, `T` a
quasi-compact and quasi-separated scheme over `Ỹ`, and `F` a sheaf of ind-`L`-groups on `T`, where `L` is the set of the primes which are invertible on `Y`. Then
`H¹(T, F) → H¹(T ×_Ỹ Ỹ', F')` is bijective. SGA takes `T = X ×_Y Ỹ`, for a quasi-compact and quasi-separated `f : X ⟶ Y`. By VIII.5.3 the two sides are then the stalks of
`g^*(R¹f_* F)` and of `R¹f'_* F'` at `y`. -/
theorem bijective_H1_strictLocalization_of_smooth [Smooth g] [CompactSpace T] [QuasiSeparatedSpace T] (hLF : IsIndLGroupSheaf (primesInvertibleOn Y) F) :
    Function.Bijective (Scheme.H1.etalePullback h hF) :=
  bijective_H1_strictLocalization y (fun _ hℓ ↦ ⟨hℓ.1, isUnit_natCast_strictLocalization (𝟙 Y) (y ≫ g) hℓ⟩) hsq hF (isUniversallyLocallyZeroAcyclic_of_smooth g)
    isLocallyOneAspherical_of_smooth_of_invertible hLF

end Stalk

end SGA.SGA4.ExposeXVI
