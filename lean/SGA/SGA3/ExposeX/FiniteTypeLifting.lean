/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeIX.Monomorphisms
import SGA.SGA3.ExposeIX.SubgroupLifting
import SGA.SGA3.ExposeX.QuasiIsotrivial

/-!
# SGA 3: lifting groups of multiplicative type and of finite type

By X 4.5, groups of multiplicative type and of finite type are quasi-isotrivial. So the results on quasi-isotrivial groups apply to them.

* `exists_lift_of_finiteType`: X 2.1, second assertion, for groups of finite type.
* `exists_lift_subgroup_of_finiteType`: IX 3.6 bis (a). A subgroup of multiplicative type and of finite type of `G_{S₀}`, with `G` smooth, lifts to
  a subgroup of `G`.
-/

set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open MonObj SGA.SGA3.ExposeVIII SGA.SGA3.ExposeIX GroupScheme

namespace SGA.SGA3.ExposeX

section Lift

variable {S S₀ : Scheme.{u}} {j : S₀ ⟶ S}

/-- A group of multiplicative type over `S` which is of finite type over a subscheme with the same points is of finite type. -/
lemma locallyOfFiniteType_of_universalHomeomorph (hj : IsUniversalHomeomorph j) {H : Grp (Over S)} (hH : IsMultiplicativeType H)
    [h : LocallyOfFiniteType ((GroupScheme.baseChange j).obj H).X.hom] : LocallyOfFiniteType H.X.hom := by
  refine hH.locallyOfFiniteType_iff.mpr fun s M _ hM ↦ ?_
  obtain ⟨s₀, rfl⟩ := hj.isHomeomorph.surjective s
  exact (hH.baseChange j).locallyOfFiniteType_iff.mp h s₀ M ((hasType_baseChange_iff j s₀).mpr hM)

/-- X.2.1, second assertion, for groups of finite type: a group of multiplicative type and of finite type over `S₀` comes from a group of
multiplicative type and of finite type over `S`. (By X 2.1, first assertion, it is unique up to a unique isomorphism.) -/
theorem exists_lift_of_finiteType (hj : IsUniversalHomeomorph j) (hl : LiftsEtale j) {H₀ : Grp (Over S₀)} (hH₀ : IsMultiplicativeType H₀)
    [LocallyOfFiniteType H₀.X.hom] : ∃ H : Grp (Over S), IsMultiplicativeType H ∧ LocallyOfFiniteType H.X.hom ∧
      Nonempty ((GroupScheme.baseChange j).obj H ≅ H₀) := by
  obtain ⟨H, hH, ⟨e⟩⟩ := exists_isQuasiIsotrivial_lift hj hl (isQuasiIsotrivial hH₀)
  have h1 : LocallyOfFiniteType ((GroupScheme.baseChange j).obj H).X.hom := (hom_iff_of_iso @LocallyOfFiniteType e).mpr ‹_›
  exact ⟨H, hH.isMultiplicativeType, locallyOfFiniteType_of_universalHomeomorph hj hH.isMultiplicativeType, ⟨e⟩⟩

end Lift

section Fibres

variable {S : Scheme.{u}} {H G : Grp (Over S)} {w : H ⟶ G} {P P' : Over S}

/-- Being a monomorphism over `P` can be checked after a faithfully flat and quasi-compact base change. -/
lemma monoOver_of_fpqc (f : P' ⟶ P) [Flat f.left] [Surjective f.left] [QuasiCompact f.left] (h : MonoOver w P') : MonoOver w P := by
  intro T t x hx
  have hsq := IsPullback.of_hasPullback t f
  have hsql : IsPullback (pullback.fst t f).left (pullback.snd t f).left t.left f.left := hsq.map (Over.forget S)
  have h1 : Flat (pullback.fst t f).left := MorphismProperty.of_isPullback (P := @Flat) hsql.flip ‹_›
  have h2 : Surjective (pullback.fst t f).left := MorphismProperty.of_isPullback (P := @Surjective) hsql.flip ‹_›
  have h3 : QuasiCompact (pullback.fst t f).left := MorphismProperty.of_isPullback (P := @QuasiCompact) hsql.flip ‹_›
  have := epi_of_fpqc (pullback.fst t f)
  rw [← cancel_epi (pullback.fst t f), MonObj.comp_one]
  exact h (pullback.snd t f) _ (by rw [Category.assoc, hx, MonObj.comp_one])

/-- A homomorphism which is a monomorphism over the fibre of `P` at `p` is one over the fibre of `S` at the image of `p`. -/
lemma monoOver_fibre_of (P : Over S) (p : P.left) (h : MonoOver w (Over.mk (P.left.fromSpecResidueField p ≫ P.hom))) :
    MonoOver w (fibreOver (P.hom p)) := by
  let f : Over.mk (P.left.fromSpecResidueField p ≫ P.hom) ⟶ fibreOver (P.hom p) :=
    Over.homMk (Spec.map (P.hom.residueFieldMap p)) (P.hom.SpecMap_residueFieldMap_fromSpecResidueField p)
  have h1 : Flat f.left := by
    let := (P.hom.residueFieldMap p).hom.toAlgebra
    exact Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr (inferInstance : Module.Flat (S.residueField (P.hom p))
      (P.left.residueField p)))
  have h2 : Surjective f.left := ⟨fun y ↦ ⟨IsLocalRing.closedPoint (P.left.residueField p), Subsingleton.elim (α := PrimeSpectrum _) _ _⟩⟩
  have h3 : QuasiCompact f.left := inferInstanceAs (QuasiCompact (Spec.map _))
  exact monoOver_of_fpqc f h

end Fibres

section Subgroup

variable {R : Type u} [CommRing R] {G : Grp (Over (Spec (.of R)))} {J : Ideal R}

/-- IX.3.6 bis (a): let `G` be smooth over `S = Spec R`, let `J` be nilpotent, and let `h₀ : H₀ ⟶ G_{S₀}` be a monomorphism from a group of
multiplicative type and of finite type over `S₀ = Spec (R / J)`. There is a group of multiplicative type and of finite type `H` over `S` and a
monomorphism `h : H ⟶ G` which lift `H₀` and `h₀`. (SGA: `H` is a subgroup scheme. Here `h` is a monomorphism, see IX 2.5 and 2.6.) -/
theorem exists_lift_subgroup_of_finiteType [Smooth G.X.hom] (hJ : IsNilpotent J) {H₀ : Grp (Over (Spec (.of (R ⧸ J))))}
    (hH₀ : IsMultiplicativeType H₀) [LocallyOfFiniteType H₀.X.hom] (h₀ : H₀ ⟶ (GroupScheme.baseChange (specBase R (R ⧸ J))).obj G)
    [Mono h₀.hom.hom] : ∃ (H : Grp (Over (Spec (.of R)))) (h : H ⟶ G)
      (φ₀ : (GroupScheme.baseChange (specBase R (R ⧸ J))).obj H ≅ H₀), IsMultiplicativeType H ∧ LocallyOfFiniteType H.X.hom ∧
        (GroupScheme.baseChange (specBase R (R ⧸ J))).map h = φ₀.hom ≫ h₀ ∧ Mono h.hom.hom := by
  obtain ⟨H, h, φ₀, hH, hφ⟩ := exists_lift_subgroup hJ (isQuasiIsotrivial hH₀) h₀
  have := surjective_specBase hJ
  have hj : IsUniversalHomeomorph (specBase R (R ⧸ J)) := isUniversalHomeomorph_of_isClosedImmersion _
  have h1 : LocallyOfFiniteType ((GroupScheme.baseChange (specBase R (R ⧸ J))).obj H).X.hom :=
    (hom_iff_of_iso @LocallyOfFiniteType φ₀).mpr ‹_›
  have hft := locallyOfFiniteType_of_universalHomeomorph hj hH.isMultiplicativeType
  -- `h` is a monomorphism over `S₀`
  have hm : Mono ((GroupScheme.baseChange (specBase R (R ⧸ J))).map h).hom.hom := by
    rw [hφ]
    have : Mono φ₀.hom.hom.hom := inferInstanceAs (Mono ((Grp.forget _).mapIso φ₀).hom)
    exact inferInstanceAs (Mono (φ₀.hom.hom.hom ≫ h₀.hom.hom))
  have hM : MonoOver h (closedOver J) := (monoOver_iff_mono (specBase R (R ⧸ J))).mpr hm
  -- so it is a monomorphism on all fibres
  have hfib (s : Spec (.of R)) : MonoOver h (fibreOver s) := by
    obtain ⟨s₀, hs₀⟩ := (specBase R (R ⧸ J)).surjective s
    have h2 : MonoOver h (Over.mk ((Spec (.of (R ⧸ J))).fromSpecResidueField s₀ ≫ specBase R (R ⧸ J))) :=
      hM.of_hom (Over.homMk ((Spec (.of (R ⧸ J))).fromSpecResidueField s₀) rfl)
    have h3 := monoOver_fibre_of (closedOver J) s₀ h2
    have h4 : (closedOver J).hom s₀ = s := hs₀
    rwa [h4] at h3
  have hall := monoOver_of_forall_fibre hfib
  have hmono : Mono h.hom.hom := ⟨fun {T} x y hxy ↦ by
    have h3 : (x * y⁻¹) ≫ h.hom.hom = 1 := by rw [MonObj.mul_comp, GrpObj.inv_comp, hxy, mul_inv_cancel]
    exact mul_inv_eq_one.mp (hall (toUnit T) _ h3)⟩
  exact ⟨H, h, φ₀, hH.isMultiplicativeType, hft, hφ, hmono⟩

end Subgroup

end SGA.SGA3.ExposeX
