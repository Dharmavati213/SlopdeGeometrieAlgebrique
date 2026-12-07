/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.CurveFundamentalGroupTame

/-!
# SGA 1, XIII.2.3 b): Galois coverings of degree prime to the residue characteristics are tame

Let `p : X ⟶ S` be a morphism, `Y ⊆ X` and `U = X - Y`. XIII.2.3 b) says that the torsors under a
sheaf of groups on `U` which is tamely ramified along `Y` relative to `S` and of rank prime to the
residue characteristics of `S` are tamely ramified. For a constant finite group this is the
statement that a Galois étale covering of `U` whose group has order prime to the residue
characteristics of `S` is tamely ramified along `Y` relative to `S`
(`isTamelyRamifiedCovering_of_isGalois`), which we prove here for every `p`, `Y` and `U`.
`SGA.SGA1.ExposeXIII.CurveFundamentalGroupTame` has the case of a curve over a separably closed
field (`galoisCoveringsTameStatement`); the proof is the same: at a maximal point `y` of a
geometric fibre `Y_s̄`, with `K` the field of fractions of `R = O_{X_s̄, y}`, the group `Aut E` acts
simply transitively on the geometric points of `E ×_U Spec K`, so the factors of its algebra are
Galois over `K` of degree dividing `|Aut E|`, which is prime to the residue characteristic of `R`
(`TameGaloisAlgebra.isTameAlgebra_pullbackAlgebra`).

The general form of 2.3 b), for torsors under a sheaf of groups, is not formalized.
-/

universe u

open CategoryTheory AlgebraicGeometry

namespace SGA.SGA1.ExposeXIII

open ExposeV PreGaloisCategory

variable {X S : Scheme.{u}} (p : X ⟶ S) (Y : Set X) (U : X.Opens)
  [ConnectedSpace (U : Scheme.{u})] (E : FEt (U : Scheme.{u})) [IsGalois E]

/-- XIII.2.3 b) for Galois coverings, in terms of the geometric points of `S`: a Galois étale
covering `E` of `U` such that `|Aut E|` is invertible in the field of every geometric point of `S`
is tamely ramified along `Y` relative to `S`. See `isTamelyRamifiedCovering_of_isGalois` for the
statement in terms of the residue fields of `S`. -/
theorem isTamelyRamifiedCovering_of_isGalois_of_forall_geometricPoint
    (hE : ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (_ : Spec (.of Ω) ⟶ S),
      ((Nat.card (Aut E) : ℕ) : Ω) ≠ 0) :
    haveI : Etale E.hom := E.prop.2
    IsTamelyRamifiedCovering p Y U (Scheme.Etale.mk E.hom) := by
  intro Ω _ _ s y _ K _ _ _ κ _
  let R := (Limits.pullback p s).presheaf.stalk y
  have hchar : ringChar (IsLocalRing.ResidueField R) = ringChar Ω := by
    let ι : Ω →+* IsLocalRing.ResidueField R := (IsLocalRing.residue R).comp
      ((Scheme.ΓSpecIso (.of Ω)).inv ≫ (Limits.pullback.snd p s).appTop ≫
        (Limits.pullback p s).presheaf.germ ⊤ y trivial).hom
    let := ι.toAlgebra
    exact (Algebra.ringChar_eq Ω _).symm
  have hp : ¬ ringChar (IsLocalRing.ResidueField R) ∣ Nat.card (Aut E) := by
    rw [hchar, ← CharP.cast_eq_zero_iff Ω (ringChar Ω)]
    exact hE Ω s
  let L := (TameGaloisAlgebra.pullbackAlgebra E κ).obj
  let : Algebra R L := ((algebraMap K L).comp (algebraMap R K)).toAlgebra
  have : IsScalarTower R K L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  exact ⟨L, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    TameGaloisAlgebra.isTameAlgebra_pullbackAlgebra E κ R hp,
    ⟨TameGaloisAlgebra.etalePullbackYonedaIso E κ⟩⟩

/-- XIII.2.3 b) for Galois coverings: let `p : X ⟶ S` be a morphism, `Y ⊆ X` and `U` an open of
`X` (in SGA, `Y` is the support of a divisor with normal crossings relative to `S` and
`U = X - Y`). A Galois étale covering `E` of `U` whose group `Aut E` has order prime to the residue
characteristics of `S` is tamely ramified along `Y` relative to `S`. (SGA 1 states 2.3 b) for the
torsors under a sheaf of groups `F` on `U`, tamely ramified and of rank prime to the residue
characteristics of `S`; this is the case where `F` is a constant finite group and the torsor is
connected. `U` is assumed connected so that the étale coverings of `U` form a Galois
category.) -/
theorem isTamelyRamifiedCovering_of_isGalois
    (hE : ∀ s : S, ((Nat.card (Aut E) : ℕ) : S.residueField s) ≠ 0) :
    haveI : Etale E.hom := E.prop.2
    IsTamelyRamifiedCovering p Y U (Scheme.Etale.mk E.hom) := by
  refine isTamelyRamifiedCovering_of_isGalois_of_forall_geometricPoint p Y U E fun Ω _ _ s ↦ ?_
  let φ := (Scheme.SpecToEquivOfField Ω S s).2
  rw [← map_natCast φ.hom]
  exact (map_ne_zero φ.hom).mpr (hE _)

end SGA.SGA1.ExposeXIII
