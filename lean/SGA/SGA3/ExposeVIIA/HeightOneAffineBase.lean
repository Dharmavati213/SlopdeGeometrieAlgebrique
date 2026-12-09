/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeVIIA.HeightOneSchemes
import SGA.SGA3.ExposeVIIA.HeightOneFlat


/-!
# SGA 3, Exposé VII_A, 7.4 for group schemes over an affine base

`HeightOneFlat` and `HeightOneClassification` prove 7.4 on bialgebras. Here `G` is a group scheme
over `Spec R`, `R` of characteristic `p`, with `G ≅ Spec B` (a group of height `≤ 1` is affine,
`isAffineHom_of_hasHeightLEOne`).

* `hasHeightLEOne_iff_of_iso`: `G` has height `≤ 1` iff `f ^ p = 0` on the augmentation ideal `I`
  of `B` (over a field this was `hasHeightLEOne_specGrp_iff`).
* `projective_cotangent_of_hasHeightLEOne`: **7.4, (iv) ⇒ (iii)**. If `G` is locally of finite
  presentation and flat, of height `≤ 1`, then `ω = I / I²` is finitely generated and projective.
* `nonempty_iso_heightOneGroup`: **7.4, (iii) ⇒ (i')**. If `G` is locally of finite presentation,
  of height `≤ 1`, and `I / I²` is free of finite rank, then `G ≅ G_p(Lie(G))`.

Not done: `ω` locally free but not free in (iii) ⇒ (i'), and non-affine bases.
-/

set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry Stacks.Frobenius MonObj
open SGA.SGA3.ExposeIX (specGrp)

namespace SGA.SGA3.ExposeVIIA

attribute [local instance] hopfAlgebra

variable (p : ℕ) [Fact p.Prime] {R : Type u} [CommRing R] [CharP R p]

/-- **VII_A 7.4**, the passage from the group scheme to its bialgebra, over any ring `R` of
characteristic `p`: `Spec B` has height `≤ 1` iff `f ^ p = 0` for every `f` in the augmentation
ideal of `B`. -/
theorem hasHeightLEOne_specGrp_iff_of_charP {B : Type u} [CommRing B] [HopfAlgebra R B]
    (hS : IsInCharacteristic (Spec (.of R)) p) :
    HasHeightLEOne p hS (specGrp R B).X ↔ ∀ f ∈ augIdeal R B, f ^ p = 0 := by
  have hinj : Function.Injective (algebraMap R B) :=
    Function.LeftInverse.injective (g := Bialgebra.counitAlgHom R B)
      fun r ↦ Bialgebra.counit_algebraMap r
  have : CharP B p := charP_of_injective_algebraMap hinj p
  have : CharP (CommRingCat.of R) p := inferInstanceAs (CharP R p)
  have : CharP (CommRingCat.of B) p := inferInstanceAs (CharP B p)
  rw [hasHeightLEOne_iff_absoluteFrobenius]
  change absoluteFrobenius (Spec (.of B)) p _ =
      Spec.map (CommRingCat.ofHom (algebraMap R B)) ≫ absoluteFrobenius (Spec (.of R)) p hS ≫
        Spec.map (CommRingCat.ofHom (Bialgebra.counitAlgHom R B : B →+* R)) ↔ _
  rw [absoluteFrobenius_spec p (.of B), absoluteFrobenius_spec p (.of R) hS, ← Spec.map_comp,
    ← Spec.map_comp, Spec.map_inj]
  constructor
  · intro h f hf
    have := congrArg (fun φ : CommRingCat.of B ⟶ CommRingCat.of B ↦ φ.hom f) h
    have hf' : Coalgebra.counit (R := R) f = 0 := hf
    simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply, frobenius_def,
      AlgHom.coe_toRingHom, Bialgebra.counitAlgHom_apply] at this
    rw [this, hf', zero_pow (Fact.out : p.Prime).ne_zero, map_zero]
  · intro h
    ext b
    simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply, frobenius_def,
      AlgHom.coe_toRingHom, Bialgebra.counitAlgHom_apply]
    have := h _ (sub_counit_mem (R := R) b)
    rw [sub_pow_char, ← map_pow] at this
    exact sub_eq_zero.mp this

/-- **VII_A 7.4, (iii) ⇒ (i')**, on bialgebras, with `I` finitely generated: `B` is the algebra of
functions on `G_p(L)`, `L` the Lie algebra of `Spec B`. -/
theorem exists_bialgEquiv_of_fg {B : Type u} [CommRing B] [Bialgebra R B]
    (hB : ∀ f ∈ augIdeal R B, f ^ p = 0) (hfg : (augIdeal R B).FG)
    [Module.Free R (augIdeal R B).Cotangent] [Module.Finite R (augIdeal R B).Cotangent] :
    ∃ (_ : Module.Free R (rightInvariantDerivations R B))
      (_ : Module.Finite R (rightInvariantDerivations R B)),
      Nonempty (B ≃ₐc[R] Functions (rightInvariantPStructure R B p)) := by
  obtain ⟨h1, h2⟩ := free_finite_lie (R := R) (B := B)
  exact ⟨h1, h2, ⟨BialgEquiv.ofBijective _ (bijective_toBialgHom p hB hfg)⟩⟩

/-- `Spec` of an isomorphism of Hopf algebras over a ring, as an isomorphism of group schemes. -/
noncomputable def specGrpIsoOfBialgEquivRing {A B : Type u} [CommRing A] [HopfAlgebra R A]
    [CommRing B] [HopfAlgebra R B] (e : A ≃ₐc[R] B) : specGrp R A ≅ specGrp R B :=
  ((hopfSpec (.of R)).mapIso (CommHopfAlgCat.isoMk e).op).symm

variable {p} (hS : IsInCharacteristic (Spec (.of R)) p) {G : Grp (Over (Spec (.of R)))}
  {B : Type u} [CommRing B] [HopfAlgebra R B]

/-- For `G ≅ Spec B`, `G` has height `≤ 1` iff `f ^ p = 0` on the augmentation ideal of `B`. -/
theorem hasHeightLEOne_iff_of_iso (eG : G ≅ specGrp R B) :
    HasHeightLEOne p hS G.X ↔ ∀ f ∈ augIdeal R B, f ^ p = 0 := by
  rw [← hasHeightLEOne_specGrp_iff_of_charP p hS]
  let e : G.X ≅ (specGrp R B).X := (Grp.forget _).mapIso eG
  have : IsMonHom e.hom := inferInstanceAs (IsMonHom eG.hom.hom.hom)
  have : IsMonHom e.symm.hom := inferInstanceAs (IsMonHom eG.inv.hom.hom)
  exact ⟨HasHeightLEOne.of_iso p hS e, HasHeightLEOne.of_iso p hS e.symm⟩

lemma finitePresentation_of_iso (eG : G ≅ specGrp R B) [LocallyOfFinitePresentation G.X.hom] :
    Algebra.FinitePresentation R B := by
  have h : LocallyOfFinitePresentation (specGrp R B).X.hom := by
    rw [← Over.w eG.inv.hom.hom]
    infer_instance
  change LocallyOfFinitePresentation (Spec.map (CommRingCat.ofHom (algebraMap R B))) at h
  rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation)] at h
  exact RingHom.finitePresentation_algebraMap.mp h

lemma flat_of_iso (eG : G ≅ specGrp R B) [Flat G.X.hom] : Module.Flat R B := by
  have : IsIso eG.inv.hom.hom.left :=
    inferInstanceAs (IsIso ((Over.forget _).map ((Grp.forget _).mapIso eG).inv))
  have h : Flat (specGrp R B).X.hom := by
    rw [← Over.w eG.inv.hom.hom]
    infer_instance
  change Flat (Spec.map (CommRingCat.ofHom (algebraMap R B))) at h
  rw [HasRingHomProperty.Spec_iff (P := @Flat)] at h
  exact RingHom.flat_algebraMap_iff.mp h

/-- **VII_A 7.4, (iv) ⇒ (iii)**, for a group scheme over an affine base `Spec R`: if `G` is locally
of finite presentation and flat, of height `≤ 1`, then `ω = I / I²` is finitely generated and
projective, where `G ≅ Spec B` (`G` is affine by `isAffineHom_of_hasHeightLEOne`) and `I` is the
augmentation ideal of `B`. SGA: any base. -/
theorem projective_cotangent_of_hasHeightLEOne [LocallyOfFinitePresentation G.X.hom]
    [Flat G.X.hom] (h : HasHeightLEOne p hS G.X) (eG : G ≅ specGrp R B) :
    Module.Projective R (augIdeal R B).Cotangent ∧ Module.Finite R (augIdeal R B).Cotangent := by
  have := finitePresentation_of_iso eG
  have := flat_of_iso eG
  exact projective_cotangent p ((hasHeightLEOne_iff_of_iso hS eG).1 h)

/-- **VII_A 7.4, (iii) ⇒ (i')**, for a group scheme over an affine base `Spec R`, with `ω` free: if
`G ≅ Spec B` is locally of finite presentation, of height `≤ 1`, and `I / I²` is free of finite
rank, then the Lie algebra `L` of `G` is free of finite rank and `G ≅ G_p(L)`. SGA: any base,
`ω` locally free. -/
theorem nonempty_iso_heightOneGroup [LocallyOfFinitePresentation G.X.hom]
    (h : HasHeightLEOne p hS G.X) (eG : G ≅ specGrp R B)
    [Module.Free R (augIdeal R B).Cotangent] [Module.Finite R (augIdeal R B).Cotangent] :
    ∃ (_ : Module.Free R (rightInvariantDerivations R B))
      (_ : Module.Finite R (rightInvariantDerivations R B)),
      Nonempty (G ≅ heightOneGroup (rightInvariantPStructure R B p)) := by
  have := finitePresentation_of_iso eG
  have hfg : (augIdeal R B).FG := Algebra.FinitePresentation.ker_fG_of_surjective
    (Bialgebra.counitAlgHom R B) fun r ↦ ⟨algebraMap R B r, Bialgebra.counit_algebraMap r⟩
  obtain ⟨h1, h2, ⟨φ⟩⟩ := exists_bialgEquiv_of_fg p ((hasHeightLEOne_iff_of_iso hS eG).1 h) hfg
  exact ⟨h1, h2, ⟨eG ≪≫ specGrpIsoOfBialgEquivRing φ⟩⟩

end SGA.SGA3.ExposeVIIA
