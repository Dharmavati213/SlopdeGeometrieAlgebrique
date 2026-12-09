/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeVIIA.HeightOneClassification
import SGA.SGA3.ExposeVIIA.FrobeniusAffine
import SGA.SGA3.ExposeIX.Integral
import SGA.SGA3.ExposeIX.Infinitesimal
import SGA.SGA3.ExposeIX.CharacterCriterionSchemes
import SGA.SGA3.ExposeVIIA.HeightOneHoms


/-!
# SGA 3, Exposé VII_A, 8.1.2 for group schemes: groups of height `≤ 1` over a field

`HeightOneClassification` proves 8.1.2 on bialgebras: a bialgebra of finite type over a field in
which `f ^ p = 0` on the augmentation ideal is the algebra of functions of `G_p(L)`. Here the group
schemes.

* `hasHeightLEOne_iff_absoluteFrobenius`: `Fr_{G/S}` is trivial iff the absolute Frobenius of `G`
  is `G → S → S → G` (absolute Frobenius of `S`, then the unit section).
* `hasHeightLEOne_specGrp_iff`: for `G = Spec B` over a field, `G` has height `≤ 1` iff `f ^ p = 0`
  for every `f` in the augmentation ideal of `B`.
* `exists_iso_heightOneGroup`: **8.1.2**, every group of height `≤ 1`, locally of finite type over a
  field, is isomorphic to `G_p(L)` for a Lie `p`-algebra `L` of finite dimension.
-/

set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory Limits AlgebraicGeometry Stacks.Frobenius MonObj CartesianMonoidalCategory
open SGA.SGA3.ExposeIX (specGrp)
open LieAlgebra LieAlgebra.PBW

namespace SGA.SGA3.ExposeVIIA

attribute [local instance] hopfAlgebra

variable {S : Scheme.{u}} (p : ℕ) [Fact p.Prime] (hS : IsInCharacteristic S p)

/-- A group `G` has height `≤ 1` iff its absolute Frobenius is `G → S → S → G`, through the absolute
Frobenius of `S` and the unit section: `Fr_{G/S}` is trivial iff its first component is. -/
theorem hasHeightLEOne_iff_absoluteFrobenius (G : Over S) [GrpObj G] :
    HasHeightLEOne p hS G ↔ absoluteFrobenius G.left p (isInCharacteristic_of_hom G.hom p hS) =
      G.hom ≫ absoluteFrobenius S p hS ≫ η[G].left := by
  rw [HasHeightLEOne,
    ← (GroupScheme.pointsMulEquiv (absoluteFrobenius S p hS) G G).injective.eq_iff, map_one]
  have e := GroupScheme.pointsMulEquiv_apply_left (absoluteFrobenius S p hS) G G
    (relativeFrobenius S p hS G)
  rw [relativeFrobenius_fst] at e
  have h1 : (1 : (Over.map (absoluteFrobenius S p hS)).obj G ⟶ G).left =
      G.hom ≫ absoluteFrobenius S p hS ≫ η[G].left := by
    rw [Hom.one_def]
    simp
  constructor
  · intro h
    rw [← e, h, h1]
  · intro h
    ext1
    rw [e, h, h1]

/-- **VII_A 8.1.2**, the passage from the group scheme to its bialgebra: for `G = Spec B`, `B` a
Hopf algebra over a field `k` of characteristic `p`, `G` has height `≤ 1` iff `f ^ p = 0` for every
`f` in the augmentation ideal. -/
theorem hasHeightLEOne_specGrp_iff {k : Type u} [Field k] [CharP k p] {B : Type u} [CommRing B]
    [HopfAlgebra k B] (hS : IsInCharacteristic (Spec (.of k)) p) :
    HasHeightLEOne p hS (specGrp k B).X ↔ ∀ f ∈ augIdeal k B, f ^ p = 0 := by
  have : Nontrivial B := (Bialgebra.counitAlgHom k B).toRingHom.domain_nontrivial
  have : CharP B p := charP_of_injective_algebraMap (algebraMap k B).injective p
  have : CharP (CommRingCat.of k) p := inferInstanceAs (CharP k p)
  have : CharP (CommRingCat.of B) p := inferInstanceAs (CharP B p)
  rw [hasHeightLEOne_iff_absoluteFrobenius]
  change absoluteFrobenius (Spec (.of B)) p _ =
      Spec.map (CommRingCat.ofHom (algebraMap k B)) ≫ absoluteFrobenius (Spec (.of k)) p hS ≫
        Spec.map (CommRingCat.ofHom (Bialgebra.counitAlgHom k B : B →+* k)) ↔ _
  rw [absoluteFrobenius_spec p (.of B), absoluteFrobenius_spec p (.of k) hS, ← Spec.map_comp,
    ← Spec.map_comp, Spec.map_inj]
  constructor
  · intro h f hf
    have := congrArg (fun φ : CommRingCat.of B ⟶ CommRingCat.of B ↦ φ.hom f) h
    have hf' : Coalgebra.counit (R := k) f = 0 := hf
    simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply, frobenius_def,
      AlgHom.coe_toRingHom, Bialgebra.counitAlgHom_apply] at this
    rw [this, hf', zero_pow (Fact.out : p.Prime).ne_zero, map_zero]
  · intro h
    ext b
    simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply, frobenius_def,
      AlgHom.coe_toRingHom, Bialgebra.counitAlgHom_apply]
    have := h _ (sub_counit_mem (R := k) b)
    rw [sub_pow_char, ← map_pow] at this
    exact sub_eq_zero.mp this

/-- Having height `≤ 1` is invariant under isomorphisms of groups. -/
theorem HasHeightLEOne.of_iso {G H : Over S} [GrpObj G] [GrpObj H] (e : G ≅ H) [IsMonHom e.hom]
    (h : HasHeightLEOne p hS G) : HasHeightLEOne p hS H := by
  have hn := relativeFrobenius_comp_map p hS e.hom
  rw [h, MonObj.one_comp] at hn
  unfold HasHeightLEOne
  rw [← cancel_epi e.hom, ← hn, MonObj.comp_one]

/-- **VII_A 8.1.2**: every group of height `≤ 1`, locally of finite type over a field `k` of
characteristic `p`, is isomorphic to `G_p(L)` for a Lie `p`-algebra `L` of finite dimension (its
Lie algebra). -/
theorem exists_iso_heightOneGroup {k : Type u} [Field k] [CharP k p]
    (hS : IsInCharacteristic (Spec (.of k)) p) (G : Grp (Over (Spec (.of k))))
    [LocallyOfFiniteType G.X.hom] (h : HasHeightLEOne p hS G.X) :
    ∃ (L : Type u) (_ : LieRing L) (_ : LieAlgebra k L) (P : PStructure k p L)
      (_ : Module.Free k L) (_ : Module.Finite k L), Nonempty (G ≅ heightOneGroup P) := by
  have : IsAffineHom G.X.hom := isAffineHom_of_hasHeightLEOne p hS G.X h
  obtain ⟨B, _, _, ⟨e⟩⟩ := SGA.SGA3.ExposeIX.exists_specGrp_iso (R := k) G
  let e' : G.X ≅ (specGrp k B).X := (Grp.forget _).mapIso e
  have : IsMonHom e'.hom := inferInstanceAs (IsMonHom e.hom.hom.hom)
  have hB : HasHeightLEOne p hS (specGrp k B).X := HasHeightLEOne.of_iso p hS e' h
  have hft : LocallyOfFiniteType (specGrp k B).X.hom := by
    rw [← Over.w e.inv.hom.hom]
    infer_instance
  have : Algebra.FiniteType k B := by
    change LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap k B))) at hft
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)] at hft
    exact RingHom.finiteType_algebraMap.mp hft
  obtain ⟨hfree, hfin, ⟨φ⟩⟩ :=
    exists_bialgEquiv_of_field p ((hasHeightLEOne_specGrp_iff p hS).1 hB)
  exact ⟨_, inferInstance, inferInstance, rightInvariantPStructure k B p, hfree, hfin,
    ⟨e ≪≫ SGA.SGA3.ExposeIX.specGrpIsoOfBialgEquiv φ⟩⟩

end SGA.SGA3.ExposeVIIA
