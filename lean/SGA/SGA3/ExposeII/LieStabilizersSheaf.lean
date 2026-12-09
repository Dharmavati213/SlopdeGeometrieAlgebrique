/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.GroupScheme.LieBracket
import SGA.Foundations.GroupScheme.LieCentralizer
import SGA.Foundations.GroupScheme.LieGood
import SGA.SGA3.ExposeII.GoodSubgroups


/-!
# SGA 3, Exposé II, 5.3.0 over a base: normalizer and centralizer in `𝓛ie(G/S)`

`LieStabilizers` gives 5.3.0 for a Lie module over a ring. Here, for a group `G` acting linearly on
an `O`-module `F` and a family `E` of submodules `E(T) ⊆ F(T)`:

* `lieNormalizer A E T`: the `X ∈ Lie(G/S)(T)` with `ρ'(X_{T'}) E(T') ⊆ E(T')` for every `T' → T`;
* `lieCentralizer A E T`: those with `ρ'(X_{T'}) E(T') = 0`.

Both are sub-`O(T)`-modules, stable under base change (`dualRestrict_mem_lieNormalizer`,
`…Centralizer`), so subobjects of `𝓛ie(G/S)`, and Lie subalgebras (`lieNormalizerSubalgebra`,
`lieCentralizerSubalgebra`; `bracket_mem_lieNormalizer`), as SGA notes. SGA writes `E_{S'}` for the
inverse image of `E`; here `E` is any family of submodules, and the condition is imposed over every
`T' → T` (SGA's condition over `S'` alone, read for the sheaf `E_{S'}`, includes these).

**5.3.1 (i)**, for `E` stable under restriction:

* `val_mem_centralizer_iff_mem_lieCentralizer`: `Lie(Centr_G(E)) = Centr_{Lie(G/S)}(E)` (from
  `LinearAction.mem_centralizer_iff_derive`);
* `isGoodGroup_centralizer`, `veryGoodGroup_centralizer`: `Centr_G(E)` is good and very good. Here
  `G` is very good; SGA assumes `G` good and gets very good if `G` is. The proof uses
  `GoodSubgroups` and the saturation `mem_lieCentralizer_of_smul`, where `F` good is needed.

5.3.1 (ii), for normalizers of good submodules, is in `NormalizerLie`.
-/

universe s t' w v u

open Opposite CategoryTheory SquareZero

namespace SGA.SGA3.ExposeII

variable {C : Type u} [Category.{v} C] {O : Cᵒᵖ ⥤ CommRingCat.{w}} [SquareZero O]
  {G : Cᵒᵖ ⥤ GrpCat.{s}} [VeryGoodGroup O G]
  {F : PresheafOfModules.{t'} (O ⋙ forget₂ CommRingCat RingCat)} [IsDualSplit O F]
  (A : LinearAction G F) (E : ∀ T : C, Submodule (O.obj (op T)) (F.obj (op T)))

omit [VeryGoodGroup O G] [IsDualSplit O F] in
/-- Restriction of Lie elements along `T'' → T' → T` is restriction along the composite. -/
lemma dualRestrict_comp [ConditionE O (G ⋙ forget GrpCat)] {T T' T'' : C} (g : T'' ⟶ T')
    (f : T' ⟶ T) (x : Lie O G T (O.obj (op T))) :
    Lie.dualRestrict (g ≫ f) x = Lie.dualRestrict g (Lie.dualRestrict f x) := by
  refine Lie.ext ?_
  rw [Lie.val_dualRestrict, Lie.val_dualRestrict, Lie.val_dualRestrict, dualMap_comp, gres_comp]

omit [VeryGoodGroup O G] [IsDualSplit O F] in
/-- Restricting `t z` along `dualMap f : I(T') → I(T)` gives `t (f^* z)`. -/
lemma dualRestrict_dualMap_smul [ConditionE O (G ⋙ forget GrpCat)] {T T' : C} (f : T' ⟶ T)
    (z : Lie O G T (O.obj (op T))) :
    Lie.dualRestrict (dualMap O f) (t O T • Lie.dualRestrict (ρ O T (O.obj (op T))) z) =
      t O T' • Lie.dualRestrict (ρ O T' (O.obj (op T'))) (Lie.dualRestrict f z) := by
  change Lie.restrict (dualMap O f) _ _ (t O T • _) = _
  rw [Lie.restrict_smul]
  change res O (dualMap O f) (t O T) •
    Lie.dualRestrict (dualMap O f) (Lie.dualRestrict (ρ O T (O.obj (op T))) z) = _
  rw [res_dualMap_t, ← dualRestrict_comp, ← dualRestrict_comp, dualMap_ρ]

/-- **II 5.3.0** over `S`: the normalizer of a sub-`O`-module `E` of `F` in `Lie(G/S)`, over `T`:
the `X` such that `ρ'(X_{T'}) E(T') ⊆ E(T')` for every `T' → T`. -/
def lieNormalizer (T : C) : Submodule (O.obj (op T)) (Lie O G T (O.obj (op T))) where
  carrier := {X | ∀ ⦃T' : C⦄ (f : T' ⟶ T), ∀ e ∈ E T', A.derive (Lie.dualRestrict f X) e ∈ E T'}
  add_mem' {X Y} hX hY T' f e he := by
    rw [map_add, map_add, LinearMap.add_apply]
    exact add_mem (hX f e he) (hY f e he)
  zero_mem' T' f e he := by
    rw [map_zero, map_zero, LinearMap.zero_apply]
    exact zero_mem _
  smul_mem' a X hX T' f e he := by
    change A.derive (Lie.restrict f _ _ (a • X)) e ∈ E T'
    rw [Lie.restrict_smul, map_smul, LinearMap.smul_apply]
    exact Submodule.smul_mem _ _ (hX f e he)

/-- **II 5.3.0** over `S`: the centralizer of `E` in `Lie(G/S)`, over `T`. -/
def lieCentralizer (T : C) : Submodule (O.obj (op T)) (Lie O G T (O.obj (op T))) where
  carrier := {X | ∀ ⦃T' : C⦄ (f : T' ⟶ T), ∀ e ∈ E T', A.derive (Lie.dualRestrict f X) e = 0}
  add_mem' {X Y} hX hY T' f e he := by
    rw [map_add, map_add, LinearMap.add_apply, hX f e he, hY f e he, add_zero]
  zero_mem' T' f e he := by
    rw [map_zero, map_zero, LinearMap.zero_apply]
  smul_mem' a X hX T' f e he := by
    change A.derive (Lie.restrict f _ _ (a • X)) e = 0
    rw [Lie.restrict_smul, map_smul, LinearMap.smul_apply]
    change _ • A.derive (Lie.dualRestrict f X) e = 0
    rw [hX f e he, smul_zero]

variable {A E}

/-- The normalizer is stable under base change, so it is a sub-`O`-module of `𝓛ie(G/S)`. -/
lemma dualRestrict_mem_lieNormalizer {T T' : C} (g : T' ⟶ T) {X : Lie O G T (O.obj (op T))}
    (hX : X ∈ lieNormalizer A E T) : Lie.dualRestrict g X ∈ lieNormalizer A E T' :=
  fun _ f e he ↦ by
    rw [← dualRestrict_comp]
    exact hX (f ≫ g) e he

lemma dualRestrict_mem_lieCentralizer {T T' : C} (g : T' ⟶ T) {X : Lie O G T (O.obj (op T))}
    (hX : X ∈ lieCentralizer A E T) : Lie.dualRestrict g X ∈ lieCentralizer A E T' :=
  fun _ f e he ↦ by
    rw [← dualRestrict_comp]
    exact hX (f ≫ g) e he

/-- The normalizer is stable under the bracket. -/
lemma bracket_mem_lieNormalizer {T : C} {X Y : Lie O G T (O.obj (op T))}
    (hX : X ∈ lieNormalizer A E T) (hY : Y ∈ lieNormalizer A E T) :
    ⁅X, Y⁆ ∈ lieNormalizer A E T := fun T' f e he ↦ by
  rw [Lie.dualRestrict_bracket, A.derive_bracket, LinearMap.sub_apply, LinearMap.comp_apply,
    LinearMap.comp_apply]
  exact sub_mem (hX f _ (hY f e he)) (hY f _ (hX f e he))

/-- The centralizer is stable under the bracket. -/
lemma bracket_mem_lieCentralizer {T : C} {X Y : Lie O G T (O.obj (op T))}
    (hX : X ∈ lieCentralizer A E T) (hY : Y ∈ lieCentralizer A E T) :
    ⁅X, Y⁆ ∈ lieCentralizer A E T := fun T' f e he ↦ by
  rw [Lie.dualRestrict_bracket, A.derive_bracket, LinearMap.sub_apply, LinearMap.comp_apply,
    LinearMap.comp_apply, hY f e he, hX f e he, map_zero, map_zero, sub_zero]

lemma lieCentralizer_le_lieNormalizer (T : C) : lieCentralizer A E T ≤ lieNormalizer A E T :=
  fun X hX T' f e he ↦ by
    rw [hX f e he]
    exact zero_mem _

variable (A E) in
/-- The normalizer of `E` in `Lie(G/S)(T)`, as a Lie subalgebra. -/
def lieNormalizerSubalgebra (T : C) : LieSubalgebra (O.obj (op T)) (Lie O G T (O.obj (op T))) :=
  { lieNormalizer A E T with lie_mem' := bracket_mem_lieNormalizer }

variable (A E) in
/-- The centralizer of `E` in `Lie(G/S)(T)`, as a Lie subalgebra. -/
def lieCentralizerSubalgebra (T : C) : LieSubalgebra (O.obj (op T)) (Lie O G T (O.obj (op T))) :=
  { lieCentralizer A E T with lie_mem' := bracket_mem_lieCentralizer }

/-- **II 5.3.1 (i)**, first half: if the family `E` is stable under restriction, the Lie algebra of
the centralizer `Centr_G(E)` is `Centr_{Lie(G/S)}(E)`: `X ∈ Lie(G/S)(T)` lies in
`Lie(Centr_G(E)/S)(T)` (its value over `I_T` is in `Centr_G(E)`) if and only if
`X ∈ lieCentralizer A E T`. -/
theorem val_mem_centralizer_iff_mem_lieCentralizer
    (hE : ∀ {T T' : C} (f : T' ⟶ T), ∀ e ∈ E T, F.map f.op e ∈ E T') {T : C}
    (X : Lie O G T (O.obj (op T))) :
    X.val ∈ (A.centralizer (fun U ↦ (E U.unop : Set (F.obj (op U.unop))))).obj (op (dual O T)) ↔
      X ∈ lieCentralizer A E T := by
  rw [A.mem_centralizer_iff_derive _ (fun f e he ↦ hE f.unop e he)]
  exact ⟨fun h T' f e he ↦ h T' f e he, fun h T' f e he ↦ h f e he⟩

variable (A) (hE : ∀ {T T' : C} (f : T' ⟶ T), ∀ e ∈ E T, F.map f.op e ∈ E T')

include hE in
/-- The centralizer of `E` is saturated in the sense of `isDualSplit_lieModule_subgroupFunctor`. -/
lemma mem_lieCentralizer_of_smul {T : C} (z : Lie O G T (O.obj (op T)))
    (h : t O T • Lie.dualRestrict (ρ O T (O.obj (op T))) z ∈ lieCentralizer A E (dual O T)) :
    z ∈ lieCentralizer A E T := by
  intro T' f e he
  refine IsDualSplit.eq_zero (O := O) (F := F) ?_
  have h' := h (dualMap O f) (mres O F (ρ O T' (O.obj (op T'))) e) (hE _ e he)
  rw [dualRestrict_dualMap_smul, map_smul, LinearMap.smul_apply, ← LinearAction.mres_derive] at h'
  exact h'

include hE in
/-- **II 5.3.1 (i)**, second half: if `E` is stable under restriction, the centralizer `Centr_G(E)`
is a good group functor. (Here `G` is very good; SGA assumes `G` good.) -/
theorem isGoodGroup_centralizer :
    IsGoodGroup O (A.centralizer (fun U ↦ (E U.unop : Set (F.obj (op U.unop))))).toPresheaf :=
  (isGoodGroup_iff O).mpr ⟨inferInstance, isDualSplit_lieModule_subgroupFunctor _ fun z h ↦
    (val_mem_centralizer_iff_mem_lieCentralizer hE z).mpr (mem_lieCentralizer_of_smul A hE z
      ((val_mem_centralizer_iff_mem_lieCentralizer hE _).mp h))⟩

include hE in
/-- **II 5.3.1 (i)**: if `G` is very good, so is `Centr_G(E)`. -/
theorem veryGoodGroup_centralizer :
    VeryGoodGroup O (A.centralizer (fun U ↦ (E U.unop : Set (F.obj (op U.unop))))).toPresheaf :=
  have := (isGoodGroup_centralizer A hE).isGoodModule.isDualSplit
  VeryGoodGroup.of_injective (SubgroupFunctor.incl _) fun _ _ _ h ↦ Subtype.ext h

end SGA.SGA3.ExposeII
