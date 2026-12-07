/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA2.ExposeXI.FormalPicard
import SGA.Foundations.Picard.FirstOrderThickening
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.ThickeningAffineFiniteOrder
import StacksFrontier.AlgebraicGeometry.PuncturedSpectrumPicard.FormalPicardAlgebraization

/-!
# SGA 2, Exposé XI, 1.1: `Pic(X̂)` and `Pic(Y_n)`

Notation as in `SGA.SGA2.ExposeXI.FormalPicard`: `Y_n = V(ℐ^{n+1})`, `P_n = ℐ^{n+1}/ℐ^{n+2}`, and an
invertible module on `X̂` is a coherent adic system with invertible terms. SGA 2 XI.1.1 says that
`Pic(X̂) → Pic(Y_n)` is injective for `n ≥ p` if `H¹(Y, P_m) = 0` for `m ≥ p`, and bijective if
moreover `H²(Y, P_m) = 0` for `m ≥ p`.

* Injectivity (`nonempty_iso_of_iso`): an isomorphism `E_m ≅ F_m` lifts to `E_{m+1} ≅ F_{m+1}`
  (`SGA.FirstOrderThickening.exists_mapIso_eq`: `H¹(Y, P_m) = 0` lets both the existence of an
  isomorphism and its choice be lifted), so an isomorphism `E_n ≅ F_n` extends to the systems.
* Surjectivity (`exists_isInvertibleAdic`): `H²(Y, P_m) = 0` lets every class on `Y_m` lift to
  `Y_{m+1}` ([Stacks, Tag 0C6R]); the lifts form an adic system
  (`Stacks.Coherent.IdealPowerStageModules`).
* `formalPicardStatement`: XI.1.1.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite

namespace SGA.SGA2.ExposeXI

open Stacks.Coherent (CoherentAdicSystems idealPowerStageSucc idealPowerStageSucc_subschemeι)
open Stacks.Thickenings (IsFirstOrderThickening idealAddSheafOnSub)
open Stacks.Picard (schemePullbackClass ofScheme)

attribute [local implicit_reducible] TopCat.Sheaf

/-- `Ext` of abelian sheaves on a topological space is computed in the universe of the
sections. -/
local instance hasExtAbelianSheafComparison (T : TopCat.{u}) :
    HasExt.{u} (TopCat.Sheaf AddCommGrpCat.{u} T) :=
  hasExt_of_enoughInjectives _

/-- A module isomorphic to an invertible module is invertible. -/
theorem isInvertibleModule_of_iso {Z : Scheme.{u}} {M N : Z.Modules} (e : M ≅ N)
    [Stacks.Ample.IsInvertibleModule Z M] : Stacks.Ample.IsInvertibleModule Z N := by
  have hM : Stacks.SheafOfModules.IsInvertible Z.presheaf Z.ringCatSheaf.2 M :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ M).2 ‹_›
  exact (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ N).1
    (Stacks.SheafOfModules.Invertible.isInvertible_of_iso Z.presheaf Z.ringCatSheaf.2 e)

/-! ### One step -/

section Step

/-- Isomorphisms between inverse images of invertible modules lift along `c : Z ⟶ Z'`: every
isomorphism `c^*P ≅ c^*Q`, with `P` and `Q` invertible on `Z'`, is the inverse image of an
isomorphism `P ≅ Q`. -/
def LiftsIso {Z Z' : Scheme.{u}} (c : Z ⟶ Z') : Prop :=
  ∀ (P Q : Z'.Modules) [Stacks.Ample.IsInvertibleModule Z' P]
    [Stacks.Ample.IsInvertibleModule Z' Q]
    (a : (Scheme.Modules.pullback c).obj P ≅ (Scheme.Modules.pullback c).obj Q),
    ∃ b : P ≅ Q, (Scheme.Modules.pullback c).mapIso b = a

/-- Inverse image along an isomorphism of schemes is fully faithful on modules. -/
noncomputable def fullyFaithfulPullbackOfIsIso {Z W : Scheme.{u}} (f : Z ⟶ W) [IsIso f] :
    (Scheme.Modules.pullback f).FullyFaithful :=
  have : (Scheme.Modules.pullback f).IsEquivalence :=
    (CategoryTheory.Equivalence.mk (Scheme.Modules.pullback f) (Scheme.Modules.pullback (inv f))
      ((Scheme.Modules.pullbackComp (inv f) f ≪≫
        Scheme.Modules.pullbackCongr (IsIso.inv_hom_id f) ≪≫ Scheme.Modules.pullbackId W).symm)
      (Scheme.Modules.pullbackComp f (inv f) ≪≫
        Scheme.Modules.pullbackCongr (IsIso.hom_inv_id f) ≪≫
          Scheme.Modules.pullbackId Z)).isEquivalence_functor
  Functor.FullyFaithful.ofFullyFaithful _

/-- `LiftsIso` is invariant under isomorphisms of arrows. -/
theorem LiftsIso.of_iso {Z Z' W W' : Scheme.{u}} {c : Z ⟶ Z'} {d : W ⟶ W'} (φ : Z ⟶ W)
    (φ' : Z' ⟶ W') [IsIso φ] [IsIso φ'] (h : c ≫ φ' = φ ≫ d) (hc : LiftsIso c) : LiftsIso d := by
  intro P Q _ _ a
  let κ : Scheme.Modules.pullback φ' ⋙ Scheme.Modules.pullback c ≅
      Scheme.Modules.pullback d ⋙ Scheme.Modules.pullback φ :=
    Scheme.Modules.pullbackComp c φ' ≪≫ Scheme.Modules.pullbackCongr h ≪≫
      (Scheme.Modules.pullbackComp φ d).symm
  obtain ⟨b', hb'⟩ := hc ((Scheme.Modules.pullback φ').obj P) ((Scheme.Modules.pullback φ').obj Q)
    (κ.app P ≪≫ (Scheme.Modules.pullback φ).mapIso a ≪≫ (κ.app Q).symm)
  let b := (fullyFaithfulPullbackOfIsIso φ').preimageIso b'
  have hb : (Scheme.Modules.pullback φ').map b.hom = b'.hom :=
    (fullyFaithfulPullbackOfIsIso φ').map_preimage b'.hom
  refine ⟨b, Iso.ext ((fullyFaithfulPullbackOfIsIso φ).map_injective ?_)⟩
  have h1 : (Scheme.Modules.pullback c).map ((Scheme.Modules.pullback φ').map b.hom) ≫
      κ.hom.app Q = κ.hom.app P ≫
        (Scheme.Modules.pullback φ).map ((Scheme.Modules.pullback d).map b.hom) :=
    κ.hom.naturality b.hom
  have h2 : (Scheme.Modules.pullback c).map b'.hom = κ.hom.app P ≫
      (Scheme.Modules.pullback φ).map a.hom ≫ κ.inv.app Q := by
    have := congrArg Iso.hom hb'
    simpa using this
  rw [hb, h2] at h1
  rw [← cancel_epi (κ.hom.app P)]
  refine Eq.trans h1.symm ?_
  simp

/-- Let `c : Z ⟶ Z'`, `j' : Z' ⟶ X` and `j = c ≫ j'`, let `p : M' ⟶ M` and `q : N' ⟶ N` be maps of
`𝒪_X`-modules whose inverse images on `Z` are isomorphisms, with `M'`, `N'` coming from `Z'` and `N`
from `Z`. If isomorphisms `c^*j'^*M' ≅ c^*j'^*N'` lift to `Z'`, every `M ≅ N` lifts to an
isomorphism `M' ≅ N'` compatible with `p` and `q`. -/
theorem exists_iso_lift {X Z Z' : Scheme.{u}} (j : Z ⟶ X) (j' : Z' ⟶ X) (c : Z ⟶ Z')
    (hc : c ≫ j' = j) {M M' N N' : X.Modules} (p : M' ⟶ M) (q : N' ⟶ N)
    [IsIso ((Scheme.Modules.pullbackPushforwardAdjunction j).unit.app N)]
    [IsIso ((Scheme.Modules.pullbackPushforwardAdjunction j').unit.app M')]
    [IsIso ((Scheme.Modules.pullbackPushforwardAdjunction j').unit.app N')]
    [IsIso ((Scheme.Modules.pullback j).map p)] [IsIso ((Scheme.Modules.pullback j).map q)]
    (hlift : ∀ a : (Scheme.Modules.pullback c).obj ((Scheme.Modules.pullback j').obj M') ≅
      (Scheme.Modules.pullback c).obj ((Scheme.Modules.pullback j').obj N'),
      ∃ b : (Scheme.Modules.pullback j').obj M' ≅ (Scheme.Modules.pullback j').obj N',
        (Scheme.Modules.pullback c).mapIso b = a) (α : M ≅ N) :
    ∃ β : M' ≅ N', β.hom ≫ q = p ≫ α.hom := by
  let L := Scheme.Modules.pullback j
  let L' := Scheme.Modules.pullback j'
  let C := Scheme.Modules.pullback c
  let adj := Scheme.Modules.pullbackPushforwardAdjunction j
  let adj' := Scheme.Modules.pullbackPushforwardAdjunction j'
  let κ : L' ⋙ C ≅ L := Scheme.Modules.pullbackComp c j' ≪≫ Scheme.Modules.pullbackCongr hc
  have hp : IsIso (L.map p) := ‹_›
  have hq : IsIso (L.map q) := ‹_›
  have hM' : IsIso (adj'.unit.app M') := ‹_›
  have hN' : IsIso (adj'.unit.app N') := ‹_›
  have hN : IsIso (adj.unit.app N) := ‹_›
  obtain ⟨b, hb⟩ := hlift (κ.app M' ≪≫ asIso (L.map p) ≪≫ L.mapIso α ≪≫
    (asIso (L.map q)).symm ≪≫ (κ.app N').symm)
  let β : M' ≅ N' := asIso (adj'.unit.app M') ≪≫
    (Scheme.Modules.pushforward j').mapIso b ≪≫ (asIso (adj'.unit.app N')).symm
  have hβ : β.hom ≫ adj'.unit.app N' =
      adj'.unit.app M' ≫ (Scheme.Modules.pushforward j').map b.hom := by
    simp [β]
  -- `j'^* β = b`
  have h1 : L'.map β.hom = b.hom := by
    apply (adj'.homEquiv _ _).injective
    rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, ← hβ]
    exact (adj'.unit.naturality β.hom).symm
  -- `j^* β` is `j^* p ≫ j^* α ≫ (j^* q)⁻¹`
  have h2 : L.map β.hom ≫ L.map q = L.map p ≫ L.map α.hom := by
    have h3 : C.map (L'.map β.hom) ≫ κ.hom.app N' = κ.hom.app M' ≫ L.map β.hom :=
      κ.hom.naturality β.hom
    have h4 : C.map b.hom = κ.hom.app M' ≫ L.map p ≫ L.map α.hom ≫ inv (L.map q) ≫
        κ.inv.app N' := by
      have := congrArg Iso.hom hb
      simpa using this
    rw [h1, h4] at h3
    have h5 : κ.hom.app M' ≫ L.map β.hom =
        κ.hom.app M' ≫ L.map p ≫ L.map α.hom ≫ inv (L.map q) := by
      rw [← h3]
      simp
    rw [(cancel_epi (κ.hom.app M')).1 h5]
    simp
  refine ⟨β, ?_⟩
  have h6 : L.map (β.hom ≫ q) = L.map (p ≫ α.hom) := by
    rw [Functor.map_comp, Functor.map_comp, h2]
  rw [← cancel_mono (adj.unit.app N)]
  have h7 := fun f : M' ⟶ N ↦ adj.unit.naturality f
  simp only [Functor.id_map, Functor.comp_map] at h7
  rw [h7, h7]
  exact congrArg (fun z ↦ adj.unit.app M' ≫ (Scheme.Modules.pushforward j).map z) h6

end Step

variable {X : Scheme.{u}} [IsLocallyNoetherian X] {Y : X.IdealSheafData}

omit [IsLocallyNoetherian X] in
/-- `Y_m ⟶ Y_{m+1}` is a first-order thickening. -/
theorem isFirstOrderThickening_idealPowerStageSucc (m : ℕ) :
    IsFirstOrderThickening (idealPowerStageSucc Y m) :=
  Stacks.Thickenings.isFirstOrderThickening_inclusion_pow Y m _

/-- The unit `M ⟶ j_* j^* M` is an isomorphism if `M` is a direct image along the closed immersion
`j`. -/
theorem isIso_unit_app_of_iso_pushforward {Z W : Scheme.{u}} (j : Z ⟶ W) [IsClosedImmersion j]
    {M : W.Modules} {N : Z.Modules} (e : M ≅ (Scheme.Modules.pushforward j).obj N) :
    IsIso ((Scheme.Modules.pullbackPushforwardAdjunction j).unit.app M) := by
  have := (Stacks.ClosedImmersion.fullyFaithfulPushforward j).full
  have := (Stacks.ClosedImmersion.fullyFaithfulPushforward j).faithful
  exact Adjunction.isIso_unit_app_of_iso _ e

omit [IsLocallyNoetherian X] in
private lemma isIso_map_comp_hom {Z : Scheme.{u}} (F : X.Modules ⥤ Z.Modules) {A B C : X.Modules}
    (f : A ⟶ B) (e : B ≅ C) (h : IsIso (F.map f)) : IsIso (F.map (f ≫ e.hom)) := by
  rw [Functor.map_comp]
  infer_instance

omit [IsLocallyNoetherian X] in
/-- The inverse image on `Y_m` of the transition `E_{m+1} ⟶ E_m` of a coherent adic system is an
isomorphism. -/
theorem isIso_pullback_map_transition (E : CoherentAdicSystems Y) (m : ℕ) :
    IsIso ((Scheme.Modules.pullback (Y ^ (m + 1)).subschemeι).map
      (E.obj.map (homOfLE (Nat.le_succ m)).op)) := by
  have h := Stacks.Algebraization.isIso_pullback_map_cokernel_π_of_ker Y (m + 1)
    (E.obj.obj (op (m + 1))) (Y ^ (m + 1)).subschemeι (Scheme.IdealSheafData.ker_subschemeι _)
  obtain ⟨e, he⟩ := E.property.2.2 m
  rw [← he]
  exact isIso_map_comp_hom _ _ e h

/-- The inverse image on `Y_m` of the `m`-th term of an invertible module on `X̂` is invertible. -/
theorem IsInvertibleAdic.isInvertibleModule_pullback {E : CoherentAdicSystems Y}
    (hE : IsInvertibleAdic Y E) (m : ℕ) :
    Stacks.Ample.IsInvertibleModule (Y ^ (m + 1)).subscheme
      ((Scheme.Modules.pullback (Y ^ (m + 1)).subschemeι).obj (E.obj.obj (op m))) := by
  obtain ⟨M, hM, ⟨e⟩⟩ := hE m
  let ι := (Y ^ (m + 1)).subschemeι
  exact isInvertibleModule_of_iso ((Scheme.Modules.pullback ι).mapIso e.symm ≪≫
    closedImmersionCounitIso ι M).symm

omit [IsLocallyNoetherian X] in
/-- If `H¹(Y, P_m) = 0`, isomorphisms of invertible modules lift from `Y_m` to `Y_{m+1}`. -/
theorem liftsIso_of_layerCohomologyVanishes (m : ℕ) (hm : LayerCohomologyVanishes Y m 1) :
    LiftsIso (idealPowerStageSucc Y m) := by
  have h0 : ∀ x : CategoryTheory.Sheaf.H.{u} (idealAddSheafOnSub (idealPowerStageSucc Y m)) 1,
      x = 0 := fun x ↦ @Subsingleton.elim _ hm x 0
  exact fun P Q _ _ a ↦ SGA.FirstOrderThickening.exists_mapIso_eq (idealPowerStageSucc Y m)
    (isFirstOrderThickening_idealPowerStageSucc m) h0 P Q a

/-- XI.1.1 (i), one step: if isomorphisms of invertible modules lift from `Y_m` to `Y_{m+1}` (for
instance if `H¹(Y, P_m) = 0`), an isomorphism `E_m ≅ F_m` between the `m`-th terms of two invertible
modules on `X̂` lifts to an isomorphism `E_{m+1} ≅ F_{m+1}`. -/
theorem exists_iso_succ (m : ℕ) (hm : LiftsIso (idealPowerStageSucc Y m))
    {E F : CoherentAdicSystems Y} (hE : IsInvertibleAdic Y E) (hF : IsInvertibleAdic Y F)
    (α : E.obj.obj (op m) ≅ F.obj.obj (op m)) :
    ∃ β : E.obj.obj (op (m + 1)) ≅ F.obj.obj (op (m + 1)),
      β.hom ≫ F.obj.map (homOfLE (Nat.le_succ m)).op =
        E.obj.map (homOfLE (Nat.le_succ m)).op ≫ α.hom := by
  have hunit : ∀ {G : CoherentAdicSystems Y} (_ : IsInvertibleAdic Y G) (k : ℕ),
      IsIso ((Scheme.Modules.pullbackPushforwardAdjunction
        (Y ^ (k + 1)).subschemeι).unit.app (G.obj.obj (op k))) := fun hG k ↦ by
    obtain ⟨M, -, ⟨e⟩⟩ := hG k
    exact isIso_unit_app_of_iso_pushforward _ e.symm
  have := hunit hF m
  have := hunit hE (m + 1)
  have := hunit hF (m + 1)
  have := isIso_pullback_map_transition E m
  have := isIso_pullback_map_transition F m
  have := hE.isInvertibleModule_pullback (m + 1)
  have := hF.isInvertibleModule_pullback (m + 1)
  exact exists_iso_lift (Y ^ (m + 1)).subschemeι (Y ^ (m + 1 + 1)).subschemeι
    (idealPowerStageSucc Y m) (idealPowerStageSucc_subschemeι Y m) _ _
    (fun a ↦ hm _ _ a) α

/-! ### The whole system -/

private lemma epi_cokernel_π_comp_hom {C : Type*} [Category C] [HasZeroMorphisms C] {A B D : C}
    (f : A ⟶ B) [HasCokernel f] (e : cokernel f ≅ D) : Epi (cokernel.π f ≫ e.hom) :=
  inferInstance

omit [IsLocallyNoetherian X] in
/-- The transition maps of a coherent adic system are epimorphisms. -/
theorem epi_transition (E : CoherentAdicSystems Y) {j m : ℕ} (h : j ≤ m) :
    Epi (E.obj.map (homOfLE h).op) := by
  induction m, h using Nat.le_induction with
  | base =>
    have : homOfLE (le_refl j) = 𝟙 j := rfl
    rw [this, op_id, E.obj.map_id]
    infer_instance
  | succ m h ih =>
    have h1 : Epi (E.obj.map (homOfLE (Nat.le_succ m)).op) := by
      obtain ⟨e, he⟩ := E.property.2.2 m
      rw [← he]
      exact epi_cokernel_π_comp_hom (C := X.Modules) _ e
    have h2 : E.obj.map (homOfLE (Nat.le_succ_of_le h)).op =
        E.obj.map (homOfLE (Nat.le_succ m)).op ≫ E.obj.map (homOfLE h).op := by
      rw [← E.obj.map_comp, ← op_comp]
      rfl
    rw [h2]
    infer_instance

omit [IsLocallyNoetherian X] in
/-- A morphism `E_m ⟶ F_m` between the `m`-th terms of two coherent adic systems descends to the
lower terms. -/
theorem exists_descend (E F : CoherentAdicSystems Y) {j m : ℕ} (h : j ≤ m)
    (f : E.obj.obj (op m) ⟶ F.obj.obj (op m)) : ∃ g : E.obj.obj (op j) ⟶ F.obj.obj (op j),
      E.obj.map (homOfLE h).op ≫ g = f ≫ F.obj.map (homOfLE h).op :=
  Stacks.Coherent.exists_coherentAdicSystemDesc Y E j m h (F.property.2.1 j) _

omit [IsLocallyNoetherian X] in
/-- Two coherent adic systems `E`, `F` are isomorphic if there are compatible isomorphisms
`E_{n+k} ≅ F_{n+k}` for all `k ≥ 0`. -/
theorem nonempty_iso_of_shift {E F : CoherentAdicSystems Y} (n : ℕ)
    (β : ∀ k : ℕ, E.obj.obj (op (n + k)) ≅ F.obj.obj (op (n + k)))
    (hβ : ∀ k, (β (k + 1)).hom ≫ F.obj.map (homOfLE (Nat.le_succ (n + k))).op =
      E.obj.map (homOfLE (Nat.le_succ (n + k))).op ≫ (β k).hom) : Nonempty (E ≅ F) := by
  have hβ' : ∀ k, (β (k + 1)).inv ≫ E.obj.map (homOfLE (Nat.le_succ (n + k))).op =
      F.obj.map (homOfLE (Nat.le_succ (n + k))).op ≫ (β k).inv := fun k ↦ by
    rw [Iso.inv_comp_eq, ← Category.assoc, hβ, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  choose g hg using fun j ↦ exists_descend E F (Nat.le_add_left j n) (β j).hom
  choose g' hg' using fun j ↦ exists_descend F E (Nat.le_add_left j n) (β j).inv
  -- the descended maps are compatible with the transitions
  have key : ∀ (G H : CoherentAdicSystems Y) (b : ∀ k : ℕ, G.obj.obj (op (n + k)) ⟶
      H.obj.obj (op (n + k))) (_ : ∀ k, b (k + 1) ≫ H.obj.map (homOfLE (Nat.le_succ (n + k))).op =
        G.obj.map (homOfLE (Nat.le_succ (n + k))).op ≫ b k)
      (f : ∀ j, G.obj.obj (op j) ⟶ H.obj.obj (op j)) (_ : ∀ j,
        G.obj.map (homOfLE (Nat.le_add_left j n)).op ≫ f j =
          b j ≫ H.obj.map (homOfLE (Nat.le_add_left j n)).op) (j : ℕ),
      G.obj.map (homOfLE (Nat.le_succ j)).op ≫ f j =
        f (j + 1) ≫ H.obj.map (homOfLE (Nat.le_succ j)).op := by
    intro G H b hb f hf j
    have := epi_transition G (Nat.le_add_left (j + 1) n)
    rw [← cancel_epi (G.obj.map (homOfLE (Nat.le_add_left (j + 1) n)).op)]
    have e1 : ∀ K : CoherentAdicSystems Y,
        K.obj.map (homOfLE (Nat.le_add_left (j + 1) n)).op ≫
          K.obj.map (homOfLE (Nat.le_succ j)).op =
        K.obj.map (homOfLE (Nat.le_succ (n + j))).op ≫
          K.obj.map (homOfLE (Nat.le_add_left j n)).op := fun K ↦ by
      rw [← K.obj.map_comp, ← K.obj.map_comp, ← op_comp, ← op_comp]
      rfl
    rw [← Category.assoc, e1 G, Category.assoc, hf j, ← Category.assoc, ← hb j, Category.assoc,
      ← e1 H, ← Category.assoc, ← hf (j + 1), Category.assoc]
  have hnat := key E F (fun k ↦ (β k).hom) hβ g hg
  have hnat' := key F E (fun k ↦ (β k).inv) hβ' g' hg'
  have hid : ∀ j, g j ≫ g' j = 𝟙 _ := fun j ↦ by
    have := epi_transition E (Nat.le_add_left j n)
    rw [← cancel_epi (E.obj.map (homOfLE (Nat.le_add_left j n)).op), ← Category.assoc, hg,
      Category.assoc, hg', Iso.hom_inv_id_assoc, Category.comp_id]
  have hid' : ∀ j, g' j ≫ g j = 𝟙 _ := fun j ↦ by
    have := epi_transition F (Nat.le_add_left j n)
    rw [← cancel_epi (F.obj.map (homOfLE (Nat.le_add_left j n)).op), ← Category.assoc, hg',
      Category.assoc, hg, Iso.inv_hom_id_assoc, Category.comp_id]
  let φ : E.obj ⟶ F.obj := NatTrans.ofOpSequence g hnat
  let ψ : F.obj ⟶ E.obj := NatTrans.ofOpSequence g' hnat'
  refine ⟨⟨ObjectProperty.homMk φ, ObjectProperty.homMk ψ, ?_, ?_⟩⟩
  · apply ObjectProperty.hom_ext
    ext j : 2
    exact hid j.unop
  · apply ObjectProperty.hom_ext
    ext j : 2
    exact hid' j.unop

/-- **SGA 2 XI.1.1 (i)**: if isomorphisms of invertible modules lift from `Y_m` to `Y_{m+1}` for
`m ≥ n` (for instance if `H¹(Y, P_m) = 0` for `m ≥ n`, `liftsIso_of_layerCohomologyVanishes`), two
invertible modules on `X̂` whose `n`-th terms are isomorphic are isomorphic. -/
theorem nonempty_iso_of_iso (n : ℕ) (hn : ∀ m ≥ n, LiftsIso (idealPowerStageSucc Y m))
    {E F : CoherentAdicSystems Y} (hE : IsInvertibleAdic Y E) (hF : IsInvertibleAdic Y F)
    (α : E.obj.obj (op n) ≅ F.obj.obj (op n)) : Nonempty (E ≅ F) := by
  choose s hs using fun (k : ℕ) (a : E.obj.obj (op (n + k)) ≅ F.obj.obj (op (n + k))) ↦
    exists_iso_succ (n + k) (hn _ (Nat.le_add_right n k)) hE hF a
  exact nonempty_iso_of_shift n
    (fun k ↦ Nat.rec (motive := fun k ↦ E.obj.obj (op (n + k)) ≅ F.obj.obj (op (n + k))) α s k)
    fun k ↦ hs k _

/-! ### Invertible modules on `X̂` from classes on the `Y_n` -/

section Tower

open Stacks.PuncturedSpectrumPicard (classModule)

/-- The inclusion `Y_j ⟶ Y_m` for `j ≤ m`. -/
noncomputable def thickeningInclusion (Y : X.IdealSheafData) {j m : ℕ} (h : j ≤ m) :
    (Y ^ (j + 1)).subscheme ⟶ (Y ^ (m + 1)).subscheme :=
  Scheme.IdealSheafData.inclusion
    (Stacks.Thickenings.idealSheaf_pow_le_pow_right (I := Y) (Nat.succ_le_succ h))

omit [IsLocallyNoetherian X] in
@[reassoc (attr := simp)]
lemma thickeningInclusion_subschemeι {j m : ℕ} (h : j ≤ m) :
    thickeningInclusion Y h ≫ (Y ^ (m + 1)).subschemeι = (Y ^ (j + 1)).subschemeι :=
  Scheme.IdealSheafData.inclusion_subschemeι _

omit [IsLocallyNoetherian X] in
lemma thickeningInclusion_comp {j k m : ℕ} (h : j ≤ k) (h' : k ≤ m) :
    thickeningInclusion Y h ≫ thickeningInclusion Y h' = thickeningInclusion Y (h.trans h') := by
  rw [← cancel_mono (Y ^ (m + 1)).subschemeι]
  simp

omit [IsLocallyNoetherian X] in
lemma idealPowerStageSucc_eq (m : ℕ) :
    idealPowerStageSucc Y m = thickeningInclusion Y (Nat.le_succ m) := rfl

/-- The tower of invertible modules on the `Y_n` representing a compatible family of Picard
classes. -/
noncomputable def stageModulesOfClasses (d : (n : ℕ) → ofScheme (Y ^ (n + 1)).subscheme)
    (hd : ∀ n, schemePullbackClass (idealPowerStageSucc Y n) (d (n + 1)) = d n) :
    Stacks.Coherent.IdealPowerStageModules Y where
  obj n := classModule (d n)
  isCoherent n :=
    have : IsLocallyNoetherian (Y ^ (n + 1)).subscheme :=
      isLocallyNoetherian_of_isClosedImmersion (Y ^ (n + 1)).subschemeι
    Stacks.PuncturedSpectrumPicard.isCoherent_classModule (d n)
  transitionIso n :=
    open Stacks.PuncturedSpectrumPicard in
    (nonempty_iso_classModule_of_schemePullbackClass_eq _ (hd n)).some

/-- The module representing a Picard class is invertible. -/
theorem isInvertibleModule_classModule {Z : Scheme.{u}} (c : ofScheme Z) :
    Stacks.Ample.IsInvertibleModule Z (classModule c) :=
  (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).1
    (Stacks.Picard.picardRepresentative Z.toRingedSpace c).property

/-- A compatible family of classes `d_n ∈ Pic(Y_n)` comes from an invertible module on `X̂`. -/
theorem exists_isInvertibleAdic_of_classes (d : (n : ℕ) → ofScheme (Y ^ (n + 1)).subscheme)
    (hd : ∀ n, schemePullbackClass (idealPowerStageSucc Y n) (d (n + 1)) = d n) :
    ∃ E : CoherentAdicSystems Y, IsInvertibleAdic Y E ∧
      ∀ n, Nonempty ((Scheme.Modules.pushforward (Y ^ (n + 1)).subschemeι).obj (classModule (d n)) ≅
        E.obj.obj (op n)) :=
  ⟨(stageModulesOfClasses d hd).adicSystem,
    fun n ↦ ⟨classModule (d n), isInvertibleModule_classModule (d n), ⟨Iso.refl _⟩⟩,
    fun _ ↦ ⟨Iso.refl _⟩⟩

omit [IsLocallyNoetherian X] in
/-- If `H²(Y, P_m) = 0` for `m ≥ n`, a class on `Y_n` extends to a compatible family of classes on
all the `Y_j`. -/
theorem exists_classes (n : ℕ) (hn : ∀ m ≥ n, LayerCohomologyVanishes Y m 2)
    (c : ofScheme (Y ^ (n + 1)).subscheme) :
    ∃ d : (j : ℕ) → ofScheme (Y ^ (j + 1)).subscheme,
      (∀ j, schemePullbackClass (idealPowerStageSucc Y j) (d (j + 1)) = d j) ∧ d n = c := by
  have hsurj : ∀ k : ℕ, Function.Surjective
      (schemePullbackClass (idealPowerStageSucc Y (n + k))) := fun k ↦
    Stacks.PuncturedSpectrumPicard.surjective_schemePullbackClass_of_forall_eq_zero _
      (isFirstOrderThickening_idealPowerStageSucc (n + k))
      fun x ↦ @Subsingleton.elim _ (hn _ (Nat.le_add_right n k)) x 0
  choose s hs using hsurj
  -- the lifts `b_k ∈ Pic(Y_{n+k})` of `c`
  let b : (k : ℕ) → ofScheme (Y ^ (n + k + 1)).subscheme :=
    fun k ↦ Nat.rec (motive := fun k ↦ ofScheme (Y ^ (n + k + 1)).subscheme) c s k
  have hb : ∀ k, schemePullbackClass (idealPowerStageSucc Y (n + k)) (b (k + 1)) = b k :=
    fun k ↦ hs k _
  have hb' : ∀ k, schemePullbackClass (thickeningInclusion Y (Nat.le_add_right n k)) (b k) = c := by
    intro k
    induction k with
    | zero =>
      have : thickeningInclusion Y (Nat.le_add_right n 0) = 𝟙 _ := by
        rw [← cancel_mono (Y ^ (n + 1)).subschemeι]
        exact (thickeningInclusion_subschemeι (Y := Y) (Nat.le_add_right n 0)).trans
          (Category.id_comp _).symm
      rw [this]
      exact Stacks.Picard.schemePullbackClass_id _ _
    | succ k ih =>
      rw [← ih, ← hb k, Stacks.Picard.schemePullbackClass_comp, idealPowerStageSucc_eq,
        thickeningInclusion_comp]
  refine ⟨fun j ↦ schemePullbackClass (thickeningInclusion Y (Nat.le_add_left j n)) (b j),
    fun j ↦ ?_, ?_⟩
  · dsimp only
    rw [← hb j, Stacks.Picard.schemePullbackClass_comp, Stacks.Picard.schemePullbackClass_comp,
      idealPowerStageSucc_eq, idealPowerStageSucc_eq, thickeningInclusion_comp,
      thickeningInclusion_comp]
  · exact hb' n

/-- **SGA 2 XI.1.1 (ii)**, surjectivity: if `H²(Y, P_m) = 0` for `m ≥ n`, every invertible module on
`Y_n` is the `n`-th term of an invertible module on `X̂`. -/
theorem exists_isInvertibleAdic (n : ℕ) (hn : ∀ m ≥ n, LayerCohomologyVanishes Y m 2)
    (M : (Y ^ (n + 1)).subscheme.Modules)
    [hM : Stacks.Ample.IsInvertibleModule (Y ^ (n + 1)).subscheme M] :
    ∃ E : CoherentAdicSystems Y, IsInvertibleAdic Y E ∧
      Nonempty ((Scheme.Modules.pushforward (Y ^ (n + 1)).subschemeι).obj M ≅
        E.obj.obj (op n)) := by
  have hM' : Stacks.SheafOfModules.IsInvertible (Y ^ (n + 1)).subscheme.presheaf
      (Y ^ (n + 1)).subscheme.ringCatIsSheaf M :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ M).2 hM
  let c : ofScheme (Y ^ (n + 1)).subscheme := (Y ^ (n + 1)).subscheme.picardClass M hM'
  obtain ⟨d, hd, hdn⟩ := exists_classes n hn c
  obtain ⟨E, hE, hE'⟩ := exists_isInvertibleAdic_of_classes d hd
  refine ⟨E, hE, ?_⟩
  obtain ⟨e⟩ := hE' n
  obtain ⟨e'⟩ : Nonempty (M ≅ classModule (d n)) := by
    rw [hdn]
    exact (Stacks.SheafOfModules.picardClass_eq_iff _ _ _ _ _ _).mp
      (Stacks.Picard.classOf_picardRepresentative _ c).symm
  exact ⟨(Scheme.Modules.pushforward (Y ^ (n + 1)).subschemeι).mapIso e' ≪≫ e⟩

end Tower

/-- **SGA 2 XI.1.1**: let `p ∈ ℕ`. (i) If `H¹(Y, P_n) = 0` for `n ≥ p`, `Pic(X̂) → Pic(Y_n)` is
injective for `n ≥ p`. (ii) If `H¹(Y, P_n) = H²(Y, P_n) = 0` for `n ≥ p`, it is bijective for
`n ≥ p`. As stated in SGA, on modules: an invertible `𝒪_X̂`-module is a coherent adic system with
invertible terms (`IsInvertibleAdic`). -/
theorem formalPicardStatement : FormalPicardStatement.{u} := by
  intro X _ Y p
  refine ⟨fun h n hn E F hE hF ⟨α⟩ ↦ ?_, fun h n hn M hM ↦ ?_⟩
  · exact nonempty_iso_of_iso n
      (fun m hm ↦ liftsIso_of_layerCohomologyVanishes m (h m (hn.trans hm))) hE hF α
  · exact exists_isInvertibleAdic n (fun m hm ↦ (h m (hn.trans hm)).2) M

end SGA.SGA2.ExposeXI
