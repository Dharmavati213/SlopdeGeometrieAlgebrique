/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Etale.Restriction

/-!
# SGA 2, XIV.1: étale depth of a sheaf of sets

Let `U` be an open of a scheme `X` with complement `Y`, and `F` an étale sheaf of sets on `X`. SGA
says that `F` has étale `Y`-depth `≥ n`, for `n ≤ 2`, if for every `W` étale over `X` the map
`F(W) → F(W ×_X U)` is injective (`n ≥ 1`) and bijective (`n ≥ 2`).

* `HasEtaleDepth U F n` (XIV.1.2): this condition. `W ×_X U` is given by any open immersion
  `W' ⟶ W` onto the inverse image of `U` (`IsOpenPart`).
* `hasEtaleDepth_one_iff`, `hasEtaleDepth_two_iff` (XIV.1.1 1°, (i) ⇔ (ii)): `F → i_* i^* F` is
  injective, or an isomorphism, for `i : U ⟶ X`.
* `HasEtaleDepth.of_le` (XIV.1.3): the depth along `Y` is at most the depth along a closed subset
  of `Y`.

Not formalized here: condition (iii) of XIV.1.1 1° (strict localizations), the cases of sheaves of
groups and of complexes, and everything after XIV.1.3.
-/

noncomputable section

universe u

open CategoryTheory Opposite AlgebraicGeometry AlgebraicGeometry.Scheme

namespace SGA.SGA2.ExposeXIV

-- As in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

variable {X : Scheme.{u}}

/-- A morphism `i : W' ⟶ W` of étale `X`-schemes identifies `W'` with the open part of `W` over `U`:
it is an open immersion onto the inverse image of `U`. -/
structure IsOpenPart (U : X.Opens) {W W' : X.Etale} (i : W' ⟶ W) : Prop where
  /-- The morphism is an open immersion. -/
  isOpenImmersion : IsOpenImmersion i.left
  /-- Its image is the inverse image of `U`. -/
  range_eq : Set.range i.left = W.hom ⁻¹' (U : Set X)

/-- The part `W ×_X U` of an étale `X`-scheme `W` over `U`. -/
def openPart (U : X.Opens) (W : X.Etale) : X.Etale :=
  (Etale.map U.ι).obj ((Etale.pullback U.ι).obj W)

/-- The inclusion `W ×_X U ⟶ W`. -/
def openPartι (U : X.Opens) (W : X.Etale) : openPart U W ⟶ W :=
  (Etale.mapPullbackAdj U.ι).counit.app W

theorem isOpenPart_openPartι (U : X.Opens) (W : X.Etale) : IsOpenPart U (openPartι U W) where
  isOpenImmersion := by
    change IsOpenImmersion (Limits.pullback.fst W.hom U.ι)
    infer_instance
  range_eq := by
    change Set.range (Limits.pullback.fst W.hom U.ι) = _
    rw [IsOpenImmersion.range_pullbackFst, Scheme.Opens.opensRange_ι]
    rfl

/-- Two open parts of `W` over `U` are isomorphic over `W`. -/
theorem IsOpenPart.exists_iso {U : X.Opens} {W W₁ W₂ : X.Etale} {i₁ : W₁ ⟶ W} {i₂ : W₂ ⟶ W}
    (h₁ : IsOpenPart U i₁) (h₂ : IsOpenPart U i₂) : ∃ e : W₁ ≅ W₂, e.hom ≫ i₂ = i₁ := by
  have := h₁.isOpenImmersion
  have := h₂.isOpenImmersion
  let e : W₁.left ≅ W₂.left :=
    IsOpenImmersion.isoOfRangeEq i₁.left i₂.left (h₁.range_eq.trans h₂.range_eq.symm)
  have he : e.hom ≫ i₂.left = i₁.left := IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _
  refine ⟨MorphismProperty.Over.isoMk e ?_, MorphismProperty.Over.Hom.ext he⟩
  have hw₁ : i₁.left ≫ W.hom = W₁.hom := MorphismProperty.Over.w i₁
  have hw₂ : i₂.left ≫ W.hom = W₂.hom := MorphismProperty.Over.w i₂
  rw [← hw₁, ← hw₂, ← Category.assoc, he]

/-- Over a bigger open part, the open part over `U` is again the open part over `U`. -/
theorem IsOpenPart.comp {U V : X.Opens} (hUV : U ≤ V) {W W₁ W₂ : X.Etale} {i : W₁ ⟶ W}
    {k : W₂ ⟶ W₁} (hi : IsOpenPart V i) (hk : IsOpenPart U k) : IsOpenPart U (k ≫ i) where
  isOpenImmersion := by
    have := hi.isOpenImmersion
    have := hk.isOpenImmersion
    change IsOpenImmersion (k.left ≫ i.left)
    infer_instance
  range_eq := by
    have hw : i.left ≫ W.hom = W₁.hom := MorphismProperty.Over.w i
    change Set.range (k.left ≫ i.left) = _
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      have hz : k.left z ∈ W₁.hom ⁻¹' (U : Set X) := hk.range_eq ▸ ⟨z, rfl⟩
      rw [← hw] at hz
      exact hz
    · intro hx
      obtain ⟨y, rfl⟩ : x ∈ Set.range i.left := hi.range_eq ▸ hUV hx
      have hy : y ∈ Set.range k.left := by
        rw [hk.range_eq, ← hw]
        exact hx
      obtain ⟨z, rfl⟩ := hy
      exact ⟨z, rfl⟩

variable (U : X.Opens) (F : Sheaf X.smallEtaleTopology (Type u))

/-- **SGA 2 XIV.1.2**, sheaves of sets: `F` has étale `Y`-depth `≥ n`, where `Y` is the complement
of `U` and `n ≤ 2`: for every `W` étale over `X`, the map `F(W) → F(W ×_X U)` is injective if `n ≥ 1`
and bijective if `n ≥ 2`. (For `n > 2` this is the condition for `n = 2`.) -/
def HasEtaleDepth (n : ℕ) : Prop :=
  ∀ ⦃W W' : X.Etale⦄ (i : W' ⟶ W), IsOpenPart U i →
    (1 ≤ n → Function.Injective (F.obj.map i.op)) ∧ (2 ≤ n → Function.Bijective (F.obj.map i.op))

/-- The condition may be tested on the fibre products `W ×_X U` only. -/
theorem hasEtaleDepth_iff (n : ℕ) : HasEtaleDepth U F n ↔ ∀ W : X.Etale,
    (1 ≤ n → Function.Injective (F.obj.map (openPartι U W).op)) ∧
      (2 ≤ n → Function.Bijective (F.obj.map (openPartι U W).op)) := by
  refine ⟨fun h W => h _ (isOpenPart_openPartι U W), fun h W W' i hi => ?_⟩
  obtain ⟨e, he⟩ := hi.exists_iso (isOpenPart_openPartι U W)
  have hm : ⇑(ConcreteCategory.hom (F.obj.map i.op)) =
      F.obj.map e.hom.op ∘ F.obj.map (openPartι U W).op := by
    funext x
    rw [← he, op_comp, Functor.map_comp_apply]
    rfl
  have hb : Function.Bijective (F.obj.map e.hom.op) := (isIso_iff_bijective _).mp inferInstance
  rw [hm]
  exact ⟨fun hn => hb.1.comp ((h W).1 hn), fun hn => hb.comp ((h W).2 hn)⟩

theorem HasEtaleDepth.mono {n m : ℕ} (hmn : m ≤ n) (h : HasEtaleDepth U F n) :
    HasEtaleDepth U F m := fun _ _ i hi =>
  ⟨fun hm => (h i hi).1 (hm.trans hmn), fun hm => (h i hi).2 (hm.trans hmn)⟩

/-- The unit `F ⟶ i_* i^* F` is, up to an isomorphism, `F(W) → F(W ×_X U)`. -/
theorem unit_comp_app (W : X.Etale) :
    ((etaleAdjunction U.ι).unit.app F ≫ (etalePushforward U.ι).map
      ((etalePullbackIsoRestrict U.ι).hom.app F)).hom.app (op W) =
        F.obj.map (openPartι U W).op := by
  have h : (etaleAdjunction U.ι).unit.app F ≫ (etalePushforward U.ι).map
      ((etalePullbackIsoRestrict U.ι).hom.app F) = (etaleRestrictAdjunction U.ι).unit.app F :=
    Adjunction.unit_leftAdjointUniq_hom_app _ _ F
  rw [h]
  rfl

/-- **SGA 2 XIV.1.1 1°**, (i) ⇔ (ii), for `n = 1`: `F` has étale `Y`-depth `≥ 1` if and only if
`F → i_* i^* F` is injective, `i` the inclusion of the complement `U` of `Y`. -/
theorem hasEtaleDepth_one_iff :
    HasEtaleDepth U F 1 ↔ Mono ((etaleAdjunction U.ι).unit.app F) := by
  let c := (etalePushforward U.ι).map ((etalePullbackIsoRestrict U.ι).hom.app F)
  have h1 : Mono ((etaleAdjunction U.ι).unit.app F) ↔
      Mono ((etaleAdjunction U.ι).unit.app F ≫ c) :=
    ⟨fun h => mono_comp _ _, fun h => mono_of_mono _ c⟩
  rw [h1, hasEtaleDepth_iff, ← (sheafToPresheaf _ _).mono_map_iff_mono, NatTrans.mono_iff_mono_app]
  constructor
  · intro h W
    refine (mono_iff_injective _).mpr ?_
    change Function.Injective (((etaleAdjunction U.ι).unit.app F ≫ c).hom.app W)
    rw [unit_comp_app]
    exact (h W.unop).1 le_rfl
  · intro h W
    refine ⟨fun _ => ?_, fun h2 => absurd h2 (by norm_num)⟩
    have h3 : Function.Injective (((etaleAdjunction U.ι).unit.app F ≫ c).hom.app (op W)) :=
      (mono_iff_injective _).mp (h (op W))
    rwa [unit_comp_app] at h3

/-- **SGA 2 XIV.1.1 1°**, (i) ⇔ (ii), for `n = 2`: `F` has étale `Y`-depth `≥ 2` if and only if
`F → i_* i^* F` is an isomorphism, `i` the inclusion of the complement `U` of `Y`. -/
theorem hasEtaleDepth_two_iff :
    HasEtaleDepth U F 2 ↔ IsIso ((etaleAdjunction U.ι).unit.app F) := by
  let c := (etalePushforward U.ι).map ((etalePullbackIsoRestrict U.ι).hom.app F)
  have h1 : IsIso ((etaleAdjunction U.ι).unit.app F) ↔
      IsIso ((etaleAdjunction U.ι).unit.app F ≫ c) :=
    ⟨fun h => inferInstance, fun h => IsIso.of_isIso_comp_right _ c⟩
  rw [h1, hasEtaleDepth_iff, ← isIso_iff_of_reflects_iso _ (sheafToPresheaf _ _),
    NatTrans.isIso_iff_isIso_app]
  constructor
  · intro h W
    refine (isIso_iff_bijective _).mpr ?_
    change Function.Bijective (((etaleAdjunction U.ι).unit.app F ≫ c).hom.app W)
    rw [unit_comp_app]
    exact (h W.unop).2 le_rfl
  · intro h W
    have h2 : Function.Bijective (((etaleAdjunction U.ι).unit.app F ≫ c).hom.app (op W)) :=
      (isIso_iff_bijective _).mp (h (op W))
    rw [unit_comp_app] at h2
    exact ⟨fun _ => h2.1, fun _ => h2⟩

variable {U F}

/-- **SGA 2 XIV.1.3**, sheaves of sets: if `F` has étale `Y`-depth `≥ n`, it has étale `Z`-depth
`≥ n` for every closed subset `Z` of `Y`; here `V ⊇ U` are the complements of `Z ⊆ Y`. -/
theorem HasEtaleDepth.of_le {V : X.Opens} (hUV : U ≤ V) {n : ℕ} (h : HasEtaleDepth U F n) :
    HasEtaleDepth V F n := by
  intro W W₁ i hi
  let k := openPartι U W₁
  have hk : IsOpenPart U k := isOpenPart_openPartι U W₁
  have hm : ⇑(ConcreteCategory.hom (F.obj.map (k ≫ i).op)) =
      F.obj.map k.op ∘ F.obj.map i.op := by
    funext x
    rw [op_comp, Functor.map_comp_apply]
    rfl
  have h1 := h (k ≫ i) (hi.comp hUV hk)
  have h2 := h k hk
  rw [hm] at h1
  exact ⟨fun hn => (h1.1 hn).of_comp, fun hn =>
    (Function.Bijective.of_comp_iff' (h2.2 hn) _).mp (h1.2 hn)⟩

end SGA.SGA2.ExposeXIV
