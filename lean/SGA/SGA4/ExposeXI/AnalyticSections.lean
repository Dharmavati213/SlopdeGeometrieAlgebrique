/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Weil.AlgebraicGeometry.ComplexPoints.ComparisonMap
import SGA.Foundations.Topology.FreeAbelianSheaf

/-!
# Classical cohomology of étale schemes as `Ext` groups

Let `Y` be locally of finite type over `ℂ` and `U` étale over `Y`. The Weil library has the sheaf `ℤ[Φ U]` on `Y(ℂ)`,
the free abelian sheaf on the sheaf of continuous sections of `U(ℂ) → Y(ℂ)`.

* `SGA.SGA4.ExposeXI.extToAn_bijective`: the map `Extⁿ(ℤ[Φ U], G) → Hⁿ(U(ℂ), G|U)` is bijective.
* `SGA.SGA4.ExposeXI.extToAn_map`: it is compatible with maps `V → U` of étale schemes.
-/

open CategoryTheory CategoryTheory.Limits Topology TopologicalSpace Abelian Opposite
open AlgebraicGeometry AlgebraicGeometry.Scheme AlgebraicGeometry.Scheme.ComplexPoints
open TopCat.SheafCohomology TopCat.SheafH
open Stacks.Cohomology.AbelianColimit (sheafPullback)

namespace SGA.SGA4.ExposeXI

universe u in
theorem res_hom' {X : TopCat.{u}} {F G : AbSh X} (φ : F ⟶ G) {V' V : TopologicalSpace.Opens X} (h : V' ≤ V)
    (t : F.obj.obj (op V)) :
    φ.hom.app (op V') (F.obj.map (homOfLE h).op t) = G.obj.map (homOfLE h).op (φ.hom.app (op V) t) :=
  ConcreteCategory.congr_hom (φ.hom.naturality (homOfLE h).op) t

section

variable {Y : Scheme.{0}} (y : Y ⟶ Spec (.of ℂ)) [LocallyOfFiniteType y] (U : Y.Etale)

/-- The sheaf of sections of `U(ℂ) → Y(ℂ)`. -/
noncomputable abbrev secSheaf : CategoryTheory.Sheaf (Opens.grothendieckTopology (analyticSpace y)) (Type 1) :=
  (sectionsFunctor y).obj U

/-- Continuous sections of `U(ℂ) → Y(ℂ)` over an open set. -/
abbrev Secs (W : TopologicalSpace.Opens (analyticSpace y)) : Type 1 := (secSheaf y U).obj.obj (op W)

theorem isLocalHomeomorph_up : IsLocalHomeomorph fun e : analyticSpace (U.hom ≫ y) =>
    (⟨etaleMap y U e.down⟩ : analyticSpace y) :=
  (Homeomorph.ulift.symm.isLocalHomeomorph.comp (isLocalHomeomorph_etaleMap y U)).comp
    Homeomorph.ulift.isLocalHomeomorph

/-- Two sections with the same value at a point have the same germ. -/
theorem grm_br_eq {W W' : TopologicalSpace.Opens (analyticSpace y)} (s : Secs y U W) (s' : Secs y U W')
    (x : analyticSpace y) (hx : x ∈ W) (hx' : x ∈ W') (h : s.1 ⟨x, hx⟩ = s'.1 ⟨x, hx'⟩) :
    TopCat.Presheaf.germ (X := analyticSpace y) (freeAb.{1} (secSheaf y U)).obj W x hx (br s) =
      TopCat.Presheaf.germ (X := analyticSpace y) (freeAb.{1} (secSheaf y U)).obj W' x hx' (br s') := by
  let N : TopologicalSpace.Opens (analyticSpace y) := W ⊓ W'
  let t : N → analyticSpace (U.hom ≫ y) := fun z => s.1 ⟨z.1, z.2.1⟩
  let t' : N → analyticSpace (U.hom ≫ y) := fun z => s'.1 ⟨z.1, z.2.2⟩
  have ht : Continuous t := s.2.1.comp (continuous_subtype_val.subtype_mk _)
  have ht' : Continuous t' := s'.2.1.comp (continuous_subtype_val.subtype_mk _)
  have heq : ∀ᶠ z in 𝓝 (⟨x, hx, hx'⟩ : N), t z = t' z := by
    refine eventuallyEq_of_isLocalHomeomorph (isLocalHomeomorph_up y U) ht.continuousAt ht'.continuousAt
      (Filter.Eventually.of_forall fun z => ?_) h
    exact congrArg ULift.up ((s.2.2 ⟨z.1, z.2.1⟩).trans (s'.2.2 ⟨z.1, z.2.2⟩).symm)
  obtain ⟨O, hO, hOo, hxO⟩ := mem_nhds_iff.1 heq
  let M : TopologicalSpace.Opens (analyticSpace y) := ⟨Subtype.val '' O, N.2.isOpenMap_subtype_val O hOo⟩
  have hMW : M ≤ W := by
    rintro _ ⟨z, _, rfl⟩
    exact z.2.1
  have hMW' : M ≤ W' := by
    rintro _ ⟨z, _, rfl⟩
    exact z.2.2
  have hxM : x ∈ M := ⟨⟨x, hx, hx'⟩, hxO, rfl⟩
  have hres : (secSheaf y U).obj.map (homOfLE hMW).op s = (secSheaf y U).obj.map (homOfLE hMW').op s' := by
    apply Subtype.ext
    funext z
    obtain ⟨_, w, hw, rfl⟩ := z
    exact hO hw
  have h1 := TopCat.Presheaf.germ_res_apply (X := analyticSpace y) (freeAb.{1} (secSheaf y U)).obj
    (homOfLE hMW) x hxM (br s)
  have h2 := TopCat.Presheaf.germ_res_apply (X := analyticSpace y) (freeAb.{1} (secSheaf y U)).obj
    (homOfLE hMW') x hxM (br s')
  refine h1.symm.trans (Eq.trans (congrArg _ ?_) h2)
  exact (br_res hMW s).trans ((congrArg br hres).trans (br_res hMW' s').symm)

/-- A section through a given point. -/
theorem exists_secs (e : analyticSpace (U.hom ≫ y)) :
    ∃ (W : TopologicalSpace.Opens (analyticSpace y)) (hW : (⟨etaleMap y U e.down⟩ : analyticSpace y) ∈ W)
      (s : Secs y U W), s.1 ⟨_, hW⟩ = e := by
  obtain ⟨φ, he, hφ⟩ := isLocalHomeomorph_up y U e
  have hφe : ∀ e', φ e' = (⟨etaleMap y U e'.down⟩ : analyticSpace y) := fun e' => (congrFun hφ e').symm
  let W : TopologicalSpace.Opens (analyticSpace y) := ⟨φ.target, φ.open_target⟩
  have hW : (⟨etaleMap y U e.down⟩ : analyticSpace y) ∈ W := by
    rw [← hφe]
    exact φ.map_source he
  refine ⟨W, hW, ⟨fun w => φ.symm w.1, ?_, fun w => ?_⟩, ?_⟩
  · exact φ.continuousOn_symm.comp_continuous continuous_subtype_val fun w => w.2
  · have h1 := φ.right_inv w.2
    rw [hφe] at h1
    exact congrArg ULift.down h1
  · change φ.symm (⟨etaleMap y U e.down⟩ : analyticSpace y) = e
    rw [← hφe]
    exact φ.left_inv he

/-- The image of a section, as an open set. -/
def secImage {W : TopologicalSpace.Opens (analyticSpace y)} (s : Secs y U W) :
    TopologicalSpace.Opens (analyticSpace (U.hom ≫ y)) :=
  ⟨Set.range s.1, by
    have h : IsOpenEmbedding s.1 := by
      refine (isLocalHomeomorph_up y U).isOpenEmbedding_of_comp ?_ s.2.1
      have h1 : (fun e : analyticSpace (U.hom ≫ y) => (⟨etaleMap y U e.down⟩ : analyticSpace y)) ∘ s.1 =
          fun w : W => w.1 := funext fun w => congrArg ULift.up (s.2.2 w)
      rw [h1]
      exact W.2.isOpenEmbedding_subtypeVal
    exact h.isOpen_range⟩

variable (p : analyticSpace (U.hom ≫ y) ⟶ analyticSpace y)
  (hp : ∀ e, p e = (⟨etaleMap y U e.down⟩ : analyticSpace y))

include hp in
theorem isLocalHomeomorph_p : IsLocalHomeomorph p := by
  have h : (p : analyticSpace (U.hom ≫ y) → analyticSpace y) = fun e => ⟨etaleMap y U e.down⟩ := funext hp
  rw [h]
  exact isLocalHomeomorph_up y U

omit [LocallyOfFiniteType y] in
include hp in
theorem p_sec {W : TopologicalSpace.Opens (analyticSpace y)} (s : Secs y U W) (w : W) : p (s.1 w) = w.1 :=
  (hp _).trans (congrArg ULift.up (s.2.2 w))

include hp in
theorem secImage_le {W : TopologicalSpace.Opens (analyticSpace y)} (s : Secs y U W) :
    secImage y U s ≤ (TopologicalSpace.Opens.map p).obj W := by
  rintro _ ⟨w, rfl⟩
  change p (s.1 w) ∈ W
  rw [p_sec y U p hp]
  exact w.2

include hp in
theorem sec_p {W : TopologicalSpace.Opens (analyticSpace y)} (s : Secs y U W) (e : analyticSpace (U.hom ≫ y))
    (he : e ∈ secImage y U s) (h : p e ∈ W) : s.1 ⟨p e, h⟩ = e := by
  obtain ⟨w, rfl⟩ := he
  have hw : (⟨p (s.1 w), h⟩ : W) = w := Subtype.ext (p_sec y U p hp s w)
  rw [hw]

include hp in
/-- The tautological section of the inverse image of `ℤ[Φ U]` on `U(ℂ)`. -/
theorem exists_taut : ∃ σ : ((sheafPullback p).obj (freeAb.{1} (secSheaf y U))).obj.obj
      (op (⊤ : TopologicalSpace.Opens (analyticSpace (U.hom ≫ y)))),
    ∀ (W : TopologicalSpace.Opens (analyticSpace y)) (s : Secs y U W),
      ((sheafPullback p).obj (freeAb.{1} (secSheaf y U))).obj.map
          (homOfLE (le_top : secImage y U s ≤ ⊤)).op σ =
        ambSec p (freeAb.{1} (secSheaf y U)) (secImage_le y U p hp s) (br s) := by
  choose W₀ hW₀ s₀ hs₀ using exists_secs y U
  have hW₀' : ∀ e, p e ∈ W₀ e := fun e => by rw [hp]; exact hW₀ e
  have hs₀' : ∀ e, (s₀ e).1 ⟨p e, hW₀' e⟩ = e := fun e => by
    have h : (⟨p e, hW₀' e⟩ : W₀ e) = ⟨⟨etaleMap y U e.down⟩, hW₀ e⟩ := Subtype.ext (hp e)
    rw [h, hs₀]
  obtain ⟨σ, hσ⟩ := TopCat.Sheaf.exists_pullback_section_of_germs p (freeAb.{1} (secSheaf y U)) ⊤
    (fun e _ => TopCat.Presheaf.germ (X := analyticSpace y) (freeAb.{1} (secSheaf y U)).obj (W₀ e) (p e)
      (hW₀' e) (br (s₀ e))) (by
      intro e _
      have hmem : e ∈ secImage y U (s₀ e) := ⟨⟨p e, hW₀' e⟩, hs₀' e⟩
      refine ⟨secImage y U (s₀ e), hmem, le_top, W₀ e, secImage_le y U p hp (s₀ e), br (s₀ e), ?_⟩
      intro e' he'
      refine grm_br_eq y U (s₀ e) (s₀ e') (p e') _ _ ?_
      exact (sec_p y U p hp (s₀ e) e' he' _).trans (hs₀' e').symm)
  refine ⟨σ, fun W s => ?_⟩
  refine TopCat.Presheaf.section_ext ((sheafPullback p).obj (freeAb.{1} (secSheaf y U))) _ _ _ fun e he => ?_
  have h1 := TopCat.Presheaf.germ_res_apply (X := analyticSpace (U.hom ≫ y))
    ((sheafPullback p).obj (freeAb.{1} (secSheaf y U))).obj (homOfLE (le_top : secImage y U s ≤ ⊤)) e he σ
  refine h1.trans ((hσ e (Opens.mem_top e)).trans ?_)
  rw [ambSec_eq_ambientSection]
  refine Eq.trans (congrArg _ ?_) (Stacks.Topology.germ_ambientSection p (C := AddCommGrpCat.{1})
    (freeAb.{1} (secSheaf y U)) (secImage_le y U p hp s) e he (br s)).symm
  refine grm_br_eq y U (s₀ e) s (p e) _ _ ?_
  exact (hs₀' e).trans (sec_p y U p hp s e he _).symm

/-- The tautological section. -/
noncomputable def taut : ((sheafPullback p).obj (freeAb.{1} (secSheaf y U))).obj.obj
    (op (⊤ : TopologicalSpace.Opens (analyticSpace (U.hom ≫ y)))) := (exists_taut y U p hp).choose

theorem taut_res {W : TopologicalSpace.Opens (analyticSpace y)} (s : Secs y U W) :
    ((sheafPullback p).obj (freeAb.{1} (secSheaf y U))).obj.map
        (homOfLE (le_top : secImage y U s ≤ ⊤)).op (taut y U p hp) =
      ambSec p (freeAb.{1} (secSheaf y U)) (secImage_le y U p hp s) (br s) :=
  (exists_taut y U p hp).choose_spec W s

/-- Global sections on `U(ℂ)` are equal if they are equal on the images of sections. -/
theorem section_ext_secs (F : AbSh.{1} (analyticSpace (U.hom ≫ y)))
    (t t' : F.obj.obj (op (⊤ : TopologicalSpace.Opens (analyticSpace (U.hom ≫ y)))))
    (h : ∀ (W : TopologicalSpace.Opens (analyticSpace y)) (s : Secs y U W),
      F.obj.map (homOfLE (le_top : secImage y U s ≤ ⊤)).op t =
        F.obj.map (homOfLE (le_top : secImage y U s ≤ ⊤)).op t') : t = t' := by
  refine TopCat.Presheaf.section_ext F _ _ _ fun e he => ?_
  obtain ⟨W, hW, s, hs⟩ := exists_secs y U e
  have hmem : e ∈ secImage y U s := ⟨_, hs⟩
  have h1 := TopCat.Presheaf.germ_res_apply (X := analyticSpace (U.hom ≫ y)) F.obj
    (homOfLE (le_top : secImage y U s ≤ ⊤)) e hmem t
  have h2 := TopCat.Presheaf.germ_res_apply (X := analyticSpace (U.hom ≫ y)) F.obj
    (homOfLE (le_top : secImage y U s ≤ ⊤)) e hmem t'
  exact h1.symm.trans ((congrArg _ (h W s)).trans h2)

theorem map_taut_res {G : AbSh.{1} (analyticSpace y)} (φ : freeAb.{1} (secSheaf y U) ⟶ G)
    {W : TopologicalSpace.Opens (analyticSpace y)} (s : Secs y U W) :
    ((sheafPullback p).obj G).obj.map (homOfLE (le_top : secImage y U s ≤ ⊤)).op
        (((sheafPullback p).map φ).hom.app (op ⊤) (taut y U p hp)) =
      ambSec p G (secImage_le y U p hp s) (φ.hom.app (op W) (br s)) := by
  have h1 := ConcreteCategory.congr_hom (((sheafPullback p).map φ).hom.naturality
    (homOfLE (le_top : secImage y U s ≤ ⊤)).op) (taut y U p hp)
  refine h1.symm.trans ?_
  refine (congrArg _ (taut_res y U p hp s)).trans ?_
  exact ambSec_naturality p φ _ _

/-- Maps from `ℤ[Φ U]` to `G` are the sections of `G` over `U(ℂ)`. -/
theorem taut_bijective (G : AbSh.{1} (analyticSpace y)) : Function.Bijective
    fun φ : freeAb.{1} (secSheaf y U) ⟶ G => ((sheafPullback p).map φ).hom.app (op ⊤) (taut y U p hp) := by
  constructor
  · intro φ φ' h
    refine freeAb_hom_ext φ φ' fun W s => ?_
    have h1 := congrArg (((sheafPullback p).obj G).obj.map (homOfLE (le_top : secImage y U s ≤ ⊤)).op) h
    dsimp only at h1
    rw [map_taut_res, map_taut_res, ambSec_eq_ambientSection, ambSec_eq_ambientSection] at h1
    refine TopCat.Sheaf.ambientSection_injective p G (secImage y U s) W ?_ _ h1
    intro w hw
    exact ⟨s.1 ⟨w, hw⟩, ⟨_, rfl⟩, p_sec y U p hp s ⟨w, hw⟩⟩
  · intro t
    have hinj : ∀ (W : TopologicalSpace.Opens (analyticSpace y)) (s : Secs y U W),
        Set.InjOn p (secImage y U s) := by
      rintro W s _ ⟨w, rfl⟩ _ ⟨w', rfl⟩ h
      rw [p_sec y U p hp, p_sec y U p hp] at h
      rw [Subtype.ext h]
    have himg : ∀ (W : TopologicalSpace.Opens (analyticSpace y)) (s : Secs y U W),
        (W : Set (analyticSpace y)) = p '' secImage y U s := by
      intro W s
      ext w
      constructor
      · exact fun hw => ⟨s.1 ⟨w, hw⟩, ⟨_, rfl⟩, p_sec y U p hp s ⟨w, hw⟩⟩
      · rintro ⟨_, ⟨w', rfl⟩, rfl⟩
        rw [p_sec y U p hp]
        exact w'.2
    have hex : ∀ (W : TopologicalSpace.Opens (analyticSpace y)) (s : Secs y U W),
        ∃ a : G.obj.obj (op W), ambSec p G (secImage_le y U p hp s) a =
          ((sheafPullback p).obj G).obj.map (homOfLE (le_top : secImage y U s ≤ ⊤)).op t := by
      intro W s
      obtain ⟨a, ha⟩ := TopCat.Sheaf.exists_ambientSection_eq p (isLocalHomeomorph_p y U p hp).isOpenMap G
        (secImage y U s) (hinj W s) W (himg W s) (secImage_le y U p hp s)
        (((sheafPullback p).obj G).obj.map (homOfLE (le_top : secImage y U s ≤ ⊤)).op t)
      exact ⟨a, (ambSec_eq_ambientSection p G _ a).trans ha⟩
    choose α hα using hex
    obtain ⟨φ, hφ⟩ := exists_freeAb_hom (Φ := secSheaf y U) G α (by
      intro W' W h s
      let s' : Secs y U W' := (secSheaf y U).obj.map (homOfLE h).op s
      have hle : secImage y U s' ≤ secImage y U s := by
        rintro _ ⟨w, rfl⟩
        exact ⟨⟨w.1, h w.2⟩, rfl⟩
      refine TopCat.Sheaf.ambientSection_injective p G (secImage y U s') W' (himg W' s').le
        (secImage_le y U p hp s') ?_
      have h1 := hα W' s'
      rw [ambSec_eq_ambientSection] at h1
      refine Eq.trans ?_ h1.symm
      have h2 := congrArg (((sheafPullback p).obj G).obj.map (homOfLE hle).op) (hα W s)
      rw [ambSec_res] at h2
      have h3 := ambSec_map p G h (secImage_le y U p hp s') (hle.trans (secImage_le y U p hp s)) (α W s)
      rw [ambSec_eq_ambientSection] at h3
      refine h3.trans (h2.trans ?_)
      rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
      rfl)
    refine ⟨φ, section_ext_secs y U _ _ _ fun W s => ?_⟩
    rw [map_taut_res, hφ, hα]

/-- The map `Extⁿ(ℤ[Φ U], G) → Hⁿ(U(ℂ), G|U)` is bijective. -/
theorem extToAn_bijective (G : AbSh.{1} (analyticSpace y)) (n : ℕ) :
    Function.Bijective (extToH p (freeAb.{1} (secSheaf y U)) (taut y U p hp) G n) :=
  extToH_bijective p _ _ (isLocalHomeomorph_p y U p hp) (taut_bijective y U p hp) n G

/-- The map of free abelian sheaves given by a map of étale schemes. -/
noncomputable def freeMap {U V : Y.Etale} (f : V ⟶ U) :
    freeAb.{1} (secSheaf y V) ⟶ freeAb.{1} (secSheaf y U) := (freeSectionsFunctor y).map f

/-- The maps `Extⁿ(ℤ[Φ U], G) → Hⁿ(U(ℂ), G|U)` are compatible with maps of étale schemes. -/
theorem extToAn_map {V : Y.Etale} (f : V ⟶ U) (v : analyticSpace (V.hom ≫ y) ⟶ analyticSpace (U.hom ≫ y))
    (hv : ∀ e, v e = ⟨etaleHomMap y f e.down⟩)
    (hp' : ∀ e, (v ≫ p) e = (⟨etaleMap y V e.down⟩ : analyticSpace y)) (G : AbSh.{1} (analyticSpace y)) (n : ℕ)
    (x : Ext.{1} (freeAb.{1} (secSheaf y U)) G n) :
    extToH (v ≫ p) (freeAb.{1} (secSheaf y V)) (taut y V (v ≫ p) hp') G n
        ((Ext.mk₀ (freeMap y f)).comp x (zero_add n)) =
      CategoryTheory.Sheaf.H.map ((pullbackCompIso p v).inv.app G) n
        (cohomologyPullback v _ n (extToH p (freeAb.{1} (secSheaf y U)) (taut y U p hp) G n x)) := by
  refine extToH_comp p v (freeMap y f) _ _ ?_ G n x
  refine section_ext_secs y V _ _ _ fun W s => ?_
  refine (map_taut_res y V (v ≫ p) hp' (freeMap y f) s).trans ?_
  let s' : Secs y U W := ((sectionsFunctor y).map f).hom.app (op W) s
  have h1 : (freeMap y f).hom.app (op W) (br s) = br s' := br_map _ s
  rw [h1]
  have hle : secImage y V s ≤ (TopologicalSpace.Opens.map v).obj (secImage y U s') := by
    rintro _ ⟨w, rfl⟩
    refine ⟨w, ?_⟩
    exact (hv _).symm
  -- restrict the right-hand side
  have h2 := res_hom' ((pullbackCompIso p v).inv.app (freeAb.{1} (secSheaf y U)))
    (le_top : secImage y V s ≤ ⊤) (unitSec v ((sheafPullback p).obj (freeAb.{1} (secSheaf y U))) ⊤
      (taut y U p hp))
  refine Eq.trans ?_ h2
  have h3 : ((sheafPullback v).obj ((sheafPullback p).obj (freeAb.{1} (secSheaf y U)))).obj.map
      (homOfLE (le_top : secImage y V s ≤ ⊤)).op (unitSec v ((sheafPullback p).obj (freeAb.{1} (secSheaf y U))) ⊤
        (taut y U p hp)) =
      ambSec v ((sheafPullback p).obj (freeAb.{1} (secSheaf y U))) hle
        (ambSec p (freeAb.{1} (secSheaf y U)) (secImage_le y U p hp s') (br s')) := by
    rw [← taut_res y U p hp s']
    exact (ambSec_map v _ (le_top : secImage y U s' ≤ ⊤) hle (fun _ _ => Opens.mem_top _) _).symm
  have h4 := ambSec_comp p v (freeAb.{1} (secSheaf y U)) (secImage_le y U p hp s') hle (br s')
  have h5 := ConcreteCategory.congr_hom (congrArg (fun ψ => ψ.hom.app (op (secImage y V s)))
    ((pullbackCompIso p v).hom_inv_id_app (freeAb.{1} (secSheaf y U))))
    (ambSec (v ≫ p) (freeAb.{1} (secSheaf y U)) (W := W)
      (fun _ hx => secImage_le y U p hp s' (hle hx)) (br s'))
  refine h5.symm.trans ?_
  exact congrArg (((pullbackCompIso p v).inv.app (freeAb.{1} (secSheaf y U))).hom.app
    (op (secImage y V s))) (h4.trans h3.symm)

end

end SGA.SGA4.ExposeXI
