/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Analytic.LocalHomeomorphSpace
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.Noetherian.Basic

/-!
# Criteria for local isomorphisms of locally ringed spaces

* `RingHom.bijective_of_bijective_comp_of_map_maximalIdeal`: a local homomorphism `s : R → S` of
  local rings with `S` noetherian, `𝔪_R S = 𝔪_S` ("unramified"), which has a left inverse up to an
  isomorphism (`t ∘ s` bijective for some local `t : S → T`) is bijective. The kernel `K` of `t`
  is a complement of `s(R)`, and `𝔪_R S = 𝔪_S` gives `K ⊆ 𝔪_S K`, so `K = 0` by Nakayama. This
  is how a local section of an unramified morphism of analytic spaces shows that its stalk maps
  are isomorphisms (SGA 1 XII.3.1 (iii)).
* `AnalyticGeometry.isLocalIsomorphism_of_isLocalHomeomorph`: a morphism of locally ringed spaces
  whose underlying map is a local homeomorphism and whose stalk maps are isomorphisms is a local
  isomorphism (it is an open immersion on every open set on which it is injective), and
  conversely (`AnalyticGeometry.isLocalIsomorphism_iff`).
* `AnalyticGeometry.hom_ext_of_isLocalIsomorphism`: two morphisms `h₁, h₂ : Y ⟶ Y'` over `X`
  with the same underlying map are equal when `Y' → X` induces isomorphisms on stalks (e.g. a
  local isomorphism).

References: Stacks Project, Tags 00DV (Nakayama), 01HJ (open immersions of locally ringed
spaces).
-/

universe u

noncomputable section

open CategoryTheory TopologicalSpace Topology IsLocalRing AlgebraicGeometry

namespace RingHom

/-- A homomorphism `s : R → S` of local rings with `S` noetherian and `𝔪_R S = 𝔪_S`, such that
`t ∘ s` is bijective for some local homomorphism `t : S → T`, is bijective. -/
theorem bijective_of_bijective_comp_of_map_maximalIdeal {R S T : Type*} [CommRing R]
    [CommRing S] [CommRing T] [IsLocalRing R] [IsLocalRing S] [IsNoetherianRing S] [Nontrivial T]
    (s : R →+* S) (t : S →+* T) [IsLocalHom t] (hts : Function.Bijective (t.comp s))
    (hs : (maximalIdeal R).map s = maximalIdeal S) : Function.Bijective s := by
  let v := RingEquiv.ofBijective (t.comp s) hts
  have hv (c : T) : t (s (v.symm c)) = c := v.apply_symm_apply c
  have hv' (a : R) : v.symm (t (s a)) = a := v.symm_apply_apply a
  -- the projection `p` of `S` onto `K = ker t` along `s(R)`
  let p : S → S := fun b ↦ b - s (v.symm (t b))
  have hpK (b : S) : p b ∈ RingHom.ker t := by
    rw [RingHom.mem_ker, map_sub, hv, sub_self]
  have hpk (k : S) (hk : k ∈ RingHom.ker t) : p k = k := by
    rw [RingHom.mem_ker] at hk
    simp only [p, hk, map_zero, sub_zero]
  have hp_add (a b : S) : p (a + b) = p a + p b := by
    simp only [p, map_add]
    ring
  have hp_mul (a : R) (b : S) : p (s a * b) = s a * p b := by
    simp only [p, map_mul, map_mul v.symm, hv']
    ring
  have hp_mul' (k b : S) (hk : k ∈ RingHom.ker t) : p (k * b) = k * b := by
    rw [RingHom.mem_ker] at hk
    simp only [p, map_mul, hk, zero_mul, map_zero, sub_zero]
  set K := RingHom.ker t
  have hKm : K ≤ maximalIdeal S := fun k hk ↦ by
    rw [mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    have := hu.map t
    rw [(RingHom.mem_ker).mp hk] at this
    exact not_isUnit_zero this
  -- `p` maps `𝔪_R S = 𝔪_S` into `𝔪_S K`
  have hpJ : ∀ x ∈ (maximalIdeal R).map s, p x ∈ maximalIdeal S • K := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, ha, rfl⟩ := hx
      have : p (s a) = s a * p 1 := by rw [← hp_mul, mul_one]
      rw [this]
      exact Submodule.smul_mem_smul (hs ▸ Ideal.mem_map_of_mem s ha) (hpK 1)
    | zero => simp [p]
    | add x y _ _ hx hy =>
      rw [hp_add]
      exact add_mem hx hy
    | smul c x hx' hx =>
      have hxm : x ∈ maximalIdeal S := hs ▸ hx'
      have hc : c = s (v.symm (t c)) + p c := by simp only [p]; ring
      change p (c * x) ∈ maximalIdeal S • K
      rw [hc, add_mul, hp_add, hp_mul, hp_mul' _ _ (hpK c), mul_comm (p c)]
      exact add_mem (Ideal.mul_mem_left _ _ hx) (Submodule.smul_mem_smul hxm (hpK c))
  -- hence `K ⊆ 𝔪_S K`
  have key : K ≤ maximalIdeal S • K := fun k hk ↦ by
    rw [← hpk k hk]
    exact hpJ k (hs ▸ hKm hk)
  have hK : K = ⊥ :=
    Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (maximalIdeal S) K
      (IsNoetherian.noetherian K) key (maximalIdeal_le_jacobson _)
  have ht : Function.Injective t := (RingHom.injective_iff_ker_eq_bot t).mpr hK
  refine ⟨fun a b hab ↦ hts.injective (by simp [hab]), fun b ↦ ⟨v.symm (t b), ?_⟩⟩
  have : p b = 0 := by
    have := hpK b
    rw [hK, Ideal.mem_bot] at this
    exact this
  exact (sub_eq_zero.mp this).symm

end RingHom

namespace AnalyticGeometry

open LocallyRingedSpace

/-- A morphism of locally ringed spaces whose underlying map is a local homeomorphism and which
induces isomorphisms on all stalks is a local isomorphism. -/
theorem isLocalIsomorphism_of_isLocalHomeomorph {X Y : LocallyRingedSpace.{0}} (q : Y ⟶ X)
    (hq : IsLocalHomeomorph q.base) [hq' : ∀ y, IsIso (q.stalkMap y)] :
    IsLocalIsomorphism q := by
  intro y
  obtain ⟨φ, hyφ, hφ⟩ := hq y
  let U : Opens Y := ⟨φ.source, φ.open_source⟩
  refine ⟨U, hyφ, ?_⟩
  have hemb : IsOpenEmbedding (Y.ofRestrict U.isOpenEmbedding ≫ q).base := by
    have h : (⇑(Y.ofRestrict U.isOpenEmbedding ≫ q).base : U → X.carrier) =
        φ.source.domRestrict φ := by
      funext x
      exact congrFun hφ x.1
    rw [h]
    exact φ.isOpenEmbedding_restrict
  have (x : Y.restrict U.isOpenEmbedding) :
      IsIso ((Y.ofRestrict U.isOpenEmbedding ≫ q).stalkMap x) := by
    rw [stalkMap_comp]
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ (hq' _) inferInstance
  exact LocallyRingedSpace.IsOpenImmersion.of_stalk_iso _ hemb

/-- A morphism of locally ringed spaces is a local isomorphism iff its underlying map is a local
homeomorphism and it induces isomorphisms on all stalks. -/
theorem isLocalIsomorphism_iff {X Y : LocallyRingedSpace.{0}} (q : Y ⟶ X) :
    IsLocalIsomorphism q ↔ IsLocalHomeomorph q.base ∧ ∀ y, IsIso (q.stalkMap y) :=
  ⟨fun h ↦ ⟨isLocalHomeomorph_of_isLocalIsomorphism h, isIso_stalkMap_of_isLocalIsomorphism h⟩,
    fun ⟨h₁, _⟩ ↦ isLocalIsomorphism_of_isLocalHomeomorph q h₁⟩

/-- A composite of local isomorphisms is a local isomorphism. -/
theorem IsLocalIsomorphism.comp {X Y Z : LocallyRingedSpace.{0}} {f : Z ⟶ Y} {g : Y ⟶ X}
    (hf : IsLocalIsomorphism f) (hg : IsLocalIsomorphism g) : IsLocalIsomorphism (f ≫ g) := by
  rw [isLocalIsomorphism_iff] at hf hg ⊢
  refine ⟨hg.1.comp hf.1, fun z ↦ ?_⟩
  rw [stalkMap_comp]
  exact @IsIso.comp_isIso _ _ _ _ _ _ _ (hg.2 _) (hf.2 z)

/-- Isomorphisms are local isomorphisms. -/
theorem isLocalIsomorphism_of_isIso {X Y : LocallyRingedSpace.{0}} (f : Y ⟶ X) [IsIso f] :
    IsLocalIsomorphism f := fun _ ↦
  ⟨⊤, trivial, LocallyRingedSpace.IsOpenImmersion.comp _ _⟩

/-- **Morphisms between spaces étale over `X` are determined by their underlying maps**: if
`p' : Y' ⟶ X` induces isomorphisms on stalks and `h₁, h₂ : Y ⟶ Y'` are morphisms over `X` with
the same underlying map, then `h₁ = h₂`. -/
theorem hom_ext_of_isIso_stalkMap {X Y Y' : LocallyRingedSpace.{u}} {p : Y ⟶ X} {p' : Y' ⟶ X}
    [∀ y, IsIso (p'.stalkMap y)] {h₁ h₂ : Y ⟶ Y'} (e₁ : h₁ ≫ p' = p) (e₂ : h₂ ≫ p' = p)
    (hb : h₁.base = h₂.base) : h₁ = h₂ := by
  obtain ⟨⟨b₁, c₁⟩, l₁⟩ := h₁
  obtain ⟨⟨b₂, c₂⟩, l₂⟩ := h₂
  change b₁ = b₂ at hb
  subst hb
  set h₁ : Y ⟶ Y' := ⟨⟨b₁, c₁⟩, l₁⟩
  set h₂ : Y ⟶ Y' := ⟨⟨b₁, c₂⟩, l₂⟩
  have hst (y : Y) : h₁.stalkMap y = h₂.stalkMap y := by
    have h₁' := stalkMap_congr_hom _ _ e₁ y
    have h₂' := stalkMap_congr_hom _ _ e₂ y
    rw [stalkMap_comp] at h₁' h₂'
    exact (cancel_epi _).mp (h₁'.trans h₂'.symm)
  refine LocallyRingedSpace.Hom.ext' (PresheafedSpace.Hom.ext _ _ rfl ?_)
  simp only [eqToHom_refl, Functor.whiskerRight_id']
  ext W s
  refine TopCat.Presheaf.section_ext Y.sheaf _ _ _ fun y hy ↦ ?_
  have e₁ := PresheafedSpace.stalkMap_germ_apply h₁.toHom W y hy s
  have e₂ := PresheafedSpace.stalkMap_germ_apply h₂.toHom W y hy s
  have e₃ := congrArg (fun φ ↦ φ.hom (Y'.presheaf.germ W (b₁ y) hy s)) (hst y)
  exact e₁.symm.trans (e₃.trans e₂)

/-- **Spaces étale over `X` are determined by their underlying spaces over `X`**: if
`p₁ : Y₁ ⟶ X`, `p₂ : Y₂ ⟶ X` induce isomorphisms on stalks (e.g. are local isomorphisms) and
`Φ : Y₁ ≃ₜ Y₂` is a homeomorphism over `X`, then `Y₁ ≅ Y₂` over `X`. Both are isomorphic over `X`
to the structure induced by their underlying maps (`LocallyRingedSpace.ofLocalHomeomorphIso`);
`Y₂` is first transported to the space of `Y₁` along `Φ` (`LocallyRingedSpace.restrict`). -/
theorem exists_iso_of_homeomorph {X Y₁ Y₂ : LocallyRingedSpace.{u}} (p₁ : Y₁ ⟶ X) (p₂ : Y₂ ⟶ X)
    [∀ y, IsIso (p₁.stalkMap y)] [hp₂ : ∀ y, IsIso (p₂.stalkMap y)] (Φ : Y₁ ≃ₜ Y₂)
    (hΦ : ∀ y, p₂.base (Φ y) = p₁.base y) : ∃ e : Y₁ ≅ Y₂, e.hom ≫ p₂ = p₁ := by
  let f : Y₁.toTopCat ⟶ Y₂.toTopCat := TopCat.ofHom ⟨Φ, Φ.continuous⟩
  have hf : IsOpenEmbedding f := Φ.isOpenEmbedding
  let j : Y₂.restrict hf ⟶ Y₂ := Y₂.ofRestrict hf
  have : IsIso j := by
    have : Epi j.base := (TopCat.epi_iff_surjective _).mpr Φ.surjective
    exact LocallyRingedSpace.IsOpenImmersion.to_iso _
  let q : Y₂.restrict hf ⟶ X := j ≫ p₂
  have (y : Y₂.restrict hf) : IsIso (q.stalkMap y) := by
    rw [stalkMap_comp]
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ (hp₂ _) inferInstance
  have hq : q.base.hom = p₁.base.hom := ContinuousMap.ext hΦ
  have key : ∀ (c : C(Y₁, X.carrier)) (h : p₁.base.hom = c),
      eqToHom (congrArg ofLocalHomeomorph h) ≫ toBaseOfLocalHomeomorph c =
        toBaseOfLocalHomeomorph p₁.base.hom := by
    rintro c rfl
    simp
  refine ⟨(ofLocalHomeomorphIso p₁).symm ≪≫ eqToIso (congrArg ofLocalHomeomorph hq).symm ≪≫
    ofLocalHomeomorphIso q ≪≫ asIso j, ?_⟩
  simp only [Iso.trans_hom, Iso.symm_hom, asIso_hom, Category.assoc]
  change _ ≫ _ ≫ (ofLocalHomeomorphIso q).hom ≫ q = p₁
  rw [ofLocalHomeomorphIso_hom, fromOfLocalHomeomorph_comp]
  exact (congrArg ((ofLocalHomeomorphIso p₁).inv ≫ ·) (key q.base.hom hq.symm)).trans
    (ofLocalHomeomorphIso_inv_comp p₁)

end AnalyticGeometry
