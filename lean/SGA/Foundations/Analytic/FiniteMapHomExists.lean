/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Analytic.FiniteMapHomExt

/-!
# Morphisms into a finite space over `X` from maps of direct image algebras

Let `q₁ : Y₁ → X` and `q₂ : Y₂ → X` be morphisms of locally ringed spaces. We assume that `q₂` is
closed with finite fibres, that `Y₂` is Hausdorff, and that the residue field extensions
`κ(q₁ y) → κ(y)` are trivial (e.g. all residue fields are `ℂ`). Then every morphism of sheaves of
rings `ρ : q₂_* 𝒪_{Y₂} → q₁_* 𝒪_{Y₁}` under `𝒪_X` comes from a morphism `u : Y₁ → Y₂` over `X`
(`LocallyRingedSpace.exists_hom_of_pushforward`). It is unique by
`LocallyRingedSpace.hom_ext_of_pushforward`, and an isomorphism `ρ` comes from an isomorphism
(`LocallyRingedSpace.exists_iso_of_pushforward`).

This is the existence half of the universal property of the analytic spectrum of a finite
`𝒪_X`-algebra (Cartan, Séminaire 1960/61, exp. 19 §5). It is used in SGA 1 XII.4.6 (essential
surjectivity, finite case).

Proof:
* at `y ∈ Y₁` over `x`, `ρ` gives `∏_{q₂(z) = x} 𝒪_{Y₂,z} = (q₂_* 𝒪_{Y₂})_x → 𝒪_{Y₁,y}`; as the
  target is local and the product is finite, this map factors through exactly one factor
  (`exists_eq_comp_evalRingHom`), whose index is `u(y)`;
* the factor `𝒪_{Y₂,u(y)} → 𝒪_{Y₁,y}` is local because the residue field of `y` is that of `x`;
* `u` is continuous and the stalk maps come from maps on sections, because a section of `𝒪_{Y₂}`
  near `z` extends, after shrinking `X`, by zero near the other points of the fibre;
* a family of local maps on stalks which sends sections to sections is a morphism of locally ringed
  spaces (`LocallyRingedSpace.homOfStalkMaps`).
-/

noncomputable section

universe u

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry

/-- A ring map from a finite product of rings to a local ring factors through one of the factors. -/
theorem exists_eq_comp_evalRingHom {ι : Type*} [Finite ι] {R : ι → Type*} [∀ i, CommRing (R i)]
    {L : Type*} [CommRing L] [IsLocalRing L] (ψ : (∀ i, R i) →+* L) :
    ∃ (i : ι) (φ : R i →+* L), ψ = φ.comp (Pi.evalRingHom R i) := by
  classical
  have := Fintype.ofFinite ι
  have hsum : ∑ i, ψ (Pi.single i 1) = 1 := by
    rw [← map_sum, ← map_one ψ]
    congr 1
    exact Finset.univ_sum_single (1 : ∀ i, R i)
  -- one of the idempotents is sent to a unit, hence to `1`
  obtain ⟨i, -, hi⟩ : ∃ i ∈ Finset.univ, IsUnit (ψ (Pi.single i 1)) := by
    by_contra! hno
    have : (∑ i, ψ (Pi.single i 1)) ∈ IsLocalRing.maximalIdeal L :=
      sum_mem fun i hi ↦ (IsLocalRing.mem_maximalIdeal _).mpr (hno i hi)
    rw [hsum] at this
    exact (IsLocalRing.mem_maximalIdeal _).mp this isUnit_one
  have h1 : ψ (Pi.single i 1) = 1 := by
    apply hi.mul_left_cancel
    rw [← map_mul, ← Pi.single_mul, mul_one, mul_one]
  refine ⟨i, { toFun := fun r ↦ ψ (Pi.single i r)
               map_one' := h1
               map_mul' := fun r s ↦ by rw [← map_mul, ← Pi.single_mul]
               map_zero' := by rw [Pi.single_zero, map_zero]
               map_add' := fun r s ↦ by rw [← map_add, ← Pi.single_add] }, ?_⟩
  refine RingHom.ext fun f ↦ ?_
  change ψ f = ψ (Pi.single i (f i))
  have : (Pi.single i (f i) : ∀ i, R i) = f * Pi.single i 1 := by
    funext j
    rcases eq_or_ne j i with rfl | h
    · simp
    · simp [h]
  rw [this, map_mul, h1, mul_one]

namespace AlgebraicGeometry.LocallyRingedSpace

section HomOfStalkMaps

variable {Y₁ Y₂ : LocallyRingedSpace.{u}} (b : Y₁.toTopCat ⟶ Y₂.toTopCat)
  (φ : ∀ y : Y₁, Y₂.presheaf.stalk (b y) →+* Y₁.presheaf.stalk y)

/-- The stalk maps `φ` send sections to sections: for `t ∈ Γ(V, 𝒪_{Y₂})` and `b y ∈ V`, the germs
`φ_{y'}(t_{b y'})` near `y` are the germs of a section of `𝒪_{Y₁}`. -/
def IsLocallySection : Prop :=
  ∀ (V : Opens Y₂) (t : Y₂.presheaf.obj (op V)) (y : Y₁), b y ∈ V →
    ∃ (N : Opens Y₁) (hN : N ≤ (Opens.map b).obj V) (_ : y ∈ N) (r : Y₁.presheaf.obj (op N)),
      ∀ (y' : Y₁) (hy' : y' ∈ N), Y₁.presheaf.germ N y' hy' r =
        φ y' (Y₂.presheaf.germ V (b y') (hN hy') t)

variable {b φ}

/-- If the stalk maps send sections to sections locally, they do so globally. -/
theorem IsLocallySection.existsUnique (H : IsLocallySection b φ) (V : Opens Y₂)
    (t : Y₂.presheaf.obj (op V)) :
    ∃! r : Y₁.presheaf.obj (op ((Opens.map b).obj V)),
      ∀ (y : Y₁) (hy : b y ∈ V), Y₁.presheaf.germ ((Opens.map b).obj V) y hy r =
        φ y (Y₂.presheaf.germ V (b y) hy t) := by
  choose N hN hyN r hr using fun y : (Opens.map b).obj V ↦ H V t y.1 y.2
  have hcov : (Opens.map b).obj V ≤ iSup N := fun y hy ↦ Opens.mem_iSup.mpr ⟨⟨y, hy⟩, hyN _⟩
  have hcompat : TopCat.Presheaf.IsCompatible Y₁.presheaf N r := by
    intro i j
    refine TopCat.Presheaf.section_ext Y₁.sheaf _ _ _ fun y hy ↦ ?_
    change Y₁.presheaf.germ _ y hy (Y₁.presheaf.map _ _) =
      Y₁.presheaf.germ _ y hy (Y₁.presheaf.map _ _)
    rw [TopCat.Presheaf.germ_res_apply, TopCat.Presheaf.germ_res_apply, hr, hr]
  obtain ⟨gl, hgl, -⟩ := TopCat.Sheaf.existsUnique_gluing' Y₁.sheaf N _ (fun i ↦ homOfLE (hN i))
    hcov r hcompat
  refine ⟨gl, fun y hy ↦ ?_, fun r' hr' ↦ ?_⟩
  · rw [← hr ⟨y, hy⟩ y (hyN _), ← hgl ⟨y, hy⟩]
    exact (TopCat.Presheaf.germ_res_apply Y₁.presheaf (homOfLE (hN ⟨y, hy⟩)) y (hyN _) gl).symm
  · refine TopCat.Presheaf.section_ext Y₁.sheaf _ _ _ fun y hy ↦ ?_
    change Y₁.presheaf.germ _ y hy r' = Y₁.presheaf.germ _ y hy gl
    rw [hr' y hy, ← hr ⟨y, hy⟩ y (hyN _), ← hgl ⟨y, hy⟩]
    exact (TopCat.Presheaf.germ_res_apply Y₁.presheaf (homOfLE (hN ⟨y, hy⟩)) y (hyN _) gl)

/-- The section of `𝒪_{Y₁}` over `b⁻¹ V` with germs `φ_y(t_{b y})`. -/
def IsLocallySection.sectionsMap (H : IsLocallySection b φ) (V : Opens Y₂)
    (t : Y₂.presheaf.obj (op V)) : Y₁.presheaf.obj (op ((Opens.map b).obj V)) :=
  (H.existsUnique V t).choose

lemma IsLocallySection.germ_sectionsMap (H : IsLocallySection b φ) (V : Opens Y₂)
    (t : Y₂.presheaf.obj (op V)) (y : Y₁) (hy : b y ∈ V) :
    Y₁.presheaf.germ ((Opens.map b).obj V) y hy (H.sectionsMap V t) =
      φ y (Y₂.presheaf.germ V (b y) hy t) :=
  (H.existsUnique V t).choose_spec.1 y hy

lemma IsLocallySection.sectionsMap_eq (H : IsLocallySection b φ) (V : Opens Y₂)
    (t : Y₂.presheaf.obj (op V)) (r : Y₁.presheaf.obj (op ((Opens.map b).obj V)))
    (hr : ∀ (y : Y₁) (hy : b y ∈ V), Y₁.presheaf.germ ((Opens.map b).obj V) y hy r =
        φ y (Y₂.presheaf.germ V (b y) hy t)) : H.sectionsMap V t = r :=
  ((H.existsUnique V t).choose_spec.2 r hr).symm

/-- `sectionsMap` as a ring homomorphism. -/
def IsLocallySection.sectionsRingHom (H : IsLocallySection b φ) (V : Opens Y₂) :
    Y₂.presheaf.obj (op V) →+* Y₁.presheaf.obj (op ((Opens.map b).obj V)) where
  toFun := H.sectionsMap V
  map_one' := H.sectionsMap_eq V 1 1 fun y hy ↦ by simp only [map_one]
  map_mul' s t := H.sectionsMap_eq V _ _ fun y hy ↦ by
    simp only [map_mul, H.germ_sectionsMap]
  map_zero' := H.sectionsMap_eq V 0 0 fun y hy ↦ by simp only [map_zero]
  map_add' s t := H.sectionsMap_eq V _ _ fun y hy ↦ by
    simp only [map_add, H.germ_sectionsMap]

/-- The morphism of presheafed spaces with underlying map `b` and stalk maps `φ`. -/
def IsLocallySection.presheafedHom (H : IsLocallySection b φ) :
    Y₁.toPresheafedSpace ⟶ Y₂.toPresheafedSpace where
  base := b
  c :=
    { app V := CommRingCat.ofHom (H.sectionsRingHom V.unop)
      naturality V V' j := by
        refine CommRingCat.hom_ext (RingHom.ext fun t ↦ ?_)
        refine H.sectionsMap_eq V'.unop _ _ fun y hy ↦ ?_
        change Y₁.presheaf.germ _ y hy (Y₁.presheaf.map ((Opens.map b).map j.unop).op
          (H.sectionsMap V.unop t)) = φ y (Y₂.presheaf.germ _ (b y) hy (Y₂.presheaf.map j t))
        refine (TopCat.Presheaf.germ_res_apply Y₁.presheaf ((Opens.map b).map j.unop) y hy
          (H.sectionsMap V.unop t)).trans ((H.germ_sectionsMap V.unop t y _).trans ?_)
        exact congrArg (φ y)
          (TopCat.Presheaf.germ_res_apply Y₂.presheaf j.unop (b y) hy t).symm }

lemma IsLocallySection.stalkMap_presheafedHom (H : IsLocallySection b φ) (y : Y₁) :
    (H.presheafedHom.stalkMap y).hom = φ y := by
  refine RingHom.ext fun g ↦ ?_
  obtain ⟨V, hV, t, rfl⟩ := Y₂.presheaf.exists_germ_eq g
  exact (PresheafedSpace.stalkMap_germ_apply H.presheafedHom V y hV t).trans
    (H.germ_sectionsMap V t y hV)

/-- **A morphism of locally ringed spaces from its stalk maps**: a continuous map `b : Y₁ → Y₂` and
local homomorphisms `φ_y : 𝒪_{Y₂,b(y)} → 𝒪_{Y₁,y}` which send sections to sections. -/
def homOfStalkMaps (H : IsLocallySection b φ) (hφ : ∀ y, IsLocalHom (φ y)) : Y₁ ⟶ Y₂ :=
  ⟨H.presheafedHom, fun y ↦ by
    rw [H.stalkMap_presheafedHom]
    exact hφ y⟩

lemma homOfStalkMaps_base (H : IsLocallySection b φ) (hφ : ∀ y, IsLocalHom (φ y)) :
    (homOfStalkMaps H hφ).base = b :=
  rfl

lemma stalkMap_homOfStalkMaps (H : IsLocallySection b φ) (hφ : ∀ y, IsLocalHom (φ y)) (y : Y₁) :
    ((homOfStalkMaps H hφ).stalkMap y).hom = φ y :=
  H.stalkMap_presheafedHom y

end HomOfStalkMaps

/-- Two morphisms of locally ringed spaces with the same underlying map and the same stalk maps on
germs of sections are equal. -/
theorem hom_ext_of_stalkMap_germ {A B : LocallyRingedSpace.{u}} {f g : A ⟶ B}
    (hb : ∀ y, f.base y = g.base y)
    (H : ∀ (V : Opens B) (t : B.presheaf.obj (op V)) (y : A) (h₁ : f.base y ∈ V)
      (h₂ : g.base y ∈ V), (f.stalkMap y).hom (B.presheaf.germ V _ h₁ t) =
        (g.stalkMap y).hom (B.presheaf.germ V _ h₂ t)) : f = g := by
  have hb' : f.base = g.base := ConcreteCategory.hom_ext _ _ hb
  obtain ⟨⟨b₁, c₁⟩, l₁⟩ := f
  obtain ⟨⟨b₂, c₂⟩, l₂⟩ := g
  change b₁ = b₂ at hb'
  subst hb'
  set f : A ⟶ B := ⟨⟨b₁, c₁⟩, l₁⟩
  set g : A ⟶ B := ⟨⟨b₁, c₂⟩, l₂⟩
  refine LocallyRingedSpace.Hom.ext' (PresheafedSpace.Hom.ext _ _ rfl ?_)
  simp only [eqToHom_refl, Functor.whiskerRight_id']
  ext V s
  refine TopCat.Presheaf.section_ext A.sheaf _ _ _ fun y hy ↦ ?_
  have f₁ := PresheafedSpace.stalkMap_germ_apply f.toHom V y hy s
  have f₂ := PresheafedSpace.stalkMap_germ_apply g.toHom V y hy s
  exact f₁.symm.trans ((H V s y hy hy).trans f₂)

/-- Let `q` be closed with finite fibres on a Hausdorff space, `z ∈ V` and `t` a section over `V`.
After shrinking to `V' ∋ z`, the section `t` extends by zero over some `q⁻¹ W`, `W ∋ q z`. -/
theorem exists_section_extending {X Y : LocallyRingedSpace.{u}} {q : Y ⟶ X}
    [T2Space Y.toPresheafedSpace] (hq : IsClosedMap q.base)
    (hfin : ∀ x, (q.base ⁻¹' {x}).Finite) (V : Opens Y) (t : Y.presheaf.obj (op V)) (z : Y)
    (hz : z ∈ V) :
    ∃ (W : Opens X) (_ : q.base z ∈ W) (s : Y.presheaf.obj (op ((Opens.map q.base).obj W)))
      (V' : Opens Y) (_ : z ∈ V') (hV' : V' ≤ V),
      ∀ (z' : Y) (hz' : z' ∈ (Opens.map q.base).obj W),
        (∀ h : z' ∈ V', Y.presheaf.germ _ z' hz' s = Y.presheaf.germ V z' (hV' h) t) ∧
          (z' ∉ V' → Y.presheaf.germ _ z' hz' s = 0) := by
  classical
  let x := q.base z
  obtain ⟨τ, hτ⟩ := TopCat.Presheaf.surjective_stalkPushforwardToPi q.base Y.presheaf x hq
    (hfin x) Y.IsSheaf fun z' ↦ if h : z'.1 = z then h ▸ Y.presheaf.germ V z hz t else 0
  obtain ⟨W₀, hxW₀, s₀, rfl⟩ := (q.base _* Y.presheaf).exists_germ_eq τ
  have hs (z' : q.base ⁻¹' {x}) (hz' : z'.1 ∈ (Opens.map q.base).obj W₀) :
      Y.presheaf.germ _ z'.1 hz' s₀ = if h : z'.1 = z then h ▸ Y.presheaf.germ V z hz t else 0 := by
    have := congrFun hτ z'
    rw [TopCat.Presheaf.stalkPushforwardToPi_germ'] at this
    exact this
  -- near `z`, `s₀` is `t`
  have hzW₀ : z ∈ (Opens.map q.base).obj W₀ := hxW₀
  have h₀ := hs ⟨z, rfl⟩ hzW₀
  rw [dite_eq_left rfl] at h₀
  obtain ⟨V', hzV', i₁, i₂, he⟩ := Y.presheaf.germ_eq z hzW₀ hz s₀ t h₀
  -- near the other points of the fibre, `s₀` is `0`
  have key (z' : q.base ⁻¹' {x}) : ∃ (N : Opens Y) (_ : z'.1 ∈ N),
      ∀ (w : Y) (hw : w ∈ (Opens.map q.base).obj W₀), w ∈ N →
        w ∈ V' ∨ Y.presheaf.germ _ w hw s₀ = 0 := by
    by_cases h : z'.1 = z
    · exact ⟨V', h ▸ hzV', fun w _ hw ↦ Or.inl hw⟩
    · have hz' : z'.1 ∈ (Opens.map q.base).obj W₀ := by
        change q.base z'.1 ∈ W₀
        rw [show q.base z'.1 = x from z'.2]
        exact hxW₀
      have h' := hs z' hz'
      rw [dite_eq_right h] at h'
      obtain ⟨N, hN, j₁, _, e⟩ := Y.presheaf.germ_eq z'.1 hz' hz' s₀ 0 (h'.trans (map_zero _).symm)
      refine ⟨N, hN, fun w hw hwN ↦ Or.inr ?_⟩
      rw [← Y.presheaf.germ_res_apply j₁ w hwN, e, map_zero, map_zero]
  choose N hN hNs using key
  obtain ⟨W', hW'o, hxW', hW'⟩ := hq.exists_isOpen_preimage_subset (y := x) (⨆ z', N z').isOpen
    fun z' hz' ↦ Opens.mem_iSup.mpr ⟨⟨z', hz'⟩, hN _⟩
  let W : Opens X := W₀ ⊓ ⟨W', hW'o⟩
  refine ⟨W, ⟨hxW₀, hxW'⟩, Y.presheaf.map ((Opens.map q.base).map (homOfLE inf_le_left)).op s₀, V',
    hzV', i₂.le, fun z' hz' ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩⟩
  · rw [TopCat.Presheaf.germ_res_apply, ← Y.presheaf.germ_res_apply i₁ z' h, he,
      Y.presheaf.germ_res_apply]
  · rw [TopCat.Presheaf.germ_res_apply]
    obtain ⟨z'', hz''⟩ := Opens.mem_iSup.mp (hW' hz'.2)
    exact (hNs z'' z' hz'.1 hz'').resolve_left h

section Pushforward

variable {X Y₁ Y₂ : LocallyRingedSpace.{u}} {q₁ : Y₁ ⟶ X} {q₂ : Y₂ ⟶ X}
  (ρ : ∀ W : Opens X, Y₂.presheaf.obj (op ((Opens.map q₂.base).obj W)) →+*
    Y₁.presheaf.obj (op ((Opens.map q₁.base).obj W)))
  (hρ : ∀ (W W' : Opens X) (j : W' ⟶ W) (s : Y₂.presheaf.obj (op ((Opens.map q₂.base).obj W))),
    ρ W' (Y₂.presheaf.map ((Opens.map q₂.base).map j).op s) =
      Y₁.presheaf.map ((Opens.map q₁.base).map j).op (ρ W s))

/-- A compatible family of ring maps `Γ(q₂⁻¹ W, 𝒪_{Y₂}) → Γ(q₁⁻¹ W, 𝒪_{Y₁})` as a morphism of
presheaves. -/
def pushforwardPresheafHom : q₂.base _* Y₂.presheaf ⟶ q₁.base _* Y₁.presheaf where
  app W := CommRingCat.ofHom (ρ W.unop)
  naturality W W' j := by
    refine CommRingCat.hom_ext (RingHom.ext fun s ↦ ?_)
    exact hρ W.unop W'.unop j.unop s

/-- The map `(q₂_* 𝒪_{Y₂})_{q₁ y} → 𝒪_{Y₁,y}` induced by `ρ`. -/
def pushforwardStalkHom (y : Y₁) :
    (q₂.base _* Y₂.presheaf).stalk (q₁.base y) ⟶ Y₁.presheaf.stalk y :=
  (TopCat.Presheaf.stalkFunctor CommRingCat (q₁.base y)).map (pushforwardPresheafHom ρ hρ) ≫
    TopCat.Presheaf.stalkPushforward CommRingCat q₁.base Y₁.presheaf y

lemma pushforwardStalkHom_germ (y : Y₁) (W : Opens X) (hy : q₁.base y ∈ W)
    (s : Y₂.presheaf.obj (op ((Opens.map q₂.base).obj W))) :
    pushforwardStalkHom ρ hρ y ((q₂.base _* Y₂.presheaf).germ W (q₁.base y) hy s) =
      Y₁.presheaf.germ ((Opens.map q₁.base).obj W) y hy (ρ W s) := by
  change TopCat.Presheaf.stalkPushforward CommRingCat q₁.base Y₁.presheaf y
    ((TopCat.Presheaf.stalkFunctor CommRingCat (q₁.base y)).map (pushforwardPresheafHom ρ hρ)
      ((q₂.base _* Y₂.presheaf).germ W (q₁.base y) hy s)) = _
  erw [TopCat.Presheaf.stalkFunctor_map_germ_apply]
  exact TopCat.Presheaf.stalkPushforward_germ_apply CommRingCat q₁.base Y₁.presheaf W y hy (ρ W s)

include hρ in
/-- At `y ∈ Y₁`, a map of direct image algebras reads one point `z` of the fibre of `q₂` over
`q₁ y`: there is a ring map `φ : 𝒪_{Y₂,z} → 𝒪_{Y₁,y}` with `(ρ s)_y = φ(s_z)`. -/
theorem exists_fiber_point_stalk_hom [T2Space Y₂.toPresheafedSpace] (hq₂ : IsClosedMap q₂.base)
    (hfin : ∀ x, (q₂.base ⁻¹' {x}).Finite) (y : Y₁) :
    ∃ (z : q₂.base ⁻¹' {q₁.base y}) (φ : Y₂.presheaf.stalk z.1 →+* Y₁.presheaf.stalk y),
      ∀ (W : Opens X) (hy : q₁.base y ∈ W) (hz : z.1 ∈ (Opens.map q₂.base).obj W)
        (s : Y₂.presheaf.obj (op ((Opens.map q₂.base).obj W))),
        Y₁.presheaf.germ ((Opens.map q₁.base).obj W) y hy (ρ W s) =
          φ (Y₂.presheaf.germ _ z.1 hz s) := by
  have : Finite (q₂.base ⁻¹' {q₁.base y}) := hfin _
  let P := TopCat.Presheaf.stalkPushforwardPiEquiv q₂.base Y₂.presheaf (q₁.base y) hq₂ (hfin _)
    Y₂.IsSheaf
  obtain ⟨z, φ, hφ⟩ := exists_eq_comp_evalRingHom
    ((pushforwardStalkHom ρ hρ y).hom.comp P.symm.toRingHom)
  refine ⟨z, φ, fun W hy hz s ↦ ?_⟩
  have h := congrArg (fun ψ ↦ ψ (P ((q₂.base _* Y₂.presheaf).germ W (q₁.base y) hy s))) hφ
  rw [← pushforwardStalkHom_germ ρ hρ y W hy s]
  have h₁ : ((pushforwardStalkHom ρ hρ y).hom.comp P.symm.toRingHom)
      (P ((q₂.base _* Y₂.presheaf).germ W (q₁.base y) hy s)) =
      pushforwardStalkHom ρ hρ y ((q₂.base _* Y₂.presheaf).germ W (q₁.base y) hy s) := by
    change (pushforwardStalkHom ρ hρ y).hom (P.symm (P _)) = _
    rw [RingEquiv.symm_apply_apply]
  refine h₁.symm.trans (h.trans ?_)
  change φ (P ((q₂.base _* Y₂.presheaf).germ W (q₁.base y) hy s) z) = _
  congr 1
  exact TopCat.Presheaf.stalkPushforwardToPi_germ' q₂.base Y₂.presheaf _ W hy s z

/-- The residue field of `Y` at `y` is that of `X` at `q(y)`: every germ at `y` agrees at `y`, up to
a non-unit, with the pull-back of a germ at `q(y)`. For analytic spaces over `ℂ` both residue
fields are `ℂ`. -/
def HasTrivialResidueExtensions {X Y : LocallyRingedSpace.{u}} (q : Y ⟶ X) : Prop :=
  ∀ (y : Y) (g : Y.presheaf.stalk y), ∃ a : X.presheaf.stalk (q.base y),
    ¬ IsUnit (g - (q.stalkMap y).hom a)

private lemma isUnit_germ_congr {X : LocallyRingedSpace.{u}} {W : Opens X}
    (a : X.presheaf.obj (op W)) {x x' : X} (e : x = x') (hx : x ∈ W) (hx' : x' ∈ W)
    (h : IsUnit (X.presheaf.germ W x hx a)) : IsUnit (X.presheaf.germ W x' hx' a) := by
  subst e
  exact h

include hρ in
/-- **Morphisms into a finite space over `X` from maps of direct image algebras.** Let `q₂` be
closed with finite fibres, `Y₂` Hausdorff, and let the residue field extensions of `q₁` be trivial.
Then a compatible family of ring maps `ρ : Γ(q₂⁻¹ W, 𝒪_{Y₂}) → Γ(q₁⁻¹ W, 𝒪_{Y₁})` under `𝒪_X` is
`u^♯` for a morphism `u : Y₁ → Y₂` over `X`. (It is unique: `hom_ext_of_pushforward`.) -/
theorem exists_hom_of_pushforward [T2Space Y₂.toPresheafedSpace] (hq₂ : IsClosedMap q₂.base)
    (hfin : ∀ x, (q₂.base ⁻¹' {x}).Finite) (hres : HasTrivialResidueExtensions q₁)
    (hs : ∀ (W : Opens X) (a : X.presheaf.obj (op W)),
      ρ W (q₂.c.app (op W) a) = q₁.c.app (op W) a) :
    ∃ u : Y₁ ⟶ Y₂, u ≫ q₂ = q₁ ∧
      ∀ (W : Opens X) (s : Y₂.presheaf.obj (op ((Opens.map q₂.base).obj W))) (y : Y₁)
        (hy : y ∈ (Opens.map q₁.base).obj W) (hy' : u.base y ∈ (Opens.map q₂.base).obj W),
        Y₁.presheaf.germ _ y hy (ρ W s) = (u.stalkMap y).hom (Y₂.presheaf.germ _ _ hy' s) := by
  choose z φ hφ using exists_fiber_point_stalk_hom ρ hρ hq₂ hfin
  have hzx (y : Y₁) : q₂.base (z y).1 = q₁.base y := (z y).2
  have hmem {W : Opens X} {y : Y₁} (hy : q₁.base y ∈ W) : (z y).1 ∈ (Opens.map q₂.base).obj W := by
    change q₂.base (z y).1 ∈ W
    rw [hzx]
    exact hy
  -- `z` is continuous
  have hcont : Continuous fun y ↦ (z y).1 := by
    refine continuous_iff_continuousAt.mpr fun y ↦ ?_
    refine (nhds_basis_opens (z y).1).tendsto_right_iff.mpr ?_
    rintro V ⟨hyV, hV⟩
    obtain ⟨W, hW, s, V', hzV', hV'V, hsV⟩ :=
      exists_section_extending hq₂ hfin ⟨V, hV⟩ 1 (z y).1 hyV
    have hyW : q₁.base y ∈ W := by rwa [hzx] at hW
    have h1 : Y₁.presheaf.germ ((Opens.map q₁.base).obj W) y hyW (ρ W s) =
        Y₁.presheaf.germ ((Opens.map q₁.base).obj W) y hyW 1 := by
      rw [hφ y W hyW (hmem hyW) s, (hsV _ (hmem hyW)).1 hzV', map_one, map_one, map_one]
    obtain ⟨N, hyN, i₁, i₂, he⟩ := Y₁.presheaf.germ_eq y hyW hyW _ _ h1
    refine Filter.mem_of_superset (N.isOpen.mem_nhds hyN) fun y' hy' ↦ ?_
    have hyW' : q₁.base y' ∈ W := i₁.le hy'
    by_contra hno
    have hno' : (z y').1 ∉ V' := fun h ↦ hno (hV'V h)
    have h0 := hφ y' W hyW' (hmem hyW') s
    rw [(hsV _ (hmem hyW')).2 hno', map_zero, ← Y₁.presheaf.germ_res_apply i₁ y' hy', he, map_one,
      map_one] at h0
    exact one_ne_zero h0
  let b : Y₁.toTopCat ⟶ Y₂.toTopCat := TopCat.ofHom ⟨fun y ↦ (z y).1, hcont⟩
  let φ' (y : Y₁) : Y₂.presheaf.stalk (b y) →+* Y₁.presheaf.stalk y := φ y
  -- the stalk maps send sections to sections
  have hloc : IsLocallySection b φ' := by
    intro V t y hy
    obtain ⟨W, hW, s, V', hzV', hV'V, hsV⟩ := exists_section_extending hq₂ hfin V t (z y).1 hy
    have hyW : q₁.base y ∈ W := by rwa [hzx] at hW
    refine ⟨(Opens.map b).obj V' ⊓ (Opens.map q₁.base).obj W, fun y' hy' ↦ hV'V hy'.1,
      ⟨hzV', hyW⟩, Y₁.presheaf.map (homOfLE inf_le_right).op (ρ W s), fun y' hy' ↦ ?_⟩
    rw [TopCat.Presheaf.germ_res_apply]
    refine (hφ y' W hy'.2 (hmem hy'.2) s).trans ?_
    exact congrArg (φ y') ((hsV _ (hmem hy'.2)).1 hy'.1)
  -- the stalk maps are local, because the residue fields are the same
  have hlocal (y : Y₁) : IsLocalHom (φ' y) := by
    refine ⟨fun a ha ↦ ?_⟩
    by_contra hna
    obtain ⟨c, hc⟩ := hres y (φ' y a)
    have hcu : IsUnit ((q₁.stalkMap y).hom c) := by
      by_contra hcn
      have := IsLocalRing.nonunits_add hc hcn
      rw [sub_add_cancel] at this
      exact this ha
    have hc' : IsUnit c := (q₁.prop y).map_nonunit c hcu
    obtain ⟨W, hW, c, rfl⟩ := X.presheaf.exists_germ_eq c
    have hW' : q₂.base (z y).1 ∈ W := hmem hW
    have e₂ := LocallyRingedSpace.stalkMap_germ_apply q₂ W (z y).1 hW' c
    have e₁ := LocallyRingedSpace.stalkMap_germ_apply q₁ W y hW c
    have hu : IsUnit (Y₂.presheaf.germ _ (z y).1 (hmem hW) (q₂.c.app (op W) c)) := by
      refine e₂ ▸ ?_
      exact (isUnit_germ_congr c (hzx y).symm hW hW' hc').map (q₂.stalkMap (z y).1).hom
    have hu' : IsUnit (Y₂.presheaf.germ _ (z y).1 (hmem hW) (q₂.c.app (op W) c) - a) := by
      by_contra hn
      have := IsLocalRing.nonunits_add hn hna
      rw [sub_add_cancel] at this
      exact this hu
    apply hc
    have h3 := (hu'.map (φ y)).neg
    rw [map_sub, neg_sub, ← hφ y W hW (hmem hW), hs] at h3
    exact e₁ ▸ h3
  refine ⟨homOfStalkMaps hloc hlocal, ?_, fun W s y hy hy' ↦ ?_⟩
  · refine hom_ext_of_stalkMap_germ (fun y ↦ hzx y) fun W a y h₁ h₂ ↦ ?_
    rw [LocallyRingedSpace.stalkMap_comp]
    change ((homOfStalkMaps hloc hlocal).stalkMap y).hom
      ((q₂.stalkMap (z y).1).hom (X.presheaf.germ W (q₂.base (z y).1) h₁ a)) = _
    rw [stalkMap_homOfStalkMaps]
    have e₂ := LocallyRingedSpace.stalkMap_germ_apply q₂ W (z y).1 h₁ a
    have e₁ := LocallyRingedSpace.stalkMap_germ_apply q₁ W y h₂ a
    refine (congrArg (φ y) e₂).trans (Eq.trans ?_ e₁.symm)
    rw [← hs]
    exact (hφ y W h₂ h₁ _).symm
  · rw [stalkMap_homOfStalkMaps]
    exact hφ y W hy hy' s

end Pushforward

section Iso

variable {X Y₁ Y₂ : LocallyRingedSpace.{u}} {q₁ : Y₁ ⟶ X} {q₂ : Y₂ ⟶ X}

private lemma comp_eq_id_of_sections [T2Space Y₁.toPresheafedSpace]
    (hq₁ : IsClosedMap q₁.base) (hfin₁ : ∀ x, (q₁.base ⁻¹' {x}).Finite) {u : Y₁ ⟶ Y₂}
    {v : Y₂ ⟶ Y₁} (hu : u ≫ q₂ = q₁) (hv : v ≫ q₁ = q₂)
    (ρ : ∀ W : Opens X, Y₂.presheaf.obj (op ((Opens.map q₂.base).obj W)) →+*
      Y₁.presheaf.obj (op ((Opens.map q₁.base).obj W)))
    (σ : ∀ W : Opens X, Y₁.presheaf.obj (op ((Opens.map q₁.base).obj W)) →+*
      Y₂.presheaf.obj (op ((Opens.map q₂.base).obj W)))
    (hu' : ∀ (W : Opens X) (s : Y₂.presheaf.obj (op ((Opens.map q₂.base).obj W))) (y : Y₁)
        (hy : y ∈ (Opens.map q₁.base).obj W) (hy' : u.base y ∈ (Opens.map q₂.base).obj W),
        Y₁.presheaf.germ _ y hy (ρ W s) = (u.stalkMap y).hom (Y₂.presheaf.germ _ _ hy' s))
    (hv' : ∀ (W : Opens X) (s : Y₁.presheaf.obj (op ((Opens.map q₁.base).obj W))) (y : Y₂)
        (hy : y ∈ (Opens.map q₂.base).obj W) (hy' : v.base y ∈ (Opens.map q₁.base).obj W),
        Y₂.presheaf.germ _ y hy (σ W s) = (v.stalkMap y).hom (Y₁.presheaf.germ _ _ hy' s))
    (hρσ : ∀ W s, ρ W (σ W s) = s) : u ≫ v = 𝟙 Y₁ := by
  refine hom_ext_of_pushforward hq₁ hfin₁ (q₁ := q₁) (by rw [Category.assoc, hv, hu])
    (Category.id_comp _) fun W s y hy₁ hy₂ ↦ ?_
  have hy : u.base y ∈ (Opens.map q₂.base).obj W := by
    change (u ≫ q₂).base y ∈ W
    rw [hu]
    exact hy₂
  rw [LocallyRingedSpace.stalkMap_comp]
  have h1 := PresheafedSpace.stalkMap_germ_apply (𝟙 Y₁ : Y₁ ⟶ Y₁).toHom
    ((Opens.map q₁.base).obj W) y hy₂ s
  refine Eq.trans ?_ h1.symm
  refine (congrArg (u.stalkMap y).hom (hv' W s (u.base y) hy hy₁)).symm.trans ?_
  refine (hu' W (σ W s) y hy₂ hy).symm.trans ?_
  rw [hρσ]
  rfl

/-- **Finite spaces over `X` with isomorphic direct image algebras are isomorphic.** Let `q₁`, `q₂`
be closed with finite fibres and trivial residue field extensions, `Y₁`, `Y₂` Hausdorff. Then a
compatible family of ring isomorphisms `ρ : Γ(q₂⁻¹ W, 𝒪_{Y₂}) ≃ Γ(q₁⁻¹ W, 𝒪_{Y₁})` under `𝒪_X`
gives an isomorphism `Y₁ ≅ Y₂` over `X`. -/
theorem exists_iso_of_pushforward [T2Space Y₁.toPresheafedSpace] [T2Space Y₂.toPresheafedSpace]
    (hq₁ : IsClosedMap q₁.base) (hfin₁ : ∀ x, (q₁.base ⁻¹' {x}).Finite)
    (hres₁ : HasTrivialResidueExtensions q₁)
    (hq₂ : IsClosedMap q₂.base) (hfin₂ : ∀ x, (q₂.base ⁻¹' {x}).Finite)
    (hres₂ : HasTrivialResidueExtensions q₂)
    (ρ : ∀ W : Opens X, Y₂.presheaf.obj (op ((Opens.map q₂.base).obj W)) ≃+*
      Y₁.presheaf.obj (op ((Opens.map q₁.base).obj W)))
    (hρ : ∀ (W W' : Opens X) (j : W' ⟶ W) (s : Y₂.presheaf.obj (op ((Opens.map q₂.base).obj W))),
      ρ W' (Y₂.presheaf.map ((Opens.map q₂.base).map j).op s) =
        Y₁.presheaf.map ((Opens.map q₁.base).map j).op (ρ W s))
    (hs : ∀ (W : Opens X) (a : X.presheaf.obj (op W)),
      ρ W (q₂.c.app (op W) a) = q₁.c.app (op W) a) :
    ∃ e : Y₁ ≅ Y₂, e.hom ≫ q₂ = q₁ := by
  obtain ⟨u, hu, hu'⟩ := exists_hom_of_pushforward (fun W ↦ (ρ W).toRingHom) hρ hq₂ hfin₂ hres₁ hs
  obtain ⟨v, hv, hv'⟩ := exists_hom_of_pushforward (q₁ := q₂) (q₂ := q₁)
    (fun W ↦ (ρ W).symm.toRingHom) (fun W W' j s ↦ by
      change (ρ W').symm _ = _
      rw [RingEquiv.symm_apply_eq]
      refine Eq.trans ?_ (hρ W W' j _).symm
      exact congrArg _ ((ρ W).apply_symm_apply s).symm)
    hq₁ hfin₁ hres₂ (fun W a ↦ by
      change (ρ W).symm _ = _
      rw [RingEquiv.symm_apply_eq, hs])
  have huv : u ≫ v = 𝟙 Y₁ := comp_eq_id_of_sections hq₁ hfin₁ hu hv (fun W ↦ (ρ W).toRingHom)
    (fun W ↦ (ρ W).symm.toRingHom) hu' hv' fun W s ↦ (ρ W).apply_symm_apply s
  have hvu : v ≫ u = 𝟙 Y₂ := comp_eq_id_of_sections hq₂ hfin₂ hv hu
    (fun W ↦ (ρ W).symm.toRingHom) (fun W ↦ (ρ W).toRingHom) hv' hu'
    fun W s ↦ (ρ W).symm_apply_apply s
  exact ⟨⟨u, v, huv, hvu⟩, hu⟩

end Iso

end AlgebraicGeometry.LocallyRingedSpace
