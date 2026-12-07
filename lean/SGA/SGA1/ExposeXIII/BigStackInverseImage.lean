/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.BigStackHomSheaf

/-!
# SGA 1, Exposé XIII, 1.10.4 for inverse images

Let `Φ ⟶ Φ₁ ⇉ Φ₂ ⇶ Φ₃` be a diagram of stacks over all `X`-schemes, which come from the étale site of `X`. If it is exact for the objects over étale
`X`-schemes, then it is exact for all objects.

* `IsFaithfulUnder.of_ne`: the faithfulness condition, for two arrows with different bases.
* `map_injective_of_etale`: the first functor is faithful.
* `isExactDiagram_of_etale`: condition a) of 1.10.2.
* `IsEtaleStack`: objects can be glued, as well as arrows.
* `isExactOver_of_etale`: XIII 1.10.4 for inverse images.
* `IsCohomologicallyProperStackLEZero.of_isExactDiagramEtale`, `IsCohomologicallyProperStackLEOne.of_isExactOverEtale`: XIII 1.12, where only the diagram over the étale site
  is supposed to be exact.
-/

universe w₃ v₃ w₂ v₂ w₁ v₁ w u

open CategoryTheory Limits AlgebraicGeometry

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

namespace SGA.SGA1.ExposeXIII.BigStack

variable {X Y S : Scheme.{u}}

section Faithful

variable {𝓕 : Type w} [Category.{v₁} 𝓕] {p : 𝓕 ⥤ Over X}

/-- The condition `IsFaithfulUnder`, for two arrows which can have different bases. -/
lemma IsFaithfulUnder.of_ne {s : X ⟶ S} (hp : p.IsFiberedInGroupoids) (H : IsFaithfulUnder s p) {x y : 𝓕} (φ ψ : x ⟶ y) (hx : Etale (p.obj x).hom)
    (hy : Etale (p.obj y).hom) {t : 𝓕} (τ : t ⟶ x) (ht : EtaleOverBaseChange s (p.obj t)) (hτ : τ ≫ φ = τ ≫ ψ) :
    EtaleLocally p t fun t' ρ ↦ ∃ (z : 𝓕) (i : z ⟶ x) (ω : t' ⟶ z), Etale (p.obj z).hom ∧ i ≫ φ = i ≫ ψ ∧ ω ≫ i = ρ ≫ τ := by
  -- the part of the base of `x` where the two maps agree
  let a : (p.obj x).left ⟶ pullback (p.obj y).hom (p.obj y).hom := pullback.lift (p.map φ).left (p.map ψ).left (by rw [Over.w, Over.w])
  let E : Over X := Over.mk (pullback.fst a (pullback.diagonal (p.obj y).hom) ≫ (p.obj x).hom)
  let c : E ⟶ p.obj x := Over.homMk (pullback.fst a (pullback.diagonal (p.obj y).hom)) rfl
  have hc : c ≫ p.map φ = c ≫ p.map ψ := by
    refine Over.OverMorphism.ext ?_
    have h₃ : c.left ≫ a = pullback.snd a (pullback.diagonal (p.obj y).hom) ≫ pullback.diagonal (p.obj y).hom := pullback.condition
    have h₄ : a ≫ pullback.fst _ _ = (p.map φ).left := pullback.lift_fst _ _ _
    have h₅ : a ≫ pullback.snd _ _ = (p.map ψ).left := pullback.lift_snd _ _ _
    refine (congrArg (c.left ≫ ·) h₄.symm).trans (Eq.trans ?_ (congrArg (c.left ≫ ·) h₅))
    rw [reassoc_of% h₃, reassoc_of% h₃, pullback.diagonal_fst, pullback.diagonal_snd]
  have hce : Etale c.left := inferInstanceAs (Etale (pullback.fst a (pullback.diagonal (p.obj y).hom)))
  obtain ⟨z, e, κ, hκ⟩ := exists_lift hp c
  have h₆ : (p.map τ).left ≫ a = (p.map τ ≫ p.map φ).left ≫ pullback.diagonal (p.obj y).hom := by
    apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc, pullback.diagonal_fst, Category.comp_id, pullback.lift_fst, Over.comp_left]
    · rw [Category.assoc, Category.assoc, pullback.diagonal_snd, Category.comp_id, pullback.lift_snd, ← Over.comp_left, ← p.map_comp, ← hτ, p.map_comp]
  let b : p.obj t ⟶ E := Over.homMk (pullback.lift _ _ h₆) (by
    change pullback.lift _ _ h₆ ≫ pullback.fst _ _ ≫ (p.obj x).hom = _
    rw [pullback.lift_fst_assoc, Over.w])
  have hb : b ≫ c = p.map τ := Over.OverMorphism.ext (pullback.lift_fst _ _ _)
  obtain ⟨τ', ⟨-, hτ'⟩, -⟩ := hp.unique_lift κ τ (b ≫ e.inv) (by rw [hκ, Category.assoc, e.inv_hom_id_assoc, hb])
  have hz : Etale (p.obj z).hom := by
    refine etale_hom_of_iso e ?_
    change Etale (c.left ≫ (p.obj x).hom)
    infer_instance
  refine (H (κ ≫ φ) (κ ≫ ψ) hz hy (by rw [p.map_comp, p.map_comp, hκ, Category.assoc, Category.assoc, hc]) τ' ht
    (by rw [reassoc_of% hτ', reassoc_of% hτ', hτ])).mono ?_
  rintro t' ρ ⟨z', i, ω, hz', h₁, h₂⟩
  exact ⟨z', i ≫ κ, ω, hz', by rw [Category.assoc, Category.assoc, h₁], by rw [reassoc_of% h₂, hτ']⟩

/-- Every `X`-scheme is étale over a base change of the identity of `X`. -/
lemma etaleOverBaseChange_id (T : Over X) : EtaleOverBaseChange (𝟙 X) T :=
  ⟨T.left, T.left, T.hom, T.hom, 𝟙 _, 𝟙 _, IsPullback.of_vert_isIso ⟨by simp⟩, inferInstance, Category.id_comp _⟩

end Faithful

section Exact

variable {𝓐 : Type w} [Category.{u} 𝓐] {𝓐₁ : Type w₁} [Category.{u} 𝓐₁] {𝓐₂ : Type w₂} [Category.{v₂} 𝓐₂] {𝓐₃ : Type w₃} [Category.{v₃} 𝓐₃]
  {p : 𝓐 ⥤ Over X} {p₁ : 𝓐₁ ⥤ Over X} {p₂ : 𝓐₂ ⥤ Over X} {p₃ : 𝓐₃ ⥤ Over X}
  {P : FunctorOver p p₁} {P₁ P₂ : FunctorOver p₁ p₂} {a : P.F ⋙ P₁.F ≅ P.F ⋙ P₂.F}

/-- A local property of an object gives a local property of its image. -/
lemma FunctorOver.etaleLocally_image {x : 𝓐} {Q : ∀ t : 𝓐, (t ⟶ x) → Prop} {R : ∀ s : 𝓐₁, (s ⟶ P.F.obj x) → Prop} (h : EtaleLocally p x Q)
    (hQR : ∀ (t : 𝓐) (ρ : t ⟶ x), Q t ρ → R (P.F.obj t) (P.F.map ρ)) : EtaleLocally p₁ (P.F.obj x) R := fun q ↦ by
  obtain ⟨v, κ, hκ, ⟨q', hq'⟩, hv⟩ := h ((P.E x).hom.left q)
  have h₁ : (p₁.map (P.F.map κ)).left = (P.E v).hom.left ≫ (p.map κ).left ≫ (P.E x).inv.left := by
    rw [P.map_F]
    rfl
  refine ⟨P.F.obj v, P.F.map κ, etale_left_of_eq (P.E v) (P.E x) (P.map_F κ) hκ, ⟨(P.E v).inv.left q', ?_⟩, hQR v κ hv⟩
  have h₂ : (P.E v).hom.left ((P.E v).inv.left q') = q' := left_hom_inv_apply (P.E v) q'
  rw [h₁, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, h₂, hq']
  exact left_hom_inv_apply (P.E x).symm q

variable (P P₁ P₂ a) in
/-- Condition a) of XIII 1.10.2, for the objects over étale `X`-schemes. -/
def IsExactDiagramEtale : Prop :=
  ∀ ⦃x y : 𝓐⦄, Etale (p.obj x).hom → Etale (p.obj y).hom → ∀ φ : P.F.obj x ⟶ P.F.obj y, P₁.F.map φ ≫ a.hom.app y = a.hom.app x ≫ P₂.F.map φ →
    ∃! ψ : x ⟶ y, P.F.map ψ = φ

variable (hp : p.IsFiberedInGroupoids) (hp₁ : p₁.IsFiberedInGroupoids) (hp₂ : p₂.IsFiberedInGroupoids) (h : IsExactDiagramEtale P P₁ P₂ a)

include h in
lemma IsExactDiagramEtale.map_injective {x y : 𝓐} (hx : Etale (p.obj x).hom) (hy : Etale (p.obj y).hom) {φ ψ : x ⟶ y} (e : P.F.map φ = P.F.map ψ) : φ = ψ :=
  (h hx hy (P.F.map ψ) (a.hom.naturality ψ)).unique e rfl

include hp hp₁ h in
/-- The first functor is faithful. -/
theorem map_injective_of_etale (H : IsEtalePrestack p) (HF : IsFullUnder (𝟙 X) p) (HE : IsEssSurjUnder (𝟙 X) p) (H₁ : IsFaithfulUnder (𝟙 X) p₁)
    {x y : 𝓐} {φ ψ : x ⟶ y} (e : P.F.map φ = P.F.map ψ) : φ = ψ := by
  have hbase : p.map φ = p.map ψ := by
    have h₁ := congrArg p₁.map e
    rw [P.map_F, P.map_F] at h₁
    exact (cancel_mono (P.E y).inv).1 ((cancel_epi (P.E x).hom).1 h₁)
  refine H.ext φ ψ hbase ?_
  -- an étale object near `y`, and one near `x`
  refine ((HE (etaleOverBaseChange_id (p.obj y))).pullback hp φ).trans ?_
  rintro t ρ - ⟨v, κ, ω, ⟨y₀, hy₀, ⟨σ⟩⟩, hω⟩
  refine (HE (etaleOverBaseChange_id (p.obj t))).trans ?_
  rintro t₁ ρ₁ - ⟨x₀, hx₀, ⟨τ⟩⟩
  -- the second arrow also goes to `v`
  obtain ⟨ω', ⟨hω', hω''⟩, -⟩ := hp.unique_lift κ (ρ ≫ ψ) (p.map ω) (by rw [← p.map_comp, hω, p.map_comp, p.map_comp, hbase])
  have hPω : P.F.map ω = P.F.map ω' := by
    refine hom_ext_of_groupoid hp₁ (P.F.map κ) ?_ ?_
    · rw [P.map_F, P.map_F, hω']
    · rw [← P.F.map_comp, ← P.F.map_comp, hω, hω'', P.F.map_comp, P.F.map_comp, e]
  -- the arrows come from étale objects
  refine (HF hx₀ hy₀ τ (ρ₁ ≫ ω ≫ σ) (etaleOverBaseChange_id _)).trans ?_
  rintro t₂ ρ₂ - ⟨z, i, j, ζ, hz, hi, hj⟩
  refine (HF hz hy₀ ζ (ρ₂ ≫ ρ₁ ≫ ω' ≫ σ) (etaleOverBaseChange_id _)).trans ?_
  rintro t₃ ρ₃ - ⟨z', i', j', ζ', hz', hi', hj'⟩
  have h₁ : P.F.map ζ' ≫ P.F.map (i' ≫ j) = P.F.map ζ' ≫ P.F.map j' := by
    rw [← P.F.map_comp, ← P.F.map_comp, hj', reassoc_of% hi', hj]
    simp only [P.F.map_comp, hPω]
  refine (P.etaleLocally hp hp₁ (H₁.of_ne hp₁ (P.F.map (i' ≫ j)) (P.F.map j') (P.etale_hom hz') (P.etale_hom hy₀) (P.F.map ζ')
    (etaleOverBaseChange_id _) h₁)).mono ?_
  rintro t₄ ρ₄ ⟨s, σ', k, ⟨z₁, i₁, ω₁, hz₁, hi₁, hω₁⟩, hρ⟩
  obtain ⟨z'', i'', m, him, ⟨ε⟩⟩ := P.exists_lift hp hp₁ i₁
  obtain ⟨ζ'', hζ'', -⟩ := P.exists_hom hp hp₁ i'' (ρ₄ ≫ ζ') (k.hom ≫ ω₁ ≫ m.inv) (by
    rw [him, Category.assoc, Category.assoc, m.inv_hom_id_assoc, hω₁, P.F.map_comp, hρ, Category.assoc])
  have h₂ : i'' ≫ i' ≫ j = i'' ≫ j' := by
    refine h.map_injective (etale_hom_of_iso ε hz₁) hy₀ ?_
    rw [P.F.map_comp i'', P.F.map_comp i'', him, Category.assoc, Category.assoc, hi₁]
  -- the two arrows to `y₀` agree
  have h₃ : ρ₄ ≫ ρ₃ ≫ ρ₂ ≫ ρ₁ ≫ ω ≫ σ = ρ₄ ≫ ρ₃ ≫ ρ₂ ≫ ρ₁ ≫ ω' ≫ σ := by
    rw [← hj', ← hj, ← reassoc_of% hi', ← reassoc_of% hζ'', ← reassoc_of% hζ'', h₂]
  have h₄ : ρ₄ ≫ ρ₃ ≫ ρ₂ ≫ ρ₁ ≫ ω = ρ₄ ≫ ρ₃ ≫ ρ₂ ≫ ρ₁ ≫ ω' :=
    hom_ext_of_groupoid hp σ (by simp only [p.map_comp, hω']) (by simpa using h₃)
  have h₅ := congrArg (· ≫ κ) h₄
  simp only [Category.assoc, hω, hω''] at h₅
  simpa using h₅

include hp hp₁ hp₂ h in
/-- **XIII 1.10.4**, for inverse images, condition a): if the diagram is exact for the objects over étale `X`-schemes, then it is exact for all objects. -/
theorem isExactDiagram_of_etale (ha : ∀ x, IsVertical (P.comp P₁) (P.comp P₂) (a.hom.app x)) (H : IsEtalePrestack p) (Hp₁ : IsEtalePrestack p₁)
    (HF : IsFullUnder (𝟙 X) p) (HE : IsEssSurjUnder (𝟙 X) p) (H₁ : IsFaithfulUnder (𝟙 X) p₁) (H₁' : IsFullUnder (𝟙 X) p₁) (H₂ : IsFaithfulUnder (𝟙 X) p₂) :
    IsExactDiagram P.F P₁.F P₂.F a := by
  intro x y φ hφ
  have hna {v w : 𝓐} (φ : v ⟶ w) : P₁.F.map (P.F.map φ) ≫ a.hom.app w = a.hom.app v ≫ P₂.F.map (P.F.map φ) := a.hom.naturality φ
  have hinj {x y : 𝓐} {φ ψ : x ⟶ y} (e : P.F.map φ = P.F.map ψ) : φ = ψ := map_injective_of_etale hp hp₁ h H HF HE H₁ e
  -- the arrow exists locally
  have hloc : EtaleLocally p x fun t ρ ↦ ∃ α : t ⟶ y, P.F.map α = P.F.map ρ ≫ φ := by
    have hy : EtaleLocally p₁ (P.F.obj y) fun s σ ↦ ∃ (v : 𝓐) (κ : v ⟶ y) (χ : s ⟶ P.F.obj v) (y₀ : 𝓐), Etale (p.obj y₀).hom ∧ Nonempty (v ⟶ y₀) ∧
        χ ≫ P.F.map κ = σ :=
      P.etaleLocally_image (HE (etaleOverBaseChange_id (p.obj y))) fun v κ ⟨y₀, hy₀, hv⟩ ↦ ⟨v, κ, 𝟙 _, y₀, hy₀, hv, Category.id_comp _⟩
    refine (P.etaleLocally hp hp₁ (hy.pullback hp₁ φ)).trans ?_
    rintro t ρ - ⟨s, σ, k, ⟨s', σ', ω, ⟨v, κ, χ, y₀, hy₀, ⟨σ₀⟩, hχ⟩, hω⟩, hρ⟩
    let χ₀ : P.F.obj t ⟶ P.F.obj v := k.hom ≫ ω ≫ χ
    have hχ₀ : χ₀ ≫ P.F.map κ = P.F.map ρ ≫ φ := by
      simp only [χ₀, Category.assoc]
      rw [hχ, hω, hρ, Category.assoc]
    refine (HE (etaleOverBaseChange_id (p.obj t))).trans ?_
    rintro t₁ ρ₁ - ⟨x₀, hx₀, ⟨τ⟩⟩
    -- the arrow between the images comes from étale objects
    obtain ⟨χ₁, hχd⟩ : ∃ χ₁ : P.F.obj t₁ ⟶ P.F.obj y₀, χ₁ = P.F.map ρ₁ ≫ χ₀ ≫ P.F.map σ₀ := ⟨_, rfl⟩
    refine (P.etaleLocally hp hp₁ (H₁' (P.etale_hom hx₀) (P.etale_hom hy₀) (P.F.map τ) χ₁ (etaleOverBaseChange_id _))).trans ?_
    rintro t₂ ρ₂ - ⟨s₂, σ₂, k₂, ⟨z₁, i₁, j₁, ω₁, hz₁, hi₁, hj₁⟩, hρ₂⟩
    obtain ⟨z, i, m, hi, ⟨ε⟩⟩ := P.exists_lift hp hp₁ i₁
    have hz : Etale (p.obj z).hom := etale_hom_of_iso ε hz₁
    let j : P.F.obj z ⟶ P.F.obj y₀ := m.hom ≫ j₁
    obtain ⟨ζ, hζ, hζ'⟩ := P.exists_hom hp hp₁ i (ρ₂ ≫ τ) (k₂.hom ≫ ω₁ ≫ m.inv) (by
      rw [hi, Category.assoc, Category.assoc, m.inv_hom_id_assoc, hi₁, P.F.map_comp, hρ₂, Category.assoc])
    have hζj : P.F.map ζ ≫ j = P.F.map ρ₂ ≫ χ₁ := by
      rw [hζ', Category.assoc, Category.assoc, m.inv_hom_id_assoc, hj₁, hρ₂, Category.assoc]
    -- the two images of `χ₀` agree
    have hχa : P₁.F.map χ₀ ≫ a.hom.app v = a.hom.app t ≫ P₂.F.map χ₀ := by
      refine hom_ext_of_groupoid hp₂ (P₂.F.map (P.F.map κ)) ?_ ?_
      · rw [p₂.map_comp, p₂.map_comp, map_of_isVertical_comp (ha v), map_of_isVertical_comp (ha t), P₁.map_F, P₂.map_F]
        simp only [Category.assoc, Iso.inv_hom_id_assoc]
      · rw [Category.assoc, ← hna, ← Category.assoc, ← P₁.F.map_comp, hχ₀, Category.assoc, ← P₂.F.map_comp, hχ₀, P₁.F.map_comp, Category.assoc, hφ,
          ← Category.assoc, hna, Category.assoc, P₂.F.map_comp]
    have hχ₁ : P₁.F.map χ₁ ≫ a.hom.app y₀ = a.hom.app t₁ ≫ P₂.F.map χ₁ := by
      rw [hχd]
      simp only [P₁.F.map_comp, P₂.F.map_comp, Category.assoc]
      rw [hna, ← Category.assoc (P₁.F.map χ₀), hχa, Category.assoc, ← Category.assoc, hna, Category.assoc]
    let Q := P.comp P₁
    have h₂ := H₂.of_ne hp₂ (P₁.F.map j ≫ a.hom.app y₀) (a.hom.app z ≫ P₂.F.map j) (Q.etale_hom hz) ((P.comp P₂).etale_hom hy₀) (P₁.F.map (P.F.map ζ))
      (Q.etaleOverBaseChange (etaleOverBaseChange_id (p.obj t₂))) (by
        have e₁ : P₁.F.map (P.F.map ζ) ≫ P₁.F.map j = P₁.F.map (P.F.map ρ₂) ≫ P₁.F.map χ₁ := by rw [← P₁.F.map_comp, hζj, P₁.F.map_comp]
        have e₂ : P₂.F.map (P.F.map ζ) ≫ P₂.F.map j = P₂.F.map (P.F.map ρ₂) ≫ P₂.F.map χ₁ := by rw [← P₂.F.map_comp, hζj, P₂.F.map_comp]
        rw [reassoc_of% e₁, hχ₁, ← Category.assoc, hna, Category.assoc, ← e₂, ← Category.assoc, ← hna, Category.assoc])
    refine (Q.etaleLocally hp hp₂ h₂).mono ?_
    rintro t₃ ρ₃ ⟨s₃, σ₃, k₃, ⟨z₂, i₂, ω₂, hz₂, hi₂, hω₂⟩, hρ₃⟩
    obtain ⟨z', i', m₂, hi', ⟨ε'⟩⟩ := Q.exists_lift hp hp₂ i₂
    have hi'₂ : P₁.F.map (P.F.map i') = m₂.hom ≫ i₂ := hi'
    obtain ⟨ζ₂, hζ₂, -⟩ := Q.exists_hom hp hp₂ i' (ρ₃ ≫ ζ) (k₃.hom ≫ ω₂ ≫ m₂.inv) (by
      rw [hi', Category.assoc, Category.assoc, m₂.inv_hom_id_assoc, hω₂, Q.F.map_comp, hρ₃, Category.assoc]
      rfl)
    obtain ⟨ψ, hψ, -⟩ := h (etale_hom_of_iso ε' hz₂) hy₀ (P.F.map i' ≫ j) (by
      have h₃ : P₁.F.map (P.F.map i') ≫ P₁.F.map j ≫ a.hom.app y₀ = P₁.F.map (P.F.map i') ≫ a.hom.app z ≫ P₂.F.map j := by
        rw [hi'₂, Category.assoc, Category.assoc, hi₂]
      rw [P₁.F.map_comp, P₂.F.map_comp, Category.assoc, h₃, ← Category.assoc, hna, Category.assoc])
    -- the arrow to `y₀`, then to `v`
    have hγ : P.F.map (ζ₂ ≫ ψ) = (P.F.map (ρ₃ ≫ ρ₂ ≫ ρ₁) ≫ χ₀) ≫ P.F.map σ₀ := by
      rw [P.F.map_comp, hψ, ← Category.assoc, ← P.F.map_comp, hζ₂, P.F.map_comp, Category.assoc, hζj]
      simp only [hχd, P.F.map_comp, Category.assoc]
    obtain ⟨α, -, hα⟩ := P.exists_hom hp hp₁ σ₀ (ζ₂ ≫ ψ) (P.F.map (ρ₃ ≫ ρ₂ ≫ ρ₁) ≫ χ₀) hγ.symm
    refine ⟨α ≫ κ, ?_⟩
    rw [P.F.map_comp, hα, Category.assoc, hχ₀]
    simp only [P.F.map_comp, Category.assoc]
  -- the arrow is glued
  let b : p.obj x ⟶ p.obj y := (P.E x).inv ≫ p₁.map φ ≫ (P.E y).hom
  have hb {t : 𝓐} {ρ : t ⟶ x} {α : t ⟶ y} (hα : P.F.map α = P.F.map ρ ≫ φ) : p.map α = p.map ρ ≫ b := by
    have h₁ := congrArg p₁.map hα
    rw [p₁.map_comp, P.map_F, P.map_F] at h₁
    rw [← cancel_epi (P.E t).hom, ← cancel_mono (P.E y).inv]
    simpa [b] using h₁
  obtain ⟨β, hβ, hβ'⟩ := H.glue b (fun t ρ ↦ ∃ α : t ⟶ y, P.F.map α = P.F.map ρ ≫ φ) (fun t ρ h ↦ h.choose) hloc (fun t ρ h ↦ hb h.choose_spec)
    (fun t t' ρ ρ' h h' s k k' hkk' ↦ hinj (by
      rw [P.F.map_comp, P.F.map_comp, h.choose_spec, h'.choose_spec, ← Category.assoc, ← Category.assoc, ← P.F.map_comp, ← P.F.map_comp, hkk']))
  have hPβ : P.F.map β = φ := by
    refine Hp₁.ext _ _ ?_ (P.etaleLocally_image hloc fun t ρ hρ ↦ ?_)
    · rw [P.map_F, hβ]
      simp [b]
    · rw [← P.F.map_comp, hβ' t ρ hρ, hρ.choose_spec]
  exact ⟨β, hPβ, fun ψ hψ ↦ hinj (hψ.trans hPβ.symm)⟩

end Exact

section Stack

variable {𝓕 : Type w} [Category.{u} 𝓕]

/-- Objects over the members `x i` of an étale covering of `T` can be glued, if they agree on the overlaps. The relation `R α β` says that the arrows `α : t ⟶ x i` and
`β : t ⟶ x j` agree. -/
structure IsEtaleStack (p : 𝓕 ⥤ Over X) : Prop extends IsEtalePrestack p where
  effective ⦃T : Over X⦄ ⦃I : Type u⦄ (x : I → 𝓕) (g : ∀ i, p.obj (x i) ⟶ T) (hg : ∀ i, Etale (g i).left) (hcov : ∀ y : T.left, ∃ i, y ∈ Set.range (g i).left)
    (R : ∀ (t : 𝓕) (i j : I), (t ⟶ x i) → (t ⟶ x j) → Prop) (hbase : ∀ t i j α β, R t i j α β → p.map α ≫ g i = p.map β ≫ g j)
    (hexists : ∀ (t : 𝓕) (i j : I) (α : t ⟶ x i) (c : p.obj t ⟶ p.obj (x j)), p.map α ≫ g i = c ≫ g j → ∃ β : t ⟶ x j, p.map β = c ∧ R t i j α β)
    (hunique : ∀ t i j α β β', R t i j α β → R t i j α β' → p.map β = p.map β' → β = β') (hrefl : ∀ t i α, R t i i α α)
    (hsymm : ∀ t i j α β, R t i j α β → R t j i β α) (htrans : ∀ t i j k α β γ, R t i j α β → R t j k β γ → R t i k α γ)
    (hprecomp : ∀ (t t' : 𝓕) (κ : t' ⟶ t) i j α β, R t i j α β → R t' i j (κ ≫ α) (κ ≫ β)) :
    ∃ (x₀ : 𝓕) (e : p.obj x₀ ≅ T) (α : ∀ i, x i ⟶ x₀), (∀ i, p.map (α i) ≫ e.hom = g i) ∧ ∀ t i j β γ, R t i j β γ → β ≫ α i = γ ≫ α j

end Stack

section ExactOver

variable {𝓐 : Type w} [Category.{u} 𝓐] {𝓐₁ : Type w₁} [Category.{u} 𝓐₁] {𝓐₂ : Type w₂} [Category.{u} 𝓐₂] {𝓐₃ : Type w₃} [Category.{v₃} 𝓐₃]
  {p : 𝓐 ⥤ Over X} {p₁ : 𝓐₁ ⥤ Over X} {p₂ : 𝓐₂ ⥤ Over X} {p₃ : 𝓐₃ ⥤ Over X}
  {P : FunctorOver p p₁} {P₁ P₂ : FunctorOver p₁ p₂} {a : P.F ⋙ P₁.F ≅ P.F ⋙ P₂.F} {P₁₂ P₂₃ P₃₁ : FunctorOver p₂ p₃} {a₁ : P₂.F ⋙ P₃₁.F ≅ P₁.F ⋙ P₁₂.F}
  {a₂ : P₂.F ⋙ P₁₂.F ≅ P₁.F ⋙ P₂₃.F} {a₃ : P₂.F ⋙ P₂₃.F ≅ P₁.F ⋙ P₃₁.F}

variable (P P₁ P₂ a P₁₂ P₂₃ P₃₁ a₁ a₂ a₃) in
/-- **XIII 1.10.2**, for the objects over étale `X`-schemes. -/
def IsExactOverEtale : Prop :=
  IsExactDiagramEtale P P₁ P₂ a ∧
    ∀ (x₁ : 𝓐₁) (u : P₁.F.obj x₁ ⟶ P₂.F.obj x₁), Etale (p₁.obj x₁).hom → IsVertical P₁ P₂ u → cocycle a₁ a₂ a₃ u = 𝟙 _ →
      ∃ (x : 𝓐) (i : P.F.obj x ≅ x₁), P₁.F.map i.hom ≫ u = a.hom.app x ≫ P₂.F.map i.hom

variable (hp : p.IsFiberedInGroupoids) (hp₁ : p₁.IsFiberedInGroupoids) (hp₂ : p₂.IsFiberedInGroupoids) (hp₃ : p₃.IsFiberedInGroupoids)
  (h : IsExactOverEtale P P₁ P₂ a P₁₂ P₂₃ P₃₁ a₁ a₂ a₃) (ha : ∀ x, IsVertical (P.comp P₁) (P.comp P₂) (a.hom.app x)) (ha₁ : ∀ x, IsVertical (P₂.comp P₃₁) (P₁.comp P₁₂) (a₁.hom.app x))
  (ha₂ : ∀ x, IsVertical (P₂.comp P₁₂) (P₁.comp P₂₃) (a₂.hom.app x)) (ha₃ : ∀ x, IsVertical (P₂.comp P₂₃) (P₁.comp P₃₁) (a₃.hom.app x))

include ha₁ ha₂ ha₃ in
lemma map_cocycle_eq_id {w₁ : 𝓐₁} {u : P₁.F.obj w₁ ⟶ P₂.F.obj w₁} (hu : IsVertical P₁ P₂ u) : p₃.map (cocycle a₁ a₂ a₃ u) = 𝟙 _ := by
  have h₃ : p₂.map u = (P₁.E w₁).hom ≫ (P₂.E w₁).inv := hu
  unfold cocycle
  simp only [p₃.map_comp]
  rw [map_of_isVertical_comp' (ha₁ w₁), map_of_isVertical_comp' (ha₂ w₁), map_of_isVertical_comp' (ha₃ w₁), P₂₃.map_F, P₃₁.map_F, P₁₂.map_F, h₃]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Iso.inv_hom_id, Category.comp_id, Category.id_comp,
      Iso.trans_hom, Iso.symm_hom]

include hp hp₁ hp₂ hp₃ h ha ha₁ ha₂ ha₃ in
/-- Condition b) of 1.10.2 holds locally. -/
lemma etaleLocally_exists_of_etale (HE₁ : IsEssSurjUnder (𝟙 X) p₁) (H₂ : IsFullUnder (𝟙 X) p₂) (H₃ : IsFaithfulUnder (𝟙 X) p₃) {x₁ : 𝓐₁}
    {u : P₁.F.obj x₁ ⟶ P₂.F.obj x₁} (hu : IsVertical P₁ P₂ u) (hc : cocycle a₁ a₂ a₃ u = 𝟙 _) :
    EtaleLocally p₁ x₁ fun s σ ↦ ∃ (t : 𝓐) (k : P.F.obj t ≅ s), P₁.F.map (k.hom ≫ σ) ≫ u = a.hom.app t ≫ P₂.F.map (k.hom ≫ σ) := by
  -- the restrictions of `u`
  have hres {s : 𝓐₁} (σ : s ⟶ x₁) : ∃ u' : P₁.F.obj s ⟶ P₂.F.obj s, IsVertical P₁ P₂ u' ∧ u' ≫ P₂.F.map σ = P₁.F.map σ ≫ u := hu.exists_restrict hp₂ σ
  have hcres {s : 𝓐₁} (σ : s ⟶ x₁) {u' : P₁.F.obj s ⟶ P₂.F.obj s} (hv : IsVertical P₁ P₂ u') (hu' : u' ≫ P₂.F.map σ = P₁.F.map σ ≫ u) :
      cocycle a₁ a₂ a₃ u' = 𝟙 _ := by
    refine hom_ext_of_groupoid hp₃ (P₂₃.F.map (P₁.F.map σ)) (by rw [map_cocycle_eq_id ha₁ ha₂ ha₃ hv, p₃.map_id]) ?_
    rw [cocycle_naturality σ hu', hc, Category.comp_id, Category.id_comp]
  refine (HE₁ (etaleOverBaseChange_id (p₁.obj x₁))).trans ?_
  rintro s σ - ⟨x₀, hx₀, ⟨τ⟩⟩
  obtain ⟨us, husv, hus⟩ := hres σ
  have h₂ := H₂.vertical hp₂ (x := P₁.F.obj x₀) (y := P₂.F.obj x₀) (P₁.E x₀ ≪≫ (P₂.E x₀).symm) (P₁.etale_hom hx₀) (P₂.etale_hom hx₀)
    (t := P₁.F.obj s) (P₁.F.map τ) (us ≫ P₂.F.map τ) (etaleOverBaseChange_id _) (by
      have h₃ : p₂.map us = (P₁.E s).hom ≫ (P₂.E s).inv := husv
      rw [p₂.map_comp, h₃, P₁.map_F, P₂.map_F]
      simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Iso.inv_hom_id, Category.comp_id, Category.id_comp,
        Iso.trans_hom, Iso.symm_hom])
  refine (P₁.etaleLocally hp₁ hp₂ h₂).trans ?_
  rintro s₂ ρ₂ - ⟨r₂, σ₂, k₂, ⟨z₂, i₂, j₂, ω₂, hz₂, hi₂, hj₂, hv⟩, hρ₂⟩
  obtain ⟨y₁, θ, m, hθ, ⟨ε⟩⟩ := P₁.exists_lift hp₁ hp₂ i₂
  have hy₁ : Etale (p₁.obj y₁).hom := etale_hom_of_iso ε hz₂
  obtain ⟨u₁, hu₁, hu₁'⟩ : ∃ u₁ : P₁.F.obj y₁ ⟶ P₂.F.obj y₁, IsVertical P₁ P₂ u₁ ∧ u₁ ≫ P₂.F.map θ = m.hom ≫ j₂ := by
    obtain ⟨u₁, ⟨h₃, h₄⟩, -⟩ := hp₂.unique_lift (P₂.F.map θ) (m.hom ≫ j₂) ((P₁.E y₁).hom ≫ (P₂.E y₁).inv) (by
      have h₅ := congrArg p₂.map hθ
      rw [p₂.map_comp, P₁.map_F] at h₅
      rw [p₂.map_comp, ← hv, ← reassoc_of% h₅, P₂.map_F]
      simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Iso.inv_hom_id, Category.comp_id, Category.id_comp,
        Iso.trans_hom, Iso.symm_hom])
    exact ⟨u₁, h₃, h₄⟩
  obtain ⟨τ₂, hτ₂, hτ₂'⟩ := P₁.exists_hom hp₁ hp₂ θ (ρ₂ ≫ τ) (k₂.hom ≫ ω₂ ≫ m.inv) (by
    rw [hθ, Category.assoc, Category.assoc, m.inv_hom_id_assoc, hi₂, P₁.F.map_comp, hρ₂, Category.assoc])
  obtain ⟨us₂, hus₂v, hus₂⟩ := hres (ρ₂ ≫ σ)
  have hρus : us₂ ≫ P₂.F.map ρ₂ = P₁.F.map ρ₂ ≫ us := by
    refine hom_ext_of_groupoid hp₂ (P₂.F.map σ) ?_ ?_
    · have e₁ : p₂.map us = (P₁.E s).hom ≫ (P₂.E s).inv := husv
      have e₂ : p₂.map us₂ = (P₁.E s₂).hom ≫ (P₂.E s₂).inv := hus₂v
      rw [p₂.map_comp, p₂.map_comp, e₁, e₂, P₁.map_F, P₂.map_F]
      simp only [Category.assoc, Iso.inv_hom_id_assoc]
    · rw [Category.assoc, ← P₂.F.map_comp, hus₂, Category.assoc, hus, P₁.F.map_comp, Category.assoc]
  have hcomp : us₂ ≫ P₂.F.map τ₂ = P₁.F.map τ₂ ≫ u₁ := by
    refine hom_ext_of_groupoid hp₂ (P₂.F.map θ) ?_ ?_
    · have e₁ : p₂.map u₁ = (P₁.E y₁).hom ≫ (P₂.E y₁).inv := hu₁
      have e₂ : p₂.map us₂ = (P₁.E s₂).hom ≫ (P₂.E s₂).inv := hus₂v
      rw [p₂.map_comp, p₂.map_comp, e₁, e₂, P₁.map_F, P₂.map_F]
      simp only [Category.assoc, Iso.inv_hom_id_assoc]
    · rw [Category.assoc, ← P₂.F.map_comp, hτ₂, P₂.F.map_comp, reassoc_of% hρus, Category.assoc, hu₁', hτ₂', Category.assoc, Category.assoc, m.inv_hom_id_assoc,
        hj₂, hρ₂, Category.assoc]
  -- the cocycle condition
  have hcus₂ := hcres (ρ₂ ≫ σ) hus₂v hus₂
  have h₃ := H₃ (cocycle a₁ a₂ a₃ u₁) (𝟙 _) ((P₁.comp P₂₃).etale_hom hy₁) ((P₁.comp P₂₃).etale_hom hy₁)
    (by rw [map_cocycle_eq_id ha₁ ha₂ ha₃ hu₁, p₃.map_id]) (P₂₃.F.map (P₁.F.map τ₂)) (etaleOverBaseChange_id _) (by
      rw [← cocycle_naturality τ₂ hcomp, hcus₂, Category.id_comp, Category.comp_id])
  refine ((P₁.comp P₂₃).etaleLocally hp₁ hp₃ h₃).mono ?_
  rintro s₃ ρ₃ ⟨r₃, σ₃, k₃, ⟨z₃, i₃, ω₃, hz₃, hi₃, hω₃⟩, hρ₃⟩
  obtain ⟨w₁, θ', m', hθ', ⟨ε'⟩⟩ := (P₁.comp P₂₃).exists_lift hp₁ hp₃ i₃
  have hw₁ : Etale (p₁.obj w₁).hom := etale_hom_of_iso ε' hz₃
  have hρ₃' : P₂₃.F.map (P₁.F.map ρ₃) = k₃.hom ≫ σ₃ := hρ₃
  have hθ'' : P₂₃.F.map (P₁.F.map θ') = m'.hom ≫ i₃ := hθ'
  obtain ⟨τ₃, hτ₃, -⟩ := (P₁.comp P₂₃).exists_hom hp₁ hp₃ θ' (ρ₃ ≫ τ₂) (k₃.hom ≫ ω₃ ≫ m'.inv) (by
    change _ ≫ P₂₃.F.map (P₁.F.map θ') = P₂₃.F.map (P₁.F.map (ρ₃ ≫ τ₂))
    rw [hθ'', Category.assoc, Category.assoc, m'.inv_hom_id_assoc, hω₃, P₁.F.map_comp, P₂₃.F.map_comp, hρ₃', Category.assoc])
  obtain ⟨u', huv, hu''⟩ := hu₁.exists_restrict hp₂ θ'
  have hcoc : cocycle a₁ a₂ a₃ u' = 𝟙 _ := by
    refine hom_ext_of_groupoid hp₃ (P₂₃.F.map (P₁.F.map θ')) (by rw [map_cocycle_eq_id ha₁ ha₂ ha₃ huv, p₃.map_id]) ?_
    rw [cocycle_naturality θ' hu'', Category.id_comp, hθ'', Category.assoc, hi₃, Category.comp_id]
  obtain ⟨x, i, hi⟩ := h.2 w₁ u' hw₁ huv hcoc
  -- the object over `s₃`
  obtain ⟨t, j, k, hj, -⟩ := P.exists_lift hp hp₁ (τ₃ ≫ i.inv)
  refine ⟨t, k, ?_⟩
  obtain ⟨us₃, hus₃v, hus₃⟩ := hres (ρ₃ ≫ ρ₂ ≫ σ)
  have hρus₃ : us₃ ≫ P₂.F.map τ₃ = P₁.F.map τ₃ ≫ u' := by
    have e₁ : p₂.map us₃ = (P₁.E s₃).hom ≫ (P₂.E s₃).inv := hus₃v
    have e₂ : p₂.map us₂ = (P₁.E s₂).hom ≫ (P₂.E s₂).inv := hus₂v
    have e₃ : p₂.map u' = (P₁.E w₁).hom ≫ (P₂.E w₁).inv := huv
    have e₄ : us₃ ≫ P₂.F.map ρ₃ = P₁.F.map ρ₃ ≫ us₂ := by
      refine hom_ext_of_groupoid hp₂ (P₂.F.map (ρ₂ ≫ σ)) ?_ ?_
      · rw [p₂.map_comp, p₂.map_comp, e₁, e₂, P₁.map_F, P₂.map_F]
        simp only [Category.assoc, Iso.inv_hom_id_assoc]
      · rw [Category.assoc, ← P₂.F.map_comp, hus₃, Category.assoc, hus₂, P₁.F.map_comp, Category.assoc]
    refine hom_ext_of_groupoid hp₂ (P₂.F.map θ') ?_ ?_
    · rw [p₂.map_comp, p₂.map_comp, e₁, e₃, P₁.map_F, P₂.map_F]
      simp only [Category.assoc, Iso.inv_hom_id_assoc]
    · rw [Category.assoc, ← P₂.F.map_comp, hτ₃, P₂.F.map_comp, reassoc_of% e₄, hcomp, Category.assoc, hu'', ← Category.assoc, ← Category.assoc,
        ← P₁.F.map_comp, ← P₁.F.map_comp, hτ₃]
  have hna {v w : 𝓐} (φ : v ⟶ w) : P₁.F.map (P.F.map φ) ≫ a.hom.app w = a.hom.app v ≫ P₂.F.map (P.F.map φ) := a.hom.naturality φ
  have hji : P.F.map j ≫ i.hom = k.hom ≫ τ₃ := by rw [hj, Category.assoc, Category.assoc, i.inv_hom_id, Category.comp_id]
  have e₅ : P₁.F.map k.hom ≫ us₃ = a.hom.app t ≫ P₂.F.map k.hom := by
    refine hom_ext_of_groupoid hp₂ (P₂.F.map τ₃) ?_ ?_
    · have e₁ : p₂.map us₃ = (P₁.E s₃).hom ≫ (P₂.E s₃).inv := hus₃v
      rw [p₂.map_comp, p₂.map_comp, e₁, map_of_isVertical_comp (ha t), P₁.map_F, P₂.map_F]
      simp only [Category.assoc, Iso.inv_hom_id_assoc]
    · rw [Category.assoc, hρus₃, ← Category.assoc, ← P₁.F.map_comp, ← hji, P₁.F.map_comp, Category.assoc, hi, ← Category.assoc, hna, Category.assoc,
        ← P₂.F.map_comp, hji, P₂.F.map_comp, Category.assoc]
  rw [show (ρ₃ ≫ ρ₂) ≫ σ = ρ₃ ≫ ρ₂ ≫ σ from Category.assoc _ _ _, P₁.F.map_comp, Category.assoc, ← hus₃, reassoc_of% e₅]
  simp only [P₂.F.map_comp]

include hp hp₁ hp₂ hp₃ h ha ha₁ ha₂ ha₃ in
/-- **XIII 1.10.4**, for inverse images: let `Φ ⟶ Φ₁ ⇉ Φ₂ ⇶ Φ₃` be a diagram of stacks over all `X`-schemes, which come from the étale site of `X`. If it is exact for the
objects over étale `X`-schemes, then it is exact for all objects. (So the inverse image of an exact diagram, by any `X' ⟶ X`, is exact. The stacks are fibred in
groupoids.) -/
theorem isExactOver_of_etale (H : IsEtaleStack p) (Hp₁ : IsEtalePrestack p₁) (Hp₂ : IsEtalePrestack p₂) (HF : IsFullUnder (𝟙 X) p) (HE : IsEssSurjUnder (𝟙 X) p)
    (H₁ : IsFaithfulUnder (𝟙 X) p₁) (H₁' : IsFullUnder (𝟙 X) p₁) (HE₁ : IsEssSurjUnder (𝟙 X) p₁) (H₂ : IsFaithfulUnder (𝟙 X) p₂) (H₂' : IsFullUnder (𝟙 X) p₂)
    (H₃ : IsFaithfulUnder (𝟙 X) p₃) : IsExactOver P P₁ P₂ a P₁₂ P₂₃ P₃₁ a₁ a₂ a₃ := by
  have hA := isExactDiagram_of_etale hp hp₁ hp₂ h.1 ha H.toIsEtalePrestack Hp₁ HF HE H₁ H₁' H₂
  have hinj {x y : 𝓐} {φ ψ : x ⟶ y} (e : P.F.map φ = P.F.map ψ) : φ = ψ := map_injective_of_isExactDiagram hA e
  have hna {v w : 𝓐} (φ : v ⟶ w) : P₁.F.map (P.F.map φ) ≫ a.hom.app w = a.hom.app v ≫ P₂.F.map (P.F.map φ) := a.hom.naturality φ
  refine ⟨hA, fun x₁ u hu hc ↦ ?_⟩
  -- the local objects
  have hloc := etaleLocally_exists_of_etale hp hp₁ hp₂ hp₃ h ha ha₁ ha₂ ha₃ HE₁ H₂' H₃ hu hc
  choose s σ hσ hcov t k hk using hloc
  let ι (i : (p₁.obj x₁).left) : P.F.obj (t i) ⟶ x₁ := (k i).hom ≫ σ i
  have hι (i) : P₁.F.map (ι i) ≫ u = a.hom.app (t i) ≫ P₂.F.map (ι i) := hk i
  let g (i : (p₁.obj x₁).left) : p.obj (t i) ⟶ p₁.obj x₁ := (P.E (t i)).inv ≫ p₁.map (ι i)
  have hbk {v : 𝓐} {i : (p₁.obj x₁).left} (α : v ⟶ t i) : (P.E v).hom ≫ p.map α ≫ g i = p₁.map (P.F.map α ≫ ι i) := by
    rw [p₁.map_comp, P.map_F]
    simp only [g, Category.assoc]
  have hgσ (i) : (g i).left = ((P.E (t i)).symm ≪≫ p₁.mapIso (k i)).hom.left ≫ (p₁.map (σ i)).left := by
    simp only [g, ι]
    rw [p₁.map_comp, Iso.trans_hom, Over.comp_left, Over.comp_left, Over.comp_left, Category.assoc]
    rfl
  let R (v : 𝓐) (i j : (p₁.obj x₁).left) (α : v ⟶ t i) (β : v ⟶ t j) : Prop := P.F.map α ≫ ι i = P.F.map β ≫ ι j
  have hRbase {v : 𝓐} {i j : (p₁.obj x₁).left} {α : v ⟶ t i} {β : v ⟶ t j} (hR : R v i j α β) : p.map α ≫ g i = p.map β ≫ g j := by
    rw [← cancel_epi (P.E v).hom, hbk, hbk]
    exact congrArg p₁.map hR
  have hRunique {v : 𝓐} {i j : (p₁.obj x₁).left} {α : v ⟶ t i} {β β' : v ⟶ t j} (hR : R v i j α β) (hR' : R v i j α β') (hb : p.map β = p.map β') : β = β' := by
    refine hinj (hom_ext_of_groupoid hp₁ (ι j) (by rw [P.map_F, P.map_F, hb]) ?_)
    exact (Eq.symm hR).trans hR'
  have hRexists {v : 𝓐} {i j : (p₁.obj x₁).left} (α : v ⟶ t i) (c : p.obj v ⟶ p.obj (t j)) (hc : p.map α ≫ g i = c ≫ g j) :
      ∃ β : v ⟶ t j, p.map β = c ∧ R v i j α β := by
    obtain ⟨φ, ⟨hφ, hφ'⟩, -⟩ := hp₁.unique_lift (ι j) (P.F.map α ≫ ι i) ((P.E v).hom ≫ c ≫ (P.E (t j)).inv) (by
      rw [← hbk α, hc]
      simp only [g, Category.assoc])
    obtain ⟨β, hβ, -⟩ := hA φ (by
      refine hom_ext_of_groupoid hp₂ (P₂.F.map (ι j)) ?_ ?_
      · rw [p₂.map_comp, p₂.map_comp, map_of_isVertical_comp (ha (t j)), map_of_isVertical_comp (ha v), P₁.map_F, P₂.map_F]
        simp only [Category.assoc, Iso.inv_hom_id_assoc]
      · calc (P₁.F.map φ ≫ a.hom.app (t j)) ≫ P₂.F.map (ι j) = P₁.F.map φ ≫ P₁.F.map (ι j) ≫ u := by rw [Category.assoc, hι]
          _ = P₁.F.map (P.F.map α) ≫ P₁.F.map (ι i) ≫ u := by rw [← Category.assoc, ← P₁.F.map_comp, hφ', P₁.F.map_comp, Category.assoc]
          _ = a.hom.app v ≫ P₂.F.map (P.F.map α) ≫ P₂.F.map (ι i) := by rw [hι, ← Category.assoc, hna, Category.assoc]
          _ = (a.hom.app v ≫ P₂.F.map φ) ≫ P₂.F.map (ι j) := by rw [Category.assoc, ← P₂.F.map_comp, ← P₂.F.map_comp, hφ'])
    refine ⟨β, ?_, ?_⟩
    · have h₁ := congrArg p₁.map hβ
      rw [P.map_F, hφ] at h₁
      exact (cancel_mono (P.E (t j)).inv).1 ((cancel_epi (P.E v).hom).1 h₁)
    · change P.F.map α ≫ ι i = P.F.map β ≫ ι j
      rw [hβ, hφ']
  obtain ⟨x₀, e, α, hα, hαR⟩ := H.effective t g (fun i ↦ by
      have hi := isIso_left ((P.E (t i)).symm ≪≫ p₁.mapIso (k i))
      have := hσ i
      rw [hgσ]
      infer_instance)
    (fun y ↦ by
      obtain ⟨q, hq⟩ := hcov y
      refine ⟨y, ((P.E (t y)).symm ≪≫ p₁.mapIso (k y)).inv.left q, ?_⟩
      rw [hgσ, Scheme.Hom.comp_apply, left_hom_inv_apply, hq])
    R (fun _ _ _ _ _ ↦ hRbase) (fun _ _ _ ↦ hRexists) (fun _ _ _ _ _ _ ↦ hRunique) (fun _ _ _ ↦ rfl) (fun _ _ _ _ _ h ↦ Eq.symm h)
    (fun _ _ _ _ _ _ _ h h' ↦ Eq.trans h h') (fun v v' κ i j β γ hR ↦ by
      change P.F.map (κ ≫ β) ≫ ι i = P.F.map (κ ≫ γ) ≫ ι j
      rw [P.F.map_comp, P.F.map_comp, Category.assoc, Category.assoc]
      exact congrArg (P.F.map κ ≫ ·) hR)
  -- the covering of the glued object
  have hαcov : EtaleLocally p x₀ fun v ρ ↦ ∃ (i : (p₁.obj x₁).left) (hi : v = t i), ρ = eqToHom hi ≫ α i := fun y ↦ by
    obtain ⟨q, hq⟩ := hcov (e.hom.left y)
    have he := isIso_left e
    have h₁ : (p.map (α (e.hom.left y))).left ≫ e.hom.left = (g (e.hom.left y)).left := by rw [← Over.comp_left, hα]
    have h₂ : Etale ((p.map (α (e.hom.left y))).left ≫ e.hom.left) := by
      have hi := isIso_left ((P.E (t (e.hom.left y))).symm ≪≫ p₁.mapIso (k (e.hom.left y)))
      have := hσ (e.hom.left y)
      rw [h₁, hgσ]
      infer_instance
    refine ⟨t (e.hom.left y), α (e.hom.left y), ?_, ⟨((P.E (t (e.hom.left y))).symm ≪≫ p₁.mapIso (k (e.hom.left y))).inv.left q, ?_⟩, e.hom.left y, rfl, ?_⟩
    · have h₃ : (p.map (α (e.hom.left y))).left = ((p.map (α (e.hom.left y))).left ≫ e.hom.left) ≫ inv e.hom.left := by rw [Category.assoc, IsIso.hom_inv_id, Category.comp_id]
      rw [h₃]
      infer_instance
    · apply (Scheme.Hom.homeomorph e.hom.left).injective
      change e.hom.left _ = e.hom.left y
      rw [← Scheme.Hom.comp_apply, h₁, hgσ, Scheme.Hom.comp_apply, left_hom_inv_apply, hq]
    · rw [eqToHom_refl, Category.id_comp]
  -- the arrow to `x₁`
  have key {v : 𝓐₁} {i j : (p₁.obj x₁).left} (κ : v ⟶ P.F.obj (t i)) (κ' : v ⟶ P.F.obj (t j)) (hκ : κ ≫ P.F.map (α i) = κ' ≫ P.F.map (α j)) :
      κ ≫ ι i = κ' ≫ ι j := by
    obtain ⟨z, l, m, hl, -⟩ := P.exists_lift hp hp₁ κ
    obtain ⟨ω, hω, hω'⟩ := P.exists_hom hp hp₁ (α j) (l ≫ α i) (m.hom ≫ κ') (by rw [P.F.map_comp, hl, Category.assoc, Category.assoc, hκ])
    obtain ⟨β, hβ, hβR⟩ := hRexists (j := j) l (p.map ω) (by
      rw [← hα, ← hα, ← Category.assoc, ← Category.assoc, ← p.map_comp, ← p.map_comp, hω])
    have hβω : β = ω := hom_ext_of_groupoid hp (α j) hβ ((hαR z i j l β hβR).symm.trans hω.symm)
    have h₁ : P.F.map l ≫ ι i = P.F.map β ≫ ι j := hβR
    rw [hβω, hl, hω', Category.assoc, Category.assoc] at h₁
    exact (cancel_epi m.hom).1 h₁
  obtain ⟨β, hβ, hβ'⟩ := Hp₁.glue ((P.E x₀).hom ≫ e.hom) (fun v ρ ↦ ∃ (i : (p₁.obj x₁).left) (κ : v ⟶ P.F.obj (t i)), κ ≫ P.F.map (α i) = ρ)
    (fun v ρ h ↦ h.choose_spec.choose ≫ ι h.choose)
    (P.etaleLocally_image hαcov fun v ρ ⟨i, hi, hρ⟩ ↦ ⟨i, P.F.map (eqToHom hi), by rw [hρ, P.F.map_comp]⟩)
    (fun v ρ h ↦ by
      have h₁ := h.choose_spec.choose_spec
      have h₂ : (P.E (t h.choose)).hom ≫ g h.choose = p₁.map (ι h.choose) := by simp [g]
      rw [p₁.map_comp, ← h₂, ← hα]
      conv_rhs => rw [← h₁, p₁.map_comp, P.map_F]
      simp only [Category.assoc, Iso.inv_hom_id_assoc])
    (fun v v' ρ ρ' h h' q κ κ' hκ ↦ by
      refine (Category.assoc _ _ _).symm.trans ((key _ _ ?_).trans (Category.assoc _ _ _))
      rw [Category.assoc, Category.assoc, h.choose_spec.choose_spec, h'.choose_spec.choose_spec, hκ])
  have hβι (i) : P.F.map (α i) ≫ β = ι i := by
    have h₁ : ∃ (j : (p₁.obj x₁).left) (κ : P.F.obj (t i) ⟶ P.F.obj (t j)), κ ≫ P.F.map (α j) = P.F.map (α i) := ⟨i, 𝟙 _, Category.id_comp _⟩
    refine (hβ' _ _ h₁).trans ((key _ (𝟙 _) ?_).trans (Category.id_comp _))
    rw [Category.id_comp]
    exact h₁.choose_spec.choose_spec
  have hβi : IsIso (p₁.map β) := by
    rw [hβ]
    infer_instance
  have := isIso_of_isIso_map hp₁ β
  refine ⟨x₀, asIso β, Hp₂.ext _ _ ?_ ((P.comp P₁).etaleLocally_image hαcov ?_)⟩
  · have h₁ : p₂.map u = (P₁.E x₁).hom ≫ (P₂.E x₁).inv := hu
    rw [asIso_hom, p₂.map_comp, p₂.map_comp, h₁, map_of_isVertical_comp (ha x₀), P₁.map_F, P₂.map_F]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
  · rintro v ρ ⟨i, rfl, hρ⟩
    rw [eqToHom_refl, Category.id_comp] at hρ
    subst hρ
    change P₁.F.map (P.F.map (α i)) ≫ P₁.F.map β ≫ u = P₁.F.map (P.F.map (α i)) ≫ a.hom.app x₀ ≫ P₂.F.map β
    rw [← Category.assoc, ← P₁.F.map_comp, hβι, hι, ← Category.assoc, hna, Category.assoc, ← P₂.F.map_comp, hβι]


variable {f : X ⟶ Y} {s : Y ⟶ S}

include hp hp₁ hp₂ ha in
/-- **XIII 1.12 1)**: let `Φ ⟶ Φ₁ ⇉ Φ₂` be a diagram of stacks which is exact over the étale `X`-schemes. If `(Φ₁, f)` is cohomologically proper in dimension `≤ 0` and
`(Φ₂, f)` in dimension `≤ -1`, then `(Φ, f)` is cohomologically proper in dimension `≤ 0`. (The stacks are fibred in groupoids. The hypotheses with `𝟙 X` say that
the categories over all `X`-schemes are the extensions of stacks on the étale site.) -/
theorem IsCohomologicallyProperStackLEZero.of_isExactDiagramEtale (h₀ : IsExactDiagramEtale P P₁ P₂ a) (H : IsEtalePrestack p) (Hp₁ : IsEtalePrestack p₁)
    (HF : IsFullUnder (𝟙 X) p) (HE : IsEssSurjUnder (𝟙 X) p) (H₁ : IsFaithfulUnder (𝟙 X) p₁) (H₁' : IsFullUnder (𝟙 X) p₁) (H₂ : IsFaithfulUnder (𝟙 X) p₂)
    (K₁ : IsCohomologicallyProperStackLEZero s f p₁) (K₂ : IsCohomologicallyProperStackLENegOne s f p₂) : IsCohomologicallyProperStackLEZero s f p :=
  IsCohomologicallyProperStackLEZero.of_isExactDiagram ha hp hp₁ hp₂ (isExactDiagram_of_etale hp hp₁ hp₂ h₀ ha H Hp₁ HF HE H₁ H₁' H₂) K₁ K₂

include hp hp₁ hp₂ hp₃ h ha ha₁ ha₂ ha₃ in
/-- **XIII 1.12 2)**: let `Φ ⟶ Φ₁ ⇉ Φ₂ ⇶ Φ₃` be a diagram of stacks which is exact over the étale `X`-schemes. If `(Φ₁, f)` is cohomologically proper in dimension `≤ 1`,
`(Φ₂, f)` in dimension `≤ 0` and `(Φ₃, f)` in dimension `≤ -1`, then `(Φ, f)` is cohomologically proper in dimension `≤ 1`. (In SGA the first hypothesis is printed for
`Φ` instead of `Φ₁`. The stacks are fibred in groupoids. The hypotheses with `𝟙 X` say that the categories over all `X`-schemes are the extensions of stacks on the
étale site. The hypothesis `hc` is the commutative diagram of 1.10.2.) -/
theorem IsCohomologicallyProperStackLEOne.of_isExactOverEtale (H : IsEtaleStack p) (Hp₁ : IsEtalePrestack p₁) (Hp₂ : IsEtalePrestack p₂)
    (HF : IsFullUnder (𝟙 X) p) (HE : IsEssSurjUnder (𝟙 X) p) (H₁ : IsFaithfulUnder (𝟙 X) p₁) (H₁' : IsFullUnder (𝟙 X) p₁) (HE₁ : IsEssSurjUnder (𝟙 X) p₁)
    (H₂ : IsFaithfulUnder (𝟙 X) p₂) (H₂' : IsFullUnder (𝟙 X) p₂) (H₃ : IsFaithfulUnder (𝟙 X) p₃) (hc : ∀ x, cocycle a₁ a₂ a₃ (a.hom.app x) = 𝟙 _)
    (K₁ : IsCohomologicallyProperStackLEOne s f p₁) (K₂ : IsCohomologicallyProperStackLEZero s f p₂) (K₃ : IsCohomologicallyProperStackLENegOne s f p₃) :
    IsCohomologicallyProperStackLEOne s f p :=
  IsCohomologicallyProperStackLEOne.of_isExactOver ha ha₁ ha₂ ha₃ hp hp₁ hp₂ hp₃
    (isExactOver_of_etale hp hp₁ hp₂ hp₃ h ha ha₁ ha₂ ha₃ H Hp₁ Hp₂ HF HE H₁ H₁' HE₁ H₂ H₂' H₃) hc K₁ K₂ K₃

end ExactOver

end SGA.SGA1.ExposeXIII.BigStack
