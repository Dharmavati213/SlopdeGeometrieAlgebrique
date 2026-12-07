/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.AlgebraicGeometry.EffectiveEpi
import SGA.Foundations.Etale.SectionsRestrict
import SGA.Foundations.EtaleStalkProperRepresentable
import SGA.SGA1.ExposeXIII.SectionsGalois

/-!
# Sections of a covering which is trivial over a connected covering

Let `V ⟶ P` be separated étale and `k : K ⟶ P` finite étale surjective, `K` connected, such that `V` has
sections through every point over `K`. Let `q : P' ⟶ P` be such that `K' = K ×_P P'` is connected.

* `existsUnique_section_of_connected_cover`: every lift `P' ⟶ V` of `q` comes from exactly one section
  `P ⟶ V`.
* `restrictsBijectively_etaleYoneda`: so the sections over `P` and over `P'` of the sheaf represented by
  `V` agree.

This is the comparison of `Γ(U₁, F)` over `S` and over `S'` in XIII 2.4 1), case b).
-/

universe u

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite
open AlgebraicGeometry.Scheme (etalePullback etaleYoneda RestrictsBijectively etaleSectionsRestrict
  etalePullbackYonedaIso etaleAdjunction)

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA1.ExposeXIII

open SGA.SGA1.ExposeV SGA.SGA1.ExposeIX

section Schemes

variable {P P' K K' V : Scheme.{u}} (π : V ⟶ P) [Etale π] [IsSeparated π] (k : K ⟶ P)

/-- A morphism from a connected scheme to `V` which meets a section stays in it. -/
lemma comp_eq_of_mem_range {T T' V : Scheme.{u}} (π : V ⟶ T) [Etale π] [IsSeparated π]
    [ConnectedSpace T'] {t : T ⟶ V} (ht : t ≫ π = 𝟙 T) {w : T' ⟶ V} {s : T' ⟶ T} (hw : w ≫ π = s)
    (x : T') (hx : w x ∈ Set.range t) : s ≫ t = w := by
  refine comp_section_eq π ht hw ?_
  have h : IsClopen (w ⁻¹' Set.range t) := (isClopen_range_of_section π ht).preimage w.continuous
  have huniv := h.eq_univ ⟨x, hx⟩
  rintro _ ⟨z, rfl⟩
  have : z ∈ w ⁻¹' Set.range t := huniv ▸ trivial
  exact this

/-- **Sections over `P'` come from sections over `P`.** -/
theorem existsUnique_section_of_connected_cover [IsFinite k] [Etale k] [Surjective k] {q : P' ⟶ P}
    {a : K' ⟶ K} {b : K' ⟶ P'} (sq : IsPullback a b k q) [ConnectedSpace K] [ConnectedSpace K']
    (h : HasSections (pullback.snd π k)) (s' : P' ⟶ V) (hs' : s' ≫ π = q) :
    ∃! s : P ⟶ V, s ≫ π = 𝟙 P ∧ q ≫ s = s' := by
  obtain ⟨x'⟩ : Nonempty K' := inferInstance
  have hepi : Epi k := Flat.epi_of_flat_of_surjective k
  have hb₁ : Flat b := MorphismProperty.of_isPullback (P := @Flat) sq inferInstance
  have hb₂ : Surjective b := MorphismProperty.of_isPullback (P := @Surjective) sq inferInstance
  have hepib : Epi b := Flat.epi_of_flat_of_surjective b
  refine existsUnique_of_exists_of_unique ?_ ?_
  · -- a partial section over `K`
    let w : K' ⟶ pullback π k := pullback.lift (b ≫ s') a (by rw [Category.assoc, hs', sq.w])
    obtain ⟨t, ht, hx⟩ := h (w x')
    have hw : a ≫ t = w := comp_eq_of_mem_range (pullback.snd π k) ht (pullback.lift_snd _ _ _) x' hx
    let σ : K ⟶ V := t ≫ pullback.fst π k
    have hσ : σ ≫ π = k := by rw [Category.assoc, pullback.condition, reassoc_of% ht]
    have haσ : a ≫ σ = b ≫ s' := by
      rw [← Category.assoc, hw, pullback.lift_fst]
    -- it descends to `P`
    let p₁ : pullback k k ⟶ K := pullback.fst k k
    let p₂ : pullback k k ⟶ K := pullback.snd k k
    have hp : p₁ ≫ k = p₂ ≫ k := pullback.condition
    let g : pullback k k ⟶ pullback π k := pullback.lift (p₁ ≫ σ) p₂ (by rw [Category.assoc, hσ, hp])
    have hg₁ : g ≫ pullback.fst π k = p₁ ≫ σ := pullback.lift_fst _ _ _
    have hg₂ : g ≫ pullback.snd π k = p₂ := pullback.lift_snd _ _ _
    let N : Set ↥(pullback k k) := (g ⁻¹' Set.range t)ᶜ
    have hN : IsClopen N :=
      ((isClopen_range_of_section (pullback.snd π k) ht).preimage g.continuous).compl
    have hp₂ : IsClopen (p₂ '' N) :=
      ⟨p₂.isClosedMap _ hN.1, p₂.isOpenMap _ hN.2⟩
    have hNempty : N = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      intro n₀ hn₀
      have huniv : p₂ '' N = Set.univ := hp₂.eq_univ ⟨_, n₀, hn₀, rfl⟩
      obtain ⟨n, hn, hnx⟩ : a x' ∈ p₂ '' N := huniv ▸ trivial
      obtain ⟨r, hr₁, hr₂⟩ := Scheme.Pullback.exists_preimage_pullback (f := p₂ ≫ k) (g := q) n (b x')
        (by
          rw [Scheme.Hom.comp_apply, hnx, ← Scheme.Hom.comp_apply, sq.w]
          rfl)
      let f₁ := pullback.fst (p₂ ≫ k) q
      let f₂ := pullback.snd (p₂ ≫ k) q
      have hf : f₁ ≫ p₂ ≫ k = f₂ ≫ q := pullback.condition
      let a₁ : pullback (p₂ ≫ k) q ⟶ K' := sq.lift (f₁ ≫ p₁) f₂ (by rw [Category.assoc, hp, hf])
      let a₂ : pullback (p₂ ≫ k) q ⟶ K' := sq.lift (f₁ ≫ p₂) f₂ (by rw [Category.assoc, hf])
      have ha₁ : a₁ ≫ a = f₁ ≫ p₁ := sq.lift_fst _ _ _
      have hb₁' : a₁ ≫ b = f₂ := sq.lift_snd _ _ _
      have ha₂ : a₂ ≫ a = f₁ ≫ p₂ := sq.lift_fst _ _ _
      have hb₂' : a₂ ≫ b = f₂ := sq.lift_snd _ _ _
      have heq : f₁ ≫ p₁ ≫ σ = f₁ ≫ p₂ ≫ σ := by
        rw [← Category.assoc, ← ha₁, Category.assoc, haσ, ← Category.assoc, hb₁', ← hb₂',
          Category.assoc, ← haσ, ← Category.assoc, ha₂, Category.assoc]
      have hgt : f₁ ≫ g = f₁ ≫ p₂ ≫ t := by
        apply pullback.hom_ext
        · rw [Category.assoc, hg₁, heq, Category.assoc, Category.assoc]
        · rw [Category.assoc, hg₂, Category.assoc, Category.assoc, ht, Category.comp_id]
      have hmem : g n ∈ Set.range t := by
        refine ⟨p₂ n, ?_⟩
        rw [← hr₁]
        exact (congr($hgt r)).symm
      exact hn hmem
    have hrange : Set.range g ⊆ Set.range t := by
      rintro _ ⟨n, rfl⟩
      by_contra hcon
      have : n ∈ N := hcon
      rw [hNempty] at this
      exact this
    have hdesc : p₁ ≫ σ = p₂ ≫ σ := by
      have h₁ : p₂ ≫ t = g := comp_section_eq (pullback.snd π k) ht hg₂ hrange
      rw [← hg₁, ← h₁, Category.assoc]
    have heff : EffectiveEpi k := inferInstance
    let s : P ⟶ V := EffectiveEpi.desc k σ fun {Z} g₁ g₂ hg ↦ by
      have e₁ : pullback.lift g₁ g₂ hg ≫ p₁ = g₁ := pullback.lift_fst _ _ _
      have e₂ : pullback.lift g₁ g₂ hg ≫ p₂ = g₂ := pullback.lift_snd _ _ _
      calc g₁ ≫ σ = (pullback.lift g₁ g₂ hg ≫ p₁) ≫ σ := (congrArg (fun z ↦ z ≫ σ) e₁).symm
        _ = pullback.lift g₁ g₂ hg ≫ p₁ ≫ σ := Category.assoc _ _ _
        _ = pullback.lift g₁ g₂ hg ≫ p₂ ≫ σ := congrArg (fun z ↦ pullback.lift g₁ g₂ hg ≫ z) hdesc
        _ = (pullback.lift g₁ g₂ hg ≫ p₂) ≫ σ := (Category.assoc _ _ _).symm
        _ = g₂ ≫ σ := congrArg (fun z ↦ z ≫ σ) e₂
    have hks : k ≫ s = σ := EffectiveEpi.fac k σ _
    refine ⟨s, ?_, ?_⟩
    · rw [← cancel_epi k, ← Category.assoc, hks, hσ, Category.comp_id]
    · rw [← cancel_epi b, ← Category.assoc, ← sq.w, Category.assoc, hks, haσ]
  · -- uniqueness
    rintro s₁ s₂ ⟨h₁, h₁'⟩ ⟨h₂, h₂'⟩
    let t (s : P ⟶ V) (hs : s ≫ π = 𝟙 P) : K ⟶ pullback π k :=
      pullback.lift (k ≫ s) (𝟙 K) (by rw [Category.assoc, hs, Category.comp_id, Category.id_comp])
    have ht (s : P ⟶ V) (hs : s ≫ π = 𝟙 P) : t s hs ≫ pullback.snd π k = 𝟙 K := pullback.lift_snd _ _ _
    have ht' (s : P ⟶ V) (hs : s ≫ π = 𝟙 P) : t s hs ≫ pullback.fst π k = k ≫ s := pullback.lift_fst _ _ _
    have hat : a ≫ t s₁ h₁ = a ≫ t s₂ h₂ := by
      apply pullback.hom_ext
      · rw [Category.assoc, Category.assoc, ht' s₁ h₁, ht' s₂ h₂, ← Category.assoc, ← Category.assoc, sq.w,
          Category.assoc, Category.assoc, h₁', h₂']
      · rw [Category.assoc, Category.assoc, ht s₁ h₁, ht s₂ h₂]
    have hmem : t s₂ h₂ (a x') ∈ Set.range (t s₁ h₁) := ⟨a x', congr($hat x')⟩
    have h₃ : 𝟙 K ≫ t s₁ h₁ = t s₂ h₂ :=
      comp_eq_of_mem_range (pullback.snd π k) (ht s₁ h₁) (ht s₂ h₂) (a x') hmem
    rw [Category.id_comp] at h₃
    have h₄ := congr($h₃ ≫ pullback.fst π k)
    rw [ht' s₁ h₁, ht' s₂ h₂] at h₄
    exact (cancel_epi k).mp h₄

end Schemes

section Sheaves

variable {P P' : Scheme.{u}} (q : P' ⟶ P) (V : P.Etale)

/-- The sections over `P` and `P'` of the sheaf represented by `V` agree if every lift `P' ⟶ V` of
`q : P' ⟶ P` comes from exactly one section `P ⟶ V`. -/
theorem restrictsBijectively_etaleYoneda
    (h : ∀ s' : P' ⟶ V.left, s' ≫ V.hom = q → ∃! s : P ⟶ V.left, s ≫ V.hom = 𝟙 P ∧ q ≫ s = s') :
    RestrictsBijectively q ((etaleYoneda P).obj V) := by
  let ι := etalePullbackYonedaIso q V
  let T := Scheme.Etale.top P
  let T' := Scheme.Etale.top P'
  let i := Scheme.Etale.pullbackTopIso q
  -- the restriction map, in terms of morphisms
  have key (x : T ⟶ V) : ι.hom.hom.app (op T') (etaleSectionsRestrict q ((etaleYoneda P).obj V) x) =
      i.inv ≫ (Scheme.Etale.pullback q).map x := by
    rw [Scheme.etaleSectionsRestrict_eq]
    have h₁ := NatTrans.naturality_apply ι.hom.hom i.inv.op
      (((etaleAdjunction q).unit.app ((etaleYoneda P).obj V)).hom.app (op T) x)
    refine h₁.trans ?_
    rw [Scheme.etalePullbackYonedaIso_hom_unit]
    rfl
  have hbij : Function.Bijective fun x : T ⟶ V ↦ i.inv ≫ (Scheme.Etale.pullback q).map x := by
    have hfst (y : T' ⟶ (Scheme.Etale.pullback q).obj V) : y.left ≫ pullback.snd V.hom q = 𝟙 P' :=
      Over.w ((MorphismProperty.Over.forget _ _ _).map y)
    have hi : i.inv.left ≫ pullback.fst (𝟙 P) q = q := by
      have h₁ : i.inv.left ≫ pullback.snd (𝟙 P) q = 𝟙 P' :=
        Over.w ((MorphismProperty.Over.forget _ _ _).map i.inv)
      have h₂ : pullback.fst (𝟙 P) q = pullback.snd (𝟙 P) q ≫ q := by
        rw [← pullback.condition, Category.comp_id]
      rw [h₂, ← Category.assoc, h₁]
      exact Category.id_comp q
    have hx (x : T ⟶ V) : (i.inv ≫ (Scheme.Etale.pullback q).map x).left ≫ pullback.fst V.hom q =
        q ≫ x.left := by
      have h₁ : ((Scheme.Etale.pullback q).map x).left ≫ pullback.fst V.hom q =
          pullback.fst (𝟙 P) q ≫ x.left := pullback.lift_fst _ _ _
      change (i.inv.left ≫ ((Scheme.Etale.pullback q).map x).left) ≫ pullback.fst V.hom q = _
      rw [Category.assoc, h₁, ← Category.assoc, hi]
    have hxw (x : T ⟶ V) : x.left ≫ V.hom = 𝟙 P := Over.w ((MorphismProperty.Over.forget _ _ _).map x)
    refine ⟨fun x₁ x₂ hx₁₂ ↦ ?_, fun y ↦ ?_⟩
    · have h₁ := congrArg (fun z ↦ z.left ≫ pullback.fst V.hom q) hx₁₂
      rw [hx, hx] at h₁
      have hq : (q ≫ x₂.left) ≫ V.hom = q := by rw [Category.assoc, hxw, Category.comp_id]
      obtain ⟨s, -, hs⟩ := h _ hq
      refine MorphismProperty.Over.Hom.ext ?_
      exact (hs x₁.left ⟨hxw x₁, h₁⟩).trans (hs x₂.left ⟨hxw x₂, rfl⟩).symm
    · have hy : (y.left ≫ pullback.fst V.hom q) ≫ V.hom = q := by
        rw [Category.assoc, pullback.condition, ← Category.assoc, hfst]
        exact Category.id_comp q
      obtain ⟨s, ⟨hs₁, hs₂⟩, -⟩ := h _ hy
      let x : T ⟶ V := MorphismProperty.Over.homMk s hs₁
      refine ⟨x, MorphismProperty.Over.Hom.ext (pullback.hom_ext ?_ ?_)⟩
      · exact (hx x).trans hs₂
      · exact (hfst _).trans (hfst y).symm
  have hι := RestrictsBijectively.bijective_hom_app ι (op T')
  refine (Function.Bijective.of_comp_iff' hι _).mp ?_
  have hfun : (ι.hom.hom.app (op T')) ∘ etaleSectionsRestrict q ((etaleYoneda P).obj V) =
      fun x : T ⟶ V ↦ i.inv ≫ (Scheme.Etale.pullback q).map x := funext key
  exact hfun ▸ hbij

end Sheaves

end SGA.SGA1.ExposeXIII
