/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA4.ExposeVI.CoherentIndObjects
import SGA.SGA4.ExposeVI.Finiteness

/-!
# SGA 4 VI 5.2: cohomology and filtered colimits

`(C, J)` is a small site whose topos `E` is coherent. The coherent objects of `E` satisfy the
conditions of Stacks 0GN3. So all functors `H^q(E, -)` commute with small filtered colimits of
abelian sheaves.
-/

universe w

open CategoryTheory Limits Opposite
open SGA.SGA4.ExposeIV

namespace SGA.SGA4.ExposeVI.Topos

variable {C : Type w} [SmallCategory C] {J : GrothendieckTopology C}

/-- In a topos with a generating class of coherent objects, an epimorphism `G → K` with `K`
quasi-compact becomes an epimorphism on some coherent object over `G`. -/
theorem exists_coherent_lift {E : Type*} [Category.{w} E] [IsTopos E]
    (hcoh : (coherentObjects E).IsSeparating) {G K : E} (f : G ⟶ K) [Epi f]
    (hK : IsQuasiCompact K) :
    ∃ (K' : E) (g : K' ⟶ G), IsCoherent K' ∧ Epi (g ≫ f) := by
  obtain ⟨κ, _, H, p, hH, hp, hfac⟩ :=
    hK.exists_finite_refinement hcoh (EpimorphicFamily.of_epi f)
  choose i l hl using hfac
  refine ⟨∐ H, Sigma.desc l, isCoherent_sigma H hH, ?_⟩
  have h : Sigma.desc l ≫ f = Sigma.desc p := Sigma.hom_ext _ _ fun k ↦ by
    rw [← Category.assoc, Sigma.ι_desc, Sigma.ι_desc]
    exact hl k
  rw [h]
  exact EpimorphicFamily.desc_iff.2 hp

/-- In a coherent topos, the equalizer of two maps between coherent objects is coherent. -/
theorem isCoherent_equalizer {E : Type*} [Category.{w} E] [IsTopos E] (hE : IsCoherentTopos E)
    {K K' : E} (a b : K ⟶ K') (hK : IsCoherent K) (hK' : IsCoherent K') :
    IsCoherent (equalizer a b) := by
  have hprod : IsCoherent (K' ⨯ K') :=
    (hE.1.isCoherent_pullback (terminal.from K') (terminal.from K') hK' hK' hE.2.2).of_iso
      ((IsPullback.of_hasPullback (terminal.from K') (terminal.from K')).isLimit'.some
        |>.conePointUniqueUpToIso
        (IsPullback.of_hasBinaryProduct' K' K').isLimit'.some)
  have h : IsCoherent (pullback (prod.lift a b) (prod.lift (𝟙 K') (𝟙 K'))) :=
    hE.1.isCoherent_pullback _ _ hK hK' hprod.2
  have hab : pullback.fst (prod.lift a b) (prod.lift (𝟙 K') (𝟙 K')) ≫ a =
      pullback.fst (prod.lift a b) (prod.lift (𝟙 K') (𝟙 K')) ≫ b := by
    have h₁ := congrArg (· ≫ prod.fst) (pullback.condition
      (f := prod.lift a b) (g := prod.lift (𝟙 K') (𝟙 K')))
    have h₂ := congrArg (· ≫ prod.snd) (pullback.condition
      (f := prod.lift a b) (g := prod.lift (𝟙 K') (𝟙 K')))
    simp only [Category.assoc, prod.lift_fst, prod.lift_snd, Category.comp_id] at h₁ h₂
    exact h₁.trans h₂.symm
  have hw : equalizer.ι a b ≫ prod.lift a b =
      (equalizer.ι a b ≫ a) ≫ prod.lift (𝟙 K') (𝟙 K') := by
    refine Limits.prod.hom_ext ?_ ?_
    · rw [Category.assoc, prod.lift_fst, Category.assoc, prod.lift_fst, Category.comp_id]
    · rw [Category.assoc, prod.lift_snd, Category.assoc, prod.lift_snd, Category.comp_id,
        equalizer.condition]
  have hsnd : pullback.fst (prod.lift a b) (prod.lift (𝟙 K') (𝟙 K')) ≫ a =
      pullback.snd (prod.lift a b) (prod.lift (𝟙 K') (𝟙 K')) := by
    have h₁ := congrArg (· ≫ prod.fst) (pullback.condition
      (f := prod.lift a b) (g := prod.lift (𝟙 K') (𝟙 K')))
    simpa only [Category.assoc, prod.lift_fst, Category.comp_id] using h₁
  refine h.of_iso ⟨equalizer.lift _ hab, pullback.lift _ _ hw, ?_, ?_⟩
  · refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, pullback.lift_fst, equalizer.lift_ι, Category.id_comp]
    · rw [Category.assoc, pullback.lift_snd, ← Category.assoc, equalizer.lift_ι, Category.id_comp,
        hsnd]
  · refine equalizer.hom_ext ?_
    rw [Category.assoc, equalizer.lift_ι, pullback.lift_fst, Category.id_comp]

attribute [local instance] Stacks.Cohomology.ColimitsOfCohomology.additive_globalSections_ab
  Stacks.Cohomology.ColimitsOfCohomology.enoughInjectives_sheaf_ab

/-- VI.5.2: let `(C, J)` be a small site whose topos of sheaves of sets is coherent. For every `q`,
the functor `H^q(E, -)` commutes with small filtered colimits of abelian sheaves. -/
theorem isIso_colimit_post_cohomology (hE : IsCoherentTopos (Sheaf J (Type w))) (q : ℕ) {I : Type w}
    [SmallCategory I] [IsFiltered I] (F : I ⥤ Sheaf J Ab.{w}) :
    IsIso (colimit.post F ((Sheaf.Γ J Ab.{w}).rightDerived q)) := by
  have hcoh := hE.1.1
  have hepi {X Y : Sheaf J (Type w)} (f : X ⟶ Y) : Sheaf.IsLocallySurjective f ↔ Epi f :=
    Sheaf.isLocallySurjective_iff_epi f
  refine Stacks.Cohomology.ColimitsOfCohomology.isIso_colimit_post_rightDerived_globalSections J
    {K | IsCoherent K} ⟨⊤_ _, hE.2, ?_⟩ ?_ ?_ ?_
    (fun K hK ↦ (isQuasiCompact_iff_sheaf K).1 hK.1) q F
  · rw [hepi]
    have : terminal.from (⊤_ (Sheaf J (Type w))) = 𝟙 _ := Subsingleton.elim _ _
    rw [this]
    infer_instance
  · intro G K f hK hf
    have := (hepi f).1 hf
    obtain ⟨K', g, hK', hg⟩ := exists_coherent_lift hcoh f hK.1
    exact ⟨K', hK', g, (hepi _).2 hg⟩
  · intro K hK K' hK'
    have h : IsCoherent (pullback (terminal.from K) (terminal.from K')) :=
      hE.1.isCoherent_pullback _ _ hK hK' hE.2.2
    have e : pullback (terminal.from K) (terminal.from K') ≅ K ⨯ K' :=
      (IsPullback.of_hasPullback (terminal.from K) (terminal.from K')).isLimit'.some
        |>.conePointUniqueUpToIso
        (IsPullback.of_hasBinaryProduct' K K').isLimit'.some
    exact ⟨_, h, e.hom, (hepi _).2 inferInstance⟩
  · intro K K' a b hK hK'
    exact ⟨_, isCoherent_equalizer hE a b hK hK', 𝟙 _, (hepi _).2 inferInstance⟩

end SGA.SGA4.ExposeVI.Topos
