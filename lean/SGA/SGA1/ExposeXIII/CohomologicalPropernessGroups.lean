/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Etale.TorsorHomSheafEtale
import SGA.SGA1.ExposeXIII.IntegralBaseChange
import SGA.SGA1.ExposeXIII.ProperBaseChangeGeneral

/-!
# SGA 1, Exposé XIII, §1: sheaves of groups in dimension `≤ 0`

The definitions are in `SGA.SGA1.ExposeXIII.CohomologicalProperness`: cohomological properness of a
sheaf of groups is taken there in the form (ii) of XIII 1.3.1, with twisted groups `^P F` and the
morphism `a₁`. Here:

* 1.3.1, (ii) ⇔ (ii bis) in dimension `≤ 0`
  (`isCohomologicallyProperLEZeroGroup_iff_homSheaf`) and (ii) ⇔ (ii bis) in dimension `≤ -1`
  (`isCohomologicallyProperLENegOneGroup_iff_homSheaf`). In (ii bis) the torsors `R` under `^P F`
  are written `Hom(P, Q)` for `F`-torsors `Q` (Giraud III 2.3: all of them are of this form).
* 1.4 for every sheaf of groups and every proper `f`, in dimension `≤ 0`
  (`isCohomologicallyProperLEZeroGroup_of_isProper`), and for every integral `f`.
* 1.7 in dimension `≤ 0` (`IsCohomologicallyProperLEZeroGroup.pushforward`).
* 1.8 for sheaves of groups in dimension `≤ 0`
  (`IsCohomologicallyProperLEZeroGroup.comp_isProper`).
* 1.9 for sheaves of groups in dimension `≤ 0`
  (`isCohomologicallyProperLEZeroGroup_pushforward_iff_of_isIntegralHom`).

The stacks of torsors of SGA, hence condition (i) of 1.3.1, and dimension `≤ 1` are not formalized.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite
open AlgebraicGeometry.Scheme (etalePullback etalePushforward etaleBaseChangeMap)

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA1.ExposeXIII

variable {S X Y Z : Scheme.{u}}

section Local

/-! ### The base change morphism of `Hom(P, Q)` where `P` and `Q` are locally isomorphic -/

variable {X' Y' : Scheme.{u}} {f : X ⟶ Y} {g : Y' ⟶ Y} {h : X' ⟶ X} {f' : X' ⟶ Y'}
  (hX : IsPullback h f' f g) {A B : Sheaf X.smallEtaleTopology (Type u)}
  {V : Scheme.{u}} (v : V ⟶ Y) [Etale v]

include hX in
/-- The base change morphism of `A`, restricted to the étale `V ×_Y Y'`, is the base change morphism
of the restriction of `A` to `X ×_Y V`. -/
lemma isIso_etalePullback_map_baseChangeMap_iff :
    ∃ (X₂ : Scheme.{u}) (m : X₂ ⟶ pullback f v) (f₂ : X₂ ⟶ pullback v g)
      (w : m ≫ pullback.snd f v = f₂ ≫ pullback.fst v g),
      ∀ A : Sheaf X.smallEtaleTopology (Type u),
        (IsIso ((etalePullback (pullback.snd v g)).map ((etaleBaseChangeMap hX.w).app A)) ↔
          IsIso ((etaleBaseChangeMap w).app ((etalePullback (pullback.fst f v)).obj A))) ∧
        (Mono ((etalePullback (pullback.snd v g)).map ((etaleBaseChangeMap hX.w).app A)) ↔
          Mono ((etaleBaseChangeMap w).app ((etalePullback (pullback.fst f v)).obj A))) := by
  let v' := pullback.snd v g
  let X₂ := pullback f' v'
  have hc : pullback.fst v g ≫ v = v' ≫ g := pullback.condition
  have h₂ : pullback.fst f' v' ≫ f' = pullback.snd f' v' ≫ v' := pullback.condition
  let m : X₂ ⟶ pullback f v := pullback.lift (pullback.fst f' v' ≫ h)
    (pullback.snd f' v' ≫ pullback.fst v g) (by
      rw [Category.assoc, Category.assoc, hX.w, hc, reassoc_of% h₂])
  have hm₁ : m ≫ pullback.fst f v = pullback.fst f' v' ≫ h := pullback.lift_fst _ _ _
  have hm₂ : m ≫ pullback.snd f v = pullback.snd f' v' ≫ pullback.fst v g := pullback.lift_snd _ _ _
  refine ⟨X₂, m, pullback.snd f' v', hm₂, fun A ↦ ?_⟩
  have hp : IsPullback (pullback.fst f' v') (pullback.snd f' v') f' v' := .of_hasPullback _ _
  have hq : IsPullback (pullback.fst f v) (pullback.snd f v) f v := .of_hasPullback _ _
  have w₁ : (pullback.fst f' v' ≫ h) ≫ f = pullback.snd f' v' ≫ v' ≫ g := by
    rw [Category.assoc, hX.w, reassoc_of% h₂]
  have w₂ : (m ≫ pullback.fst f v) ≫ f = pullback.snd f' v' ≫ pullback.fst v g ≫ v := by
    rw [hm₁, hc, w₁]
  constructor
  · rw [← isIso_baseChangeMap_comp_etale_iff hp hX.w w₁ A,
      ← isIso_baseChangeMap_etale_comp_iff hq hm₂ w₂ A]
    exact isIso_baseChangeMap_congr hm₁.symm hc.symm w₁ w₂ A
  · rw [← mono_baseChangeMap_comp_etale_iff hp hX.w w₁ A,
      ← mono_baseChangeMap_etale_comp_iff hq hm₂ w₂ A]
    exact mono_baseChangeMap_congr hm₁.symm hc.symm w₁ w₂ A

include hX in
/-- If `A` and `B` become isomorphic on `X ×_Y V`, then their base change morphisms are both
isomorphisms over `V ×_Y Y'`, or neither is. -/
lemma isIso_etalePullback_map_baseChangeMap_congr
    (e : (etalePullback (pullback.fst f v)).obj A ≅ (etalePullback (pullback.fst f v)).obj B)
    (hA : IsIso ((etaleBaseChangeMap hX.w).app A)) :
    IsIso ((etalePullback (pullback.snd v g)).map ((etaleBaseChangeMap hX.w).app B)) := by
  obtain ⟨X₂, m, f₂, w, H⟩ := isIso_etalePullback_map_baseChangeMap_iff hX v
  rw [(H B).1, etaleBaseChangeMap_app_eq_of_iso w e]
  have := (H A).1.1 inferInstance
  infer_instance

include hX in
/-- If `A` and `B` become isomorphic on `X ×_Y V`, then their base change morphisms are both
monomorphisms over `V ×_Y Y'`, or neither is. -/
lemma mono_etalePullback_map_baseChangeMap_congr
    (e : (etalePullback (pullback.fst f v)).obj A ≅ (etalePullback (pullback.fst f v)).obj B)
    (hA : Mono ((etaleBaseChangeMap hX.w).app A)) :
    Mono ((etalePullback (pullback.snd v g)).map ((etaleBaseChangeMap hX.w).app B)) := by
  obtain ⟨X₂, m, f₂, w, H⟩ := isIso_etalePullback_map_baseChangeMap_iff hX v
  rw [(H B).2, etaleBaseChangeMap_app_eq_of_iso w e]
  have := (H A).2.1 inferInstance
  infer_instance

end Local

section Equivalence

/-! ### XIII 1.3.1, (ii) and (ii bis) -/

variable {s : Y ⟶ S} {f : X ⟶ Y} {G : X.Etaleᵒᵖ ⥤ GrpCat.{u}}
  (hG : Presieve.IsSheaf X.smallEtaleTopology (G ⋙ forget GrpCat))

/-- XIII 1.3.1, (ii) ⇔ (ii bis) in dimension `≤ -1`: a sheaf of groups `F` is cohomologically proper
for `f` relative to `S` in dimension `≤ -1` if and only if, for every étale `Y₁ ⟶ Y` and all
`F₁`-torsors `P`, `Q` on `X₁ = X ×_Y Y₁`, the sheaf of sets `Hom(P, Q)` (a torsor under `^P F₁`) is
cohomologically proper for `f₁` relative to `S` in dimension `≤ -1`. -/
theorem isCohomologicallyProperLENegOneGroup_iff_homSheaf :
    IsCohomologicallyProperLENegOneGroup s f G ↔
      ∀ ⦃Y₁ X₁ : Scheme.{u}⦄ (e : Y₁ ⟶ Y) [Etale e] (e' : X₁ ⟶ X) [Etale e'] (f₁ : X₁ ⟶ Y₁),
        IsPullback e' f₁ f e → ∀ P Q : Torsor X₁.smallEtaleTopology (restrictGroup G e'),
          IsCohomologicallyProperLENegOne (e ≫ s) f₁ (Torsor.homSheaf P Q) := by
  refine ⟨fun H Y₁ X₁ e _ e' _ f₁ hsq P Q ↦ ?_, fun H Y₁ X₁ e _ e' _ f₁ hsq P ↦
    (H e e' f₁ hsq P P).of_iso (Torsor.twistSheafIsoHomSheaf P).symm⟩
  intro S' Y' X' t s' g h f' hY hX
  refine Scheme.mono_of_forall_exists_mono_etalePullback _ fun W hW w ↦ ?_
  have : Etale W.hom := W.prop
  obtain ⟨V, v, _, ⟨z, hz⟩, hV⟩ := Scheme.exists_nonempty_of_nonempty_etalePullback g _ W.hom hW
    (y' := W.hom w) ⟨w, rfl⟩
  obtain ⟨i⟩ := (Scheme.nonempty_etalePushforward_homSheaf_iff f₁ P Q v).1 hV
  obtain ⟨j⟩ := Scheme.nonempty_etalePullback_homSheaf_iso (pullback.fst f₁ v) i
  obtain ⟨y, -, hy⟩ := Scheme.Pullback.exists_preimage_pullback (f := v) (g := g) z (W.hom w) hz
  exact ⟨_, pullback.snd v g, inferInstance, ⟨y, hy⟩,
    mono_etalePullback_map_baseChangeMap_congr hX v j.symm (H e e' f₁ hsq P t s' g h f' hY hX)⟩

/-- XIII 1.3.1, (ii) ⇔ (ii bis) in dimension `≤ 0`: a sheaf of groups `F` is cohomologically proper
for `f` relative to `S` in dimension `≤ 0` if and only if, for every étale `Y₁ ⟶ Y` and all
`F₁`-torsors `P`, `Q` on `X₁ = X ×_Y Y₁`, the sheaf of sets `Hom(P, Q)` (a torsor under `^P F₁`) is
cohomologically proper for `f₁` relative to `S` in dimension `≤ 0`. -/
theorem isCohomologicallyProperLEZeroGroup_iff_homSheaf :
    IsCohomologicallyProperLEZeroGroup s f G hG ↔
      ∀ ⦃Y₁ X₁ : Scheme.{u}⦄ (e : Y₁ ⟶ Y) [Etale e] (e' : X₁ ⟶ X) [Etale e'] (f₁ : X₁ ⟶ Y₁),
        IsPullback e' f₁ f e → ∀ P Q : Torsor X₁.smallEtaleTopology (restrictGroup G e'),
          IsCohomologicallyProperLEZero (e ≫ s) f₁ (Torsor.homSheaf P Q) := by
  constructor
  · rintro ⟨H₀, H₁⟩ Y₁ X₁ e _ e' _ f₁ hsq P Q
    intro S' Y' X' t s' g h f' hY hX
    refine Scheme.isIso_of_forall_exists_isIso_etalePullback _ fun W hW w ↦ ?_
    have : Etale W.hom := W.prop
    -- the inverse images of `P` and `Q` are isomorphic near the image of `w`, hence `P` and `Q` are
    have hloc : IsLocallyIsoOverAt f'
        (Scheme.etalePullbackTorsor h (isSheaf_restrictGroup hG e') P)
        (Scheme.etalePullbackTorsor h (isSheaf_restrictGroup hG e') Q) (W.hom w) :=
      ⟨W.left, W.hom, inferInstance, ⟨w, rfl⟩,
        Scheme.nonempty_etaleRestrictTorsor_iso_of_etalePushforward
          (isSheaf_restrictGroup hG e') h f' P Q W.hom hW⟩
    have hY₂ := IsPullback.of_hasPullback s t
    let eY' : Y' ⟶ pullback s t := pullback.lift (g ≫ e) s' (by rw [Category.assoc, hY.w])
    have hg : IsPullback g eY' e (pullback.fst s t) :=
      IsPullback.of_bot (by simpa [eY'] using hY) (by simp [eY']) hY₂
    obtain ⟨V, v, _, ⟨z, hz⟩, hV⟩ := H₁ t _ _ hY₂ e e' f₁ hsq eY' g hg h f' hX P Q (W.hom w) hloc
    obtain ⟨j⟩ := Scheme.nonempty_etalePullback_homSheaf_iso (pullback.fst f₁ v) hV.some
    obtain ⟨y, -, hy⟩ := Scheme.Pullback.exists_preimage_pullback (f := v) (g := g) z (W.hom w) hz
    exact ⟨_, pullback.snd v g, inferInstance, ⟨y, hy⟩,
      isIso_etalePullback_map_baseChangeMap_congr hX v j.symm
        (H₀ e e' f₁ hsq P t s' g h f' hY hX)⟩
  · intro H
    refine ⟨fun Y₁ X₁ e _ e' _ f₁ hsq P ↦
      (H e e' f₁ hsq P P).of_iso (Torsor.twistSheafIsoHomSheaf P).symm, ?_⟩
    rintro S' Y' t s' g hY Y₁ X₁ Y'₁ X'₁ e _ e' _ f₁ hsq eY' g₁ hg h₁ f'₁ hX P Q y'
      ⟨V', v', _, hy', hiso⟩
    have hne := Scheme.nonempty_etalePushforward_etalePullback_homSheaf
      (isSheaf_restrictGroup hG e') h₁ f'₁ P Q v' hiso
    have hi := H e e' f₁ hsq P Q t (eY' ≫ s') g₁ h₁ f'₁ (hg.paste_vert hY) hX
    have hne' : Nonempty (((etalePullback g₁).obj ((etalePushforward f₁).obj
        (Torsor.homSheaf P Q))).obj.obj (op (Scheme.Etale.mk v'))) :=
      hne.map ((inv ((etaleBaseChangeMap hX.w).app (Torsor.homSheaf P Q))).hom.app _)
    obtain ⟨V, v, _, hV, hne''⟩ :=
      Scheme.exists_nonempty_of_nonempty_etalePullback g₁ _ v' hne' hy'
    exact ⟨V, v, inferInstance, hV,
      (Scheme.nonempty_etalePushforward_homSheaf_iff f₁ P Q v).1 hne''⟩

end Equivalence

section Proper

/-! ### XIII 1.4 -/

variable (s : Y ⟶ S) (f : X ⟶ Y) {G : X.Etaleᵒᵖ ⥤ GrpCat.{u}}
  (hG : Presieve.IsSheaf X.smallEtaleTopology (G ⋙ forget GrpCat))

/-- XIII 1.4 for sheaves of groups, in dimension `≤ 0`: for a proper morphism `f`, every sheaf of
groups on `X` is cohomologically proper for `f` in dimension `≤ 0`, relative to any `S`. (SGA: for
every sheaf of groups in dimension `≤ 0`, relative to `Y`; the dimension `≤ 1` for sheaves of
ind-finite groups, and the statement for stacks, are not formalized.) Deduced from the case of
sheaves of sets by 1.3.1 (ii bis) ⇒ (ii). -/
theorem isCohomologicallyProperLEZeroGroup_of_isProper [IsProper f] :
    IsCohomologicallyProperLEZeroGroup s f G hG := by
  rw [isCohomologicallyProperLEZeroGroup_iff_homSheaf]
  intro Y₁ X₁ e _ e' _ f₁ hsq P Q
  have : IsProper f₁ := MorphismProperty.of_isPullback hsq inferInstance
  exact isCohomologicallyProperLEZero_of_isProper' f₁ _ (e ≫ s)

/-- XIII 1.4 for sheaves of groups, in dimension `≤ 0`, with an integral morphism in place of a
proper one (used in 1.9). -/
theorem isCohomologicallyProperLEZeroGroup_of_isIntegralHom [IsIntegralHom f] :
    IsCohomologicallyProperLEZeroGroup s f G hG := by
  rw [isCohomologicallyProperLEZeroGroup_iff_homSheaf]
  intro Y₁ X₁ e _ e' _ f₁ hsq P Q
  have : IsIntegralHom f₁ := MorphismProperty.of_isPullback hsq inferInstance
  exact (isCohomologicallyProperLEZero_of_isIntegralHom f₁ _).of_id (e ≫ s)

end Proper

section Composition

/-! ### XIII 1.7, 1.8 and 1.9 -/

variable {sZ : Z ⟶ S} {f : X ⟶ Y} {g : Y ⟶ Z} {G : X.Etaleᵒᵖ ⥤ GrpCat.{u}}
  (hG : Presieve.IsSheaf X.smallEtaleTopology (G ⋙ forget GrpCat))

include hG in
/-- The direct image of a sheaf of groups is a sheaf. -/
lemma isSheaf_pushforwardGroup (f : X ⟶ Y) :
    Presieve.IsSheaf Y.smallEtaleTopology (pushforwardGroup f G ⋙ forget GrpCat) :=
  (Scheme.Etale.pullback f).op_comp_isSheaf_of_isSheaf_type _ hG

/-- XIII 1.8 for sheaves of groups, in dimension `≤ 0`: if `(F, f)` is cohomologically proper
relative to `S` in dimension `≤ 0` and `g` is proper, then `(F, f ≫ g)` is cohomologically proper
relative to `S` in dimension `≤ 0`. (SGA assumes `f` coherent and states this for ind-finite
stacks, in dimensions `≤ -1`, `≤ 0` and `≤ 1`; in dimension `≤ 0` neither hypothesis is needed for
a sheaf of groups.) -/
theorem IsCohomologicallyProperLEZeroGroup.comp_isProper [IsProper g]
    (H : IsCohomologicallyProperLEZeroGroup (g ≫ sZ) f G hG) :
    IsCohomologicallyProperLEZeroGroup sZ (f ≫ g) G hG := by
  rw [isCohomologicallyProperLEZeroGroup_iff_homSheaf] at H ⊢
  intro Z₁ X₁ e _ e' _ h₁ hX P Q
  obtain ⟨f₁, hsq, rfl⟩ := exists_isPullback_factor hX
  have hY := IsPullback.of_hasPullback g e
  have h₀ := H (pullback.fst g e) e' f₁ hsq P Q
  have e₁ : pullback.fst g e ≫ g ≫ sZ = pullback.snd g e ≫ e ≫ sZ := by
    rw [← Category.assoc, hY.w, Category.assoc]
  rw [e₁] at h₀
  exact h₀.comp_isProper

/-- XIII 1.8 for sheaves of groups, in dimension `≤ -1`. -/
theorem IsCohomologicallyProperLENegOneGroup.comp_universallyClosed [UniversallyClosed g]
    (H : IsCohomologicallyProperLENegOneGroup (g ≫ sZ) f G) :
    IsCohomologicallyProperLENegOneGroup sZ (f ≫ g) G := by
  rw [isCohomologicallyProperLENegOneGroup_iff_homSheaf] at H ⊢
  intro Z₁ X₁ e _ e' _ h₁ hX P Q
  obtain ⟨f₁, hsq, rfl⟩ := exists_isPullback_factor hX
  have hY := IsPullback.of_hasPullback g e
  have h₀ := H (pullback.fst g e) e' f₁ hsq P Q
  have e₁ : pullback.fst g e ≫ g ≫ sZ = pullback.snd g e ≫ e ≫ sZ := by
    rw [← Category.assoc, hY.w, Category.assoc]
  rw [e₁] at h₀
  exact h₀.comp_of_universallyClosed

include hG in
/-- For a cartesian square with `Y₁ ⟶ Y` étale and two torsors `Q`, `Q'` under `(f_* F)|Y₁`, there
are `F|X₁`-torsors `R`, `R'` with `Hom(Q, Q') ≅ (f₁)_* Hom(R, R')`. -/
theorem exists_homSheaf_iso_etalePushforward {Y₁ X₁ : Scheme.{u}} {eX : X₁ ⟶ X} {eY : Y₁ ⟶ Y}
    {f₁ : X₁ ⟶ Y₁} [Etale eY] [Etale eX] (hsq : IsPullback eX f₁ f eY)
    (Q Q' : Torsor Y₁.smallEtaleTopology (restrictGroup (pushforwardGroup f G) eY)) :
    ∃ R R' : Torsor X₁.smallEtaleTopology (restrictGroup G eX),
      Nonempty (Torsor.homSheaf Q Q' ≅ (etalePushforward f₁).obj (Torsor.homSheaf R R')) := by
  have key : ∀ Q : Torsor Y₁.smallEtaleTopology (restrictGroup (pushforwardGroup f G) eY),
      ∃ (R : Torsor X₁.smallEtaleTopology (restrictGroup G eX))
        (hR : R.IsLocallyTrivialAlong Y₁.smallEtaleTopology (Scheme.Etale.pullback f₁)),
        Nonempty (R.pushforward (Scheme.Etale.pullback f₁) (Scheme.pushforwardRestrictIso hsq G)
          hR ≅ Q) := by
    intro Q
    obtain ⟨U, hU, hQ⟩ := Scheme.exists_etale_trivialization Q
    exact Torsor.exists_pushforward_iso (Scheme.Etale.pullback f₁)
      (Scheme.pushforwardRestrictIso hsq G) (isSheaf_restrictGroup hG eX) Q hU
      (fun y ↦ (hQ y).some) (Scheme.coversTop_etalePullback hU f₁)
  obtain ⟨R, hR, ⟨i⟩⟩ := key Q
  obtain ⟨R', hR', ⟨i'⟩⟩ := key Q'
  exact ⟨R, R', ⟨Torsor.homSheafIsoOfIso i.symm i'.symm ≪≫
    (Torsor.homPushforwardIso _ _ R R' hR hR').symm⟩⟩

/-- XIII 1.7, dimension `≤ 0`: if `(F, f ≫ g)` is cohomologically proper relative to `S` in
dimension `≤ 0` and `(F, f)` in dimension `≤ -1`, then `(f_* F, g)` is cohomologically proper
relative to `S` in dimension `≤ 0`. -/
theorem IsCohomologicallyProperLEZeroGroup.pushforward
    (H : IsCohomologicallyProperLEZeroGroup sZ (f ≫ g) G hG)
    (Hf : IsCohomologicallyProperLENegOneGroup (g ≫ sZ) f G) :
    IsCohomologicallyProperLEZeroGroup sZ g (pushforwardGroup f G)
      (isSheaf_pushforwardGroup hG f) := by
  rw [isCohomologicallyProperLEZeroGroup_iff_homSheaf] at H ⊢
  rw [isCohomologicallyProperLENegOneGroup_iff_homSheaf] at Hf
  intro Z₁ Y₁ e _ eY _ g₁ hY Q Q'
  have hsq : IsPullback (pullback.fst f eY) (pullback.snd f eY) f eY := .of_hasPullback f eY
  have hX : IsPullback (pullback.fst f eY) (pullback.snd f eY ≫ g₁) (f ≫ g) e :=
    hsq.paste_vert hY
  obtain ⟨R, R', ⟨i⟩⟩ := exists_homSheaf_iso_etalePushforward hG hsq Q Q'
  have h₀ := H e (pullback.fst f eY) (pullback.snd f eY ≫ g₁) hX R R'
  have h₁ := Hf eY (pullback.fst f eY) (pullback.snd f eY) hsq R R'
  have e₁ : eY ≫ g ≫ sZ = g₁ ≫ e ≫ sZ := by rw [← Category.assoc, hY.w, Category.assoc]
  rw [e₁] at h₁
  exact (h₀.of_comp h₁).of_iso i.symm

/-- XIII 1.9 for sheaves of groups, dimension `≤ 0`: for `f` integral, `(f_* F, g)` is
cohomologically proper relative to `S` in dimension `≤ 0` if and only if `(F, f ≫ g)` is. -/
theorem isCohomologicallyProperLEZeroGroup_pushforward_iff_of_isIntegralHom [IsIntegralHom f] :
    IsCohomologicallyProperLEZeroGroup sZ g (pushforwardGroup f G)
        (isSheaf_pushforwardGroup hG f) ↔
      IsCohomologicallyProperLEZeroGroup sZ (f ≫ g) G hG := by
  refine ⟨fun H ↦ ?_, fun H ↦ H.pushforward hG
    (isCohomologicallyProperLENegOneGroup_of_universallyClosed (g ≫ sZ) f G)⟩
  rw [isCohomologicallyProperLEZeroGroup_iff_homSheaf] at H ⊢
  intro Z₁ X₁ e _ eX _ h₁ hX P P'
  obtain ⟨f₁, hsq, rfl⟩ := exists_isPullback_factor hX
  have hY := IsPullback.of_hasPullback g e
  have : IsIntegralHom f₁ := MorphismProperty.of_isPullback hsq ‹_›
  have hP := isLocallyTrivialAlong_of_isIntegralHom (f := f₁) P
  have hP' := isLocallyTrivialAlong_of_isIntegralHom (f := f₁) P'
  have h₀ := (H e (pullback.fst g e) (pullback.snd g e) hY
    (P.pushforward (Scheme.Etale.pullback f₁) (Scheme.pushforwardRestrictIso hsq G) hP)
    (P'.pushforward (Scheme.Etale.pullback f₁) (Scheme.pushforwardRestrictIso hsq G) hP')).of_iso
      (Torsor.homPushforwardIso _ _ P P' hP hP').symm
  exact ((isCohomologicallyProperLEZero_of_isIntegralHom f₁ _).of_id _).comp h₀

end Composition

end SGA.SGA1.ExposeXIII
