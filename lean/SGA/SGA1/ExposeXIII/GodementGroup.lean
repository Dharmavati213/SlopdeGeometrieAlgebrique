/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Etale.IndFiniteGroup
import SGA.Foundations.Etale.SectionsPointwiseSepClosed
import SGA.Foundations.Etale.TorsorPushforward
import SGA.SGA1.ExposeXIII.TorsorChart

/-!
# SGA 1, Exposé XIII, 1.8: the direct image from a product of geometric points

Let `u : Λ ⟶ X` be a surjective morphism from a scheme over which étale coverings split, and `F` a sheaf of groups on `X`.

* `nonempty_of_torsor_pushforwardGroup`: a torsor under a direct image from `Λ` has a global section.
* `godementGroup u hF`: the group `u_* u^* F`. The group `F` is a subgroup of it (`injective_toGodementGroup`).
* `exists_homOver_godementGroup`: a torsor under `F` has an equivariant map to `u_* u^* F`.
* `exists_torsorChart_of_homOver`: so a torsor under `F` with a map to `P'` gives a chart of `P'`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite
open AlgebraicGeometry.Scheme (SectionMap section_eq_of_local IsPointwiseSepClosed etalePullbackGroup etaleUnitGroup etalePullbackMapIso)

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace SGA.SGA1.ExposeXIII

section Sections

variable {Λ Y Y₁ M : Scheme.{u}} {v : Λ ⟶ Y} {e : Y₁ ⟶ Y} [Etale e] {eM : M ⟶ Λ} [Etale eM] {q : M ⟶ Y₁} (hsq : IsPullback eM q v e) [IsAffine M]
  (hM : IsPointwiseSepClosed Γ(M, ⊤)) {H : Λ.Etaleᵒᵖ ⥤ GrpCat.{u}} (hH : Presieve.IsSheaf Λ.smallEtaleTopology (H ⋙ forget GrpCat))

include hsq hM hH in
/-- A torsor under a direct image from `Λ` has a global section, if every étale covering of the part of `Λ` over its base splits. -/
theorem nonempty_of_torsor_pushforwardGroup (T : Torsor Y₁.smallEtaleTopology (restrictGroup (pushforwardGroup v H) e)) :
    Nonempty (T.obj.obj (op (Scheme.Etale.top Y₁))) := by
  obtain ⟨U, hU, hT⟩ := Scheme.exists_etale_trivialization T
  obtain ⟨R, hR, ⟨i⟩⟩ := Torsor.exists_pushforward_iso (Scheme.Etale.pullback q) (Scheme.pushforwardRestrictIso hsq H) (isSheaf_restrictGroup hH eM) T hU
    (fun y ↦ (hT y).some) (Scheme.coversTop_etalePullback hU q)
  obtain ⟨r⟩ := hM.nonempty_top R.toSheaf fun x ↦ by
    obtain ⟨V, a, z, ⟨s⟩, hz⟩ := (Scheme.mem_smallEtaleTopology_iff _ _).1 (R.nonemptySieve_mem (Scheme.Etale.top M)) x
    have ha : a.left = V.hom := (Category.comp_id _).symm.trans (MorphismProperty.Over.w a)
    exact ⟨V, z, (congr($ha.symm z)).trans hz, ⟨s⟩⟩
  exact ⟨i.hom.hom.app (op (Scheme.Etale.top Y₁))
    (show (R.pushforward _ _ hR).obj.obj (op (Scheme.Etale.top Y₁)) from
      R.obj.map ((Scheme.Etale.isTerminalTop M).from ((Scheme.Etale.pullback q).obj (Scheme.Etale.top Y₁))).op r)⟩

end Sections

section Embedding

variable {X Λ : Scheme.{u}} (u : Λ ⟶ X) {F : X.Etaleᵒᵖ ⥤ GrpCat.{u}} (hF : Presieve.IsSheaf X.smallEtaleTopology (F ⋙ forget GrpCat))

/-- The direct image of the inverse image of a sheaf of groups. -/
abbrev godementGroup : X.Etaleᵒᵖ ⥤ GrpCat.{u} := pushforwardGroup u (etalePullbackGroup u hF)

lemma isSheaf_godementGroup : Presieve.IsSheaf X.smallEtaleTopology (godementGroup u hF ⋙ forget GrpCat) :=
  isSheaf_pushforwardGroup (Scheme.isSheaf_etalePullbackGroup u hF) u

/-- The map from a sheaf of groups to the direct image of its inverse image. -/
abbrev toGodementGroup : F ⟶ godementGroup u hF := etaleUnitGroup u hF

variable [Surjective u]

lemma injective_toGodementGroup (U : X.Etaleᵒᵖ) : Function.Injective ((toGodementGroup u hF).app U) := by
  intro x y h
  refine section_eq_of_local (PresheafOfGroups.toSheaf F hF) (V := U.unop) fun z ↦ ?_
  have hs : Surjective (pullback.fst U.unop.hom u) := MorphismProperty.of_isPullback (P := @Surjective) (IsPullback.of_hasPullback U.unop.hom u).flip inferInstance
  obtain ⟨t, ht⟩ := hs.surj z
  obtain ⟨V, a, v, hv, e⟩ := (SectionMap.isInverseImage_unitGroup (m := u) hF).eq_local U.unop x y ((Scheme.Etale.pullback u).obj U.unop)
    (pullback.fst U.unop.hom u) pullback.condition (by
      change (etalePullbackGroup u hF).map _ ((etaleUnitGroup u hF).app U x) = (etalePullbackGroup u hF).map _ ((etaleUnitGroup u hF).app U y)
      exact congrArg _ h) t
  exact ⟨V, a, v, hv.trans ht, e⟩

variable {u hF} {E : X.Etale} [Etale E.hom] (R : Torsor E.left.smallEtaleTopology (restrictGroup F E.hom))

omit [Surjective u] in
/-- A torsor on an étale scheme `E` has an equivariant map to `G`, if every étale covering of the part of `Λ` over `E` splits. -/
theorem exists_homOver_godementGroup [IsAffine ((Scheme.Etale.pullback u).obj E).left] (hE : IsPointwiseSepClosed Γ(((Scheme.Etale.pullback u).obj E).left, ⊤)) :
    Nonempty (Torsor.HomOver (Functor.whiskerLeft (Scheme.Etale.map E.hom).op (toGodementGroup u hF)) R
      (Scheme.etaleRestrictTorsor E.hom (Torsor.trivial X.smallEtaleTopology (godementGroup u hF) (isSheaf_godementGroup u hF)))) := by
  let E₁ := (Scheme.Etale.pullback u).obj E
  have hE₁ : Etale E₁.hom := E₁.prop
  let p : E₁.left ⟶ E.left := pullback.fst E.hom u
  have hp : p ≫ E.hom = E₁.hom ≫ u := pullback.condition
  have hsq : IsPullback E₁.hom p u E.hom := (IsPullback.of_hasPullback E.hom u).flip
  let Φ := (SectionMap.unitGroup u hF).restrict E.hom E₁.hom p hp
  have HΦ : Φ.IsInverseImage := (SectionMap.isInverseImage_unitGroup hF).restrict E.hom E₁.hom p hp
  have hΦ : SectionMap.IsGroupMap (G := restrictGroup F E.hom) (G' := restrictGroup (etalePullbackGroup u hF) E₁.hom) Φ :=
    (SectionMap.isGroupMap_unitGroup hF).restrict E.hom E₁.hom p hp
  obtain ⟨R', Ω, hΩ⟩ := SectionMap.exists_torsor (isSheaf_restrictGroup hF E.hom) (isSheaf_restrictGroup (Scheme.isSheaf_etalePullbackGroup u hF) E₁.hom) HΦ hΦ R
  obtain ⟨ρ⟩ := hE.nonempty_top R'.toSheaf fun x ↦ by
    obtain ⟨V, a, z, ⟨s⟩, hz⟩ := (Scheme.mem_smallEtaleTopology_iff _ _).1 (R'.nonemptySieve_mem (Scheme.Etale.top E₁.left)) x
    have ha : a.left = V.hom := (Category.comp_id _).symm.trans (MorphismProperty.Over.w a)
    exact ⟨V, z, (congr($ha.symm z)).trans hz, ⟨s⟩⟩
  let F₁ := etalePullbackGroup u hF
  let o (K : E.left.Etale) : E₁.left.Etale := (Scheme.Etale.pullback p).obj K
  let t (K : E₁.left.Etale) : R'.obj.obj (op K) := R'.obj.map ((Scheme.Etale.isTerminalTop E₁.left).from K).op ρ
  have ht {K K' : E₁.left.Etale} (a : K' ⟶ K) : R'.obj.map a.op (t K) = t K' := by
    simp only [t]
    rw [← Functor.map_comp_apply, ← op_comp]
    exact congrArg (fun r : K' ⟶ Scheme.Etale.top E₁.left ↦ R'.obj.map r.op ρ) ((Scheme.Etale.isTerminalTop E₁.left).hom_ext _ _)
  let r (K : E.left.Etale) := etalePullbackMapIso hsq K
  let c (K : E.left.Etale) (x : R.obj.obj (op K)) : F₁.obj (op ((Scheme.Etale.map E₁.hom).obj (o K))) := R'.diff (t (o K)) (Ω.family K x)
  have hc {K K' : E.left.Etale} (a : K' ⟶ K) (x : R.obj.obj (op K)) : F₁.map ((Scheme.Etale.map E₁.hom).map ((Scheme.Etale.pullback p).map a)).op (c K x) =
      c K' (R.obj.map a.op x) := by
    refine (R'.map_diff ((Scheme.Etale.pullback p).map a).op _ _).trans ?_
    rw [ht, Ω.family_naturality]
  have hr {K K' : E.left.Etale} (a : K' ⟶ K) : (Scheme.Etale.pullback u).map ((Scheme.Etale.map E.hom).map a) ≫ (r K).inv =
      (r K').inv ≫ (Scheme.Etale.map E₁.hom).map ((Scheme.Etale.pullback p).map a) := by
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
    exact Scheme.etalePullbackMapIso_naturality hsq a
  refine ⟨⟨{ app := fun K ↦ ↾fun x ↦ F₁.map (r K.unop).inv.op (c K.unop x), naturality := fun K K' a ↦ ?_ }, fun K g x ↦ ?_⟩⟩
  · refine ConcreteCategory.hom_ext _ _ fun x ↦ ?_
    change F₁.map (r K'.unop).inv.op (c K'.unop (R.obj.map a.unop.op x)) =
      F₁.map ((Scheme.Etale.pullback u).map ((Scheme.Etale.map E.hom).map a.unop)).op (F₁.map (r K.unop).inv.op (c K.unop x))
    rw [← hc, ← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp, hr]
  · change F₁.map (r K.unop).inv.op (c K.unop (g • x)) =
      (show F₁.obj (op ((Scheme.Etale.pullback u).obj ((Scheme.Etale.map E.hom).obj K.unop))) from (etaleUnitGroup u hF).app _ g) *
        F₁.map (r K.unop).inv.op (c K.unop x)
    have h₁ : c K.unop (g • x) = Φ.gapp (G := restrictGroup F E.hom) (G' := restrictGroup F₁ E₁.hom) (V := o K.unop) (pullback.fst K.unop.hom p) pullback.condition g * c K.unop x := by
      refine (congrArg (R'.diff (t (o K.unop))) (hΩ _ _ g x)).trans ?_
      exact R'.diff_smul_right _ _ _
    rw [h₁, map_mul]
    refine congrArg (· * _) ?_
    -- the two ways to write the image of `g`
    let gx : F.obj (op ((Scheme.Etale.map E.hom).obj K.unop)) := g
    have h₂ := (SectionMap.unitGroup u hF).map_app (W := (Scheme.Etale.map E.hom).obj K.unop) (V := (Scheme.Etale.map E₁.hom).obj (o K.unop))
      (V' := (Scheme.Etale.pullback u).obj ((Scheme.Etale.map E.hom).obj K.unop)) (pullback.fst K.unop.hom p) (by
        change pullback.fst K.unop.hom p ≫ K.unop.hom ≫ E.hom = (pullback.snd K.unop.hom p ≫ E₁.hom) ≫ u
        rw [pullback.condition_assoc, hp, Category.assoc]) (r K.unop).inv (pullback.fst (K.unop.hom ≫ E.hom) u) pullback.condition (by
        rw [← Scheme.etalePullbackMapIso_hom_left_fst hsq K.unop]
        have h₃ : (r K.unop).inv.left ≫ (r K.unop).hom.left = 𝟙 _ := congrArg (fun s ↦ s.left) (r K.unop).inv_hom_id
        exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ pullback.fst (K.unop.hom ≫ E.hom) u) h₃).trans (Category.id_comp _))) gx
    refine h₂.trans ?_
    exact SectionMap.ofFamily_app_fst (A := F ⋙ forget GrpCat) (A' := F₁ ⋙ forget GrpCat) (fun W g ↦ (etaleUnitGroup u hF).app (op W) g)
      (Scheme.isInverseImageMap_unit u (PresheafOfGroups.toSheaf F hF)).naturality ((Scheme.Etale.map E.hom).obj K.unop) gx

end Embedding

section Chart

variable {X X' Y Y' : Scheme.{u}} {f : X ⟶ Y} {f' : X' ⟶ Y'} {m : X' ⟶ X} {k : Y' ⟶ Y} {w : m ≫ f = f' ≫ k}
  {F G : X.Etaleᵒᵖ ⥤ GrpCat.{u}} {φ : F ⟶ G} {hG : Presieve.IsSheaf X.smallEtaleTopology (G ⋙ forget GrpCat)}
  {A : Sheaf X.smallEtaleTopology (Type u)} {π : (Torsor.trivial X.smallEtaleTopology G hG).obj ⟶ A.obj}
  {F' : X'.Etaleᵒᵖ ⥤ GrpCat.{u}} {Φ : SectionMap m (F ⋙ forget GrpCat) (F' ⋙ forget GrpCat)} {P' : Torsor X'.smallEtaleTopology F'}
  {N : Y'.Etale} {V : Y.Etale} {n : N.left ⟶ V.left} {hn : n ≫ V.hom = N.hom ≫ k}

/-- A torsor under `F` with an equivariant map to `G` and a map to `P'` gives a chart of `P'`. -/
theorem exists_torsorChart_of_homOver (hA : Torsor.IsQuotient φ (Torsor.trivial X.smallEtaleTopology G hG) A π) (hφ : ∀ U, Function.Injective (φ.app U))
    (R : Torsor ((Scheme.Etale.pullback f).obj V).left.smallEtaleTopology (restrictGroup F ((Scheme.Etale.pullback f).obj V).hom))
    (Θ : SectionMap (SectionMap.directImageMap w n hn) R.obj (Scheme.etaleRestrictTorsor ((Scheme.Etale.pullback f').obj N).hom P').obj)
    (hΘ : SectionMap.IsEquivariant (G := restrictGroup F ((Scheme.Etale.pullback f).obj V).hom) (G' := restrictGroup F' ((Scheme.Etale.pullback f').obj N).hom)
      (P := R) (P' := Scheme.etaleRestrictTorsor ((Scheme.Etale.pullback f').obj N).hom P')
      (Φ.restrict ((Scheme.Etale.pullback f).obj V).hom ((Scheme.Etale.pullback f').obj N).hom (SectionMap.directImageMap w n hn)
        (SectionMap.directImageMap_hom w n hn)) Θ)
    (ι : Torsor.HomOver (Functor.whiskerLeft (Scheme.Etale.map ((Scheme.Etale.pullback f).obj V).hom).op φ) R
      (Scheme.etaleRestrictTorsor ((Scheme.Etale.pullback f).obj V).hom (Torsor.trivial X.smallEtaleTopology G hG))) :
    ∃ e : A.obj.obj (op ((Scheme.Etale.pullback f).obj V)), Nonempty (TorsorChart w φ π Φ P' n hn e) := by
  let E := (Scheme.Etale.pullback f).obj V
  let E' := (Scheme.Etale.pullback f').obj N
  have hE := hA.restrict E.left.smallEtaleTopology (Scheme.Etale.map E.hom)
  obtain ⟨s, hs, hP⟩ := hE.exists_section ι
  -- the section of the quotient
  let τ : E ⟶ (Scheme.Etale.map E.hom).obj (Scheme.Etale.top E.left) := MorphismProperty.Over.homMk (𝟙 _) (by
    change 𝟙 _ ≫ 𝟙 _ ≫ E.hom = E.hom
    rw [Category.id_comp, Category.id_comp])
  let s₀ : A.obj.obj (op ((Scheme.Etale.map E.hom).obj (Scheme.Etale.top E.left))) := s (op (Scheme.Etale.top E.left))
  let e : A.obj.obj (op E) := A.obj.map τ.op s₀
  have he (K : E.left.Etale) : (show A.obj.obj (op ((Scheme.Etale.map E.hom).obj K)) from s (op K)) = A.obj.map (overHom K).op e := by
    refine (hs ((Scheme.Etale.isTerminalTop E.left).from K).op).symm.trans ?_
    change A.obj.map ((Scheme.Etale.map E.hom).map ((Scheme.Etale.isTerminalTop E.left).from K)).op s₀ = _
    rw [map_map_section]
    refine congrArg (fun r : _ ⟶ _ ↦ A.obj.map r.op s₀) (MorphismProperty.Over.Hom.ext ?_)
    have h₁ : ((Scheme.Etale.isTerminalTop E.left).from K).left = K.hom :=
      (Category.comp_id _).symm.trans (MorphismProperty.Over.w ((Scheme.Etale.isTerminalTop E.left).from K))
    exact h₁.trans (Category.comp_id _).symm
  -- the section of the torsor given by a section of `G`
  have key {K : X.Etale} (κ : K ⟶ E) (x : G.obj (op K)) (hx : quo π x = A.obj.map κ.op e) :
      ∃! r : R.obj.obj (op (asOver κ)), (show G.obj (op ((Scheme.Etale.map E.hom).obj (asOver κ))) from ι.hom.app (op (asOver κ)) r) =
        G.map (asOverIso κ).hom.op x := by
    refine hE.exists_of_app_eq (fun _ ↦ hφ _) ι hs hP (U := op (asOver κ)) (G.map (asOverIso κ).hom.op x) ?_
    refine (map_quo π (asOverIso κ).hom x).symm.trans ((congrArg (A.obj.map (asOverIso κ).hom.op) hx).trans ?_)
    rw [map_map_section, asOverIso_comp]
    exact (he _).symm
  choose r hr hru using @key
  have hj (b : Probe w n hn) : b.j ≫ (asOver b.κ).hom = (asOver b.μ).hom ≫ SectionMap.directImageMap w n hn := b.hc
  let val (b : Probe w n hn) (x : G.obj (op b.K)) (hx : quo π x = A.obj.map b.κ.op e) : P'.obj.obj (op b.M) :=
    P'.obj.map (asOverIso b.μ).inv.op (Θ.app (W := asOver b.κ) (V := asOver b.μ) b.j (hj b) (r b.κ x hx))
  refine ⟨e, ⟨⟨val, fun b b' s₁ t₁ hs₁ ht₁ hst x hx hx' ↦ ?_, fun b g x hx hx' ↦ ?_⟩⟩⟩
  · let s₂ : asOver b'.κ ⟶ asOver b.κ := MorphismProperty.Over.homMk s₁.left (congrArg (fun r ↦ r.left) hs₁)
    let t₂ : asOver b'.μ ⟶ asOver b.μ := MorphismProperty.Over.homMk t₁.left (congrArg (fun r ↦ r.left) ht₁)
    have h₁ : R.obj.map s₂.op (r b.κ x hx) = r b'.κ (G.map s₁.op x) hx' := by
      refine hru b'.κ _ hx' _ ?_
      refine (NatTrans.naturality_apply ι.hom s₂.op (r b.κ x hx)).trans ?_
      change G.map ((Scheme.Etale.map E.hom).map s₂).op _ = _
      refine (congrArg (G.map ((Scheme.Etale.map E.hom).map s₂).op) (hr b.κ x hx)).trans ?_
      rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp]
      exact congrArg (fun r : _ ⟶ b.K ↦ G.map r.op x) (MorphismProperty.Over.Hom.ext ((Category.comp_id _).trans (Category.id_comp _).symm))
    have h₂ := Θ.map_app_eq (W := asOver b.κ) (V := asOver b.μ) b.j (hj b) t₂ s₂ b'.j (hj b') hst (r b.κ x hx)
    rw [h₁] at h₂
    change P'.obj.map t₁.op (P'.obj.map (asOverIso b.μ).inv.op _) = P'.obj.map (asOverIso b'.μ).inv.op _
    rw [← h₂]
    change _ = P'.obj.map (asOverIso b'.μ).inv.op (P'.obj.map ((Scheme.Etale.map E'.hom).map t₂).op _)
    rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp]
    refine congrArg (fun r : _ ⟶ (Scheme.Etale.map E'.hom).obj (asOver b.μ) ↦ P'.obj.map r.op _) (MorphismProperty.Over.Hom.ext ?_)
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  · let g₂ : F.obj (op ((Scheme.Etale.map E.hom).obj (asOver b.κ))) := F.map (asOverIso b.κ).hom.op g
    have h₁ : (show (restrictGroup F E.hom).obj (op (asOver b.κ)) from g₂) • r b.κ x hx = r b.κ _ hx' := by
      refine hru b.κ _ hx' _ ?_
      refine (ι.map_smul (op (asOver b.κ)) g₂ (r b.κ x hx)).trans ?_
      change φ.app (op ((Scheme.Etale.map E.hom).obj (asOver b.κ))) g₂ * _ = _
      rw [map_mul, NatTrans.naturality_apply]
      exact congrArg (_ * ·) (hr b.κ x hx)
    change P'.obj.map (asOverIso b.μ).inv.op _ = _ • P'.obj.map (asOverIso b.μ).inv.op _
    rw [← h₁]
    have hk : b.j ≫ ((Scheme.Etale.map E.hom).obj (asOver b.κ)).hom = ((Scheme.Etale.map E'.hom).obj (asOver b.μ)).hom ≫ m := by
      have h₃ : b.κ.left ≫ E.hom = b.K.hom := MorphismProperty.Over.w b.κ
      have h₄ : b.μ.left ≫ E'.hom = b.M.hom := MorphismProperty.Over.w b.μ
      change b.j ≫ b.κ.left ≫ E.hom = (b.μ.left ≫ E'.hom) ≫ m
      rw [h₃, h₄, b.hj]
    have hk' : (b.j ≫ 𝟙 b.K.left) ≫ b.K.hom = ((Scheme.Etale.map E'.hom).obj (asOver b.μ)).hom ≫ m := by
      have h₄ : b.μ.left ≫ E'.hom = b.M.hom := MorphismProperty.Over.w b.μ
      change (b.j ≫ 𝟙 b.K.left) ≫ b.K.hom = (b.μ.left ≫ E'.hom) ≫ m
      rw [Category.comp_id, h₄, b.hj]
    have e₁ := hΘ (W := asOver b.κ) (V := asOver b.μ) b.j (hj b) g₂ (r b.κ x hx)
    have e₂ : Φ.app (W := (Scheme.Etale.map E.hom).obj (asOver b.κ)) (V := (Scheme.Etale.map E'.hom).obj (asOver b.μ)) b.j hk g₂ =
        Φ.app (W := b.K) (V := (Scheme.Etale.map E'.hom).obj (asOver b.μ)) (b.j ≫ 𝟙 b.K.left) hk' g :=
      Φ.app_map (W' := (Scheme.Etale.map E.hom).obj (asOver b.κ)) (V := (Scheme.Etale.map E'.hom).obj (asOver b.μ)) b.j hk (asOverIso b.κ).hom
        (b.j ≫ 𝟙 b.K.left) hk' rfl g
    have e₃ := Φ.map_app (W := b.K) (V := (Scheme.Etale.map E'.hom).obj (asOver b.μ)) (V' := b.M) (b.j ≫ 𝟙 b.K.left) hk' (asOverIso b.μ).inv b.j b.hj
      ((Category.id_comp _).trans (Category.comp_id _)) g
    refine (congrArg (P'.obj.map (asOverIso b.μ).inv.op) e₁).trans ((P'.map_smul' (asOverIso b.μ).inv.op _ _).trans ?_)
    refine congrArg (· • _) ?_
    exact (congrArg (F'.map (asOverIso b.μ).inv.op) e₂).trans e₃

end Chart

end SGA.SGA1.ExposeXIII
