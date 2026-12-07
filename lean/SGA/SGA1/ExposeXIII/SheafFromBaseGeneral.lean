/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Etale.LocalAcyclicityComparison
import SGA.SGA1.ExposeXIII.SheafFromBase

/-!
# SGA 4 XV 1.15, over any quasi-compact and quasi-separated base

Let `f : X ⟶ S` be flat, quasi-compact and quasi-separated, locally `0`-acyclic, with connected geometric fibres, and `F` a sheaf of sets on `X` which is constant on the
geometric fibres. Then `F` is the inverse image of a sheaf on `S` (`isInverseImage_pushMap_of_isLocallyZeroAcyclic`).

The sheaf `F` is contained in an inverse image `F₁` of a sheaf on `S` (a direct image from the scheme of all geometric points). The part of `X` where a section of `F₁`
is in `F` is a union of fibres. It is open, so it is the inverse image of an open subset of `S`, because `f` is flat and surjective.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite
open AlgebraicGeometry.Scheme (SectionMap ConstantValue etalePullback etalePushforward etaleAgreementLocus)

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA1.ExposeXIII

section Constant

variable {T : Scheme.{u}}

/-- A sheaf isomorphic to a constant one is constant. -/
noncomputable def constantValueOfIso {A B : Sheaf T.smallEtaleTopology (Type u)} (i : A ≅ B) {E : Type u} (κ : ConstantValue A E) : ConstantValue B E where
  γ W e := i.hom.hom.app (op W) (κ.γ W e)
  map_γ a e := (NatTrans.naturality_apply i.hom.hom a.op _).symm.trans (congrArg _ (κ.map_γ a e))
  exists_local W x w := by
    have hi (W : T.Etale) (x : B.obj.obj (op W)) : i.hom.hom.app (op W) (i.inv.hom.app (op W) x) = x :=
      congrArg (fun k : B ⟶ B ↦ k.hom.app (op W) x) i.inv_hom_id
    obtain ⟨V, a, e, hv, he⟩ := κ.exists_local W (i.inv.hom.app (op W) x) w
    refine ⟨V, a, e, hv, ?_⟩
    rw [← he, NatTrans.naturality_apply, hi]
  γ_injective W w := by
    have hi (x : A.obj.obj (op W)) : i.inv.hom.app (op W) (i.hom.hom.app (op W) x) = x :=
      congrArg (fun k : A ⟶ A ↦ k.hom.app (op W) x) i.hom_inv_id
    refine Function.Injective.comp (fun x y h ↦ ?_) (κ.γ_injective W w)
    rw [← hi x, ← hi y, h]

/-- The inverse image of a sheaf on the spectrum of a separably closed field is constant. -/
lemma exists_constantValue_of_sepClosed {K : Type u} [Field K] [IsSepClosed K] (M : Sheaf (Spec (.of K)).smallEtaleTopology (Type u)) (q : T ⟶ Spec (.of K)) :
    ∃ E : Type u, Nonempty (ConstantValue ((etalePullback q).obj M) E) := by
  have h₁ := Scheme.isIso_constantSheafAdj_counit_app M
  obtain ⟨κ⟩ := Scheme.nonempty_constantValue (asIso ((constantSheafAdj _ (Type u) (Scheme.Etale.isTerminalTop (Spec (.of K)))).counit.app M))
  exact ⟨_, ⟨constantValuePullback κ q⟩⟩

end Constant

section Fibre

variable {X S : Scheme.{u}} {f : X ⟶ S} {W : S.Etale}

/-- Two points of `X ×_S W` over the same point of `W`: a connected geometric fibre with two points over them. -/
lemma exists_geometric_fibre (hconn : ∀ (K : Type u) [Field K] [IsSepClosed K] (s : Spec (.of K) ⟶ S), ConnectedSpace ↥(pullback f s))
    (z z' : ((Scheme.Etale.pullback f).obj W).left) (hz : pullback.fst W.hom f z = pullback.fst W.hom f z') :
    ∃ (K : Type u) (_ : Field K) (_ : IsSepClosed K) (s : Spec (.of K) ⟶ S) (m : pullback f s ⟶ ((Scheme.Etale.pullback f).obj W).left) (y y' : ↥(pullback f s)),
      m ≫ ((Scheme.Etale.pullback f).obj W).hom = pullback.fst f s ∧ m y = z ∧ m y' = z' ∧ ConnectedSpace ↥(pullback f s) := by
  let w := pullback.fst W.hom f z
  let sW : Spec (.of (AlgebraicClosure (W.left.residueField w))) ⟶ W.left := W.left.fromSpecAlgClosure w
  have hsW (p : Spec (.of (AlgebraicClosure (W.left.residueField w)))) : sW p = w :=
    (congrArg sW (Subsingleton.elim (α := ↥(Spec (.of (AlgebraicClosure (W.left.residueField w))))) p _)).trans (Scheme.fromSpecAlgClosure_apply _ _)
  let s := sW ≫ W.hom
  let m : pullback f s ⟶ pullback W.hom f := pullback.lift (pullback.snd f s ≫ sW) (pullback.fst f s) (by
    rw [Category.assoc, pullback.condition])
  have hm₁ : m ≫ pullback.fst W.hom f = pullback.snd f s ≫ sW := pullback.lift_fst _ _ _
  have hm₂ : m ≫ pullback.snd W.hom f = pullback.fst f s := pullback.lift_snd _ _ _
  have hsq : IsPullback m (pullback.snd f s) (pullback.fst W.hom f) sW := by
    refine IsPullback.of_right (h₁₂ := pullback.snd W.hom f) (h₂₂ := W.hom) (v₁₃ := f) ?_ hm₁ (IsPullback.of_hasPullback W.hom f).flip
    rw [hm₂]
    exact IsPullback.of_hasPullback f s
  have hpt (z : ↥(pullback W.hom f)) (hz : pullback.fst W.hom f z = w) : ∃ y, m y = z := by
    obtain ⟨p⟩ : Nonempty (Spec (.of (AlgebraicClosure (W.left.residueField w)))) := inferInstance
    obtain ⟨q, hq, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := pullback.fst W.hom f) (g := sW) z p (hz.trans (hsW p).symm)
    refine ⟨hsq.isoPullback.inv q, ?_⟩
    rw [← Scheme.Hom.comp_apply, hsq.isoPullback_inv_fst]
    exact hq
  obtain ⟨y, hy⟩ := hpt z rfl
  obtain ⟨y', hy'⟩ := hpt z' hz.symm
  exact ⟨_, inferInstance, inferInstance, s, m, y, y', hm₂, hy, hy', hconn _ s⟩

variable {F : Sheaf X.smallEtaleTopology (Type u)} (hconn : ∀ (K : Type u) [Field K] [IsSepClosed K] (s : Spec (.of K) ⟶ S), ConnectedSpace ↥(pullback f s))
  (hF : IsFibrewiseConstant f F)

include hconn hF

/-- If two sections of `F` on `X ×_S W` agree near a point, then they agree near all the points of the fibre. -/
lemma mem_agreementLocus_of_fibre (x y : F.obj.obj (op ((Scheme.Etale.pullback f).obj W))) (z z' : ((Scheme.Etale.pullback f).obj W).left)
    (hz : pullback.fst W.hom f z = pullback.fst W.hom f z') (h : z ∈ etaleAgreementLocus F x y) : z' ∈ etaleAgreementLocus F x y := by
  obtain ⟨K, _, _, s, m, p, p', hm, hp, hp', hc⟩ := exists_geometric_fibre hconn z z' hz
  obtain ⟨E, ⟨κ⟩⟩ := hF K s
  let XW := (Scheme.Etale.pullback f).obj W
  obtain ⟨T, hT, hTl⟩ : ∃ (T : (pullback f s).Etale) (_ : IsIso T.hom), PreconnectedSpace T.left :=
    ⟨Scheme.Etale.mk (𝟙 _), inferInstanceAs (IsIso (𝟙 _)), hc.toPreconnectedSpace⟩
  let Θ := SectionMap.unitSheaf (pullback.fst f s) F
  have hΘ : Θ.IsInverseImage := SectionMap.isInverseImage_unitSheaf _ F
  have hk : (T.hom ≫ m) ≫ XW.hom = T.hom ≫ pullback.fst f s := by rw [Category.assoc, hm]
  have hTinv (q : ↥(pullback f s)) : T.hom (inv T.hom q) = q := by
    rw [← Scheme.Hom.comp_apply, IsIso.inv_hom_id]
    rfl
  have hTm (q : ↥(pullback f s)) : (T.hom ≫ m) (inv T.hom q) = m q := (Scheme.Hom.comp_apply _ _ _).trans (congrArg m (hTinv q))
  have heq : Θ.app (T.hom ≫ m) hk x = Θ.app (T.hom ≫ m) hk y := by
    refine constantValue_eq_of_agree κ (inv T.hom p) ?_
    obtain ⟨V, g, v, hV, hv⟩ := h
    -- the inverse image of the neighbourhood
    obtain ⟨q, hq₁, hq₂⟩ := Scheme.Pullback.exists_preimage_pullback (f := g.left) (g := T.hom ≫ m) v (inv T.hom p)
      (hv.trans (hp.symm.trans (hTm p).symm))
    have hge : Etale g.left := Scheme.etale_etaleHom_left g
    have hTe : Etale T.hom := T.prop
    let N : (pullback f s).Etale := Scheme.Etale.mk (pullback.snd g.left (T.hom ≫ m) ≫ T.hom)
    let b : N ⟶ T := MorphismProperty.Over.homMk (pullback.snd g.left (T.hom ≫ m)) rfl
    have hg : g.left ≫ XW.hom = V.hom := MorphismProperty.Over.w g
    have hl : pullback.fst g.left (T.hom ≫ m) ≫ V.hom = N.hom ≫ pullback.fst f s := by
      change _ = (pullback.snd g.left (T.hom ≫ m) ≫ T.hom) ≫ pullback.fst f s
      rw [← hg, pullback.condition_assoc, Category.assoc, Category.assoc, hm]
    have key (t : F.obj.obj (op XW)) : ((etalePullback (pullback.fst f s)).obj F).obj.map b.op (Θ.app (T.hom ≫ m) hk t) =
        Θ.app (pullback.fst g.left (T.hom ≫ m)) hl (F.obj.map g.op t) :=
      Θ.map_app_eq (T.hom ≫ m) hk b g (pullback.fst g.left (T.hom ≫ m)) hl pullback.condition t
    exact ⟨N, b, q, by rw [key, key, hV], hq₂⟩
  obtain ⟨V, g, v, hv, hV⟩ := hΘ.eq_local XW x y T (T.hom ≫ m) hk heq (inv T.hom p')
  exact ⟨V, g, v, hV, hv.trans ((hTm p').trans hp')⟩

/-- A sheaf `F` contained in the inverse image `F₁` of a sheaf on `S`: if a section of `F₁` on `X ×_S W` is in `F` near a point, then it is in `F` near all the points of
the fibre. -/
lemma mem_subsheafLocus_of_fibre {F₁ : Sheaf X.smallEtaleTopology (Type u)} (i : F ⟶ F₁) {H : Sheaf S.smallEtaleTopology (Type u)} (hF₁ : Nonempty ((etalePullback f).obj H ≅ F₁))
    (σ : F₁.obj.obj (op ((Scheme.Etale.pullback f).obj W))) (z z' : ((Scheme.Etale.pullback f).obj W).left)
    (hz : pullback.fst W.hom f z = pullback.fst W.hom f z')
    (h : ∃ (V : X.Etale) (g : V ⟶ (Scheme.Etale.pullback f).obj W) (v : V.left) (y : F.obj.obj (op V)), g.left v = z ∧ i.hom.app (op V) y = F₁.obj.map g.op σ) :
    ∃ (V : X.Etale) (g : V ⟶ (Scheme.Etale.pullback f).obj W) (v : V.left) (y : F.obj.obj (op V)), g.left v = z' ∧ i.hom.app (op V) y = F₁.obj.map g.op σ := by
  obtain ⟨K, _, _, s, m, p, p', hm, hp, hp', hc⟩ := exists_geometric_fibre hconn z z' hz
  obtain ⟨E, ⟨κ⟩⟩ := hF K s
  let q := pullback.fst f s
  let XW := (Scheme.Etale.pullback f).obj W
  -- the inverse image of `F₁` is constant
  obtain ⟨E₁, ⟨κ₁⟩⟩ : ∃ E₁ : Type u, Nonempty (ConstantValue ((etalePullback q).obj F₁) E₁) := by
    obtain ⟨j⟩ := hF₁
    obtain ⟨E₁, ⟨κ₁⟩⟩ := exists_constantValue_of_sepClosed ((etalePullback s).obj H) (pullback.snd f s)
    have k₁ := (Scheme.etalePullbackComp (pullback.snd f s) s).app H
    have k₂ := (Scheme.etalePullbackComp q f).app H
    rw [show pullback.snd f s ≫ s = q ≫ f from pullback.condition.symm] at k₁
    exact ⟨E₁, ⟨constantValueOfIso (k₁ ≪≫ k₂.symm ≪≫ (etalePullback q).mapIso j) κ₁⟩⟩
  obtain ⟨T, hT, hTl⟩ : ∃ (T : (pullback f s).Etale) (_ : IsIso T.hom), PreconnectedSpace T.left :=
    ⟨Scheme.Etale.mk (𝟙 _), inferInstanceAs (IsIso (𝟙 _)), hc.toPreconnectedSpace⟩
  have hTe : Etale T.hom := T.prop
  let Θ := SectionMap.unitSheaf q F
  have hΘ : Θ.IsInverseImage := SectionMap.isInverseImage_unitSheaf q F
  let Θ₁ := SectionMap.unitSheaf q F₁
  have hΘ₁ : Θ₁.IsInverseImage := SectionMap.isInverseImage_unitSheaf q F₁
  let iq := (etalePullback q).map i
  have hi {V : X.Etale} {N : (pullback f s).Etale} (k : N.left ⟶ V.left) (hk : k ≫ V.hom = N.hom ≫ q) (y : F.obj.obj (op V)) :
      iq.hom.app (op N) (Θ.app k hk y) = Θ₁.app k hk (i.hom.app (op V) y) := by
    have h₁ : iq.hom.app (op ((Scheme.Etale.pullback q).obj V)) (Scheme.etaleUnitApp q F V y) = Scheme.etaleUnitApp q F₁ V (i.hom.app (op V) y) :=
      (Sheaf.hom_app_congr _ ((Scheme.etaleAdjunction q).unit.naturality i) (op V) y).symm
    exact (NatTrans.naturality_apply iq.hom (Scheme.Etale.toPullback k hk).op (Scheme.etaleUnitApp q F V y)).trans
      (congrArg (((etalePullback q).obj F₁).obj.map (Scheme.Etale.toPullback k hk).op) h₁)
  have hTinv (r : ↥(pullback f s)) : T.hom (inv T.hom r) = r := by
    rw [← Scheme.Hom.comp_apply, IsIso.inv_hom_id]
    rfl
  have hTm (r : ↥(pullback f s)) : (T.hom ≫ m) (inv T.hom r) = m r := (Scheme.Hom.comp_apply _ _ _).trans (congrArg m (hTinv r))
  have hk : (T.hom ≫ m) ≫ XW.hom = T.hom ≫ q := by rw [Category.assoc, hm]
  -- the value of the section of `F` on the fibre
  obtain ⟨V, g, v, y, hv, hy⟩ := h
  have hg : g.left ≫ XW.hom = V.hom := MorphismProperty.Over.w g
  obtain ⟨r, hr₁, hr₂⟩ := Scheme.Pullback.exists_preimage_pullback (f := g.left) (g := T.hom ≫ m) v (inv T.hom p) (hv.trans (hp.symm.trans (hTm p).symm))
  have hge : Etale g.left := Scheme.etale_etaleHom_left g
  let N : (pullback f s).Etale := Scheme.Etale.mk (pullback.snd g.left (T.hom ≫ m) ≫ T.hom)
  let b : N ⟶ T := MorphismProperty.Over.homMk (pullback.snd g.left (T.hom ≫ m)) rfl
  have hl : pullback.fst g.left (T.hom ≫ m) ≫ V.hom = N.hom ≫ q := by
    change _ = (pullback.snd g.left (T.hom ≫ m) ≫ T.hom) ≫ q
    rw [← hg, pullback.condition_assoc, Category.assoc, Category.assoc, hm]
  obtain ⟨N₁, n, e, ⟨r₁, hr₁'⟩, he⟩ := κ.exists_local N (Θ.app (pullback.fst g.left (T.hom ≫ m)) hl y) r
  have hσ : iq.hom.app (op T) (κ.γ T e) = Θ₁.app (T.hom ≫ m) hk σ := by
    refine constantValue_eq_of_agree κ₁ (inv T.hom p) ⟨N₁, n ≫ b, r₁, ?_, ?_⟩
    · have e₁ : ((etalePullback q).obj F₁).obj.map b.op (Θ₁.app (T.hom ≫ m) hk σ) = Θ₁.app (pullback.fst g.left (T.hom ≫ m)) hl (F₁.obj.map g.op σ) :=
        Θ₁.map_app_eq (T.hom ≫ m) hk b g (pullback.fst g.left (T.hom ≫ m)) hl pullback.condition σ
      have e₂ : ((etalePullback q).obj F₁).obj.map (n ≫ b).op (iq.hom.app (op T) (κ.γ T e)) = iq.hom.app (op N₁) (κ.γ N₁ e) :=
        (NatTrans.naturality_apply iq.hom (n ≫ b).op (κ.γ T e)).symm.trans (congrArg (iq.hom.app (op N₁)) (κ.map_γ (n ≫ b) e))
      have e₃ : iq.hom.app (op N₁) (κ.γ N₁ e) = ((etalePullback q).obj F₁).obj.map n.op (iq.hom.app (op N) (Θ.app (pullback.fst g.left (T.hom ≫ m)) hl y)) := by
        rw [← he]
        exact NatTrans.naturality_apply iq.hom n.op _
      rw [e₂, e₃, hi, hy, ← e₁, op_comp, Functor.map_comp_apply]
    · have e₁ : b.left r = inv T.hom p := hr₂
      exact (Scheme.Hom.comp_apply n.left b.left r₁).trans ((congrArg b.left hr₁').trans e₁)
  -- this value near the other point
  obtain ⟨V', a, W', k, hk', y', ⟨v', hv'⟩, hy'⟩ := hΘ.exists_local T (κ.γ T e) (inv T.hom p')
  let Z := Scheme.Etale.fibreProd W' XW
  let p₁ : Z ⟶ W' := Scheme.Etale.fibreFst W' XW
  let p₂ : Z ⟶ XW := Scheme.Etale.fibreSnd W' XW
  have ha : a.left ≫ T.hom = V'.hom := MorphismProperty.Over.w a
  have hak : (a.left ≫ T.hom ≫ m) ≫ XW.hom = V'.hom ≫ q := by rw [Category.assoc, Category.assoc, hm, reassoc_of% ha]
  let d : V'.left ⟶ Z.left := pullback.lift k (a.left ≫ T.hom ≫ m) (hk'.trans hak.symm)
  have hd₁ : d ≫ p₁.left = k := pullback.lift_fst _ _ _
  have hd₂ : d ≫ p₂.left = a.left ≫ T.hom ≫ m := pullback.lift_snd _ _ _
  have hp₁ : p₁.left ≫ W'.hom = Z.hom := MorphismProperty.Over.w p₁
  have hd : d ≫ Z.hom = V'.hom ≫ q := by
    rw [← hp₁, ← Category.assoc, hd₁]
    exact hk'
  have heq : Θ₁.app d hd (i.hom.app (op Z) (F.obj.map p₁.op y')) = Θ₁.app d hd (F₁.obj.map p₂.op σ) := by
    rw [← hi, Θ.app_map d hd p₁ k hk' hd₁ y', ← hy', Θ₁.app_map d hd p₂ _ hak hd₂ σ, ← Θ₁.map_app (T.hom ≫ m) hk a _ hak rfl σ, ← hσ]
    exact NatTrans.naturality_apply iq.hom a.op (κ.γ T e)
  obtain ⟨V₂, g₂, v₂, hv₂, hV₂⟩ := hΘ₁.eq_local Z _ _ V' d hd heq v'
  refine ⟨V₂, g₂ ≫ p₂, v₂, F.obj.map (g₂ ≫ p₁).op y', ?_, ?_⟩
  · have e₁ : p₂.left (d v') = m p' := by
      rw [← Scheme.Hom.comp_apply, hd₂, Scheme.Hom.comp_apply, hv']
      exact hTm p'
    exact (Scheme.Hom.comp_apply g₂.left p₂.left v₂).trans ((congrArg p₂.left hv₂).trans (e₁.trans hp'))
  · rw [op_comp, op_comp, Functor.map_comp_apply, Functor.map_comp_apply, ← hV₂]
    exact NatTrans.naturality_apply i.hom g₂.op _

end Fibre

section Main

variable {X S : Scheme.{u}} {f : X ⟶ S}

/-- A point of `X ×_S W` over an open subset of `W`. -/
lemma exists_preimage_pullback_map {W W' : S.Etale} (b : W' ⟶ W) [IsOpenImmersion b.left] (z : ((Scheme.Etale.pullback f).obj W).left)
    (hz : pullback.fst W.hom f z ∈ Set.range b.left) : ∃ z', ((Scheme.Etale.pullback f).map b).left z' = z := by
  let c := (pullback W.hom f).fromSpecResidueField z
  have hc (p) : c p = z := (congrArg c (Subsingleton.elim (α := ↥(Spec ((pullback W.hom f).residueField z))) p (IsLocalRing.closedPoint _))).trans
    (Scheme.fromSpecResidueField_apply _ _)
  have hr : Set.range (c ≫ pullback.fst W.hom f) ⊆ Set.range b.left := by
    rintro _ ⟨p, rfl⟩
    rw [Scheme.Hom.comp_apply, hc]
    exact hz
  obtain ⟨l, hl⟩ : ∃ l, l ≫ b.left = c ≫ pullback.fst W.hom f := ⟨_, IsOpenImmersion.lift_fac b.left _ hr⟩
  have hb : b.left ≫ W.hom = W'.hom := MorphismProperty.Over.w b
  let t : Spec ((pullback W.hom f).residueField z) ⟶ pullback W'.hom f := pullback.lift l (c ≫ pullback.snd W.hom f) (by
    rw [← hb, reassoc_of% hl, pullback.condition, Category.assoc])
  have ht : t ≫ ((Scheme.Etale.pullback f).map b).left = c := by
    apply pullback.hom_ext
    · have h₁ := Scheme.Etale.pullback_map_left_fst f b
      refine (Category.assoc _ _ _).trans ((congrArg (t ≫ ·) h₁).trans ?_)
      rw [← Category.assoc, pullback.lift_fst]
      exact hl
    · have h₁ : ((Scheme.Etale.pullback f).map b).left ≫ pullback.snd W.hom f = pullback.snd W'.hom f := MorphismProperty.Over.w ((Scheme.Etale.pullback f).map b)
      refine (Category.assoc _ _ _).trans ((congrArg (t ≫ ·) h₁).trans ?_)
      exact pullback.lift_snd _ _ _
  exact ⟨t (IsLocalRing.closedPoint _), (Scheme.Hom.comp_apply _ _ _).symm.trans (congr($ht _).trans (hc _))⟩

/-- An open subset of `X ×_S W` which is a union of fibres is the inverse image of an open subset of `W`. -/
lemma exists_open_of_fibres [Flat f] [QuasiCompact f] [Surjective f] (W : S.Etale) (O : Set ((Scheme.Etale.pullback f).obj W).left) (hO : IsOpen O)
    (hsat : ∀ z z', pullback.fst W.hom f z = pullback.fst W.hom f z' → z ∈ O → z' ∈ O) (z₀ : ((Scheme.Etale.pullback f).obj W).left) (hz₀ : z₀ ∈ O) :
    ∃ (W' : S.Etale) (b : W' ⟶ W) (_ : IsOpenImmersion b.left), pullback.fst W.hom f z₀ ∈ Set.range b.left ∧
      Set.range ((Scheme.Etale.pullback f).map b).left ⊆ O := by
  have hq := Flat.isQuotientMap_of_surjective (pullback.fst W.hom f)
  have hD : IsOpen (pullback.fst W.hom f '' O) := by
    have h₁ : pullback.fst W.hom f ⁻¹' (pullback.fst W.hom f '' O) = O :=
      Set.ext fun z ↦ ⟨fun ⟨z', hz', h⟩ ↦ hsat z' z h hz', fun hz ↦ ⟨z, hz, rfl⟩⟩
    rw [← hq.isOpen_preimage, h₁]
    exact hO
  let D : W.left.Opens := ⟨pullback.fst W.hom f '' O, hD⟩
  have hW : Etale W.hom := W.prop
  let W' : S.Etale := Scheme.Etale.mk (D.ι ≫ W.hom)
  let b : W' ⟶ W := MorphismProperty.Over.homMk D.ι rfl
  have hb : IsOpenImmersion b.left := inferInstanceAs (IsOpenImmersion D.ι)
  refine ⟨W', b, hb, ⟨⟨_, z₀, hz₀, rfl⟩, rfl⟩, ?_⟩
  rintro _ ⟨z, rfl⟩
  have h₁ : pullback.fst W.hom f (((Scheme.Etale.pullback f).map b).left z) = D.ι (pullback.fst W'.hom f z) :=
    (Scheme.Hom.comp_apply _ _ _).symm.trans (congr($(Scheme.Etale.pullback_map_left_fst f b) z).trans (Scheme.Hom.comp_apply _ _ _))
  obtain ⟨z', hz', h₂⟩ := (pullback.fst W'.hom f z : (D : Scheme.{u})).2
  exact hsat z' _ (h₂.trans h₁.symm) hz'

variable {F : Sheaf X.smallEtaleTopology (Type u)}

/-- Two sections of `F` over `X ×_S W` which agree near a point agree over a neighbourhood of its image in `W`. -/
lemma eq_local_pushMap_of_fibres [Flat f] [QuasiCompact f] [Surjective f]
    (hconn : ∀ (K : Type u) [Field K] [IsSepClosed K] (s : Spec (.of K) ⟶ S), ConnectedSpace ↥(pullback f s)) (hF : IsFibrewiseConstant f F) (W : S.Etale)
    (x y : F.obj.obj (op ((Scheme.Etale.pullback f).obj W))) (V : X.Etale) (k : V.left ⟶ W.left) (hk : k ≫ W.hom = V.hom ≫ f)
    (hxy : F.obj.map (Scheme.Etale.toPullback k hk).op x = F.obj.map (Scheme.Etale.toPullback k hk).op y) (v : V.left) :
    ∃ (W' : S.Etale) (b : W' ⟶ W) (w : W'.left), b.left w = k v ∧
      F.obj.map ((Scheme.Etale.pullback f).map b).op x = F.obj.map ((Scheme.Etale.pullback f).map b).op y := by
  obtain ⟨W', b, -, ⟨w, hw⟩, hb⟩ := exists_open_of_fibres W (etaleAgreementLocus F x y) (Scheme.isOpen_etaleAgreementLocus x y)
    (fun z z' hz h ↦ mem_agreementLocus_of_fibre hconn hF x y z z' hz h) ((Scheme.Etale.toPullback k hk).left v) ⟨V, _, v, hxy, rfl⟩
  refine ⟨W', b, w, hw.trans ?_, Scheme.map_eq_of_range_subset_etaleAgreementLocus _ hb⟩
  exact (Scheme.Hom.comp_apply _ _ _).symm.trans congr($(Scheme.Etale.toPullback_left_fst k hk) v)

/-- If `F` is contained in an inverse image `F₁` of a sheaf on `S`, then `F` is the inverse image of its direct image. -/
theorem isInverseImage_pushMap_of_mono [Flat f] [QuasiCompact f] [Surjective f]
    (hconn : ∀ (K : Type u) [Field K] [IsSepClosed K] (s : Spec (.of K) ⟶ S), ConnectedSpace ↥(pullback f s)) (hF : IsFibrewiseConstant f F)
    {F₁ : Sheaf X.smallEtaleTopology (Type u)} (i : F ⟶ F₁) (hi : ∀ V : X.Etale, Function.Injective (i.hom.app (op V))) {H : Sheaf S.smallEtaleTopology (Type u)}
    (Φ : SectionMap f H.obj F₁.obj) (hΦ : Φ.IsInverseImage) : (pushMap f F).IsInverseImage where
  eq_local W x y V k hk hxy v := eq_local_pushMap_of_fibres hconn hF W x y V k hk hxy v
  exists_local V x' v := by
    have hiso := hΦ.isInverseImageMap
    have hF₁ : Nonempty ((etalePullback f).obj H ≅ F₁) := ⟨asIso hiso.toHom⟩
    obtain ⟨V', a, W, k, hk, σ, ⟨v', hv'⟩, hσ⟩ := hΦ.exists_local V (i.hom.app (op V) x') v
    let XW := (Scheme.Etale.pullback f).obj W
    let σW : F₁.obj.obj (op XW) := Φ.app (W := W) (V := XW) (pullback.fst W.hom f) pullback.condition σ
    let t : V' ⟶ XW := Scheme.Etale.toPullback k hk
    have ht : t.left ≫ pullback.fst W.hom f = k := Scheme.Etale.toPullback_left_fst k hk
    have hσt : F₁.obj.map t.op σW = i.hom.app (op V') (F.obj.map a.op x') := by
      rw [NatTrans.naturality_apply, hσ]
      exact Φ.map_app (pullback.fst W.hom f) pullback.condition t k hk ht σ
    -- the part where the section is in `F`
    let O : Set XW.left := {z | ∃ (V : X.Etale) (g : V ⟶ XW) (v : V.left) (y : F.obj.obj (op V)), g.left v = z ∧ i.hom.app (op V) y = F₁.obj.map g.op σW}
    have hO : IsOpen O := by
      rw [isOpen_iff_forall_mem_open]
      rintro _ ⟨V, g, v, y, rfl, hy⟩
      have hg : Etale g.left := Scheme.etale_etaleHom_left g
      refine ⟨Set.range g.left, ?_, g.left.isOpenMap.isOpen_range, ⟨v, rfl⟩⟩
      rintro _ ⟨v₁, rfl⟩
      exact ⟨V, g, v₁, y, rfl, hy⟩
    obtain ⟨W', b, hbo, ⟨w, hw⟩, hb⟩ := exists_open_of_fibres W O hO (fun z z' hz h ↦ mem_subsheafLocus_of_fibre hconn hF i hF₁ σW z z' hz h) (t.left v')
      ⟨V', t, v', F.obj.map a.op x', rfl, hσt.symm⟩
    let XW' := (Scheme.Etale.pullback f).obj W'
    let β : XW' ⟶ XW := (Scheme.Etale.pullback f).map b
    -- the section of `F` over the open subset
    let R : Sieve XW' :=
      { arrows N g := ∃ y : F.obj.obj (op N), i.hom.app (op N) y = F₁.obj.map (g ≫ β).op σW
        downward_closed := by
          rintro N N' g ⟨y, hy⟩ c
          refine ⟨F.obj.map c.op y, ?_⟩
          rw [NatTrans.naturality_apply, hy, Category.assoc, op_comp, Functor.map_comp_apply, op_comp, Functor.map_comp_apply, op_comp, Functor.map_comp_apply] }
    have hR : R ∈ X.smallEtaleTopology XW' := (Scheme.mem_smallEtaleTopology_iff _ _).2 fun z ↦ by
      obtain ⟨V₁, g, v₁, y, hv₁, hy⟩ := hb ⟨z, rfl⟩
      obtain ⟨q, hq₁, hq₂⟩ := Scheme.Pullback.exists_preimage_pullback (f := g.left) (g := β.left) v₁ z hv₁
      refine ⟨Scheme.Etale.fibreProdOver g β, Scheme.Etale.overSnd g β, q, ⟨F.obj.map (Scheme.Etale.overFst g β).op y, ?_⟩, hq₂⟩
      rw [NatTrans.naturality_apply, hy, ← Scheme.Etale.over_condition, op_comp, Functor.map_comp_apply]
    choose y hy using fun (N : X.Etale) (g : N ⟶ XW') (hg : R g) ↦ hg
    have hsh := (isSheaf_iff_isSheaf_of_type _ _).1 F.property
    obtain ⟨s, hs, -⟩ := hsh R hR (fun N g hg ↦ y N g hg) (by
      intro N₁ N₂ N c₁ c₂ g₁ g₂ h₁ h₂ hc
      refine hi N ?_
      rw [NatTrans.naturality_apply, NatTrans.naturality_apply, hy, hy, ← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp, reassoc_of% hc])
    have hsσ : i.hom.app (op XW') s = F₁.obj.map β.op σW := by
      refine Scheme.eq_of_etaleAgreementLocus_eq_univ (F := F₁) fun z ↦ ?_
      obtain ⟨N, g, n, hg, hn⟩ := (Scheme.mem_smallEtaleTopology_iff _ _).1 hR z
      refine ⟨N, g, n, ?_, hn⟩
      have h₁ : F.obj.map g.op s = y N g hg := hs g hg
      rw [← NatTrans.naturality_apply, h₁, hy, op_comp, Functor.map_comp_apply]
    -- compare with the given section
    let V₂ := Scheme.Etale.fibreProdOver t β
    let c₁ : V₂ ⟶ V' := Scheme.Etale.overFst t β
    let c₂ : V₂ ⟶ XW' := Scheme.Etale.overSnd t β
    have hc : c₁ ≫ t = c₂ ≫ β := Scheme.Etale.over_condition t β
    obtain ⟨z', hz'⟩ := exists_preimage_pullback_map b (t.left v') ⟨w, hw⟩
    obtain ⟨q, hq₁, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := t.left) (g := β.left) v' z' hz'.symm
    have hk' : (c₂.left ≫ pullback.fst W'.hom f) ≫ W'.hom = V₂.hom ≫ f := by
      have h₁ : c₂.left ≫ pullback.snd W'.hom f = V₂.hom := MorphismProperty.Over.w c₂
      rw [Category.assoc, pullback.condition, reassoc_of% h₁]
    refine ⟨V₂, c₁ ≫ a, W', c₂.left ≫ pullback.fst W'.hom f, hk', s, ⟨q, ?_⟩, ?_⟩
    · exact (Scheme.Hom.comp_apply c₁.left a.left q).trans ((congrArg a.left hq₁).trans hv')
    · have h₁ : Scheme.Etale.toPullback (c₂.left ≫ pullback.fst W'.hom f) hk' = c₂ := Scheme.Etale.toPullback_hom_ext (Scheme.Etale.toPullback_left_fst _ _)
      rw [pushMap_app, h₁]
      refine hi V₂ ?_
      have e₁ : i.hom.app (op V₂) (F.obj.map c₂.op s) = F₁.obj.map c₂.op (i.hom.app (op XW') s) := NatTrans.naturality_apply i.hom c₂.op s
      have e₂ : i.hom.app (op V₂) (F.obj.map c₁.op (F.obj.map a.op x')) = F₁.obj.map c₁.op (i.hom.app (op V') (F.obj.map a.op x')) :=
        NatTrans.naturality_apply i.hom c₁.op _
      have e₃ : F₁.obj.map c₁.op (F₁.obj.map t.op σW) = F₁.obj.map c₂.op (F₁.obj.map β.op σW) := by
        rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp, hc]
      rw [op_comp, Functor.map_comp_apply]
      exact e₂.trans ((congrArg (F₁.obj.map c₁.op) hσt.symm).trans (e₃.trans ((congrArg (F₁.obj.map c₂.op) hsσ.symm).trans e₁.symm)))

/-- A morphism with connected geometric fibres is surjective. -/
lemma surjective_of_connected_fibres (hconn : ∀ (K : Type u) [Field K] [IsSepClosed K] (s : Spec (.of K) ⟶ S), ConnectedSpace ↥(pullback f s)) : Surjective f :=
  ⟨fun x ↦ by
    let s := S.fromSpecAlgClosure x
    have := hconn _ s
    obtain ⟨y⟩ : Nonempty ↥(pullback f s) := inferInstance
    refine ⟨pullback.fst f s y, ?_⟩
    rw [← Scheme.Hom.comp_apply, pullback.condition, Scheme.Hom.comp_apply]
    exact (congrArg s (Subsingleton.elim (α := ↥(Spec (.of (AlgebraicClosure (S.residueField x))))) _ _)).trans (Scheme.fromSpecAlgClosure_apply _ _)⟩

/-- The inverse image of a fibrewise constant sheaf by a base change is fibrewise constant. -/
lemma IsFibrewiseConstant.baseChange (hF : IsFibrewiseConstant f F) {Λ : Scheme.{u}} (u : Λ ⟶ S) :
    IsFibrewiseConstant (pullback.snd f u) ((etalePullback (pullback.fst f u)).obj F) := by
  intro K _ _ s
  obtain ⟨E, ⟨κ⟩⟩ := hF K (s ≫ u)
  let m : pullback (pullback.snd f u) s ⟶ pullback f (s ≫ u) := pullback.lift (pullback.fst _ _ ≫ pullback.fst f u) (pullback.snd _ _) (by
    rw [Category.assoc, pullback.condition, pullback.condition_assoc])
  have hm : m ≫ pullback.fst f (s ≫ u) = pullback.fst (pullback.snd f u) s ≫ pullback.fst f u := pullback.lift_fst _ _ _
  have k₁ := (Scheme.etalePullbackComp m (pullback.fst f (s ≫ u))).app F
  have k₂ := (Scheme.etalePullbackComp (pullback.fst (pullback.snd f u) s) (pullback.fst f u)).app F
  rw [hm] at k₁
  exact ⟨E, ⟨constantValueOfIso (k₁ ≪≫ k₂.symm) (constantValuePullback κ m)⟩⟩

/-- The geometric fibres after a base change are connected. -/
lemma connected_fibres_baseChange (hconn : ∀ (K : Type u) [Field K] [IsSepClosed K] (s : Spec (.of K) ⟶ S), ConnectedSpace ↥(pullback f s))
    {Λ : Scheme.{u}} (u : Λ ⟶ S) (K : Type u) [Field K] [IsSepClosed K] (s : Spec (.of K) ⟶ Λ) : ConnectedSpace ↥(pullback (pullback.snd f u) s) := by
  have h₁ := hconn K (s ≫ u)
  let e := (IsPullback.paste_horiz (IsPullback.of_hasPullback (pullback.snd f u) s) (IsPullback.of_hasPullback f u)).isoPullback
  exact e.symm.hom.homeomorph.surjective.connectedSpace e.symm.hom.homeomorph.continuous

/-- **SGA 4 XV 1.15**, for sheaves of sets: let `f : X ⟶ S` be flat, quasi-compact and quasi-separated, locally `0`-acyclic, with connected geometric fibres, and `S`
quasi-compact and quasi-separated. If the sheaf of sets `F` on `X` is constant on the geometric fibres, then it is the inverse image of its direct image on `S`.
(SGA 4 does not suppose that `f` is flat. It supposes that `f` is `0`-acyclic; here this follows from the hypotheses.) -/
theorem isInverseImage_pushMap_of_isLocallyZeroAcyclic [Flat f] [QuasiCompact f] [QuasiSeparated f] [CompactSpace S] [QuasiSeparatedSpace S]
    (hf : f.IsLocallyZeroAcyclic) (hconn : ∀ (K : Type u) [Field K] [IsSepClosed K] (s : Spec (.of K) ⟶ S), ConnectedSpace ↥(pullback f s))
    (hF : IsFibrewiseConstant f F) : (pushMap f F).IsInverseImage := by
  have hsurj := surjective_of_connected_fibres hconn
  obtain ⟨Λ, hΛ, u, hu, hst⟩ := exists_surjective_sepClosed_stalks S
  have hΛc : CompactSpace Λ := inferInstance
  have hΛs : QuasiSeparatedSpace Λ := inferInstance
  have huc : QuasiCompact u := inferInstance
  have hus : QuasiSeparated u := inferInstance
  let h : pullback f u ⟶ X := pullback.fst f u
  let fΛ : pullback f u ⟶ Λ := pullback.snd f u
  have hsq : IsPullback fΛ h u f := (IsPullback.of_hasPullback f u).flip
  let FΛ := (etalePullback h).obj F
  have hΨ : (pushMap fΛ FΛ).IsInverseImage :=
    isInverseImage_pushMap_of_sepClosed_stalks hst (fun K _ _ s ↦ connected_fibres_baseChange hconn u K s) (hF.baseChange u)
  have hiso : IsIso ((Scheme.etaleBaseChangeMap hsq.w).app ((etalePushforward fΛ).obj FΛ)) :=
    Scheme.isIso_etaleBaseChangeMap_of_flat_of_isLocallyZeroAcyclic hsq hf _
  have hΦ := SectionMap.IsInverseImage.pushSquare (A := (etalePushforward fΛ).obj FΛ) (A' := FΛ) hΨ hsq.w
  let i : F ⟶ (etalePushforward h).obj FΛ := (Scheme.etaleAdjunction h).unit.app F
  refine isInverseImage_pushMap_of_mono (F₁ := (etalePushforward h).obj FΛ) hconn hF i (fun V x y hxy ↦ ?_)
    (H := (etalePushforward u).obj ((etalePushforward fΛ).obj FΛ)) ((pushMap fΛ FΛ).pushSquare hsq.w) hΦ
  have hh : Surjective h := inferInstance
  refine Scheme.eq_of_etaleAgreementLocus_eq_univ (F := F) fun v ↦ ?_
  obtain ⟨q, hq⟩ := hh.surj (V.hom v)
  obtain ⟨v', hv', -⟩ := Scheme.Pullback.exists_preimage_pullback (f := V.hom) (g := h) v q hq.symm
  have he (t : F.obj.obj (op V)) : (SectionMap.unitSheaf h F).app (W := V) (V := (Scheme.Etale.pullback h).obj V) (pullback.fst V.hom h) pullback.condition t =
      Scheme.etaleUnitApp h F V t := SectionMap.ofFamily_app_fst (Scheme.etaleUnitApp h F) (Scheme.isInverseImageMap_unit h F).naturality V t
  have hxy' : (SectionMap.unitSheaf h F).app (W := V) (V := (Scheme.Etale.pullback h).obj V) (pullback.fst V.hom h) pullback.condition x =
      (SectionMap.unitSheaf h F).app (W := V) (V := (Scheme.Etale.pullback h).obj V) (pullback.fst V.hom h) pullback.condition y :=
    (he x).trans (hxy.trans (he y).symm)
  obtain ⟨V', b, w, hw, hb⟩ := (SectionMap.isInverseImage_unitSheaf h F).eq_local V x y ((Scheme.Etale.pullback h).obj V) (pullback.fst V.hom h) pullback.condition hxy' v'
  exact ⟨V', b, w, hb, hw.trans hv'⟩

end Main

end SGA.SGA1.ExposeXIII
