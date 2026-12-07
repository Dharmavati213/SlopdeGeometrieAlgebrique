/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.KunnethAnyBaseGlue

/-!
# SGA 1, Exposé XIII, 4.6 in characteristic `0`: `π₁(X × Y) ≅ π₁(X) × π₁(Y)` for any connected `Y`

Let `k` be an algebraically closed field of characteristic `0`, `X` a connected, quasi-compact and quasi-separated `k`-scheme, and `Y` a connected `k`-scheme.

* `isConstantAfter_of_map`: a map from `A × Y'` to `E` which is an isomorphism over a part of `Y'` is an isomorphism.
* `exists_isConstantAfter_of_connectedSpace`: every covering `E` of `X × Y` comes from `X` after a change of base by an étale covering of `Y`.
* `bijective_map_prod_of_connectedSpace`: 4.6.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite
open AlgebraicGeometry.Scheme (etalePullback etalePushforward etaleYoneda IsLocallyConstantFiniteSheaf etaleBaseChangeMap)

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA1.ExposeXIII

open SGA.SGA1.ExposeV (FEt finiteEtaleHom)

namespace KunnethAnyBase

section Glue

/-- A map of coverings is an isomorphism if it is so after a change of base, in terms of cartesian squares. -/
lemma isIso_of_isPullback {T T' : Scheme.{u}} [ConnectedSpace T] (j : T' ⟶ T) {Ω : Type u} [Field Ω] [IsSepClosed Ω] (t : Spec (.of Ω) ⟶ T')
    {P Q : FEt T} (Φ : P ⟶ Q) (θ : pullback P.hom j ≅ pullback Q.hom j) (h₁ : θ.hom ≫ pullback.fst Q.hom j = pullback.fst P.hom j ≫ Φ.left)
    (h₂ : θ.hom ≫ pullback.snd Q.hom j = pullback.snd P.hom j) : IsIso Φ := by
  refine isIso_of_isIso_pullback_point j t Φ ?_
  let ψ : (ExposeV.FEt.pullback j).obj P ≅ (ExposeV.FEt.pullback j).obj Q := MorphismProperty.Over.isoMk θ h₂
  have e₁ : ((ExposeV.FEt.pullback j).map Φ).left ≫ pullback.fst Q.hom j = pullback.fst P.hom j ≫ Φ.left := pullback.lift_fst _ _ _
  have e₂ : ((ExposeV.FEt.pullback j).map Φ).left ≫ pullback.snd Q.hom j = pullback.snd P.hom j := pullback.lift_snd _ _ _
  have : (ExposeV.FEt.pullback j).map Φ = ψ.hom :=
    MorphismProperty.Over.Hom.ext (pullback.hom_ext (e₁.trans h₁.symm) (e₂.trans h₂.symm))
  rw [this]
  infer_instance

variable {k : Type u} [Field k] {X Y : Scheme.{u}} (sX : X ⟶ Spec (.of k)) (sY : Y ⟶ Spec (.of k)) (E : FEt (pullback sX sY)) (A : FEt X)

/-- Let `φ` be a map from `A × Y'` to `E` over `X × Y`, with `X × Y'` connected. If it is an isomorphism over a part `W` of `Y'`, then `E` comes from `A` over `Y'`. The
isomorphism over `W` is the one given by `V`. -/
lemma isConstantAfter_of_map {Y' : FEt Y} [ConnectedSpace ↥(pullback sX (Y'.hom ≫ sY))] (φ : pullback Y'.hom (prodCovSnd sX sY A) ⟶ E.left)
    (hφ : φ ≫ E.hom = pullback.snd _ _ ≫ prodCovHom sX sY A) {V E' : Scheme.{u}} {v : V ⟶ Y} {ε : E' ⟶ E.left} {e' : E' ⟶ pullback sX (v ≫ sY)}
    {ρ : E' ⟶ A.left} (h₁ : IsPullback ε e' E.hom (prodMap sX sY v)) (h₂ : IsPullback ρ e' A.hom (pullback.fst sX (v ≫ sY)))
    {W : Scheme.{u}} (a : W ⟶ V) (b : W ⟶ Y'.left) (hab : b ≫ Y'.hom = a ≫ v) {Ω : Type u} [Field Ω] [IsSepClosed Ω] (t : Spec (.of Ω) ⟶ pullback sX (a ≫ v ≫ sY))
    (hW : ∀ {T : Scheme.{u}} (α : T ⟶ W) (β : T ⟶ prodCov sX sY A) (h : (α ≫ b) ≫ Y'.hom = β ≫ prodCovSnd sX sY A) (ζ : T ⟶ E'),
      ζ ≫ ρ = β ≫ prodCovFst sX sY A → ζ ≫ e' ≫ pullback.snd sX (v ≫ sY) = α ≫ a → pullback.lift (α ≫ b) β h ≫ φ = ζ ≫ ε) :
    IsConstantAfter sX sY E.hom Y'.hom := by
  -- the two coverings of `X × Y'`
  obtain ⟨P, pA, hPsq⟩ : ∃ (P : FEt (pullback sX (Y'.hom ≫ sY))) (pA : P.left ⟶ A.left), IsPullback pA P.hom A.hom (pullback.fst sX (Y'.hom ≫ sY)) :=
    ⟨(ExposeV.FEt.pullback (pullback.fst sX (Y'.hom ≫ sY))).obj A, pullback.fst _ _, IsPullback.of_hasPullback _ _⟩
  obtain ⟨Q, qE, hQsq⟩ : ∃ (Q : FEt (pullback sX (Y'.hom ≫ sY))) (qE : Q.left ⟶ E.left), IsPullback qE Q.hom E.hom (prodMap sX sY Y'.hom) :=
    ⟨(ExposeV.FEt.pullback (prodMap sX sY Y'.hom)).obj E, pullback.fst _ _, IsPullback.of_hasPullback _ _⟩
  let pZ : P.left ⟶ pullback sX (Y'.hom ≫ sY) := P.hom
  have hpA : pA ≫ A.hom = pZ ≫ pullback.fst sX (Y'.hom ≫ sY) := hPsq.w
  let β₀ : P.left ⟶ prodCov sX sY A := pullback.lift pA (pZ ≫ prodMap sX sY Y'.hom) (by rw [hpA, Category.assoc, pullback.lift_fst])
  have hβ₁ : β₀ ≫ prodCovFst sX sY A = pA := pullback.lift_fst _ _ _
  have hβ₂ : β₀ ≫ prodCovHom sX sY A = pZ ≫ prodMap sX sY Y'.hom := pullback.lift_snd _ _ _
  have hβ₃ : β₀ ≫ prodCovSnd sX sY A = (pZ ≫ pullback.snd sX (Y'.hom ≫ sY)) ≫ Y'.hom := by
    rw [reassoc_of% hβ₂, pullback.lift_snd, Category.assoc]
  let κ : P.left ⟶ pullback Y'.hom (prodCovSnd sX sY A) := pullback.lift (pZ ≫ pullback.snd sX (Y'.hom ≫ sY)) β₀ hβ₃.symm
  have hκ₁ : κ ≫ pullback.fst Y'.hom (prodCovSnd sX sY A) = pZ ≫ pullback.snd sX (Y'.hom ≫ sY) := pullback.lift_fst _ _ _
  have hκ₂ : κ ≫ pullback.snd Y'.hom (prodCovSnd sX sY A) = β₀ := pullback.lift_snd _ _ _
  have hκ : (κ ≫ φ) ≫ E.hom = pZ ≫ prodMap sX sY Y'.hom := by
    rw [Category.assoc, hφ, reassoc_of% hκ₂, hβ₂]
  let Φ : P ⟶ Q := MorphismProperty.Over.homMk (hQsq.lift (κ ≫ φ) pZ hκ) (hQsq.lift_snd _ _ hκ)
  have hΦ₁ : Φ.left ≫ qE = κ ≫ φ := hQsq.lift_fst _ _ hκ
  have hΦ₂ : Φ.left ≫ Q.hom = pZ := hQsq.lift_snd _ _ hκ
  -- the part over `W`
  let Z' := pullback sX (a ≫ v ≫ sY)
  have hbw : b ≫ Y'.hom ≫ sY = a ≫ v ≫ sY := by rw [reassoc_of% hab]
  let j : Z' ⟶ pullback sX (Y'.hom ≫ sY) := pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ b) (by rw [Category.assoc, hbw, pullback.condition])
  let r : Z' ⟶ pullback sX (v ≫ sY) := pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ a) (by rw [Category.assoc, pullback.condition])
  have hj₁ : j ≫ pullback.fst sX (Y'.hom ≫ sY) = pullback.fst sX (a ≫ v ≫ sY) := pullback.lift_fst _ _ _
  have hj₂ : j ≫ pullback.snd sX (Y'.hom ≫ sY) = pullback.snd sX (a ≫ v ≫ sY) ≫ b := pullback.lift_snd _ _ _
  have hr₁ : r ≫ pullback.fst sX (v ≫ sY) = pullback.fst sX (a ≫ v ≫ sY) := pullback.lift_fst _ _ _
  have hr₂ : r ≫ pullback.snd sX (v ≫ sY) = pullback.snd sX (a ≫ v ≫ sY) ≫ a := pullback.lift_snd _ _ _
  have hm₁ {T : Scheme.{u}} (d : T ⟶ Y) : prodMap sX sY d ≫ pullback.fst sX sY = pullback.fst sX (d ≫ sY) := pullback.lift_fst _ _ _
  have hm₂ {T : Scheme.{u}} (d : T ⟶ Y) : prodMap sX sY d ≫ pullback.snd sX sY = pullback.snd sX (d ≫ sY) ≫ d := pullback.lift_snd _ _ _
  have hjr : j ≫ prodMap sX sY Y'.hom = r ≫ prodMap sX sY v := by
    apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc, hm₁, hm₁, hr₁]
      exact hj₁
    · rw [Category.assoc, Category.assoc, hm₂, hm₂, reassoc_of% hr₂, ← hab]
      exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ Y'.hom) hj₂).trans (Category.assoc _ _ _))
  let fP : pullback P.hom j ⟶ P.left := pullback.fst P.hom j
  let sP : pullback P.hom j ⟶ Z' := pullback.snd P.hom j
  let fQ : pullback Q.hom j ⟶ Q.left := pullback.fst Q.hom j
  let sQ : pullback Q.hom j ⟶ Z' := pullback.snd Q.hom j
  have hfP : fP ≫ pZ = sP ≫ j := pullback.condition
  have hfQ : fQ ≫ Q.hom = sQ ≫ j := pullback.condition
  have hP : IsPullback (fP ≫ pA) sP A.hom (r ≫ pullback.fst sX (v ≫ sY)) := by
    have h := (IsPullback.of_hasPullback P.hom j).paste_horiz hPsq
    rw [hj₁] at h
    rw [hr₁]
    exact h
  have hQ : IsPullback (fQ ≫ qE) sQ E.hom (r ≫ prodMap sX sY v) := by
    have h := (IsPullback.of_hasPullback Q.hom j).paste_horiz hQsq
    rw [hjr] at h
    exact h
  have hPw : (fP ≫ pA) ≫ A.hom = (sP ≫ r) ≫ pullback.fst sX (v ≫ sY) := hP.w.trans (Category.assoc _ _ _).symm
  let ζ : pullback P.hom j ⟶ E' := h₂.lift _ _ hPw
  have hζ₁ : ζ ≫ ρ = fP ≫ pA := h₂.lift_fst _ _ hPw
  have hζ₂ : ζ ≫ e' = sP ≫ r := h₂.lift_snd _ _ hPw
  have hζ : IsPullback ζ sP e' r := IsPullback.of_right (by rw [hζ₁]; exact hP) hζ₂ h₂
  have hζQ : IsPullback (ζ ≫ ε) sP E.hom (r ≫ prodMap sX sY v) := hζ.paste_horiz h₁
  let θ : pullback P.hom j ≅ pullback Q.hom j := hζQ.isoIsPullback _ _ hQ
  have hθ₁ : θ.hom ≫ fQ ≫ qE = ζ ≫ ε := hζQ.isoIsPullback_hom_fst _ _ hQ
  have hθ₂ : θ.hom ≫ sQ = sP := hζQ.isoIsPullback_hom_snd _ _ hQ
  -- the comparison over `W`
  have hκj : fP ≫ κ ≫ φ = ζ ≫ ε := by
    have hα : fP ≫ pZ ≫ pullback.snd sX (Y'.hom ≫ sY) = (sP ≫ pullback.snd sX (a ≫ v ≫ sY)) ≫ b := by
      rw [reassoc_of% hfP, hj₂, Category.assoc]
    have hw : ((sP ≫ pullback.snd sX (a ≫ v ≫ sY)) ≫ b) ≫ Y'.hom = (fP ≫ β₀) ≫ prodCovSnd sX sY A := by
      rw [Category.assoc fP, hβ₃, ← hα]
      simp only [Category.assoc]
    have h := hW (sP ≫ pullback.snd sX (a ≫ v ≫ sY)) (fP ≫ β₀) hw ζ (by rw [hζ₁, Category.assoc, hβ₁]) (by
      rw [reassoc_of% hζ₂, hr₂, Category.assoc])
    have hl : fP ≫ κ = pullback.lift ((sP ≫ pullback.snd sX (a ≫ v ≫ sY)) ≫ b) (fP ≫ β₀) hw := by
      apply pullback.hom_ext
      · rw [Category.assoc, hκ₁, pullback.lift_fst, hα]
      · rw [Category.assoc, hκ₂, pullback.lift_snd]
    rw [← h, ← hl, Category.assoc]
  have hΦ : IsIso Φ := by
    refine isIso_of_isPullback j t Φ θ ?_ hθ₂
    refine hQsq.hom_ext ?_ ?_
    · rw [Category.assoc, Category.assoc, hΦ₁]
      exact hθ₁.trans hκj.symm
    · rw [Category.assoc, Category.assoc, hΦ₂]
      exact (congrArg (θ.hom ≫ ·) hfQ).trans ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ j) hθ₂).trans hfP.symm))
  have hΦ₀ : IsIso Φ.left := ⟨(inv Φ).left, congrArg (fun m : P ⟶ P ↦ m.left) (IsIso.hom_inv_id Φ), congrArg (fun m : Q ⟶ Q ↦ m.left) (IsIso.inv_hom_id Φ)⟩
  refine ⟨A, P.left, κ ≫ φ, pZ, pA, ?_, hPsq⟩
  exact IsPullback.of_iso hQsq (asIso Φ.left).symm (Iso.refl _) (Iso.refl _) (Iso.refl _) (by simp [← hΦ₁]) (by simp [← hΦ₂]) (by simp) (by simp)

variable [IsAlgClosed k] [CharZero k] [QuasiCompact sX] [QuasiSeparated sX] [ConnectedSpace X] [ConnectedSpace Y]

lemma exists_geometricPoint (T : Scheme.{u}) [h : Nonempty T] :
    ∃ (Ω : Type u) (_ : Field Ω) (_ : IsAlgClosed Ω), Nonempty (Spec (.of Ω) ⟶ T) := by
  obtain ⟨z⟩ := h
  exact ⟨AlgebraicClosure (T.residueField z), inferInstance, inferInstance, ⟨T.fromSpecAlgClosure z⟩⟩

/-- Every covering of `X × Y` comes from a covering of `X`, after a change of base by an étale covering of `Y`. -/
theorem exists_isConstantAfter_of_connectedSpace : ∃ Y' : FEt Y, Nonempty Y'.left ∧ IsConstantAfter sX sY E.hom Y'.hom := by
  obtain ⟨y₀⟩ : Nonempty Y := inferInstance
  have hloc := exists_etale_isConstantAfter sX sY E
  obtain ⟨V, v, hv, ⟨z₀, -⟩, A, E', ε, e', ρ, h₁, h₂⟩ := hloc y₀
  -- the covering which represents the maps from `A × Y` to `E`
  let g := prodCovSnd sX sY A
  let M := fEtObj (covOn sX sY E A)
  obtain ⟨H, ⟨η⟩⟩ := exists_fEt_iso_of_isLocallyConstantFiniteSheaf (isLocallyConstantFiniteSheaf_homSheaf sX sY E A hloc)
  let V₀ : Y.Etale := Scheme.Etale.mk v
  have hc₀w : (pullback.snd v g ≫ prodCovFst sX sY A ≫ A.hom) ≫ sX = pullback.fst v g ≫ v ≫ sY := by
    rw [pullback.condition_assoc, Category.assoc, Category.assoc]
    exact congrArg (pullback.snd v g ≫ ·) (isPullback_prodCov sX sY A).w
  let c₀ : pullback v g ⟶ pullback sX (v ≫ sY) := pullback.lift _ _ hc₀w
  have hc₀ : c₀ ≫ prodMap sX sY v = pullback.snd v g ≫ prodCovHom sX sY A := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst, Category.assoc, pullback.condition]
    · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc, pullback.condition, Category.assoc]
  have hωw : (pullback.snd v g ≫ prodCovFst sX sY A) ≫ A.hom = c₀ ≫ pullback.fst sX (v ≫ sY) := by
    rw [pullback.lift_fst, Category.assoc]
  let ω : pullback v g ⟶ E' := h₂.lift _ _ hωw
  have hωρ : ω ≫ ρ = pullback.snd v g ≫ prodCovFst sX sY A := h₂.lift_fst _ _ hωw
  have hωe : ω ≫ e' = c₀ := h₂.lift_snd _ _ hωw
  have hu₀w : (ω ≫ ε) ≫ E.hom = pullback.snd v g ≫ prodCovHom sX sY A := by
    rw [Category.assoc, h₁.w, reassoc_of% hωe, hc₀]
  let u₀ : (Scheme.Etale.pullback g).obj V₀ ⟶ M := MorphismProperty.Over.homMk (pullback.lift (ω ≫ ε) (pullback.snd v g) hu₀w) (pullback.lift_snd _ _ _)
  let t₀ : V₀ ⟶ fEtObj H := η.inv.hom.app (op V₀) u₀
  have ht₀ : η.hom.hom.app (op V₀) t₀ = u₀ := by
    have h := congrArg (fun m ↦ m.hom.app (op V₀)) η.inv_hom_id
    exact congr($h u₀)
  have ht₀w : t₀.left ≫ H.hom = v := MorphismProperty.Over.w t₀
  -- a connected component
  have : Nonempty V := ⟨z₀⟩
  obtain ⟨Ω, _, _, ⟨x⟩⟩ := exists_geometricPoint V
  obtain ⟨Y', i, x', hconn, hx'⟩ := exists_component H (x ≫ t₀.left) (x ≫ v) (by rw [Category.assoc, ht₀w])
  have hiw : i.left ≫ H.hom = Y'.hom := MorphismProperty.Over.w i
  have hHe : Etale H.hom := H.prop.2
  have hYe : Etale Y'.hom := Y'.prop.2
  have hie : Etale i.left := by
    have : Etale (i.left ≫ H.hom) := by rw [hiw]; exact hYe
    exact Etale.of_comp i.left H.hom
  have hYc : ConnectedSpace Y'.left := ExposeV.FEt.connectedSpace_of_isConnected Y'
  have hYc' : ConnectedSpace ((𝟭 Scheme.{u}).obj Y'.left) := hYc
  have hZc : ConnectedSpace ↥(pullback sX (Y'.hom ≫ sY)) := connectedSpace_pullback_of_isAlgClosed_of_connectedSpace sX (Y'.hom ≫ sY)
  let W := pullback t₀.left i.left
  let a : W ⟶ V := pullback.fst t₀.left i.left
  let b : W ⟶ Y'.left := pullback.snd t₀.left i.left
  have hae : Etale a := inferInstanceAs (Etale (pullback.fst t₀.left i.left))
  have hcond : a ≫ t₀.left = b ≫ i.left := pullback.condition
  have hab : b ≫ Y'.hom = a ≫ v := by rw [← hiw, ← reassoc_of% hcond, ht₀w]
  let Wb : Y.Etale := Scheme.Etale.mk (a ≫ v)
  let a₁ : Wb ⟶ V₀ := MorphismProperty.Over.homMk a rfl
  let b₁ : Wb ⟶ fEtObj Y' := MorphismProperty.Over.homMk b hab
  let iE : fEtObj Y' ⟶ fEtObj H := MorphismProperty.Over.homMk i.left hiw
  have hai : a₁ ≫ t₀ = b₁ ≫ iE := MorphismProperty.Over.Hom.ext hcond
  let u' : (Scheme.Etale.pullback g).obj (fEtObj Y') ⟶ M := η.hom.hom.app (op (fEtObj Y')) iE
  have hnat : (Scheme.Etale.pullback g).map a₁ ≫ u₀ = (Scheme.Etale.pullback g).map b₁ ≫ u' := by
    have e₁ : η.hom.hom.app (op Wb) (a₁ ≫ t₀) = (Scheme.Etale.pullback g).map a₁ ≫ u₀ := by
      rw [← ht₀]
      exact NatTrans.naturality_apply η.hom.hom a₁.op t₀
    have e₂ : η.hom.hom.app (op Wb) (b₁ ≫ iE) = (Scheme.Etale.pullback g).map b₁ ≫ u' := NatTrans.naturality_apply η.hom.hom b₁.op iE
    rw [← e₁, ← e₂, hai]
  have hu'w : u'.left ≫ pullback.snd E.hom (prodCovHom sX sY A) = pullback.snd Y'.hom g := MorphismProperty.Over.w u'
  -- a geometric point
  have hWn : Nonempty W := by
    obtain ⟨p⟩ : Nonempty ↥(Spec (.of Ω)) := inferInstanceAs (Nonempty (PrimeSpectrum Ω))
    exact ⟨(pullback.lift x x' hx'.symm : Spec (.of Ω) ⟶ W) p⟩
  have hZn : Nonempty ↥(pullback sX (a ≫ v ≫ sY)) := by
    obtain ⟨p⟩ : Nonempty X := inferInstance
    obtain ⟨q⟩ := hWn
    obtain ⟨z, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := sX) (g := a ≫ v ≫ sY) p q (Subsingleton.elim (α := PrimeSpectrum k) _ _)
    exact ⟨z⟩
  obtain ⟨Ω', _, _, ⟨t⟩⟩ := exists_geometricPoint (pullback sX (a ≫ v ≫ sY))
  refine ⟨Y', inferInstance, isConstantAfter_of_map sX sY E A (Y' := Y') (u'.left ≫ pullback.fst E.hom (prodCovHom sX sY A)) ?_ h₁ h₂ a b hab t ?_⟩
  · rw [Category.assoc, pullback.condition, reassoc_of% hu'w]
  · intro T α β h ζ hζ₁ hζ₂
    have hw : α ≫ a ≫ v = β ≫ g := by rw [← h, Category.assoc, hab]
    let l : T ⟶ pullback (a ≫ v) g := pullback.lift α β hw
    have hwa : (α ≫ a) ≫ v = β ≫ g := by rw [Category.assoc, hw]
    have hb : l ≫ ((Scheme.Etale.pullback g).map b₁).left = pullback.lift (α ≫ b) β h := by
      apply pullback.hom_ext
      · refine (Category.assoc _ _ _).trans ((congrArg (l ≫ ·) (Scheme.Etale.pullback_map_left_fst g b₁)).trans ?_)
        exact (pullback.lift_fst_assoc _ _ _ _).trans (pullback.lift_fst _ _ _).symm
      · refine (Category.assoc _ _ _).trans ((congrArg (l ≫ ·) (MorphismProperty.Over.w ((Scheme.Etale.pullback g).map b₁))).trans ?_)
        exact (pullback.lift_snd _ _ _).trans (pullback.lift_snd _ _ _).symm
    have ha : l ≫ ((Scheme.Etale.pullback g).map a₁).left = pullback.lift (α ≫ a) β hwa := by
      apply pullback.hom_ext
      · refine (Category.assoc _ _ _).trans ((congrArg (l ≫ ·) (Scheme.Etale.pullback_map_left_fst g a₁)).trans ?_)
        exact (pullback.lift_fst_assoc _ _ _ _).trans (pullback.lift_fst _ _ _).symm
      · refine (Category.assoc _ _ _).trans ((congrArg (l ≫ ·) (MorphismProperty.Over.w ((Scheme.Etale.pullback g).map a₁))).trans ?_)
        exact (pullback.lift_snd _ _ _).trans (pullback.lift_snd _ _ _).symm
    have hnat' : ((Scheme.Etale.pullback g).map a₁).left ≫ u₀.left = ((Scheme.Etale.pullback g).map b₁).left ≫ u'.left :=
      congrArg (fun m : (Scheme.Etale.pullback g).obj Wb ⟶ M ↦ m.left) hnat
    have hu₀ : u₀.left ≫ pullback.fst E.hom (prodCovHom sX sY A) = ω ≫ ε := pullback.lift_fst _ _ _
    have hζ : pullback.lift (α ≫ a) β hwa ≫ ω = ζ := by
      apply h₂.hom_ext
      · rw [Category.assoc, hωρ, pullback.lift_snd_assoc, hζ₁]
      · rw [Category.assoc, hωe]
        apply pullback.hom_ext
        · rw [Category.assoc, pullback.lift_fst, pullback.lift_snd_assoc, Category.assoc, ← h₂.w, reassoc_of% hζ₁]
        · rw [Category.assoc, pullback.lift_snd, pullback.lift_fst, Category.assoc, hζ₂]
    calc pullback.lift (α ≫ b) β h ≫ u'.left ≫ pullback.fst E.hom (prodCovHom sX sY A)
        = l ≫ (((Scheme.Etale.pullback g).map b₁).left ≫ u'.left) ≫ pullback.fst E.hom (prodCovHom sX sY A) := by
          rw [← hb, Category.assoc, Category.assoc]
      _ = l ≫ (((Scheme.Etale.pullback g).map a₁).left ≫ u₀.left) ≫ pullback.fst E.hom (prodCovHom sX sY A) := by rw [hnat']
      _ = pullback.lift (α ≫ a) β hwa ≫ ω ≫ ε := by rw [Category.assoc, hu₀, ← Category.assoc, ha]
      _ = ζ ≫ ε := by rw [← Category.assoc, hζ]

end Glue

end KunnethAnyBase

open KunnethAnyBase in
/-- **XIII 4.6** in characteristic `0`: let `k` be an algebraically closed field of characteristic `0`, `X` a connected, quasi-compact and quasi-separated `k`-scheme, and `Y`
any connected `k`-scheme. Then `π₁(X × Y) → π₁(X) × π₁(Y)` is an isomorphism, at every geometric point. (In SGA, `k` is separably closed of characteristic `p`, and the
schemes of finite type over its algebraic closure can be strongly desingularized; the conclusion is about the primes different from `p`. In characteristic `0` this is the
whole of 4.6. Resolution of singularities is not used here.) -/
theorem bijective_map_prod_of_connectedSpace {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X Y : Scheme.{u}} (sX : X ⟶ Spec (.of k)) (sY : Y ⟶ Spec (.of k))
    [QuasiCompact sX] [QuasiSeparated sX] [ConnectedSpace X] [ConnectedSpace Y] (Ω : Type u) [Field Ω] [IsSepClosed Ω] (c : Spec (.of Ω) ⟶ pullback sX sY) :
    Function.Bijective ((FundamentalGroup.map (pullback.fst sX sY) c).prod (FundamentalGroup.map (pullback.snd sX sY) c)) :=
  ⟨injective_map_prod_of_isConstantAfter sX sY (fun E ↦ exists_isConstantAfter_of_connectedSpace sX sY E) Ω c,
    surjective_map_prod_of_isAlgClosed sX sY Ω c⟩

end SGA.SGA1.ExposeXIII
