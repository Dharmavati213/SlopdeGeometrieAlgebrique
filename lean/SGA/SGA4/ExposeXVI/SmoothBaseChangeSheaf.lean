/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.DirectImageR1BaseChange
import SGA.SGA4.ExposeXVI.SmoothBaseChangeNear

/-!
# SGA 4 XVI 1.1 and 1.2 for sheaves of groups: base change for the sheaf `R¹f_* F`

Let `X' = X ×_Y Y'`, where `f : X → Y` is quasi-compact and quasi-separated. Let `F` be a sheaf of groups on `X`, and `F'` its inverse image on `X'`. Let `A` be the sheaf
`R¹f_* F` and `A'` the sheaf `R¹f'_* F'`. The base change map `g^*(R¹f_* F) → R¹f'_* F'` is a map of sections `Ψ` from `A` to `A'` along `g`: it sends the class of a torsor to
the class of its inverse image (`IsDirectImageR1.existsUnique_baseChange`, SGA 1 XIII).

* `isInverseImage_baseChangeR1`: the base change map is an isomorphism if `g` is flat, universally locally `0`-acyclic, and locally `1`-aspherical for a set `L` of primes which
  are invertible on `Y`, and `F` is a sheaf of ind-`L`-groups.
* `isInverseImage_baseChangeR1_of_smooth`: the case of a smooth `g`.
* `injective_baseChangeR1`: the base change map is injective for every sheaf of groups `F`, if `g` is flat and universally locally `0`-acyclic.
-/

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry
open AlgebraicGeometry.Scheme (SectionMap etaleRestrictTorsor)
open SGA.SGA1
open SGA.SGA1.ExposeXIII hiding FundamentalGroup
open IsLocalRing (closedPoint)

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace SGA.SGA4.ExposeXVI

section Restriction

variable {X S : Scheme.{u}} {f : X ⟶ S} {F : X.Etaleᵒᵖ ⥤ GrpCat.{u}} {U : S.Etale} {P P' : R1Torsor f F U} {V₀ : Scheme.{u}} {v : V₀ ⟶ U.left} [Etale v]
  {Q Q' : R1Torsor f F (etaleOver U v)} {T : Scheme.{u}} (r : T ⟶ overEtale f U) [Etale r] (s : overEtale f (etaleOver U v) ⟶ T)

/-- Two torsors on `X ×_S U` whose restrictions to `T` are isomorphic have isomorphic restrictions to `X ×_S V`, if `X ×_S V ⟶ X ×_S U` factors through `T`. -/
theorem nonempty_iso_of_etaleRestrictTorsor_factor (hs : s ≫ r = overMap f (etaleOverHom U v)) (hQ : IsRestriction (etaleOverHom U v) P Q)
    (hQ' : IsRestriction (etaleOverHom U v) P' Q') (φ : etaleRestrictTorsor r P ≅ etaleRestrictTorsor r P') : Nonempty (Q ≅ Q') := by
  let V := etaleOver U v
  let Φ := ((idOn F (overProj f V)).restrictSource (overProj f U) (overMap f (etaleOverHom U v)) (overMap_proj f _)).restrictSource r s hs
  have H : Φ.IsInverseImage := ((isInverseImage_idOn (F := F) (overProj f V)).restrictSource (overProj f U) _ (overMap_proj f _)).restrictSource r s hs
  have h₁ : SectionMap.IsGroupMap (G := restrictGroup F (overProj f U)) (G' := restrictGroup F (overProj f V))
      ((idOn F (overProj f V)).restrictSource (overProj f U) (overMap f (etaleOverHom U v)) (overMap_proj f _)) :=
    (isGroupMap_idOn (F := F) (overProj f V)).restrictSource (overProj f U) _ (overMap_proj f _)
  have h : SectionMap.IsGroupMap (G := restrictGroup (restrictGroup F (overProj f U)) r) (G' := restrictGroup F (overProj f V)) Φ := h₁.restrictSource r s hs
  have key {R : R1Torsor f F U} {R' : R1Torsor f F V} (hR : IsRestriction (etaleOverHom U v) R R') :
      SectionMap.IsTorsorInverseImage (G := restrictGroup (restrictGroup F (overProj f U)) r) (G' := restrictGroup F (overProj f V)) Φ
        (etaleRestrictTorsor r R) R' := by
    obtain ⟨Θ, hΘ⟩ := hR
    exact ⟨Θ.restrictSource r s hs, hΘ.restrictSource r s hs⟩
  exact SectionMap.IsTorsorInverseImage.nonempty_iso H h ((key hQ).of_iso φ (Iso.refl _)) (key hQ')

end Restriction

variable {X S X' S' : Scheme.{u}} {f : X ⟶ S} {f' : X' ⟶ S'} {h : X' ⟶ X} {g : S' ⟶ S} (hX : IsPullback h f' f g) {F : X.Etaleᵒᵖ ⥤ GrpCat.{u}}
  (hF : Presieve.IsSheaf X.smallEtaleTopology (F ⋙ forget GrpCat)) {F' : X'.Etaleᵒᵖ ⥤ GrpCat.{u}}
  (hF' : Presieve.IsSheaf X'.smallEtaleTopology (F' ⋙ forget GrpCat)) {Φ : SectionMap h (F ⋙ forget GrpCat) (F' ⋙ forget GrpCat)} (HΦ : Φ.IsInverseImage)
  (hΦ : Φ.IsGroupMap)

section Squares

include hX in
/-- The square of `X' ×_{S'} V` and `X`, for `V` étale over `S'`. -/
lemma isPullback_overEtale_base (V : S'.Etale) : IsPullback (overProj f' V ≫ h) (overBase f' V) f (V.hom ≫ g) :=
  (isPullback_over f' V).paste_horiz hX

include hX in
/-- The square of `X' ×_{S'} V` and `X ×_S U`, for a map `V ⟶ U` over `g`, where `V` is étale over `S'` and `U` étale over `S`. -/
lemma isPullback_overChange {U : S.Etale} {V : S'.Etale} (k : V.left ⟶ U.left) (hk : k ≫ U.hom = V.hom ≫ g) :
    IsPullback (overChange hX.w k hk) (overBase f' V) (overBase f U) k := by
  refine IsPullback.of_right ?_ (overChange_base hX.w k hk) (isPullback_over f U)
  rw [overChange_proj, hk]
  exact isPullback_overEtale_base hX V

/-- A map `V ⟶ U` over `g` is étale over a base change of `g`. -/
lemma exists_etale_factor {U : S.Etale} {V : S'.Etale} (k : V.left ⟶ U.left) (hk : k ≫ U.hom = V.hom ≫ g) :
    ∃ (a : V.left ⟶ pullback U.hom g) (_ : Etale a), a ≫ pullback.fst U.hom g = k := by
  have hU : Etale U.hom := U.prop
  have hV : Etale V.hom := V.prop
  have h₂ : pullback.lift k V.hom hk ≫ pullback.snd U.hom g = V.hom := pullback.lift_snd _ _ _
  have h₃ : Etale (pullback.lift k V.hom hk ≫ pullback.snd U.hom g) := by rw [h₂]; exact hV
  exact ⟨pullback.lift k V.hom hk, Etale.of_comp _ (pullback.snd U.hom g), pullback.lift_fst _ _ _⟩

/-- A map `V ⟶ U` over a flat `g` is flat. -/
lemma flat_of_over [Flat g] {U : S.Etale} {V : S'.Etale} (k : V.left ⟶ U.left) (hk : k ≫ U.hom = V.hom ≫ g) : Flat k := by
  obtain ⟨a, _, rfl⟩ := exists_etale_factor k hk
  infer_instance

/-- A map `V ⟶ U` over a universally locally `0`-acyclic `g` is universally locally `0`-acyclic. -/
lemma isUniversallyLocallyZeroAcyclic_of_over (hg₀ : g.IsUniversallyLocallyZeroAcyclic) {U : S.Etale} {V : S'.Etale} (k : V.left ⟶ U.left)
    (hk : k ≫ U.hom = V.hom ≫ g) : k.IsUniversallyLocallyZeroAcyclic := by
  obtain ⟨a, _, rfl⟩ := exists_etale_factor k hk
  exact (hg₀.of_isPullback (IsPullback.of_hasPullback U.hom g).flip).comp_etale a

end Squares

section Local

variable [QuasiCompact f] [QuasiSeparated f]

include hX hF hF' HΦ hΦ in
/-- **XVI.1.4 a)** for sheaves of groups: two torsors on `X ×_S U` whose inverse images on `X' ×_{S'} V` are isomorphic are isomorphic near the image of each point of `V`. Here
`g` is flat and universally locally `0`-acyclic. -/
theorem isLocallyIsoOverAt_of_isR1Inverse [Flat g] (hg₀ : g.IsUniversallyLocallyZeroAcyclic) {U : S.Etale} {V : S'.Etale} {k : V.left ⟶ U.left}
    {hk : k ≫ U.hom = V.hom ≫ g} {P Q : R1Torsor f F U} {P' : R1Torsor f' F' V} (hP : IsR1Inverse hX.w k hk Φ P P') (hQ : IsR1Inverse hX.w k hk Φ Q P')
    (v : V.left) : ∃ (W : S.Etale) (a : W ⟶ U) (P₁ Q₁ : R1Torsor f F W), k v ∈ Set.range a.left ∧ IsRestriction a P P₁ ∧ IsRestriction a Q Q₁ ∧
      Nonempty (P₁ ≅ Q₁) := by
  have hflat : Flat k := flat_of_over k hk
  have hqc : QuasiCompact (overBase f U) := inferInstance
  have hqs : QuasiSeparated (overBase f U) := inferInstance
  obtain ⟨Θ₁, hΘ₁⟩ := hP
  obtain ⟨Θ₂, hΘ₂⟩ := hQ
  let ξ := V.left.fromSpecAlgClosure v
  obtain ⟨n, ⟨φ⟩⟩ := exists_iso_near (isPullback_overChange hX k hk) ξ (isSheaf_restrictGroup hF (overProj f U)) (isSheaf_restrictGroup hF' (overProj f' V))
    (isInverseImage_r1ChangeMap HΦ) (isGroupMap_r1ChangeMap hΦ) (isUniversallyLocallyZeroAcyclic_of_over hg₀ k hk) P Q hΘ₁ hΘ₂
  have hn : Etale n.nbhd.hom := n.nbhd.prop
  obtain ⟨P₁, hP₁⟩ := exists_isRestriction hF (etaleOverHom U n.nbhd.hom) P
  obtain ⟨Q₁, hQ₁⟩ := exists_isRestriction hF (etaleOverHom U n.nbhd.hom) Q
  let s : overEtale f (etaleOver U n.nbhd.hom) ⟶ pullback n.nbhd.hom (overBase f U) :=
    pullback.lift (overBase f (etaleOver U n.nbhd.hom)) (overMap f (etaleOverHom U n.nbhd.hom)) (overMap_base f (etaleOverHom U n.nbhd.hom)).symm
  have hs : s ≫ pullback.snd n.nbhd.hom (overBase f U) = overMap f (etaleOverHom U n.nbhd.hom) := pullback.lift_snd _ _ _
  have hr : Etale (pullback.snd n.nbhd.hom (overBase f U)) := inferInstance
  refine ⟨etaleOver U n.nbhd.hom, etaleOverHom U n.nbhd.hom, P₁, Q₁, ?_, hP₁, hQ₁,
    nonempty_iso_of_etaleRestrictTorsor_factor (pullback.snd n.nbhd.hom (overBase f U)) s hs hP₁ hQ₁ φ⟩
  have e₁ : n.point.left ≫ n.nbhd.hom = ξ ≫ k := Over.w n.point
  have e₂ : ξ (closedPoint _) = v := Scheme.fromSpecAlgClosure_apply _ _
  refine ⟨n.point.left (closedPoint _), ?_⟩
  refine (Scheme.Hom.comp_apply _ _ _).symm.trans ((congr($e₁ (closedPoint _))).trans ?_)
  rw [Scheme.Hom.comp_apply, e₂]

include hX hF hF' HΦ hΦ in
/-- **XVI.1.1 for sheaves of groups, `q = 1`**, local surjectivity: every torsor on `X' ×_{S'} V` is, near each point of `V`, the inverse image of a torsor on some `X ×_S W`. -/
theorem exists_isR1Inverse_near [Flat g] (hg₀ : g.IsUniversallyLocallyZeroAcyclic) {L : Set ℕ} (hLS : L ⊆ primesInvertibleOn S)
    (hg₁ : IsLocallyOneAspherical L g) (hLF : IsIndLGroupSheaf L F) {V : S'.Etale} (P' : R1Torsor f' F' V) (v : V.left) :
    ∃ (V₁ : S'.Etale) (a : V₁ ⟶ V) (W : S.Etale) (b : V₁.left ⟶ W.left) (hb : b ≫ W.hom = V₁.hom ≫ g) (P : R1Torsor f F W) (R : R1Torsor f' F' V₁),
      v ∈ Set.range a.left ∧ IsRestriction a P' R ∧ IsR1Inverse hX.w b hb Φ P R := by
  have hV : Etale V.hom := V.prop
  let ξ := V.left.fromSpecAlgClosure v
  let Φ₁ := Φ.restrictTarget (overProj f' V) (overProj f' V ≫ h) rfl
  have HΦ₁ : Φ₁.IsInverseImage := HΦ.restrictTarget (overProj f' V) _ rfl
  have hΦ₁ : SectionMap.IsGroupMap (G' := restrictGroup F' (overProj f' V)) Φ₁ := hΦ.restrictTarget (overProj f' V) _ rfl
  obtain ⟨k, P, l, b, m, hm, Θ, hb, hmb, hbp, hΘ⟩ := exists_torsor_near (isPullback_overEtale_base hX V) ξ hF (isSheaf_restrictGroup hF' (overProj f' V)) HΦ₁
    hΦ₁ (hg₀.comp_etale V.hom) hLS (hg₁.comp_etale V.hom) hLF P'
  have hl : Etale l.nbhd.hom := l.nbhd.prop
  let V₁ : S'.Etale := etaleOver V l.nbhd.hom
  let a : V₁ ⟶ V := etaleOverHom V l.nbhd.hom
  obtain ⟨R, hR⟩ := exists_isRestriction hF' a P'
  have hbw : b ≫ k.nbhd.hom = V₁.hom ≫ g := hb.trans (Category.assoc _ _ _).symm
  -- the map from `X' ×_{S'} V₁` to the fibre product of `X' ×_{S'} V` and `V₁`
  let s : overEtale f' V₁ ⟶ pullback l.nbhd.hom (overBase f' V) := pullback.lift (overBase f' V₁) (overMap f' a) (overMap_base f' a).symm
  have hs₁ : s ≫ pullback.fst l.nbhd.hom (overBase f' V) = overBase f' V₁ := pullback.lift_fst _ _ _
  have hs₂ : s ≫ nbhdSnd (overBase f' V) l = overMap f' a := pullback.lift_snd _ _ _
  have hsm : s ≫ m = overChange hX.w (U := k.nbhd) (V := V₁) b hbw := by
    apply pullback.hom_ext
    · refine (Category.assoc _ _ _).trans ((congrArg (s ≫ ·) hmb).trans ((Category.assoc _ _ _).symm.trans ?_))
      exact (congrArg (· ≫ b) hs₁).trans (overChange_base hX.w (U := k.nbhd) (V := V₁) b hbw).symm
    · refine (Category.assoc _ _ _).trans ((congrArg (s ≫ ·) hm).trans ((Category.assoc _ _ _).symm.trans ?_))
      refine (congrArg (· ≫ overProj f' V ≫ h) hs₂).trans ((Category.assoc _ _ _).symm.trans ?_)
      exact (congrArg (· ≫ h) (overMap_proj f' a)).trans (overChange_proj hX.w (U := k.nbhd) (V := V₁) b hbw).symm
  refine ⟨V₁, a, k.nbhd, b, hbw, P, R, ?_, hR, ?_⟩
  · have e₁ : l.point.left ≫ l.nbhd.hom = ξ := Over.w l.point
    have e₂ : ξ (closedPoint _) = v := Scheme.fromSpecAlgClosure_apply _ _
    refine ⟨l.point.left (closedPoint _), ?_⟩
    exact (Scheme.Hom.comp_apply _ _ _).symm.trans ((congr($e₁ (closedPoint _))).trans e₂)
  · obtain ⟨Θ', hΘ'⟩ := hR
    let Φ₂ := ((idOn F' (overProj f' V₁)).restrictSource (overProj f' V) (overMap f' a) (overMap_proj f' a)).restrictSource (nbhdSnd (overBase f' V) l) s hs₂
    have h₂ : SectionMap.IsTorsorInverseImage (G := restrictGroup (restrictGroup F' (overProj f' V)) (nbhdSnd (overBase f' V) l))
        (G' := restrictGroup F' (overProj f' V₁)) Φ₂ (etaleRestrictTorsor (nbhdSnd (overBase f' V) l) P') R :=
      ⟨Θ'.restrictSource _ s hs₂, hΘ'.restrictSource _ s hs₂⟩
    have h₁ : SectionMap.IsTorsorInverseImage (G := restrictGroup F (nbhdSnd f k))
        (G' := restrictGroup (restrictGroup F' (overProj f' V)) (nbhdSnd (overBase f' V) l))
        (Φ₁.restrict (nbhdSnd f k) (nbhdSnd (overBase f' V) l) m hm) P (etaleRestrictTorsor (nbhdSnd (overBase f' V) l) P') := ⟨Θ, hΘ⟩
    refine SectionMap.IsTorsorInverseImage.comp (G := restrictGroup F (nbhdSnd f k))
      (G' := restrictGroup (restrictGroup F' (overProj f' V)) (nbhdSnd (overBase f' V) l)) (G'' := restrictGroup F' (overProj f' V₁)) (ht := hsm)
      (fun C N j hj x ↦ ?_) h₁ h₂
    have hj' : j ≫ C.hom = (N.hom ≫ s) ≫ m := hj.trans ((congrArg (N.hom ≫ ·) hsm.symm).trans (Category.assoc _ _ _).symm)
    have hj₁ : j ≫ C.hom ≫ overProj f k.nbhd = (N.hom ≫ overProj f' V₁) ≫ h := by
      rw [reassoc_of% hj, overChange_proj, Category.assoc]
    have hfst : pullback.fst C.hom m ≫ C.hom ≫ overProj f k.nbhd = (pullback.snd C.hom m ≫ nbhdSnd (overBase f' V) l ≫ overProj f' V) ≫ h := by
      rw [pullback.condition_assoc]
      refine (congrArg (pullback.snd C.hom m ≫ ·) hm).trans ?_
      simp only [Category.assoc]
    let o : X'.Etale := (Scheme.Etale.map (overProj f' V)).obj ((Scheme.Etale.map (nbhdSnd (overBase f' V) l)).obj ((Scheme.Etale.pullback m).obj C))
    let c : (Scheme.Etale.map (overProj f' V₁)).obj N ⟶ o := MorphismProperty.Over.homMk (pullback.lift j (N.hom ≫ s) hj') (by
      change pullback.lift j (N.hom ≫ s) hj' ≫ pullback.snd C.hom m ≫ nbhdSnd (overBase f' V) l ≫ overProj f' V = N.hom ≫ overProj f' V₁
      rw [pullback.lift_snd_assoc, Category.assoc, reassoc_of% hs₂, overMap_proj])
    exact Φ.map_app (W := (Scheme.Etale.map (overProj f k.nbhd)).obj C) (V := o) (V' := (Scheme.Etale.map (overProj f' V₁)).obj N)
      (pullback.fst C.hom m) hfst c j hj₁ (pullback.lift_fst _ _ _) x

end Local

section Sheaf

variable [QuasiCompact f] [QuasiSeparated f] {A : Sheaf S.smallEtaleTopology (Type u)} {c : ∀ U : S.Etale, R1Torsor f F U → A.obj.obj (op U)}
  {A' : Sheaf S'.smallEtaleTopology (Type u)} {c' : ∀ V : S'.Etale, R1Torsor f' F' V → A'.obj.obj (op V)} {Ψ : SectionMap g A.obj A'.obj}
  (hΨ : ∀ ⦃U : S.Etale⦄ ⦃V : S'.Etale⦄ (k : V.left ⟶ U.left) (hk : k ≫ U.hom = V.hom ≫ g) (P : R1Torsor f F U) (P' : R1Torsor f' F' V),
    IsR1Inverse hX.w k hk Φ P P' → Ψ.app k hk (c U P) = c' V P')

include hX hF hF' HΦ hΦ hΨ in
/-- **XVI.1.4 a)** for sheaves of groups: let `g` be flat and universally locally `0`-acyclic. The base change map `Ψ : g^*(R¹f_* F) ⟶ R¹f'_* F'` is injective: if two sections of
`R¹f_* F` have the same image, they are equal near the image of each point. Here `F` is any sheaf of groups, and `F'` its inverse image. (SGA does not suppose that `g` is
flat.) -/
theorem injective_baseChangeR1 [Flat g] (hg₀ : g.IsUniversallyLocallyZeroAcyclic) (hA : IsDirectImageR1 f F A c) (hA' : IsDirectImageR1 f' F' A' c')
    {U : S.Etale} (x y : A.obj.obj (op U)) {V : S'.Etale} (k : V.left ⟶ U.left) (hk : k ≫ U.hom = V.hom ≫ g) (hxy : Ψ.app k hk x = Ψ.app k hk y)
    (v : V.left) : ∃ (N : S.Etale) (a : N ⟶ U), k v ∈ Set.range a.left ∧ A.obj.map a.op x = A.obj.map a.op y := by
  -- near the image of `v`, the two sections are classes of torsors
  obtain ⟨U₁, a₁, P₁, ⟨u₁, hu₁⟩, hP₁⟩ := hA.exists_local U x (k v)
  obtain ⟨U₂, a₂, Q, ⟨u₂, hu₂⟩, hQ⟩ := hA.exists_local U₁ (A.obj.map a₁.op y) u₁
  obtain ⟨P, hP⟩ := exists_isRestriction hF a₂ P₁
  have hx : A.obj.map (a₂ ≫ a₁).op x = c U₂ P := by
    rw [op_comp, Functor.map_comp_apply, hP₁, hA.map_eq a₂ P₁ P hP]
  have hy : A.obj.map (a₂ ≫ a₁).op y = c U₂ Q := by rw [op_comp, Functor.map_comp_apply, hQ]
  have hu : (a₂ ≫ a₁).left u₂ = k v := (Scheme.Hom.comp_apply a₂.left a₁.left u₂).trans ((congrArg _ hu₂).trans hu₁)
  obtain ⟨V₁, b, k₁, v₁, hk₁, hka, hv, hku⟩ := exists_lift_over k hk (a₂ ≫ a₁) v u₂ hu
  have hk₂ : (b.left ≫ k) ≫ U.hom = V₁.hom ≫ g := by
    have h₁ : b.left ≫ V.hom = V₁.hom := MorphismProperty.Over.w b
    rw [Category.assoc, hk, ← h₁, Category.assoc]
  have key₁ (z : A.obj.obj (op U)) : A'.obj.map b.op (Ψ.app k hk z) = Ψ.app k₁ hk₁ (A.obj.map (a₂ ≫ a₁).op z) :=
    (Ψ.map_app k hk b _ hk₂ rfl z).trans (Ψ.app_map k₁ hk₁ (a₂ ≫ a₁) _ hk₂ hka z).symm
  obtain ⟨P', hP'⟩ := exists_isR1Inverse (w := hX.w) (k := k₁) (hk := hk₁) hF hF' HΦ hΦ P
  obtain ⟨Q', hQ'⟩ := exists_isR1Inverse (w := hX.w) (k := k₁) (hk := hk₁) hF hF' HΦ hΦ Q
  have hPQ : c' V₁ P' = c' V₁ Q' := by
    rw [← hΨ k₁ hk₁ P P' hP', ← hΨ k₁ hk₁ Q Q' hQ', ← hx, ← hy, ← key₁, ← key₁, hxy]
  -- near `v₁`, the two inverse images are isomorphic
  obtain ⟨V₀, v', _, ⟨v₂, hv₂⟩, ⟨φ⟩⟩ := hA'.eq_local V₁ P' Q' hPQ v₁
  obtain ⟨P₂, hP₂⟩ := exists_isRestriction hF' (etaleOverHom V₁ v') P'
  obtain ⟨Q₂, hQ₂⟩ := exists_isRestriction hF' (etaleOverHom V₁ v') Q'
  obtain ⟨ψ⟩ := hP₂.nonempty_iso_of_etaleRestrictTorsor hQ₂ φ
  let V₂ := etaleOver V₁ v'
  have hk₃ : (v' ≫ k₁) ≫ U₂.hom = V₂.hom ≫ g := (Category.assoc _ _ _).trans ((congrArg (v' ≫ ·) hk₁).trans (Category.assoc _ _ _).symm)
  have hP₃ : IsR1Inverse hX.w (V := V₂) (v' ≫ k₁) hk₃ Φ P P₂ := hP'.restrict hP₂ (k' := v' ≫ k₁) (hk' := hk₃) rfl
  have hQ₃ : IsR1Inverse hX.w (V := V₂) (v' ≫ k₁) hk₃ Φ Q P₂ := (hQ'.restrict hQ₂ (k' := v' ≫ k₁) (hk' := hk₃) rfl).of_iso (Iso.refl _) ψ.symm
  obtain ⟨N, a₃, P₃, Q₃, ⟨n, hn⟩, hP₄, hQ₄, ⟨i⟩⟩ := isLocallyIsoOverAt_of_isR1Inverse hX hF hF' HΦ hΦ hg₀ hP₃ hQ₃ v₂
  refine ⟨N, a₃ ≫ a₂ ≫ a₁, ⟨n, ?_⟩, ?_⟩
  · have hn' : a₃.left n = k₁ (v' v₂) := hn.trans (Scheme.Hom.comp_apply _ _ v₂)
    rw [hv₂, hku] at hn'
    exact (Scheme.Hom.comp_apply a₃.left (a₂ ≫ a₁).left n).trans ((congrArg _ hn').trans hu)
  · rw [op_comp, Functor.map_comp_apply, Functor.map_comp_apply, hx, hy, hA.map_eq a₃ P P₃ hP₄, hA.map_eq a₃ Q Q₃ hQ₄, hA.eq_of_iso (hF := hF) i]

include hX hF hF' HΦ hΦ hΨ in
/-- **XVI.1.1 for sheaves of groups, `q = 1`**: let `f` be quasi-compact and quasi-separated, and let `g` be flat, universally locally `0`-acyclic, and locally `1`-aspherical for
a set `L` of primes which are invertible on `S`. Let `F` be a sheaf of ind-`L`-groups. The base change map `g^*(R¹f_* F) ⟶ R¹f'_* F'` is an isomorphism: the map of sections `Ψ`
of `IsDirectImageR1.existsUnique_baseChange` makes `R¹f'_* F'` the inverse image of `R¹f_* F`. Here `F'` is any inverse image of `F`. (SGA does not suppose that `g` is flat, or
that the primes of `L` are invertible. It supposes that `g` is universally locally `1`-aspherical.) -/
theorem isInverseImage_baseChangeR1 [Flat g] (hg₀ : g.IsUniversallyLocallyZeroAcyclic) {L : Set ℕ} (hLS : L ⊆ primesInvertibleOn S)
    (hg₁ : IsLocallyOneAspherical L g) (hLF : IsIndLGroupSheaf L F) (hA : IsDirectImageR1 f F A c) (hA' : IsDirectImageR1 f' F' A' c') : Ψ.IsInverseImage := by
  refine ⟨fun V z v ↦ ?_, fun U x y V k hk hxy v ↦ ?_⟩
  swap
  · obtain ⟨N, a, ⟨n, hn⟩, ha⟩ := injective_baseChangeR1 hX hF hF' HΦ hΦ hΨ hg₀ hA hA' x y k hk hxy v
    exact ⟨N, a, n, hn, ha⟩
  obtain ⟨V₁, α₁, P', ⟨v₁, hv₁⟩, hP'⟩ := hA'.exists_local V z v
  obtain ⟨V₂, α, W, b, hb, P, R, ⟨v₂, hv₂⟩, hR, hPR⟩ := exists_isR1Inverse_near hX hF hF' HΦ hΦ hg₀ hLS hg₁ hLF P' v₁
  refine ⟨V₂, α ≫ α₁, W, b, hb, c W P, ⟨v₂, ?_⟩, ?_⟩
  · rw [← hv₁, ← hv₂]
    exact Scheme.Hom.comp_apply _ _ _
  · rw [op_comp, Functor.map_comp_apply, hP', hA'.map_eq α P' R hR, hΨ b hb P R hPR]

include hX hF hF' HΦ hΦ hΨ in
/-- **XVI.1.2 for sheaves of groups, `q = 1`** (smooth base change): let `f` be quasi-compact and quasi-separated, `g` smooth, and `F` a sheaf of ind-`L`-groups, where `L` is the
set of the primes which are invertible on `S`. The base change map `g^*(R¹f_* F) ⟶ R¹f'_* F'` is an isomorphism: the map of sections `Ψ` of
`IsDirectImageR1.existsUnique_baseChange` makes `R¹f'_* F'` the inverse image of `R¹f_* F`. Here `F'` is any inverse image of `F`. -/
theorem isInverseImage_baseChangeR1_of_smooth [Smooth g] (hLF : IsIndLGroupSheaf (primesInvertibleOn S) F) (hA : IsDirectImageR1 f F A c)
    (hA' : IsDirectImageR1 f' F' A' c') : Ψ.IsInverseImage :=
  isInverseImage_baseChangeR1 hX hF hF' HΦ hΦ hΨ (ExposeXV.isUniversallyLocallyZeroAcyclic_of_smooth g) subset_rfl
    isLocallyOneAspherical_of_smooth_of_invertible hLF hA hA'

end Sheaf

end SGA.SGA4.ExposeXVI
