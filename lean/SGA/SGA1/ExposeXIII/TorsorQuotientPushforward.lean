/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.GaloisQuotientTorsor
import SGA.SGA1.ExposeXIII.ProperSmoothAnyBase
import SGA.SGA1.ExposeXIII.TameExactSequence

/-!
# SGA 1, Exposé XIII: the direct image of a quotient of a torsor

Let `f : X ⟶ S` be a morphism, `C` a finite group, `H` a subgroup, `P` a torsor under the constant group `C`, and `A = P/H`.

* `nonempty_iso_of_isQuotient`: the quotient is unique.
* `isLocallyConstantFiniteSheaf_of_isQuotient`: `P/H` is locally constant with finite values.
* `exists_isR1Inverse_local`: if `F` is cohomologically proper in dimension `≤ 1`, then, after a change of base, every torsor comes, locally on the base, from a torsor.
* `isEtaleLocallyConstructible_pushforward_of_isQuotient`: if `f` comes, locally on `S`, from a smooth morphism over a noetherian base, then `f_*(P/H)` is constructible locally on `S`.
  It does not matter whether `P` itself comes from the noetherian base.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite
open AlgebraicGeometry.Scheme (SectionMap locConstGroup isSheaf_locConstGroup etalePullback etalePushforward IsLocallyConstantFiniteSheaf etaleBaseChangeMap
  mem_smallEtaleTopology_iff)

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA1.ExposeXIII

section Unique

universe v w u₁

variable {D : Type u₁} [Category.{v} D] {J : GrothendieckTopology D} {F G : Dᵒᵖ ⥤ GrpCat.{w}} {φ : F ⟶ G} {Q : Torsor J G}

/-- The quotient of a torsor by a subgroup is unique. -/
theorem nonempty_iso_of_isQuotient {A B : Sheaf J (Type w)} {π : Q.obj ⟶ A.obj} {ρ : Q.obj ⟶ B.obj} (hA : Torsor.IsQuotient φ Q A π) (hB : Torsor.IsQuotient φ Q B ρ) :
    Nonempty (A ≅ B) := by
  have hAs := (isSheaf_iff_isSheaf_of_type _ _).1 A.property
  have hBs := (isSheaf_iff_isSheaf_of_type _ _).1 B.property
  obtain ⟨δ, hδ⟩ := exists_desc_of_locally_surjective hBs π (fun U b ↦ hA.exists_local b) ρ fun U e e' h ↦ (hB.app_eq_iff _ _).2 ((hA.app_eq_iff _ _).1 h)
  obtain ⟨ε, hε⟩ := exists_desc_of_locally_surjective hAs ρ (fun U b ↦ hB.exists_local b) π fun U e e' h ↦ (hA.app_eq_iff _ _).2 ((hB.app_eq_iff _ _).1 h)
  have h₁ : δ ≫ ε = 𝟙 A.obj := by
    refine NatTrans.ext (funext fun U ↦ ConcreteCategory.hom_ext _ _ fun a ↦ ?_)
    obtain ⟨R, hR, hRe⟩ := hA.exists_local (U := U.unop) a
    refine (hAs.isSeparated R hR).ext fun V f hf ↦ ?_
    obtain ⟨x, hx⟩ := hRe f hf
    have e₁ : A.obj.map f.op (ε.app U (δ.app U a)) = ε.app _ (δ.app _ (A.obj.map f.op a)) := by
      rw [← NatTrans.naturality_apply, ← NatTrans.naturality_apply]
    refine e₁.trans ?_
    rw [← hx, hδ, hε]
    exact hx
  have h₂ : ε ≫ δ = 𝟙 B.obj := by
    refine NatTrans.ext (funext fun U ↦ ConcreteCategory.hom_ext _ _ fun a ↦ ?_)
    obtain ⟨R, hR, hRe⟩ := hB.exists_local (U := U.unop) a
    refine (hBs.isSeparated R hR).ext fun V f hf ↦ ?_
    obtain ⟨x, hx⟩ := hRe f hf
    have e₁ : B.obj.map f.op (δ.app U (ε.app U a)) = δ.app _ (ε.app _ (B.obj.map f.op a)) := by
      rw [← NatTrans.naturality_apply, ← NatTrans.naturality_apply]
    refine e₁.trans ?_
    rw [← hx, hε, hδ]
    exact hx
  exact ⟨⟨ObjectProperty.homMk (P := Presheaf.IsSheaf _) δ, ObjectProperty.homMk (P := Presheaf.IsSheaf _) ε, Sheaf.hom_ext h₁, Sheaf.hom_ext h₂⟩⟩

end Unique

section LocallyConstant

/-- A finite nonempty type has a group structure. -/
lemma nonempty_group_of_finite (M : Type u) [Finite M] [Nonempty M] : Nonempty (Group M) := by
  obtain ⟨n, hn⟩ : ∃ n, Nat.card M = n + 1 := ⟨Nat.card M - 1, (Nat.sub_add_cancel Nat.card_pos).symm⟩
  let e : M ≃ Multiplicative (Fin (n + 1)) := (Finite.equivFinOfCardEq hn).trans Multiplicative.ofAdd
  exact ⟨e.group⟩

/-- The quotient of a torsor under a constant finite group by a constant subgroup is locally constant with finite values. -/
theorem isLocallyConstantFiniteSheaf_of_isQuotient {X : Scheme.{u}} {C : Type u} [Group C] [Finite C] (H : Subgroup C)
    {P : Torsor X.smallEtaleTopology (locConstGroup X C)} {A : Sheaf X.smallEtaleTopology (Type u)} {π : P.obj ⟶ A.obj}
    (hA : Torsor.IsQuotient (locConstSubgroupHom X H) P A π) : IsLocallyConstantFiniteSheaf A := by
  intro x
  obtain ⟨U, f, v, ⟨s⟩, hv⟩ := (mem_smallEtaleTopology_iff _ _).1 (P.nonemptySieve_mem (Scheme.Etale.top X)) x
  have hU : Etale U.hom := U.prop
  let e : U.left ⟶ X := U.hom
  have hx : e v = x := by
    have h₁ : f.left = U.hom := (Category.comp_id _).symm.trans (MorphismProperty.Over.w f)
    rw [← hv, h₁]
    rfl
  let M := Quotient (QuotientGroup.rightRel H)
  have hM : Nonempty M := ⟨Quotient.mk _ 1⟩
  obtain ⟨_⟩ := nonempty_group_of_finite M
  -- the section of `P` over `U`
  let t (W : U.left.Etale) : P.obj.obj (op ((Scheme.Etale.map e).obj W)) := P.obj.map (MorphismProperty.Over.homMk W.hom rfl : (Scheme.Etale.map e).obj W ⟶ U).op s
  have ht {W W' : U.left.Etale} (a : W' ⟶ W) : P.obj.map ((Scheme.Etale.map e).map a).op (t W) = t W' := by
    refine (Functor.map_comp_apply P.obj _ _ s).symm.trans ?_
    have h₁ : (Scheme.Etale.map e).map a ≫ (MorphismProperty.Over.homMk W.hom rfl : (Scheme.Etale.map e).obj W ⟶ U) = MorphismProperty.Over.homMk W'.hom rfl :=
      MorphismProperty.Over.Hom.ext (MorphismProperty.Over.w a)
    exact congrArg (fun r : (Scheme.Etale.map e).obj W' ⟶ U ↦ P.obj.map r.op s) h₁
  let d (W : U.left.Etale) (y : P.obj.obj (op ((Scheme.Etale.map e).obj W))) : LocallyConstant W.left C := P.diff (U := op ((Scheme.Etale.map e).obj W)) (t W) y
  have hd (W : U.left.Etale) (y : P.obj.obj (op ((Scheme.Etale.map e).obj W))) : P.smul (op ((Scheme.Etale.map e).obj W)) (d W y) (t W) = y :=
    P.diff_smul (U := op ((Scheme.Etale.map e).obj W)) (t W) y
  let ρ : (Scheme.etaleRestrictTorsor e P).obj ⟶ (groupSheaf (isSheaf_locConstGroup U.left M)).obj :=
    { app W := ↾fun y ↦ (LocallyConstant.map (Quotient.mk (QuotientGroup.rightRel H)) (d W.unop y) : LocallyConstant W.unop.left M)
      naturality W W' a := ConcreteCategory.hom_ext _ _ fun y ↦ by
        refine LocallyConstant.ext fun z ↦ ?_
        have h₁ : P.diff (U := op ((Scheme.Etale.map e).obj W'.unop)) (t W'.unop) (P.obj.map ((Scheme.Etale.map e).map a.unop).op y) =
            (locConstGroup X C).map ((Scheme.Etale.map e).map a.unop).op (P.diff (U := op ((Scheme.Etale.map e).obj W.unop)) (t W.unop) y) := by
          rw [← ht a.unop]
          exact (P.map_diff _ _ _).symm
        have h₂ : d W'.unop (P.obj.map ((Scheme.Etale.map e).map a.unop).op y) z = d W.unop y (a.unop.left z) := congrArg (fun r : LocallyConstant W'.unop.left C ↦ r z) h₁
        exact congrArg (Quotient.mk (QuotientGroup.rightRel H)) h₂ }
  have hρ : Torsor.IsQuotient (F := (Scheme.Etale.map e).op ⋙ locConstGroup X H) (Functor.whiskerLeft (Scheme.Etale.map e).op (locConstSubgroupHom X H))
      (Scheme.etaleRestrictTorsor e P) (groupSheaf (isSheaf_locConstGroup U.left M)) ρ := by
    constructor
    · intro W y y'
      let c := d W.unop y
      let c' := d W.unop y'
      constructor
      · intro h
        have h₁ (z : W.unop.left) : c' z * (c z)⁻¹ ∈ H := by
          have h₂ : Quotient.mk (QuotientGroup.rightRel H) (c z) = Quotient.mk (QuotientGroup.rightRel H) (c' z) := congrArg (fun r : LocallyConstant W.unop.left M ↦ r z) h
          exact QuotientGroup.rightRel_apply.1 (Quotient.exact h₂)
        obtain ⟨g, hg⟩ := exists_locConstSubgroupHom_eq (X := X) H (U := (Scheme.Etale.map e).obj W.unop) (c' * c⁻¹ : LocallyConstant W.unop.left C) h₁
        refine ⟨g, ?_⟩
        change P.smul (op ((Scheme.Etale.map e).obj W.unop)) ((locConstSubgroupHom X H).app (op ((Scheme.Etale.map e).obj W.unop)) g) y = y'
        rw [hg]
        refine (congrArg (P.smul (op ((Scheme.Etale.map e).obj W.unop)) _) (hd W.unop y).symm).trans ((P.mul_smul _ _ _ _).symm.trans ?_)
        refine (congrArg (fun r ↦ P.smul (op ((Scheme.Etale.map e).obj W.unop)) r (t W.unop)) ?_).trans (hd W.unop y')
        exact inv_mul_cancel_right c' c
      · rintro ⟨g, hg⟩
        have h₁ : d W.unop y' = (show LocallyConstant W.unop.left C from (locConstSubgroupHom X H).app (op ((Scheme.Etale.map e).obj W.unop)) g) * d W.unop y := by
          refine (P.diff_eq_iff (U := op ((Scheme.Etale.map e).obj W.unop))).2 ?_
          refine (P.mul_smul _ _ _ _).trans ?_
          refine (congrArg (P.smul _ _) (hd W.unop y)).trans hg
        refine LocallyConstant.ext fun z ↦ Quotient.sound (QuotientGroup.rightRel_apply.2 ?_)
        have h₂ : d W.unop y' z = (show LocallyConstant W.unop.left H from g) z * d W.unop y z := congrArg (fun r : LocallyConstant W.unop.left C ↦ r z) h₁
        change d W.unop y' z * (d W.unop y z)⁻¹ ∈ H
        rw [h₂, mul_inv_cancel_right]
        exact ((show LocallyConstant W.unop.left H from g) z).2
    · intro W b
      refine ⟨⊤, GrothendieckTopology.top_mem _ _, fun V a _ ↦ ?_⟩
      let b' : LocallyConstant V.left M := (groupSheaf (isSheaf_locConstGroup U.left M)).obj.map a.op b
      let c : LocallyConstant V.left C := b'.map Quotient.out
      refine ⟨P.smul (op ((Scheme.Etale.map e).obj V)) c (t V), LocallyConstant.ext fun z ↦ ?_⟩
      have h₁ : d V (P.smul (op ((Scheme.Etale.map e).obj V)) c (t V)) = c := (P.diff_eq_iff (U := op ((Scheme.Etale.map e).obj V))).2 rfl
      change Quotient.mk (QuotientGroup.rightRel H) (d V (P.smul (op ((Scheme.Etale.map e).obj V)) c (t V)) z) = b' z
      rw [h₁]
      exact Quotient.out_eq _
  obtain ⟨i⟩ := nonempty_iso_of_isQuotient (hA.restrict U.left.smallEtaleTopology (Scheme.Etale.map e)) hρ
  have h₁ : IsLocallyConstantFiniteSheaf (restrictSheaf e A) := (isLocallyConstantConstructible_locConstGroup M U.left).of_iso i.symm
  -- the restriction is the inverse image
  let Φ : SectionMap e A.obj (restrictSheaf e A).obj := (SectionMap.id A.obj).restrictTarget e e (Category.comp_id e)
  have hΦ : Φ.IsInverseImage := SectionMap.isInverseImage_id.restrictTarget e e (Category.comp_id e)
  let i' : (etalePullback e).obj A ≅ restrictSheaf e A := asIso (Scheme.IsInverseImageMap.toHom (A := A) (A' := restrictSheaf e A) hΦ.isInverseImageMap)
  obtain ⟨W, a, _, z, hz, E, hE, ⟨j⟩⟩ := (h₁.of_iso i'.symm) v
  exact ⟨W, a ≫ e, inferInstance, z, by rw [Scheme.Hom.comp_apply, hz, hx], E, hE, ⟨((Scheme.etalePullbackComp a e).app A).symm ≪≫ j⟩⟩

end LocallyConstant

section Local

variable {X X' S S' : Scheme.{u}} {f : X ⟶ S} {f' : X' ⟶ S'} {g : S' ⟶ S} {h : X' ⟶ X} (hX : IsPullback h f' f g)
  {F : X.Etaleᵒᵖ ⥤ GrpCat.{u}} (hF : Presieve.IsSheaf X.smallEtaleTopology (F ⋙ forget GrpCat))
  {F' : X'.Etaleᵒᵖ ⥤ GrpCat.{u}} (hF' : Presieve.IsSheaf X'.smallEtaleTopology (F' ⋙ forget GrpCat))
  {Φ : SectionMap h (F ⋙ forget GrpCat) (F' ⋙ forget GrpCat)} (HΦ : Φ.IsInverseImage) (hΦ : Φ.IsGroupMap)

include hX hF' HΦ hΦ in
/-- **XIII 1.3.1**: if `F` is cohomologically proper in dimension `≤ 1`, then, after a change of base, every torsor under the inverse image `F'` of `F` comes, locally on the base, from a
torsor under `F`. -/
theorem exists_isR1Inverse_local (hcp : IsCohomologicallyProperLEOneGroup (𝟙 S) f hF) (V : S'.Etale) (P' : R1Torsor f' F' V) (v : V.left) :
    ∃ (V₁ : S'.Etale) (a : V₁ ⟶ V) (U : S.Etale) (k : V₁.left ⟶ U.left) (hk : k ≫ U.hom = V₁.hom ≫ g) (P : R1Torsor f F U) (Q' : R1Torsor f' F' V₁),
      v ∈ Set.range a.left ∧ IsRestriction a P' Q' ∧ IsR1Inverse hX.w k hk Φ P Q' := by
  have hF₁ := Scheme.isSheaf_etalePullbackGroup h hF
  have HΦ₁ := SectionMap.isInverseImage_unitGroup (m := h) hF
  have hΦ₁ := SectionMap.isGroupMap_unitGroup (m := h) hF
  have hA := isDirectImageR1_directImageR1 f hF
  have hA' := isDirectImageR1_directImageR1 f' hF'
  obtain ⟨Ψ, hΨ, -⟩ := IsDirectImageR1.existsUnique_baseChange hX.w hF hF' HΦ hΦ hA hA'
  obtain ⟨ι, hι, hιΦ⟩ := SectionMap.exists_groupIso hF hF' hF₁ HΦ hΦ HΦ₁ hΦ₁
  have hA'₁ := hA'.transport (asIso ι) hF'
  have HΨ : Ψ.IsInverseImage := by
    refine IsDirectImageR1.isInverseImage_baseChange hX hF (fun U V k hk P P₁ hP ↦ ?_) hA hA'₁ hcp
    refine hΨ k hk P (transportR1 (asIso ι) P₁) ?_
    obtain ⟨Θ, hΘ⟩ := hP
    refine ⟨Θ, fun W V' j hj γ x ↦ (hΘ j hj γ x).trans ?_⟩
    refine congrArg (fun r ↦ P₁.smul _ r (Θ.app j hj x)) ?_
    exact (hιΦ ((Scheme.Etale.map (overProj f U)).obj W) ((Scheme.Etale.map (overProj f' V)).obj V') _ _ _).symm
  obtain ⟨V₁, a, W, k, hk, x, ⟨v₁, hv₁⟩, hx⟩ := HΨ.exists_local V _ v
  obtain ⟨W₂, b, P, ⟨w₂, hw₂⟩, hP⟩ := hA.exists_local W x (k v₁)
  obtain ⟨V₂, a₂, k₂, v₂, hk₂, hkk, hv₂, -⟩ := exists_lift_over k hk b v₁ w₂ hw₂
  obtain ⟨Q, hQ⟩ := exists_isRestriction hF' (a₂ ≫ a) P'
  obtain ⟨R, hR⟩ := exists_isR1Inverse hF hF' HΦ hΦ (w := hX.w) (k := k₂) (hk := hk₂) P
  have hk' : (a₂.left ≫ k) ≫ W.hom = V₂.hom ≫ g := by
    have h₁ : a₂.left ≫ V₁.hom = V₂.hom := MorphismProperty.Over.w a₂
    rw [Category.assoc, hk, reassoc_of% h₁]
  have hQR := (hA'.map_eq (a₂ ≫ a) P' Q hQ).symm.trans ((Functor.map_comp_apply (directImageR1 f' hF').obj a.op a₂.op _).trans ((congrArg _ hx).trans
    ((Ψ.map_app k hk a₂ (a₂.left ≫ k) hk' rfl x).trans ((Ψ.app_map k₂ hk₂ b (a₂.left ≫ k) hk' hkk x).symm.trans ((congrArg _ hP).trans (hΨ k₂ hk₂ P R hR))))))
  obtain ⟨V₀, e, _, ⟨z, hz⟩, ⟨φ⟩⟩ := hA'.eq_local V₂ Q R hQR v₂
  obtain ⟨Q₃, hQ₃⟩ := exists_isRestriction hF' (etaleOverHom V₂ e) Q
  obtain ⟨R₃, hR₃⟩ := exists_isRestriction hF' (etaleOverHom V₂ e) R
  obtain ⟨i⟩ := hQ₃.nonempty_iso_of_etaleRestrictTorsor hR₃ φ
  have hk₃ : (e ≫ k₂) ≫ W₂.hom = (etaleOver V₂ e).hom ≫ g := by
    change (e ≫ k₂) ≫ W₂.hom = (e ≫ V₂.hom) ≫ g
    rw [Category.assoc, hk₂, Category.assoc]
  refine ⟨etaleOver V₂ e, etaleOverHom V₂ e ≫ a₂ ≫ a, W₂, e ≫ k₂, hk₃, P, Q₃, ⟨z, ?_⟩, hQ.comp hQ₃, (hR.restrict hR₃ rfl).of_iso (Iso.refl _) i.symm⟩
  change (e ≫ a₂.left ≫ a.left) z = v
  rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, hz, hv₂, hv₁]

/-- The square of the schemes over `U` and `V` is cartesian. -/
lemma isPullback_overChange {U : S.Etale} {V : S'.Etale} (k : V.left ⟶ U.left) (hk : k ≫ U.hom = V.hom ≫ g) :
    IsPullback (overChange hX.w k hk) (overBase f' V) (overBase f U) k := by
  refine IsPullback.of_right (h₁₂ := overProj f U) (h₂₂ := U.hom) (v₁₃ := f) ?_ (overChange_base _ _ _) (isPullback_over f U)
  rw [overChange_proj, hk]
  exact (isPullback_over f' V).paste_horiz hX

end Local

/-- Cohomological properness relative to `S` gives cohomological properness relative to a scheme étale over `S`. -/
lemma isCohomologicallyProperLEZero_id_of_comp_id {X S S' : Scheme.{u}} (e : S' ⟶ S) [Etale e] (f : X ⟶ S') (A : Sheaf X.smallEtaleTopology (Type u))
    (h : IsCohomologicallyProperLEZero (e ≫ 𝟙 S) f A) : IsCohomologicallyProperLEZero (𝟙 S') f A := by
  refine IsCohomologicallyProperLEZero.of_comp_etale_base (σ := e) ?_
  rwa [Category.comp_id, ← Category.id_comp e] at h

section Constant

variable {X X' S S' : Scheme.{u}} {f : X ⟶ S} {f' : X' ⟶ S'} {g : S' ⟶ S} {h : X' ⟶ X} {C : Type u} [Group C] (H : Subgroup C)

variable (f) in
/-- `A` is the quotient of the torsor `P` by the subgroup `H`. -/
abbrev IsR1Quotient {U : S.Etale} (P : R1Torsor f (locConstGroup X C) U) (A : Sheaf (overEtale f U).smallEtaleTopology (Type u)) (π : P.obj ⟶ A.obj) : Prop :=
  Torsor.IsQuotient (F := restrictGroup (locConstGroup X H) (overProj f U)) (Functor.whiskerLeft (Scheme.Etale.map (overProj f U)).op (locConstSubgroupHom X H)) P A π

/-- The inverse image of the quotient of a torsor is the quotient of the inverse image. -/
lemma exists_isR1Quotient_etalePullback {w : h ≫ f = f' ≫ g} {U : S.Etale} {V : S'.Etale} {k : V.left ⟶ U.left} {hk : k ≫ U.hom = V.hom ≫ g}
    {P : R1Torsor f (locConstGroup X C) U} {P' : R1Torsor f' (locConstGroup X' C) V} (hP : IsR1Inverse w k hk (lcMap C h) P P')
    {A : Sheaf (overEtale f U).smallEtaleTopology (Type u)} {π : P.obj ⟶ A.obj} (hA : IsR1Quotient f H P A π) :
    ∃ π', IsR1Quotient f' H P' ((etalePullback (overChange w k hk)).obj A) π' := by
  obtain ⟨Θ, hΘ⟩ := hP
  have HC := isInverseImage_r1ChangeMap (w := w) (k := k) (hk := hk) (isInverseImage_lcMap C h)
  have hC := isGroupMap_r1ChangeMap (w := w) (k := k) (hk := hk) (isGroupMap_lcMap C h)
  have HH := isInverseImage_r1ChangeMap (w := w) (k := k) (hk := hk) (isInverseImage_lcMap H h)
  have hH := isGroupMap_r1ChangeMap (w := w) (k := k) (hk := hk) (isGroupMap_lcMap H h)
  have HΘ : Scheme.IsInverseImageMap (overChange w k hk) P.toSheaf.obj P'.toSheaf.obj Θ.family := (SectionMap.isInverseImage_of_family ((HC.isInverseImageMap_hom hC).torsor Θ.family_naturality fun _ γ x ↦ hΘ _ _ γ x)).isInverseImageMap
  let π₁ : P.toSheaf ⟶ A := ObjectProperty.homMk (P := Presheaf.IsSheaf _) π
  refine ⟨_, Torsor.IsQuotient.inverseImage (φ := Functor.whiskerLeft (Scheme.Etale.map (overProj f U)).op (locConstSubgroupHom X H))
    (φ' := Functor.whiskerLeft (Scheme.Etale.map (overProj f' V)).op (locConstSubgroupHom X' H)) (α := fun W ↦ hC.hom W) (β := fun W ↦ hH.hom W)
    (HH.isInverseImageMap_hom hH) (fun W ↦ locConstSubgroupHom_injective X' H _) (isSheaf_restrictGroup (isSheaf_locConstGroup X' H) (overProj f' V)) (fun W x ↦ rfl) HΘ
    (fun W γ x ↦ hΘ _ _ γ x) (π := π₁) hA⟩

/-- The quotient of a torsor under a constant group is locally constant with finite values. -/
lemma IsR1Quotient.isLocallyConstantFiniteSheaf [Finite C] {H : Subgroup C} {U : S.Etale} {P : R1Torsor f (locConstGroup X C) U}
    {A : Sheaf (overEtale f U).smallEtaleTopology (Type u)} {π : P.obj ⟶ A.obj} (hA : IsR1Quotient f H P A π) : IsLocallyConstantFiniteSheaf A :=
  isLocallyConstantFiniteSheaf_of_isQuotient (X := overEtale f U) H (P := P) hA

/-- The quotient of a torsor under a constant group is cohomologically proper, if `C` and `H` are so. -/
lemma IsR1Quotient.isCohomologicallyProperLEZero {H : Subgroup C} (hC : IsCohomologicallyProperLEOneGroup (𝟙 S) f (isSheaf_locConstGroup X C))
    (hH : IsCohomologicallyProperLEOneGroup (𝟙 S) f (isSheaf_locConstGroup X H)) {U : S.Etale} {P : R1Torsor f (locConstGroup X C) U}
    {A : Sheaf (overEtale f U).smallEtaleTopology (Type u)} {π : P.obj ⟶ A.obj} (hA : IsR1Quotient f H P A π) :
    IsCohomologicallyProperLEZero (𝟙 U.left) (overBase f U) A := by
  have hU : Etale U.hom := U.prop
  have h₁ := hH.restrict (isPullback_over f U)
  have h₂ := (hC.restrict (isPullback_over f U)).1
  have h₃ : IsCohomologicallyProperLEZero (U.hom ≫ 𝟙 S) (overBase f U) A :=
    isCohomologicallyProperLEZero_of_isQuotient (φ := Functor.whiskerLeft (Scheme.Etale.map (overProj f U)).op (locConstSubgroupHom X H))
      (fun W ↦ locConstSubgroupHom_injective X H _) h₁ h₂ hA
  exact isCohomologicallyProperLEZero_id_of_comp_id U.hom (overBase f U) A h₃

/-- The direct image of a quotient of a torsor is locally constant, for a smooth quasi-compact morphism over a locally noetherian base. -/
lemma IsR1Quotient.isLocallyConstantFiniteSheaf_pushforward [Finite C] [IsLocallyNoetherian S] [Smooth f] [QuasiCompact f] {H : Subgroup C}
    (hC : IsCohomologicallyProperLEOneGroup (𝟙 S) f (isSheaf_locConstGroup X C)) (hH : IsCohomologicallyProperLEOneGroup (𝟙 S) f (isSheaf_locConstGroup X H))
    {U : S.Etale} {P : R1Torsor f (locConstGroup X C) U} {A : Sheaf (overEtale f U).smallEtaleTopology (Type u)} {π : P.obj ⟶ A.obj} (hA : IsR1Quotient f H P A π) :
    IsLocallyConstantFiniteSheaf ((etalePushforward (overBase f U)).obj A) := by
  have hU : Etale U.hom := U.prop
  let eU : U.left ⟶ S := U.hom
  have heU : Etale eU := hU
  have hUn : IsLocallyNoetherian U.left := LocallyOfFiniteType.isLocallyNoetherian eU
  have hs : Smooth (overBase f U) := MorphismProperty.of_isPullback (isPullback_over f U) ‹Smooth f›
  have hq : QuasiCompact (overBase f U) := MorphismProperty.of_isPullback (isPullback_over f U) ‹QuasiCompact f›
  have hcp := hA.isCohomologicallyProperLEZero hC hH
  have hF := hA.isLocallyConstantFiniteSheaf
  have hg : (overBase f U).IsLocallyZeroAcyclic := (isLocallyOneAspherical_of_smooth_base (overBase f U)).isLocallyZeroAcyclic
  refine isLocallyConstantFiniteSheaf_of_finite_fibres (isConstantAlongSpecializations_pushforward_of_isLocallyZeroAcyclic hF.isLocallyConstantSheaf hcp hg)
    fun Ω _ _ ξ ↦ ?_
  have hsq : IsPullback (pullback.fst (overBase f U) ξ) (pullback.snd (overBase f U) ξ) (overBase f U) ξ := .of_hasPullback _ ξ
  have hiso : IsIso ((etaleBaseChangeMap hsq.w).app A) := hcp.isIso_etaleBaseChangeMap hsq
  let B := (etalePullback (pullback.fst (overBase f U) ξ)).obj A
  have hln : IsLocallyNoetherian (pullback (overBase f U) ξ) := LocallyOfFiniteType.isLocallyNoetherian (pullback.snd (overBase f U) ξ)
  have hcs : CompactSpace ↥(pullback (overBase f U) ξ) := QuasiCompact.compactSpace_of_compactSpace (pullback.snd (overBase f U) ξ)
  have hN : IsNoetherian (pullback (overBase f U) ξ) := { }
  have hns : TopologicalSpace.NoetherianSpace ↥(pullback (overBase f U) ξ) := inferInstance
  have h₁ : Finite (B.obj.obj (op (Scheme.Etale.top (pullback (overBase f U) ξ)))) := finite_sections_of_noetherianSpace (hF.etalePullback _)
  have h₂ : Finite (B.obj.obj (op ((Scheme.Etale.pullback (pullback.snd (overBase f U) ξ)).obj (Scheme.Etale.top (Spec (.of Ω)))))) :=
    Finite.of_injective _ ((B.obj.mapIso (Scheme.Etale.pullbackTopIso (pullback.snd (overBase f U) ξ)).symm.op).toEquiv.injective)
  exact @Finite.of_injective _ _ h₂ _ (Scheme.RestrictsBijectively.bijective_hom_app (asIso ((etaleBaseChangeMap hsq.w).app A)) (op (Scheme.Etale.top _))).1

end Constant

section Main

variable {X S : Scheme.{u}} (f : X ⟶ S) (C : Type u) [Group C] (H : Subgroup C)

/-- The morphism `f` comes, locally on `S` for the étale topology, from a smooth quasi-compact morphism over a locally noetherian base, for which the constant groups `C` and `H` are
cohomologically proper in dimension `≤ 1`. -/
def HasNoetherianModels : Prop :=
  ∀ s : S, ∃ (V T X₀ XV : Scheme.{u}) (j : V ⟶ S) (_ : Etale j) (q : XV ⟶ X) (fV : XV ⟶ V) (g : V ⟶ T) (c : XV ⟶ X₀) (f₀ : X₀ ⟶ T),
    s ∈ Set.range j ∧ IsPullback q fV f j ∧ IsPullback c fV f₀ g ∧ IsLocallyNoetherian T ∧ Smooth f₀ ∧ QuasiCompact f₀ ∧
      IsCohomologicallyProperLEOneGroup (𝟙 T) f₀ (isSheaf_locConstGroup X₀ C) ∧ IsCohomologicallyProperLEOneGroup (𝟙 T) f₀ (isSheaf_locConstGroup X₀ H)

variable {f C H}

/-- Let `f : X ⟶ S` come, locally on `S`, from a smooth morphism over a noetherian base. Let `P` be a torsor under the finite constant group `C` on `X ×_S U`, with `U` étale over `S`, and
`A = P/H`. Then the direct image of `A` on `U` is constructible locally for the étale topology. -/
theorem isEtaleLocallyConstructible_pushforward_of_isQuotient [Finite C] (hC : IsCohomologicallyProperLEOneGroup (𝟙 S) f (isSheaf_locConstGroup X C))
    (hH : IsCohomologicallyProperLEOneGroup (𝟙 S) f (isSheaf_locConstGroup X H)) (hmodel : HasNoetherianModels f C H) {U : S.Etale}
    {P : R1Torsor f (locConstGroup X C) U} {A : Sheaf (overEtale f U).smallEtaleTopology (Type u)} {π : P.obj ⟶ A.obj} (hA : IsR1Quotient f H P A π) :
    IsEtaleLocallyConstructible ((etalePushforward (overBase f U)).obj A) := by
  intro u
  have hU : Etale U.hom := U.prop
  obtain ⟨V, T, X₀, XV, j, _, q, fV, g, c, f₀, ⟨y, hy⟩, hq, hc, _, _, _, hC₀, hH₀⟩ := hmodel (U.hom u)
  -- the part over `V`
  obtain ⟨z, hz, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := U.hom) (g := j) u y hy.symm
  let UV : V.Etale := (Scheme.Etale.pullback j).obj U
  let k₀ : UV.left ⟶ U.left := pullback.fst U.hom j
  have hk₀ : k₀ ≫ U.hom = UV.hom ≫ j := pullback.condition
  obtain ⟨PV, hPV⟩ := exists_isR1Inverse (isSheaf_locConstGroup X C) (isSheaf_locConstGroup XV C) (isInverseImage_lcMap C q) (isGroupMap_lcMap C q) (w := hq.w) (k := k₀)
    (hk := hk₀) P
  -- it comes from `T`, locally
  obtain ⟨V₁, a, W, k, hk, P₁, Q, ⟨v, hv⟩, hQ, hP₁⟩ := exists_isR1Inverse_local hc (isSheaf_locConstGroup X₀ C) (isSheaf_locConstGroup XV C) (isInverseImage_lcMap C c)
    (isGroupMap_lcMap C c) hC₀ UV PV z
  have hk₁ : (a.left ≫ k₀) ≫ U.hom = V₁.hom ≫ j := by
    have h₁ : a.left ≫ UV.hom = V₁.hom := MorphismProperty.Over.w a
    rw [Category.assoc, hk₀, reassoc_of% h₁]
  have hP : IsR1Inverse hq.w (a.left ≫ k₀) hk₁ (lcMap C q) P Q := hPV.restrict hQ rfl
  obtain ⟨A₁, π₁, hA₁⟩ : ∃ (A₁ : Sheaf (overEtale f₀ W).smallEtaleTopology (Type u)) (π₁ : P₁.obj ⟶ A₁.obj), IsR1Quotient f₀ H P₁ A₁ π₁ :=
    Torsor.exists_isQuotient P₁ (fun W ↦ locConstSubgroupHom_injective X₀ H _) (isSheaf_restrictGroup (isSheaf_locConstGroup X₀ H) (overProj f₀ W))
  obtain ⟨ρ, hρ⟩ := exists_isR1Quotient_etalePullback H hP hA
  obtain ⟨ρ₁, hρ₁⟩ := exists_isR1Quotient_etalePullback H hP₁ hA₁
  obtain ⟨i⟩ := nonempty_iso_of_isQuotient hρ hρ₁
  -- the direct images
  have hsq := isPullback_overChange hq (a.left ≫ k₀) hk₁
  have hsq₁ := isPullback_overChange hc k hk
  have hiso : IsIso ((etaleBaseChangeMap hsq.w).app A) := (hA.isCohomologicallyProperLEZero hC hH).isIso_etaleBaseChangeMap hsq
  have hiso₁ : IsIso ((etaleBaseChangeMap hsq₁.w).app A₁) := (hA₁.isCohomologicallyProperLEZero hC₀ hH₀).isIso_etaleBaseChangeMap hsq₁
  have ha : Etale a.left := Scheme.etale_etaleHom_left a
  have hk₀e : Etale k₀ := MorphismProperty.pullback_fst _ _ inferInstance
  refine ⟨V₁.left, a.left ≫ k₀, inferInstance, ⟨v, by rw [Scheme.Hom.comp_apply, hv]; exact hz⟩, ?_⟩
  have h₁ := (hA₁.isLocallyConstantFiniteSheaf_pushforward hC₀ hH₀).etalePullback k
  exact (h₁.of_iso (asIso ((etaleBaseChangeMap hsq₁.w).app A₁) ≪≫ (etalePushforward (overBase fV V₁)).mapIso i.symm ≪≫
    (asIso ((etaleBaseChangeMap hsq.w).app A)).symm)).isConstructibleSheaf

end Main

end SGA.SGA1.ExposeXIII
