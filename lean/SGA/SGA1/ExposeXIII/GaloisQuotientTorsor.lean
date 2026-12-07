/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Etale.LocallyConstantFunctions
import SGA.Foundations.Etale.TorsorQuotient
import SGA.SGA1.ExposeIX.DescentFiniteGeneration
import SGA.SGA1.ExposeXIII.HomotopySequenceGeneral

/-!
# SGA 1, Exposé XIII, 4.2: quotients of Galois coverings

* `isTorsorAction_aut`: a Galois covering `Q` of a connected scheme is a torsor under the constant group `Aut(Q)`.
* `isQuotient_galoisQuotientMap`: if `E` is a quotient of `Q`, and `H` is the group of the automorphisms of `Q` over `E`, then the sheaf
  represented by `E` is the quotient of the torsor `Q` by the constant group `H`.
* `IsLGaloisQuotient.exists_isGalois`: the Galois covering in the definition of `IsLGaloisQuotient`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite PreGaloisCategory
open AlgebraicGeometry.Scheme (ConstantGroup etaleYoneda locConstGroup locConstConstantGroup)
open AlgebraicGeometry.Scheme.ConstantGroup (IsTorsorAction)

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA1.ExposeXIII

section Agree

variable {X : Scheme.{u}}

/-- Two maps of étale schemes which agree at a point agree near this point. -/
lemma exists_comp_eq_of_agree {U E : X.Etale} (x y : U ⟶ E) {W : Scheme.{u}} (w : W ⟶ U.left) (h : w ≫ x.left = w ≫ y.left) (t : W) :
    ∃ (V : X.Etale) (a : V ⟶ U), w t ∈ Set.range a.left ∧ a ≫ x = a ≫ y := by
  have hE : Etale E.hom := E.prop
  have hU : Etale U.hom := U.prop
  have hxy : x.left ≫ E.hom = y.left ≫ E.hom := (MorphismProperty.Over.w x).trans (MorphismProperty.Over.w y).symm
  let v : U.left ⟶ pullback E.hom E.hom := pullback.lift x.left y.left hxy
  let d := pullback.diagonal E.hom
  let q : pullback d v ⟶ U.left := pullback.snd d v
  have hq : IsOpenImmersion q := MorphismProperty.pullback_snd _ _ inferInstance
  let V : X.Etale := Scheme.Etale.mk (q ≫ U.hom)
  let a : V ⟶ U := MorphismProperty.Over.homMk q rfl
  have hc : pullback.fst d v ≫ d = q ≫ v := pullback.condition
  refine ⟨V, a, ?_, MorphismProperty.Over.Hom.ext ?_⟩
  · let l : W ⟶ pullback d v := pullback.lift (w ≫ x.left) w (by
      apply pullback.hom_ext
      · rw [Category.assoc, Category.assoc, pullback.diagonal_fst, Category.comp_id, Category.assoc, pullback.lift_fst]
      · rw [Category.assoc, Category.assoc, pullback.diagonal_snd, Category.comp_id, Category.assoc, pullback.lift_snd, h])
    refine ⟨l t, ?_⟩
    have h₁ : l ≫ q = w := pullback.lift_snd _ _ _
    exact (Scheme.Hom.comp_apply l q t).symm.trans congr($h₁ t)
  · have h₁ : q ≫ x.left = pullback.fst d v := by
      have h₂ := congrArg (· ≫ pullback.fst E.hom E.hom) hc
      simp only [Category.assoc, d, v, pullback.diagonal_fst, pullback.lift_fst, Category.comp_id] at h₂
      exact h₂.symm
    have h₂ : q ≫ y.left = pullback.fst d v := by
      have h₃ := congrArg (· ≫ pullback.snd E.hom E.hom) hc
      simp only [Category.assoc, d, v, pullback.diagonal_snd, pullback.lift_snd, Category.comp_id] at h₃
      exact h₃.symm
    exact h₁.trans h₂.symm

end Agree

section Galois

variable {X : Scheme.{u}} [ConnectedSpace X] (Q : FEt X)

/-- An automorphism of a covering, as a map of the étale site. -/
noncomputable def fEtAut (c : Aut Q) : fEtObj Q ⟶ fEtObj Q := MorphismProperty.Over.homMk c.hom.left (MorphismProperty.Over.w c.hom)

omit [ConnectedSpace X] in
/-- A map of coverings, as a map of the étale site. -/
noncomputable def fEtHom {Q E : FEt X} (q : Q ⟶ E) : fEtObj Q ⟶ fEtObj E := MorphismProperty.Over.homMk q.left (MorphismProperty.Over.w q)

variable {Q} in
/-- An automorphism of a connected covering which fixes a section over a nonempty étale scheme, after a map to another covering. -/
lemma hom_comp_eq_of_agree [IsConnected Q] {E : FEt X} {a b : Q ⟶ E} {U : X.Etale} (u : U.left) (x : U ⟶ fEtObj Q)
    (h : x ≫ fEtHom a = x ≫ fEtHom b) : a = b := by
  have hconn : ConnectedSpace Q.left := ExposeV.FEt.connectedSpace_of_isConnected Q
  have hE₁ : IsFinite E.hom := E.prop.1
  have hE₂ : Etale E.hom := E.prop.2
  have hne : Nonempty U.left := ⟨u⟩
  refine MorphismProperty.Over.Hom.ext (ExposeX.eq_of_comp_eq_of_connectedSpace E.hom ?_ x.left ?_)
  · exact (MorphismProperty.Over.w a).trans (MorphismProperty.Over.w b).symm
  · exact congrArg (fun r : U ⟶ fEtObj E ↦ r.left) h

/-- A Galois covering `Q` of a connected scheme is a torsor under the constant group `Aut(Q)`. -/
theorem isTorsorAction_aut [IsGalois Q] : IsTorsorAction (fEtObj Q) (fEtAut Q) where
  one := rfl
  mul c d := rfl
  exists_local {U} x y u := by
    let w : Spec (.of (AlgebraicClosure (U.left.residueField u))) ⟶ U.left := ExposeV.geometricPointAt U.left u
    have hx : x.left ≫ Q.hom = U.hom := MorphismProperty.Over.w x
    have hy : y.left ≫ Q.hom = U.hom := MorphismProperty.Over.w y
    obtain ⟨c, hc⟩ := ExposeIX.DescentFiniteGeneration.exists_aut_comp_eq Q (w ≫ x.left) (w ≫ y.left) (by
      change (w ≫ x.left) ≫ Q.hom = (w ≫ y.left) ≫ Q.hom
      rw [Category.assoc, Category.assoc, hx, hy])
    obtain ⟨V, a, ⟨v, hv⟩, ha⟩ := exists_comp_eq_of_agree y (x ≫ fEtAut Q c) w (hc.symm.trans (Category.assoc _ _ _))
      (IsLocalRing.closedPoint _)
    exact ⟨V, a, c, ⟨v, hv.trans ((Scheme.Hom.comp_apply _ _ _).trans (Scheme.fromSpecResidueField_apply u _))⟩, ha⟩
  eq_one {U} u x c h := by
    have h₁ : c.hom = 𝟙 Q := hom_comp_eq_of_agree u x (h.trans (Category.comp_id x).symm)
    exact Iso.ext h₁
  surjective := by
    have hconn : ConnectedSpace Q.left := ExposeV.FEt.connectedSpace_of_isConnected Q
    exact ⟨Set.range_eq_univ.1 (ExposeV.FEt.range_eq_univ Q)⟩

variable {Q} {E : FEt X} (q : Q ⟶ E)

/-- The automorphisms of a covering `Q` over a covering `E`. -/
def autOver : Subgroup (Aut Q) where
  carrier := {c | c.hom ≫ q = q}
  mul_mem' {c d} hc hd := by
    change (d.hom ≫ c.hom) ≫ q = q
    rw [Category.assoc, hc, hd]
  one_mem' := Category.id_comp q
  inv_mem' {c} hc := by
    change c.inv ≫ q = q
    rw [Iso.inv_comp_eq]
    exact hc.symm

end Galois

section Quotient

/-- The map of constant groups defined by a subgroup. -/
noncomputable def locConstSubgroupHom (X : Scheme.{u}) {C : Type u} [Group C] (H : Subgroup C) : locConstGroup X H ⟶ locConstGroup X C where
  app U := GrpCat.ofHom
    { toFun f := LocallyConstant.map H.subtype f
      map_one' := rfl
      map_mul' _ _ := rfl }
  naturality _ _ _ := rfl

lemma locConstSubgroupHom_injective (X : Scheme.{u}) {C : Type u} [Group C] (H : Subgroup C) (U : X.Etaleᵒᵖ) :
    Function.Injective ((locConstSubgroupHom X H).app U) := fun f g h ↦ by
  refine LocallyConstant.ext fun z ↦ Subtype.ext ?_
  exact congrArg (fun r : LocallyConstant U.unop.left C ↦ r z) h

lemma exists_locConstSubgroupHom_eq {X : Scheme.{u}} {C : Type u} [Group C] (H : Subgroup C) {U : X.Etale}
    (g : LocallyConstant U.left C) (hg : ∀ z, g z ∈ H) :
    ∃ f : (locConstGroup X H).obj (op U), (locConstSubgroupHom X H).app (op U) f = g := by
  refine ⟨(⟨fun z ↦ ⟨g z, hg z⟩, ?_⟩ : LocallyConstant U.left H), LocallyConstant.ext fun z ↦ rfl⟩
  rw [IsLocallyConstant.iff_exists_open]
  intro z
  obtain ⟨O, hO, hz, h⟩ := (IsLocallyConstant.iff_exists_open _).1 g.isLocallyConstant z
  exact ⟨O, hO, hz, fun y hy ↦ Subtype.ext (h y hy)⟩

variable {X : Scheme.{u}} [ConnectedSpace X] {Q : FEt X} [IsGalois Q] {E : FEt X} (q : Q ⟶ E)

variable (Q) in
/-- A Galois covering, as a torsor under the constant group `Aut(Q)`. -/
noncomputable abbrev galoisTorsor : Torsor X.smallEtaleTopology (locConstGroup X (Aut Q)) :=
  ConstantGroup.torsor (locConstConstantGroup X (Aut Q)) (isTorsorAction_aut Q) (Scheme.isSheaf_locConstGroup X (Aut Q))

/-- The map from the torsor `Q` to the sheaf represented by `E`. -/
noncomputable def galoisQuotientMap : (galoisTorsor Q).obj ⟶ ((etaleYoneda X).obj (fEtObj E)).obj := yoneda.map (fEtHom q)

lemma galoisQuotientMap_app {U : X.Etale} (x : U ⟶ fEtObj Q) : (galoisQuotientMap q).app (op U) x = x ≫ fEtHom q := rfl

/-- The sheaf represented by a quotient `E` of a Galois covering `Q` is the quotient of the torsor `Q` by the constant group of the
automorphisms of `Q` over `E`. -/
theorem isQuotient_galoisQuotientMap (hE : IsConnected E) : Torsor.IsQuotient (locConstSubgroupHom X (autOver q)) (galoisTorsor Q)
    ((etaleYoneda X).obj (fEtObj E)) (galoisQuotientMap q) where
  app_eq_iff {U} x y := by
    let x' : U.unop ⟶ fEtObj Q := x
    let y' : U.unop ⟶ fEtObj Q := y
    constructor
    · intro h
      have h' : x' ≫ fEtHom q = y' ≫ fEtHom q := h
      obtain ⟨g, hg⟩ := ((galoisTorsor Q).existsUnique_smul' x y).exists
      have hrel := ConstantGroup.torsor_rel (γ := locConstConstantGroup X (Aut Q)) (isTorsorAction_aut Q)
        (Scheme.isSheaf_locConstGroup X (Aut Q)) g x'
      rw [show (show U.unop ⟶ fEtObj Q from g • (show (galoisTorsor Q).obj.obj (op U.unop) from x')) = y' from hg] at hrel
      obtain ⟨f, hf⟩ := exists_locConstSubgroupHom_eq (autOver q) (U := U.unop) g fun z ↦ by
        obtain ⟨V, a, c, ⟨v, hv⟩, hc, hxy⟩ := hrel z
        have h₁ : (show LocallyConstant U.unop.left (Aut Q) from g) z = c := by
          have h₂ := congrArg (fun r : LocallyConstant V.left (Aut Q) ↦ r v) hc
          rw [← hv]
          exact h₂
        rw [h₁]
        refine hom_comp_eq_of_agree v (a ≫ x') ?_
        have h₃ : fEtHom (c.hom ≫ q) = fEtAut Q c ≫ fEtHom q := rfl
        rw [h₃, ← Category.assoc, Category.assoc a x', ← hxy, Category.assoc, ← h', Category.assoc]
      exact ⟨f, by rw [hf]; exact hg⟩
    · rintro ⟨f, rfl⟩
      let g : (locConstGroup X (Aut Q)).obj (op U.unop) := (locConstSubgroupHom X (autOver q)).app (op U.unop) f
      let y' : U.unop ⟶ fEtObj Q := g • (show (galoisTorsor Q).obj.obj (op U.unop) from x')
      have hrel := ConstantGroup.torsor_rel (γ := locConstConstantGroup X (Aut Q)) (isTorsorAction_aut Q)
        (Scheme.isSheaf_locConstGroup X (Aut Q)) g x'
      change x' ≫ fEtHom q = y' ≫ fEtHom q
      refine ConstantGroup.etale_hom_ext_of_local fun z ↦ ?_
      obtain ⟨V, a, c, ⟨v, hv⟩, hc, hxy⟩ := hrel z
      refine ⟨V, a, ⟨v, hv⟩, ?_⟩
      have h₁ : c = ((show LocallyConstant U.unop.left (autOver q) from f) z : Aut Q) := by
        have h₂ := congrArg (fun r : LocallyConstant V.left (Aut Q) ↦ r v) hc
        rw [← hv]
        exact h₂.symm
      have h₂ : c.hom ≫ q = q := by
        rw [h₁]
        exact ((show LocallyConstant U.unop.left (autOver q) from f) z).2
      have h₃ : fEtAut Q c ≫ fEtHom q = fEtHom q := congrArg fEtHom h₂
      have hxy' : a ≫ y' = a ≫ x' ≫ fEtAut Q c := hxy
      rw [← Category.assoc a y', hxy', Category.assoc, Category.assoc, h₃]
  exists_local {U} s := by
    have hQ : IsConnected Q := inferInstance
    have hQc : ConnectedSpace Q.left := ExposeV.FEt.connectedSpace_of_isConnected Q
    have hEc : ConnectedSpace E.left := ExposeV.FEt.connectedSpace_of_isConnected E
    have hs : Surjective (fEtHom q).left := by
      have hne : Nonempty (overCovering q).left := (inferInstance : Nonempty Q.left)
      exact ⟨Set.range_eq_univ.1 (ExposeV.FEt.range_eq_univ (overCovering q))⟩
    let s' : U ⟶ fEtObj E := s
    let R : Sieve U :=
      { arrows V a := ∃ x : V ⟶ fEtObj Q, x ≫ fEtHom q = a ≫ s'
        downward_closed := fun {_ _ _} ⟨x, hx⟩ b ↦ ⟨b ≫ x, by rw [Category.assoc, hx, Category.assoc]⟩ }
    refine ⟨R, (Scheme.mem_smallEtaleTopology_iff _ _).2 fun u ↦ ?_, fun V a ⟨x, hx⟩ ↦ ⟨x, hx⟩⟩
    obtain ⟨z, hz⟩ := (fEtHom q).left.surjective (s'.left u)
    obtain ⟨Z, p₁, p₂, t, hp, ht, -⟩ := Scheme.Etale.exists_fibreProd_of_left_eq s' (fEtHom q) u z hz.symm
    exact ⟨Z, p₁, t, ⟨p₂, hp.symm⟩, ht⟩

end Quotient

section Exists

variable {X : Scheme.{u}} [ConnectedSpace X] {L : Set ℕ}

/-- The Galois covering `Q` in the definition of `IsLGaloisQuotient`, and the map from `Q` to the quotient `E`. -/
theorem IsLGaloisQuotient.exists_isGalois {E : FEt X} (h : IsLGaloisQuotient L E) :
    IsConnected E ∧ ∃ (Q : FEt X) (_ : IsGalois Q) (_ : Q ⟶ E), IsLGroup L (Aut Q) := by
  obtain ⟨hE, Ω, _, _, x, e, N, hN, hNo, hNL, hNe⟩ := h
  refine ⟨ExposeV.FEt.isConnected_of_connectedSpace E, ?_⟩
  let F := ExposeV.FEt.fiber Ω x
  obtain ⟨Q, q₀, hQ, hq₀⟩ := exists_isConnected_stabilizer_eq F ⟨N, hNo⟩
  have hq₀' : MulAction.stabilizer (Aut F) q₀ = N := hq₀
  have hstab (y : F.obj Q) : MulAction.stabilizer (Aut F) y = N := by
    obtain ⟨σ, rfl⟩ := MulAction.exists_smul_eq (Aut F) q₀ y
    rw [MulAction.stabilizer_smul_eq_stabilizer_map_conj, hq₀']
    exact Subgroup.normal_iff_map_conj_eq.1 hN σ
  have hgal : IsGalois Q := by
    rw [isGalois_iff_pretransitive F Q]
    refine ⟨fun y z ↦ ?_⟩
    obtain ⟨f, hf⟩ := exists_hom_of_stabilizer_le F y z (by rw [hstab, hstab])
    have : Nonempty (F.obj Q) := ⟨q₀⟩
    have hsurj := surjective_of_nonempty_fiber_of_isConnected F f
    have : IsIso (F.map f) := (ConcreteCategory.isIso_iff_bijective _).mpr ⟨Finite.injective_iff_surjective.mpr hsurj, hsurj⟩
    have : IsIso f := isIso_of_reflects_iso f F
    exact ⟨asIso f, hf⟩
  obtain ⟨q, -⟩ := exists_hom_of_stabilizer_le F q₀ e (hq₀'.trans_le hNe)
  refine ⟨Q, hgal, q, ?_⟩
  have hcard : Nat.card (Aut Q) = N.index := by
    rw [Nat.card_congr (evaluationEquivOfIsGalois F Q q₀), ← MulAction.index_stabilizer_of_transitive (Aut F) q₀, hq₀']
  refine ⟨inferInstance, fun p hp hd ↦ hNL.2 p hp ?_⟩
  rwa [← hcard]

end Exists

end SGA.SGA1.ExposeXIII
