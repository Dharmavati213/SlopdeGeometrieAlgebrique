/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.BigStackFramingCocycle

/-!
# SGA 1, Exposé XIII, 1.4: framed charts which agree

An object `t` with local maps to a framed object gives a cocycle (`exists_framingCocycle`). If the torsor of this cocycle has a section over `O`, the framings can be
changed such that the maps agree over `O`.

* `FramedCharts`: maps from parts of `t` to framed objects, which agree on the overlaps.
* `exists_framedCharts`: the statement above.
* `exists_hom_of_framedCharts`: with proper base change, `t` then comes locally from an object over the inverse image of an étale `Y`-scheme.
-/

universe w u

open CategoryTheory Limits AlgebraicGeometry Opposite
open AlgebraicGeometry.Scheme (SectionMap)

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace SGA.SGA1.ExposeXIII.BigStack

variable {X Y : Scheme.{u}} {𝓕 : Type w} [Category.{u} 𝓕] {p : 𝓕 ⥤ Over X} {hp : p.IsFiberedInGroupoids} {l : 𝓕} {x : EtObj p}

section Change

/-- Two framings which are changed by automorphisms are equal, if the difference of the framings is the difference of the automorphisms. -/
lemma framingAct_inv_eq {z : EtObj p} {ω ω' : Framing hp l z} {κ κ' : VertEnd hp (framingObj hp l z.U)} (h : framingDiff ω ω' * κ' = κ) :
    framingAct κ⁻¹ ω = framingAct κ'⁻¹ ω' := by
  have h₁ : κ⁻¹ * framingDiff ω ω' = κ'⁻¹ := by rw [← h, mul_inv_rev, inv_mul_cancel_right]
  refine Subtype.ext ?_
  change κ⁻¹.1 ≫ ω.1 = κ'⁻¹.1 ≫ ω'.1
  rw [← framingDiff_comp ω ω', ← Category.assoc, ← VertEnd.mul_val, h₁]

variable (σ₀ : Framing hp l x) {t : 𝓕} {B' : (p.obj t).left.Etaleᵒᵖ ⥤ GrpCat.{u}}
  (Ψ : SectionMap (p.obj t).hom (framingGroup hp l ⋙ forget GrpCat) (B' ⋙ forget GrpCat)) {N : (p.obj t).left.Etale}

/-- The image in the inverse image of the group of an automorphism of the inverse image of `l` over the base of `z`. -/
def autValue {z : EtObj p} (φ : res hp t N ⟶ z.obj) (κ : VertEnd hp (framingObj hp l z.U)) : B'.obj (op N) :=
  Ψ.gapp (G := framingGroup hp l) (W := z.U) (arrowMap hp φ) (arrowMap_hom hp φ) κ

lemma map_autValue {M : (p.obj t).left.Etale} (b : M ⟶ N) {z : EtObj p} (φ : res hp t N ⟶ z.obj) (κ : VertEnd hp (framingObj hp l z.U)) :
    B'.map b.op (autValue Ψ φ κ) = autValue Ψ (resMap hp t b ≫ φ) κ :=
  Ψ.map_app (arrowMap hp φ) (arrowMap_hom hp φ) b _ (arrowMap_hom hp (resMap hp t b ≫ φ)) (arrowMap_resMap hp b φ).symm _

lemma autValue_pull {z v : EtObj p} (i : v.obj ⟶ z.obj) (τ : res hp t N ⟶ v.obj) (κ : VertEnd hp (framingObj hp l z.U)) :
    autValue Ψ τ (VertEnd.pull (framingMap hp l (EtObj.mapU i)) κ) = autValue Ψ (z := z) (τ ≫ i) κ :=
  Ψ.app_map (arrowMap hp τ) (arrowMap_hom hp τ) (EtObj.mapU i) _ (arrowMap_hom hp (τ ≫ i)) (arrowMap_comp hp τ i).symm _

/-- A map from a part of `t` to `x`, and a section of the group near its image, give a smaller étale neighbourhood of `x`. -/
lemma exists_framing_change (φ' : res hp t N ⟶ x.obj) (V : X.Etale) (n : N.left ⟶ V.left) (hn : n ≫ V.hom = N.hom ≫ (p.obj t).hom)
    (y : (framingGroup hp l).obj (op V)) : ∃ (z : EtObj p) (a : z.obj ⟶ x.obj) (φ : res hp t N ⟶ z.obj) (κ : VertEnd hp (framingObj hp l z.U)),
      φ ≫ a = φ' ∧ autValue Ψ φ κ = Ψ.gapp (G := framingGroup hp l) n hn y := by
  let U := Scheme.Etale.fibreProd x.U V
  let q : U ⟶ x.U := Scheme.Etale.fibreFst _ _
  let q' : U ⟶ V := Scheme.Etale.fibreSnd _ _
  obtain ⟨z, e, a, ha⟩ := Decoration.exists_etObj_lift hp (etale_overOf U) x (overMap q ≫ x.n)
  let k := Scheme.Etale.overProdLift _ (arrowMap_hom hp φ') n hn
  have hk : k ≫ U.hom = N.hom ≫ (p.obj t).hom := Scheme.Etale.overProdLift_hom _ (arrowMap_hom hp φ') n hn
  have hk₁ : k ≫ q.left = arrowMap hp φ' := Scheme.Etale.overProdLift_fst _ (arrowMap_hom hp φ') n hn
  have hk₂ : k ≫ q'.left = n := Scheme.Etale.overProdLift_snd _ (arrowMap_hom hp φ') n hn
  let g : p.obj (res hp t N) ⟶ overOf U := Over.homMk (resLeft hp t N ≫ k) (by
    change (resLeft hp t N ≫ k) ≫ U.hom = _
    rw [Category.assoc, hk, resLeft_hom])
  have hg : (g ≫ e.inv) ≫ p.map a = p.map φ' := by
    rw [ha, Category.assoc, e.inv_hom_id_assoc]
    refine Over.OverMorphism.ext ?_
    change (resLeft hp t N ≫ k) ≫ q.left ≫ 𝟙 _ = _
    rw [Category.comp_id, Category.assoc, hk₁, resLeft_arrowMap]
  obtain ⟨φ, ⟨hφ, hφ'⟩, -⟩ := hp.unique_lift a φ' (g ≫ e.inv) hg
  let κ : VertEnd hp (framingObj hp l z.U) := VertEnd.pull (framingMap hp l (z.toU (U := U) e.hom ≫ q')) (show VertEnd hp (framingObj hp l V) from y)
  refine ⟨z, a, φ, κ, hφ', ?_⟩
  refine Ψ.app_map (W := V) (W' := z.U) (arrowMap hp φ) (arrowMap_hom hp φ) (z.toU (U := U) e.hom ≫ q') n hn ?_ y
  have h₁ : (p.map φ).left ≫ e.hom.left = resLeft hp t N ≫ k := by
    rw [hφ, ← Over.comp_left, Category.assoc, e.inv_hom_id, Category.comp_id]
    rfl
  change (inv (resLeft hp t N) ≫ (p.map φ).left) ≫ e.hom.left ≫ q'.left = n
  rw [Category.assoc, reassoc_of% h₁, hk₂, IsIso.inv_hom_id_assoc]

variable {Ψ}

/-- The comparison of two changed framings. -/
lemma germEq_of_change (Hg : IsFullUnder (𝟙 X) p) (HΨ : Ψ.IsInverseImage) (hΨ : SectionMap.IsGroupMap (G := framingGroup hp l) (G' := B') Ψ) {z z' : EtObj p}
    (a : z.obj ⟶ x.obj) (a' : z'.obj ⟶ x.obj) (κ : VertEnd hp (framingObj hp l z.U)) (κ' : VertEnd hp (framingObj hp l z'.U))
    (ψ : res hp t N ⟶ z.obj) (ψ' : res hp t N ⟶ z'.obj) (γ₀ : B'.obj (op N))
    (hγ₀ : ∀ (M : (p.obj t).left.Etale) (b : M ⟶ N) (v : EtObj p) (α β : v.obj ⟶ x.obj) (τ : res hp t M ⟶ v.obj), τ ≫ α = resMap hp t b ≫ ψ ≫ a →
      τ ≫ β = resMap hp t b ≫ ψ' ≫ a' → B'.map b.op γ₀ = framingValue σ₀ Ψ α β τ) (h : γ₀ * autValue Ψ ψ' κ' = autValue Ψ ψ κ) :
    (framing hp l).GermEq (res hp t N) (framingAct κ⁻¹ (σ₀.pull a)) ψ (framingAct κ'⁻¹ (σ₀.pull a')) ψ' := by
  intro y₀
  obtain ⟨M, b, m, hm, v, i, j, τ, hv, h₁, h₂⟩ := exists_res_of_etaleLocally hp (Hg z.etale z'.etale ψ ψ' (etaleOverBaseChange_id _))
    (fun s s' ρ κ ⟨v, α, β, τ, hv, h₁, h₂⟩ ↦ ⟨v, α, β, κ ≫ τ, hv, by rw [Category.assoc, h₁, Category.assoc], by rw [Category.assoc, h₂, Category.assoc]⟩)
    (resLeft hp t N y₀)
  let v' : EtObj p := ⟨v, hv⟩
  let i' : v'.obj ⟶ z.obj := i
  let j' : v'.obj ⟶ z'.obj := j
  let τ' : res hp t M ⟶ v'.obj := τ
  -- the equation in the group
  have e₁ : B'.map b.op γ₀ = framingValue σ₀ Ψ (v := v') (i' ≫ a) (j' ≫ a') τ' :=
    hγ₀ M b v' (i' ≫ a) (j' ≫ a') τ' (by rw [← Category.assoc, ← Category.assoc]; exact congrArg (· ≫ a) h₁)
      (by rw [← Category.assoc, ← Category.assoc]; exact congrArg (· ≫ a') h₂)
  have e₂ : B'.map b.op (autValue Ψ ψ κ) = autValue Ψ τ' (VertEnd.pull (framingMap hp l (EtObj.mapU i')) κ) := by
    rw [map_autValue, autValue_pull]
    exact congrArg (fun r : res hp t M ⟶ z.obj ↦ autValue Ψ r κ) h₁.symm
  have e₃ : B'.map b.op (autValue Ψ ψ' κ') = autValue Ψ τ' (VertEnd.pull (framingMap hp l (EtObj.mapU j')) κ') := by
    rw [map_autValue, autValue_pull]
    exact congrArg (fun r : res hp t M ⟶ z'.obj ↦ autValue Ψ r κ') h₂.symm
  have e₄ : autValue Ψ τ' (transition σ₀ (i' ≫ a) (j' ≫ a') * VertEnd.pull (framingMap hp l (EtObj.mapU j')) κ') =
      autValue Ψ τ' (VertEnd.pull (framingMap hp l (EtObj.mapU i')) κ) := by
    refine (hΨ (W := v'.U) (arrowMap hp τ') (arrowMap_hom hp τ') (transition σ₀ (i' ≫ a) (j' ≫ a')) (VertEnd.pull (framingMap hp l (EtObj.mapU j')) κ')).trans ?_
    rw [← e₂, ← h, map_mul, e₁, e₃]
    rfl
  obtain ⟨M₁, b₁, W₁, c, k₁, m₁, hk₁, hc, hm₁, e₅⟩ := HΨ.exists_map_eq (W := v'.U) (k := arrowMap hp τ') (hk := arrowMap_hom hp τ') e₄ m
  -- the smaller object
  obtain ⟨v₁, e, c₁, hc₁⟩ := Decoration.exists_etObj_lift hp (etale_overOf W₁) v' (overMap c ≫ v'.n)
  have hU : EtObj.mapU c₁ = v₁.toU (U := W₁) e.hom ≫ c := by
    refine MorphismProperty.Over.Hom.ext ?_
    change (p.map c₁).left = e.hom.left ≫ c.left
    rw [hc₁]
    exact congrArg (e.hom.left ≫ ·) (Category.comp_id _)
  have e₆ : VertEnd.pull (framingMap hp l (EtObj.mapU c₁)) (transition σ₀ (i' ≫ a) (j' ≫ a') * VertEnd.pull (framingMap hp l (EtObj.mapU j')) κ') =
      VertEnd.pull (framingMap hp l (EtObj.mapU c₁)) (VertEnd.pull (framingMap hp l (EtObj.mapU i')) κ) := by
    rw [hU, ← framingMap_comp, ← VertEnd.pull_pull, ← VertEnd.pull_pull]
    exact congrArg (VertEnd.pull (framingMap hp l (v₁.toU (U := W₁) e.hom))) e₅
  rw [map_mul, ← transition_comp, VertEnd.pull_pull, VertEnd.pull_pull, framingMap_comp, framingMap_comp, ← EtObj.mapU_comp, ← EtObj.mapU_comp] at e₆
  have e₇ : (framing hp l).pull (c₁ ≫ i') (framingAct κ⁻¹ (σ₀.pull a)) = (framing hp l).pull (c₁ ≫ j') (framingAct κ'⁻¹ (σ₀.pull a')) := by
    rw [framing_pull, framing_pull, framingAct_pull, framingAct_pull, map_inv, map_inv, Framing.pull_pull, Framing.pull_pull]
    refine framingAct_inv_eq ?_
    rw [← e₆, Category.assoc, Category.assoc]
    rfl
  -- the map to the smaller object
  let g : p.obj (res hp t M₁) ⟶ overOf W₁ := Over.homMk (resLeft hp t M₁ ≫ k₁) (by
    change (resLeft hp t M₁ ≫ k₁) ≫ W₁.hom = _
    rw [Category.assoc, hk₁, resLeft_hom])
  have hg : (g ≫ e.inv) ≫ p.map c₁ = p.map (resMap hp t b₁ ≫ τ') := by
    rw [hc₁, Category.assoc, e.inv_hom_id_assoc]
    refine Over.OverMorphism.ext ?_
    change (resLeft hp t M₁ ≫ k₁) ≫ c.left ≫ 𝟙 _ = _
    rw [Category.comp_id, Category.assoc, hc, ← Category.assoc, ← resMap_left, p.map_comp, Over.comp_left, Category.assoc, resLeft_arrowMap]
  obtain ⟨τ₁, ⟨-, hτ₁⟩, -⟩ := hp.unique_lift c₁ (resMap hp t b₁ ≫ τ') (g ≫ e.inv) hg
  refine ⟨res hp t M₁, resMap hp t (b₁ ≫ b), etale_resMap hp t _, ⟨(inv (resLeft hp t M₁)) m₁, ?_⟩, v₁, c₁ ≫ i', c₁ ≫ j', τ₁, ?_, ?_, e₇⟩
  · apply (resLeft hp t N).injective
    rw [← Scheme.Hom.comp_apply, resMap_left, Scheme.Hom.comp_apply, resLeft_inv_apply]
    change (b₁.left ≫ b.left) m₁ = _
    rw [Scheme.Hom.comp_apply, hm₁, hm]
  · rw [reassoc_of% hτ₁, ← resMap_comp, Category.assoc]
    exact congrArg (resMap hp t b₁ ≫ ·) h₁
  · rw [reassoc_of% hτ₁, ← resMap_comp, Category.assoc]
    exact congrArg (resMap hp t b₁ ≫ ·) h₂

end Change

variable (hp l x) in
/-- Maps from parts of `t` over `O` to framed objects, which agree on the overlaps. -/
structure FramedCharts (t : 𝓕) (O : (p.obj t).left.Etale) where
  /-- The indices. -/
  J : Type u
  /-- The parts of the base of `t`. -/
  N : J → (p.obj t).left.Etale
  /-- The maps to `O`. -/
  c (j : J) : N j ⟶ O
  /-- The objects. -/
  z : J → EtObj p
  /-- The maps to `x`. -/
  a (j : J) : (z j).obj ⟶ x.obj
  /-- The framings. -/
  d (j : J) : Framing hp l (z j)
  /-- The maps. -/
  φ (j : J) : res hp t (N j) ⟶ (z j).obj
  covers (y : O.left) : ∃ (j : J) (n : (N j).left), (c j).left n = y
  compatible (j j' : J) (N₀ : (p.obj t).left.Etale) (q : N₀ ⟶ N j) (q' : N₀ ⟶ N j') (h : q ≫ c j = q' ≫ c j') :
    (framing hp l).GermEq (res hp t N₀) (d j) (resMap hp t q ≫ φ j) (d j') (resMap hp t q' ≫ φ j')

section Exists

variable (σ₀ : Framing hp l x) {t : 𝓕} {B' : (p.obj t).left.Etaleᵒᵖ ⥤ GrpCat.{u}} (hB' : Presieve.IsSheaf (p.obj t).left.smallEtaleTopology (B' ⋙ forget GrpCat))
  {Ψ : SectionMap (p.obj t).hom (framingGroup hp l ⋙ forget GrpCat) (B' ⋙ forget GrpCat)}

/-- If the torsor of the cocycle has a section over `O`, there are framed charts over `O`. -/
theorem exists_framedCharts (Hg : IsFullUnder (𝟙 X) p) (HΨ : Ψ.IsInverseImage)
    (hΨ : SectionMap.IsGroupMap (G := framingGroup hp l) (G' := B') Ψ) {I : Type u} (N : I → (p.obj t).left.Etale) (φ : ∀ i, res hp t (N i) ⟶ x.obj)
    (hN : (p.obj t).left.smallEtaleTopology.CoversTop N) (hN' : ∀ y : (p.obj t).left, ∃ (i : I) (n : (N i).left), (N i).hom n = y)
    (γ : PresheafOfGroups.OneCocycle B' N) (hγ : ∀ (i j : I) (M : (p.obj t).left.Etale) (a : M ⟶ N i) (b : M ⟶ N j)
      (v : EtObj p) (α β : v.obj ⟶ x.obj) (τ : res hp t M ⟶ v.obj), τ ≫ α = resMap hp t a ≫ φ i → τ ≫ β = resMap hp t b ≫ φ j →
        γ.ev i j a b = framingValue σ₀ Ψ α β τ) {O : (p.obj t).left.Etale} (s : (γ.torsor hB' hN).obj.obj (op O)) :
    Nonempty (FramedCharts hp l x t O) := by
  let T := γ.torsor hB' hN
  let s₀ (i : I) := γ.torsorSection hB' hN i
  -- the coordinates of the section
  let M (i : I) : (p.obj t).left.Etale := Scheme.Etale.fibreProd (N i) O
  let y (i : I) : B'.obj (op (M i)) := T.diff (T.obj.map (Scheme.Etale.fibreSnd (N i) O).op s) (T.obj.map (Scheme.Etale.fibreFst (N i) O).op (s₀ i))
  have hy (i j : I) {Z : (p.obj t).left.Etale} (q : Z ⟶ M i) (q' : Z ⟶ M j) (hq : q ≫ Scheme.Etale.fibreSnd (N i) O = q' ≫ Scheme.Etale.fibreSnd (N j) O) :
      γ.ev i j (q ≫ Scheme.Etale.fibreFst (N i) O) (q' ≫ Scheme.Etale.fibreFst (N j) O) * B'.map q'.op (y j) = B'.map q.op (y i) := by
    rw [← γ.torsor_cocycle_ev hB' hN, Torsor.cocycle_ev]
    simp only [y]
    rw [T.map_diff, T.map_diff, ← Functor.map_comp_apply, ← Functor.map_comp_apply, ← Functor.map_comp_apply, ← Functor.map_comp_apply,
      ← op_comp, ← op_comp, ← op_comp, ← op_comp, hq]
    exact T.diff_mul_diff _ _ _
  -- they come locally from sections of the group on `X`
  let J := Σ i, (M i).left
  have hloc (τ : J) := HΨ.exists_local (M τ.1) (y τ.1) τ.2
  choose Nτ r Vτ nτ hnτ yτ hr hyτ using hloc
  let φ' (τ : J) : res hp t (Nτ τ) ⟶ x.obj := resMap hp t (r τ ≫ Scheme.Etale.fibreFst (N τ.1) O) ≫ φ τ.1
  choose z a φτ κ hφτ hκ using fun τ : J ↦ exists_framing_change Ψ (φ' τ) (Vτ τ) (nτ τ) (hnτ τ) (yτ τ)
  have hκ' (τ : J) : autValue Ψ (φτ τ) (κ τ) = B'.map (r τ).op (y τ.1) := (hκ τ).trans (hyτ τ).symm
  refine ⟨⟨J, Nτ, fun τ ↦ r τ ≫ Scheme.Etale.fibreSnd (N τ.1) O, z, a, fun τ ↦ framingAct (κ τ)⁻¹ (σ₀.pull (a τ)), φτ, fun w ↦ ?_, ?_⟩⟩
  · obtain ⟨i, n, hn⟩ := hN' (O.hom w)
    obtain ⟨n₁, hn₁, hn₁'⟩ := Scheme.Pullback.exists_preimage_pullback (f := (N i).hom) (g := O.hom) n w hn
    obtain ⟨n₂, hn₂⟩ := hr ⟨i, n₁⟩
    refine ⟨⟨i, n₁⟩, n₂, ?_⟩
    change ((r ⟨i, n₁⟩).left ≫ (Scheme.Etale.fibreSnd (N i) O).left) n₂ = w
    rw [Scheme.Hom.comp_apply, hn₂]
    exact hn₁'
  · intro τ σ N₀ q q' hq
    have hτ : (resMap hp t q ≫ φτ τ) ≫ a τ = resMap hp t (q ≫ r τ ≫ Scheme.Etale.fibreFst (N τ.1) O) ≫ φ τ.1 := by
      rw [Category.assoc, hφτ, ← Category.assoc, resMap_comp]
    have hσ : (resMap hp t q' ≫ φτ σ) ≫ a σ = resMap hp t (q' ≫ r σ ≫ Scheme.Etale.fibreFst (N σ.1) O) ≫ φ σ.1 := by
      rw [Category.assoc, hφτ, ← Category.assoc, resMap_comp]
    refine germEq_of_change σ₀ Hg HΨ hΨ (a τ) (a σ) (κ τ) (κ σ) (resMap hp t q ≫ φτ τ) (resMap hp t q' ≫ φτ σ)
      (γ.ev τ.1 σ.1 (q ≫ r τ ≫ Scheme.Etale.fibreFst (N τ.1) O) (q' ≫ r σ ≫ Scheme.Etale.fibreFst (N σ.1) O)) (fun M₁ b v α β ω h₁ h₂ ↦ ?_) ?_
    · rw [γ.ev_precomp]
      refine hγ _ _ _ _ _ v α β ω ?_ ?_
      · rw [h₁, hτ, ← Category.assoc, resMap_comp]
      · rw [h₂, hσ, ← Category.assoc, resMap_comp]
    · rw [← map_autValue, ← map_autValue, hκ', hκ', ← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp]
      have e := hy τ.1 σ.1 (q ≫ r τ) (q' ≫ r σ) (by simpa only [Category.assoc] using hq)
      simp only [Category.assoc] at e
      exact e

end Exists

section Proper

variable {f : X ⟶ Y} [IsProper f] (t : Pushforward f p)

/-- Framed charts agree at every object. -/
lemma FramedCharts.germEq {t : 𝓕} {O : (p.obj t).left.Etale} (C : FramedCharts hp l x t O) {s : 𝓕} {j j' : C.J} (κ : s ⟶ res hp t (C.N j))
    (κ' : s ⟶ res hp t (C.N j')) (h : κ ≫ resMap hp t (C.c j) = κ' ≫ resMap hp t (C.c j')) :
    (framing hp l).GermEq s (C.d j) (κ ≫ C.φ j) (C.d j') (κ' ≫ C.φ j') := by
  let N₀ := Scheme.Etale.fibreProdOver (C.c j) (C.c j')
  let q : N₀ ⟶ C.N j := Scheme.Etale.overFst _ _
  let q' : N₀ ⟶ C.N j' := Scheme.Etale.overSnd _ _
  have h₁ : ((p.map κ).left ≫ resLeft hp t (C.N j)) ≫ (C.c j).left = ((p.map κ').left ≫ resLeft hp t (C.N j')) ≫ (C.c j').left := by
    have h₂ := congrArg (fun r ↦ (p.map r).left ≫ resLeft hp t O) h
    simp only [p.map_comp, Over.comp_left, Category.assoc, resMap_left] at h₂
    rw [Category.assoc, Category.assoc, h₂]
  have h₂ : κ ≫ resHom hp t (C.N j) = κ' ≫ resHom hp t (C.N j') := by
    rw [← resMap_hom hp t (C.c j), ← resMap_hom hp t (C.c j'), reassoc_of% h]
  let k : (p.obj s).left ⟶ N₀.left := pullback.lift _ _ h₁
  have hk₁ : k ≫ q.left = (p.map κ).left ≫ resLeft hp t (C.N j) := pullback.lift_fst _ _ _
  have hk₂ : k ≫ q'.left = (p.map κ').left ≫ resLeft hp t (C.N j') := pullback.lift_snd _ _ _
  have hk : k ≫ N₀.hom = (p.map (κ ≫ resHom hp t (C.N j))).left := by
    have h₃ : q.left ≫ (C.N j).hom = N₀.hom := MorphismProperty.Over.w q
    rw [← h₃, reassoc_of% hk₁, p.map_comp, Over.comp_left, map_resHom_left]
  let μ := toRes hp (κ ≫ resHom hp t (C.N j)) k hk
  have hμ₁ : μ ≫ resMap hp t q = κ := by
    refine hom_ext_res hp ?_ ?_
    · rw [p.map_comp, Over.comp_left, Category.assoc, resMap_left, reassoc_of% toRes_left hp _ k hk, hk₁]
    · rw [Category.assoc, resMap_hom, toRes_hom]
  have hμ₂ : μ ≫ resMap hp t q' = κ' := by
    refine hom_ext_res hp ?_ ?_
    · rw [p.map_comp, Over.comp_left, Category.assoc, resMap_left, reassoc_of% toRes_left hp _ k hk, hk₂]
    · rw [Category.assoc, resMap_hom, toRes_hom, h₂]
  have e := (C.compatible j j' N₀ q q' (Scheme.Etale.over_condition _ _)).precomp hp μ
  rwa [reassoc_of% hμ₁, reassoc_of% hμ₂] at e

/-- **XIII 1.4**: let `f` be proper. If an object over a base change of `f` has framed charts, then near each point of the base it comes from an object over the inverse
image of an étale `Y`-scheme. -/
theorem exists_hom_of_framedCharts [Surjective (p.obj l).hom] (H : IsEtaleStack p) (Hf : IsFaithfulUnder (𝟙 X) p) (Hg : IsFullUnder (𝟙 X) p)
    (Z₂ : t.base.left.Etale) (C : FramedCharts hp l x t.obj ((Scheme.Etale.pullback t.proj).obj Z₂)) (z₂ : Z₂.left) :
    ∃ (Z₃ : Z₂.left.Etale) (z₃ : Z₃.left) (A : Pushforward f p), Z₃.hom z₃ = z₂ ∧ Etale A.base.hom ∧
      Nonempty ((t.restrict hp Z₂).restrict hp Z₃ ⟶ A) := by
  let O := (Scheme.Etale.pullback t.proj).obj Z₂
  let s := res hp t.obj O
  -- the charts of the restriction
  have hce (j : C.J) : Etale (C.c j).left := Scheme.etale_etaleHom_left _
  let N' (j : C.J) : (p.obj s).left.Etale := Scheme.Etale.mk ((C.c j).left ≫ inv (resLeft hp t.obj O))
  have hk (j : C.J) : resLeft hp s (N' j) ≫ (C.N j).hom = (p.map (resHom hp s (N' j) ≫ resHom hp t.obj O)).left := by
    have h₁ : (C.c j).left ≫ O.hom = (C.N j).hom := MorphismProperty.Over.w (C.c j)
    rw [p.map_comp, Over.comp_left, map_resHom_left, map_resHom_left]
    change _ = (resLeft hp s (N' j) ≫ (C.c j).left ≫ inv (resLeft hp t.obj O)) ≫ resLeft hp t.obj O ≫ O.hom
    simp only [Category.assoc, IsIso.inv_hom_id_assoc, h₁]
  let ι (j : C.J) : res hp s (N' j) ⟶ res hp t.obj (C.N j) := toRes hp (resHom hp s (N' j) ≫ resHom hp t.obj O) (resLeft hp s (N' j)) (hk j)
  have hι (j : C.J) : ι j ≫ resMap hp t.obj (C.c j) = resHom hp s (N' j) := by
    refine hom_ext_res hp ?_ ?_
    · rw [p.map_comp, Over.comp_left, Category.assoc, resMap_left, reassoc_of% toRes_left hp _ _ (hk j), map_resHom_left]
      change _ = (resLeft hp s (N' j) ≫ (C.c j).left ≫ inv (resLeft hp t.obj O)) ≫ resLeft hp t.obj O
      simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
    · rw [Category.assoc, resMap_hom, toRes_hom]
  let c (j : C.J) : ObjChart hp (framing hp l) x (t.restrict hp Z₂).obj := ⟨N' j, C.z j, C.a j, C.d j, ι j ≫ C.φ j⟩
  refine exists_hom_of_rigid_charts hp H Hf Hg (isRigid_framing hp l H.toIsEtalePrestack Hf) (t.restrict hp Z₂) c (fun y ↦ ?_) (fun i j N₀ q q' ↦ ?_) z₂
  · obtain ⟨j, n, hn⟩ := C.covers (resLeft hp t.obj O y)
    refine ⟨j, n, ?_⟩
    apply (resLeft hp t.obj O).injective
    change resLeft hp t.obj O (((C.c j).left ≫ inv (resLeft hp t.obj O)) n) = _
    rw [← Scheme.Hom.comp_apply, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
    exact hn
  · change (framing hp l).GermEq (res hp s N₀) (C.d i) (resMap hp s q ≫ ι i ≫ C.φ i) (C.d j) (resMap hp s q' ≫ ι j ≫ C.φ j)
    rw [← Category.assoc, ← Category.assoc]
    refine C.germEq (resMap hp s q ≫ ι i) (resMap hp s q' ≫ ι j) ?_
    rw [Category.assoc, Category.assoc, hι, hι, resMap_hom, resMap_hom]

end Proper

end SGA.SGA1.ExposeXIII.BigStack
