/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.TameBaseChangeR1

/-!
# SGA 1, Exposé XIII, 2.4 1), for sheaves of groups, case b): injectivity

Let `Y` be the support of a divisor of `X` with normal crossings relative to `S`, `U = X - Y`, `i : U ⟶ X`, and `F` a sheaf of groups
on `U`, locally constant with finite values and tamely ramified.

* `IsInjectiveTameBaseChangeR1`, `isInjectiveTameBaseChangeR1`: the map `Ψ : k^*(R¹_tame i_* F) ⟶ R¹_tame i'_* F'` is injective. Two
  tame torsors under `F` whose inverse images are isomorphic near a point are isomorphic near the image of the point.
* `isBijectiveTameBaseChangeR1`: `Ψ` is bijective on stalks, so it is an isomorphism (XIII 2.4 1), case b)).
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite TopologicalSpace
open AlgebraicGeometry.Scheme (SectionMap etalePullback etalePullbackTorsor etaleRestrictTorsor)

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA1.ExposeXIII

open SGA.SGA1.ExposeV

section Restrict

variable {T₁ T T₂ N : Scheme.{u}} {G : T₁.Etaleᵒᵖ ⥤ GrpCat.{u}} {u : T ⟶ T₁} [Etale u] {v : T₂ ⟶ T} [Etale v] {c : N ⟶ T₁} [Etale c]

/-- If two torsors are isomorphic on an étale `T₂ ⟶ T ⟶ T₁`, they are isomorphic on every étale `N ⟶ T₁` that factors through `T₂`. -/
lemma nonempty_etaleRestrictTorsor_iso_of_two_steps (s : N ⟶ T₂) [Etale s] (hs : s ≫ v ≫ u = c) {P Q : Torsor T₁.smallEtaleTopology G}
    (ψ : etaleRestrictTorsor v (etaleRestrictTorsor u P) ≅ etaleRestrictTorsor v (etaleRestrictTorsor u Q)) :
    Nonempty (etaleRestrictTorsor c P ≅ etaleRestrictTorsor c Q) := by
  let o (W : N.Etale) : T₁.Etale := (Scheme.Etale.map u).obj ((Scheme.Etale.map v).obj ((Scheme.Etale.map s).obj W))
  have ho (W : N.Etale) : W.hom ≫ c = ((W.hom ≫ s) ≫ v) ≫ u := by rw [← hs]; simp only [Category.assoc]
  let a (W : N.Etale) : (Scheme.Etale.map c).obj W ⟶ o W := MorphismProperty.Over.homMk (𝟙 W.left)
    ((Category.id_comp _).trans (ho W).symm)
  let b (W : N.Etale) : o W ⟶ (Scheme.Etale.map c).obj W := MorphismProperty.Over.homMk (𝟙 W.left)
    ((Category.id_comp _).trans (ho W))
  have hab (W : N.Etale) : a W ≫ b W = 𝟙 _ := MorphismProperty.Over.Hom.ext (Category.id_comp _)
  let o' {W W' : N.Etale} (f : W' ⟶ W) : o W' ⟶ o W :=
    (Scheme.Etale.map u).map ((Scheme.Etale.map v).map ((Scheme.Etale.map s).map f))
  have ha {W W' : N.Etale} (f : W' ⟶ W) : (Scheme.Etale.map c).map f ≫ a W = a W' ≫ o' f :=
    MorphismProperty.Over.Hom.ext ((Category.comp_id _).trans (Category.id_comp _).symm)
  have hb {W W' : N.Etale} (f : W' ⟶ W) : o' f ≫ b W = b W' ≫ (Scheme.Etale.map c).map f :=
    MorphismProperty.Over.Hom.ext ((Category.comp_id _).trans (Category.id_comp _).symm)
  let ψ₁ (W : N.Etale) (x : P.obj.obj (op (o W))) : Q.obj.obj (op (o W)) := ψ.hom.hom.app (op ((Scheme.Etale.map s).obj W)) x
  have hψ₁ {W W' : N.Etale} (f : W' ⟶ W) (x : P.obj.obj (op (o W))) :
      Q.obj.map (o' f).op (ψ₁ W x) = ψ₁ W' (P.obj.map (o' f).op x) :=
    (NatTrans.naturality_apply ψ.hom.hom ((Scheme.Etale.map s).map f).op x).symm
  have hψ₁s (W : N.Etale) (g : G.obj (op (o W))) (x : P.obj.obj (op (o W))) : ψ₁ W (g • x) = g • ψ₁ W x :=
    ψ.hom.map_smul (op ((Scheme.Etale.map s).obj W)) g x
  let φ : etaleRestrictTorsor c P ⟶ etaleRestrictTorsor c Q :=
    { hom :=
        { app := fun W ↦ ↾fun x ↦ Q.obj.map (a W.unop).op (ψ₁ W.unop (P.obj.map (b W.unop).op x))
          naturality := fun W W' f ↦ by
            refine ConcreteCategory.hom_ext _ _ fun x ↦ ?_
            change Q.obj.map (a W'.unop).op (ψ₁ W'.unop (P.obj.map (b W'.unop).op (P.obj.map ((Scheme.Etale.map c).map f.unop).op x))) =
              Q.obj.map ((Scheme.Etale.map c).map f.unop).op (Q.obj.map (a W.unop).op (ψ₁ W.unop (P.obj.map (b W.unop).op x)))
            rw [← Functor.map_comp_apply, ← op_comp, ← hb, op_comp, Functor.map_comp_apply, ← hψ₁, ← Functor.map_comp_apply,
              ← Functor.map_comp_apply, ← op_comp, ← op_comp, ha] }
      map_smul := fun W g x ↦ by
        let g' : G.obj (op ((Scheme.Etale.map c).obj W.unop)) := g
        let x' : P.obj.obj (op ((Scheme.Etale.map c).obj W.unop)) := x
        change Q.obj.map (a W.unop).op (ψ₁ W.unop (P.obj.map (b W.unop).op (g' • x'))) =
          g' • Q.obj.map (a W.unop).op (ψ₁ W.unop (P.obj.map (b W.unop).op x'))
        rw [P.map_smul', hψ₁s, Q.map_smul', ← Functor.map_comp_apply, ← op_comp, hab, op_id]
        congr 1
        exact ConcreteCategory.congr_hom (G.map_id _) _ }
  exact ⟨asIso φ⟩

/-- Torsors with sections over an étale scheme are isomorphic on every étale scheme that factors through it. -/
lemma nonempty_etaleRestrictTorsor_iso_of_sections (hG : Presieve.IsSheaf T₁.smallEtaleTopology (G ⋙ forget GrpCat))
    {P Q : Torsor T₁.smallEtaleTopology G} {Z : T₁.Etale} (x : P.obj.obj (op Z)) (y : Q.obj.obj (op Z)) (s : N ⟶ Z.left)
    (hs : s ≫ Z.hom = c) : Nonempty (etaleRestrictTorsor c P ≅ etaleRestrictTorsor c Q) := by
  let r : Scheme.Etale.mk c ⟶ Z := MorphismProperty.Over.homMk s hs
  obtain ⟨i₁⟩ := (Scheme.nonempty_etaleRestrictTorsor_iso_trivial_iff hG P c).2 ⟨P.obj.map r.op x⟩
  obtain ⟨i₂⟩ := (Scheme.nonempty_etaleRestrictTorsor_iso_trivial_iff hG Q c).2 ⟨Q.obj.map r.op y⟩
  exact ⟨i₁ ≪≫ i₂.symm⟩

end Restrict

section Main

variable {X S : Scheme.{u}} (p : X ⟶ S) (Y : Set X) {U : X.Opens}
  {F : (U : Scheme.{u}).Etaleᵒᵖ ⥤ GrpCat.{u}} (hF : Presieve.IsSheaf (U : Scheme.{u}).smallEtaleTopology (F ⋙ forget GrpCat))

/-- The map `Ψ : k^*(R¹_tame i_* F) ⟶ R¹_tame i'_* F'` is injective, for every change of base `S' ⟶ S`, for `i : U ⟶ X`.

This is stated on stalks, like the second half of `IsCohomologicallyProperLEZeroGroup`. Let `Y₁` be étale over `X`, `V₁ = U ×_X Y₁`,
`P` and `Q` torsors on `V₁` under `F`, tame along the divisor relative to `S`, and `y'` a point of `Y'₁ = Y₁ ×_S S'`. If the inverse images
of `P` and `Q` are isomorphic near `y'`, then `P` and `Q` are isomorphic near the image of `y'`. -/
def IsInjectiveTameBaseChangeR1 : Prop :=
  ∀ ⦃S' X' : Scheme.{u}⦄ (t : S' ⟶ S) (p' : X' ⟶ S') (g : X' ⟶ X), IsPullback g p' p t →
    ∀ ⦃Y₁ V₁ Y'₁ V'₁ : Scheme.{u}⦄ (e : Y₁ ⟶ X) [Etale e] (e' : V₁ ⟶ U) [Etale e'] (f₁ : V₁ ⟶ Y₁) [IsOpenImmersion f₁],
      IsPullback e' f₁ U.ι e → ∀ (eY' : Y'₁ ⟶ X') (g₁ : Y'₁ ⟶ Y₁), IsPullback g₁ eY' e g →
      ∀ (h₁ : V'₁ ⟶ V₁) (f'₁ : V'₁ ⟶ Y'₁), IsPullback h₁ f'₁ f₁ g₁ →
      ∀ P Q : Torsor V₁.smallEtaleTopology (restrictGroup F e'), IsTameOn (e ≫ p) (e ⁻¹' Y) f₁ P.toSheaf →
        IsTameOn (e ≫ p) (e ⁻¹' Y) f₁ Q.toSheaf → ∀ y' : Y'₁,
        IsLocallyIsoOverAt f'₁ (etalePullbackTorsor h₁ (isSheaf_restrictGroup hF e') P)
          (etalePullbackTorsor h₁ (isSheaf_restrictGroup hF e') Q) y' →
        IsLocallyIsoOverAt f₁ P Q (g₁ y')

variable {p Y} (hU : (U : Set X) = Yᶜ) (hY : IsNormalCrossingsSupport p Y)
  (hfin : IsLocallyConstantConstructible (groupSheaf hF)) (htame : IsTamelyRamifiedSheaf p Y U (groupSheaf hF))

include hU hY hfin htame in
/-- XIII 2.4 1) for groups, case b), injectivity of `Ψ` on stalks: for a locally constant sheaf of finite groups `F`, tamely
ramified. -/
theorem isInjectiveTameBaseChangeR1 : IsInjectiveTameBaseChangeR1 p Y hF := by
  intro S' X' t p' g hX Y₁ V₁ Y'₁ V'₁ e _ e' _ f₁ _ hsq eY' g₁ hsqY h₁ f'₁ hsq' P Q hP hQ y' hloc
  obtain ⟨V, v, hv, ⟨y, hy⟩, ⟨φ⟩⟩ := hloc
  have hf'₁ : IsOpenImmersion f'₁ := MorphismProperty.of_isPullback hsq' inferInstance
  have hG₁ := isSheaf_restrictGroup hF e'
  have hrange (z : Y₁) : z ∈ Set.range f₁ ↔ e z ∈ U := by
    constructor
    · rintro ⟨x, rfl⟩
      have h₂ : e (f₁ x) = U.ι (e' x) := by rw [← Scheme.Hom.comp_apply, ← hsq.w, Scheme.Hom.comp_apply]
      rw [h₂]
      exact (e' x).2
    · intro hz
      obtain ⟨x, -, hx⟩ := Scheme.exists_preimage_of_isPullback hsq ⟨e z, hz⟩ z rfl
      exact ⟨x, hx⟩
  by_cases hyY : e (g₁ y') ∈ Y
  swap
  · -- off the divisor
    have hyU : e (g₁ y') ∈ U := by
      rw [← SetLike.mem_coe, hU]
      exact hyY
    obtain ⟨z, hz⟩ := (hrange (g₁ y')).mpr hyU
    obtain ⟨Z₁, c₁, z₁, ⟨x₁⟩, hz₁⟩ := (Scheme.mem_smallEtaleTopology_iff _ _).1 (P.nonemptySieve_mem (Scheme.Etale.top V₁)) z
    obtain ⟨Z₂, c₂, z₂, ⟨x₂⟩, hz₂⟩ := (Scheme.mem_smallEtaleTopology_iff _ _).1 (Q.nonemptySieve_mem (Scheme.Etale.top V₁)) z
    obtain ⟨Z, q₁, q₂, z₃, hq, hz₃, -⟩ := Scheme.Etale.exists_fibreProd_of_left_eq c₁ c₂ z₁ z₂ (hz₁.trans hz₂.symm)
    let Zs : Scheme.{u} := Z.left
    let zh : Zs ⟶ V₁ := Z.hom
    have hZ : Etale zh := Z.prop
    have hzh : zh z₃ = z := by
      have h₂ : (q₁ ≫ c₁).left = zh := (Category.comp_id _).symm.trans (MorphismProperty.Over.w (q₁ ≫ c₁))
      have h₃ : (q₁ ≫ c₁).left z₃ = z := (Scheme.Hom.comp_apply q₁.left c₁.left z₃).trans ((congrArg _ hz₃).trans hz₁)
      exact congr($h₂.symm z₃).trans h₃
    refine ⟨Zs, zh ≫ f₁, inferInstance, ⟨z₃, ?_⟩, ?_⟩
    · exact (Scheme.Hom.comp_apply zh f₁ z₃).trans ((congrArg f₁ hzh).trans hz)
    · refine nonempty_etaleRestrictTorsor_iso_of_sections hG₁ (Z := Z) (P.obj.map q₁.op x₁) (Q.obj.map q₂.op x₂)
        (pullback.snd f₁ (zh ≫ f₁)) ?_
      rw [← cancel_mono f₁]
      exact (Category.assoc _ _ _).trans pullback.condition.symm
  · -- near the divisor: a chart
    obtain ⟨α, Wα, wα, hwα, hcov, hlocα⟩ := id hY
    obtain ⟨α₀, w₀, hw₀⟩ := Set.mem_iUnion.1 (hcov ▸ Set.mem_univ (e (g₁ y')) :)
    obtain ⟨ι, _, f, hf, hYW⟩ := hlocα α₀
    let W := Wα α₀
    let eW : W ⟶ X := wα α₀
    have heW : Etale eW := hwα α₀
    let W₁ := pullback eW e
    let gW : W₁ ⟶ W := pullback.fst eW e
    let aW : W₁ ⟶ Y₁ := pullback.snd eW e
    have hgW : gW ≫ eW = aW ≫ e := pullback.condition
    obtain ⟨w₁, -, hw₁⟩ := Scheme.Pullback.exists_preimage_pullback (f := eW) (g := e) w₀ (g₁ y') hw₀
    let f₂ : ι → Γ(W₁, ⊤) := pullbackFunctions gW f
    have hf₂ : IsStrictNormalCrossings (aW ≫ e ≫ p) f₂ := by
      have h₂ := hf.comp_etale gW
      rwa [reassoc_of% hgW] at h₂
    have hYW₁ : aW ⁻¹' (e ⁻¹' Y) = ⋃ j, W₁.zeroLocus {f₂ j} := by
      ext z
      have h₂ : e (aW z) = eW (gW z) := by rw [← Scheme.Hom.comp_apply, ← hgW, Scheme.Hom.comp_apply]
      have h₃ : z ∈ aW ⁻¹' (e ⁻¹' Y) ↔ gW z ∈ eW ⁻¹' Y := by
        change e (aW z) ∈ Y ↔ eW (gW z) ∈ Y
        rw [h₂]
      rw [h₃, hYW, Set.mem_iUnion, Set.mem_iUnion]
      exact exists_congr fun j ↦ (mem_zeroLocus_appTop_iff (f j) z).symm
    -- the change of base
    let X₂ := pullback aW (v ≫ g₁)
    let gX : X₂ ⟶ W₁ := pullback.fst aW (v ≫ g₁)
    let bX : X₂ ⟶ V := pullback.snd aW (v ≫ g₁)
    have hgX : gX ≫ aW = bX ≫ v ≫ g₁ := pullback.condition
    obtain ⟨x₂, hx₂, hx₂'⟩ := Scheme.Pullback.exists_preimage_pullback (f := aW) (g := v ≫ g₁) w₁ y (by
      rw [hw₁, Scheme.Hom.comp_apply, hy])
    have hf' : IsStrictNormalCrossings (bX ≫ v ≫ eY' ≫ p') (pullbackFunctions gX f₂) := by
      let W₂ := pullback aW g₁
      let n : X₂ ⟶ W₂ := pullback.lift gX (bX ≫ v) (by rw [hgX, Category.assoc])
      have hn₁ : n ≫ pullback.fst aW g₁ = gX := pullback.lift_fst _ _ _
      have hn₂ : n ≫ pullback.snd aW g₁ = bX ≫ v := pullback.lift_snd _ _ _
      have hn : IsPullback n bX (pullback.snd aW g₁) v := by
        refine IsPullback.of_right (h₁₂ := pullback.fst aW g₁) (h₂₂ := g₁) (v₁₃ := aW) ?_ hn₂ (IsPullback.of_hasPullback aW g₁).flip.flip
        rw [hn₁]
        exact IsPullback.of_hasPullback aW (v ≫ g₁)
      have hnet : Etale n := MorphismProperty.of_isPullback hn.flip inferInstance
      have hsq₂ : IsPullback (pullback.fst aW g₁) (pullback.snd aW g₁ ≫ eY' ≫ p') (aW ≫ e ≫ p) t :=
        (IsPullback.of_hasPullback aW g₁).paste_vert (hsqY.paste_vert hX)
      have h₂ := (hf₂.of_isPullback hsq₂).comp_etale n
      rw [reassoc_of% hn₂] at h₂
      have h₃ : (fun j ↦ n.appTop ((pullback.fst aW g₁).appTop (f₂ j))) = pullbackFunctions gX f₂ := by
        funext j
        change (((pullback.fst aW g₁).appTop ≫ n.appTop) (f₂ j)) = gX.appTop (f₂ j)
        rw [← Scheme.Hom.comp_appTop, hn₁]
      rwa [h₃] at h₂
    -- the point
    let ξ' := geometricPointAt X₂ x₂
    have hξ' : ξ'.imagePoint = x₂ := imagePoint_geometricPointAt x₂
    have haw : aW w₁ = g₁ y' := hw₁
    have hξ : (ξ' ≫ gX).imagePoint ∈ ⋃ j, W₁.zeroLocus {f₂ j} := by
      rw [← hYW₁, Scheme.Hom.imagePoint_comp, hξ']
      change e (aW (gX x₂)) ∈ Y
      rw [hx₂, haw]
      exact hyY
    -- the open subsets
    let u := pullback.fst f₁ aW
    let i := pullback.snd f₁ aW
    have hui : u ≫ f₁ = i ≫ aW := pullback.condition
    let vV := pullback.fst f'₁ v
    let sV := pullback.snd f'₁ v
    have hvs : vV ≫ f'₁ = sV ≫ v := pullback.condition
    let u₂ := pullback.fst sV bX
    let i₂ := pullback.snd sV bX
    have hui₂ : u₂ ≫ sV = i₂ ≫ bX := pullback.condition
    have hrW (z : W₁) : z ∈ Set.range i ↔ (aW ≫ e) z ∈ U := by
      rw [Scheme.Pullback.range_snd, Set.mem_preimage, hrange, Scheme.Hom.comp_apply]
    have hi : Set.range i = (⨅ j, W₁.basicOpen (f₂ j) : W₁.Opens) := by
      refine range_eq_iInf_basicOpen hU (aW ≫ e) ?_ i hrW
      rw [← hYW₁]
      ext z
      change (aW ≫ e) z ∈ Y ↔ e (aW z) ∈ Y
      rw [Scheme.Hom.comp_apply]
    have hi₂ : Set.range i₂ = (⨅ j, X₂.basicOpen (pullbackFunctions gX f₂ j) : X₂.Opens) := by
      ext z
      have h₂ : z ∈ Set.range i₂ ↔ gX z ∈ Set.range i := by
        rw [Scheme.Pullback.range_snd, Set.mem_preimage, Scheme.Pullback.range_snd, Set.mem_preimage, hrW]
        have h₃ : v (bX z) ∈ Set.range f'₁ ↔ g₁ (v (bX z)) ∈ Set.range f₁ := by
          constructor
          · rintro ⟨x, hx⟩
            exact ⟨h₁ x, by rw [← hx, ← Scheme.Hom.comp_apply, hsq'.w, Scheme.Hom.comp_apply]⟩
          · rintro ⟨x, hx⟩
            obtain ⟨x', -, hx'⟩ := Scheme.exists_preimage_of_isPullback hsq' x (v (bX z)) hx
            exact ⟨x', hx'⟩
        have h₄ : (aW ≫ e) (gX z) = e (g₁ (v (bX z))) := by
          rw [← Scheme.Hom.comp_apply, reassoc_of% hgX, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply]
        rw [h₃, hrange, h₄]
      rw [h₂, hi, Opens.coe_iInf, Opens.coe_iInf, Set.mem_iInter, Set.mem_iInter]
      refine forall_congr' fun j ↦ ?_
      have h₅ : z ∈ gX ⁻¹ᵁ W₁.basicOpen (f₂ j) ↔ z ∈ X₂.basicOpen (gX.appTop (f₂ j)) := by rw [Scheme.preimage_basicOpen_top]
      exact h₅
    let hW : pullback sV bX ⟶ pullback f₁ aW := pullback.lift (u₂ ≫ vV ≫ h₁) (i₂ ≫ gX) (by
      simp only [Category.assoc, hsq'.w, reassoc_of% hvs, reassoc_of% hui₂, hgX])
    have hWu : hW ≫ u = u₂ ≫ vV ≫ h₁ := pullback.lift_fst _ _ _
    have hWi : hW ≫ i = i₂ ≫ gX := pullback.lift_snd _ _ _
    -- the groups
    have hF₁ := isSheaf_restrictGroup hG₁ u
    have hF' := isSheaf_restrictGroup (isSheaf_restrictGroup (Scheme.isSheaf_etalePullbackGroup h₁ hG₁) vV) u₂
    let Φ := (unitGroupOn hG₁ h₁ vV).restrict u u₂ hW hWu
    have H : Φ.IsInverseImage := (isInverseImage_unitGroupOn hG₁ vV).restrict u u₂ hW hWu
    have hΦ : SectionMap.IsGroupMap (G := restrictGroup (restrictGroup F e') u)
        (G' := restrictGroup (restrictGroup (Scheme.etalePullbackGroup h₁ hG₁) vV) u₂) Φ :=
      (isGroupMap_unitGroupOn hG₁ vV).restrict u u₂ hW hWu
    let i₀ : (etalePullback e').obj (groupSheaf hF) ≅ groupSheaf hG₁ := (Scheme.etalePullbackIsoRestrict e').app (groupSheaf hF)
    let i₁ : (etalePullback u).obj (groupSheaf hG₁) ≅ groupSheaf hF₁ := (Scheme.etalePullbackIsoRestrict u).app (groupSheaf hG₁)
    have hfinG : IsLocallyConstantConstructible (groupSheaf hG₁) := (Scheme.IsLocallyConstantFiniteSheaf.etalePullback hfin e').of_iso i₀
    have hfin₁ : IsLocallyConstantConstructible (groupSheaf hF₁) :=
      (Scheme.IsLocallyConstantFiniteSheaf.etalePullback hfinG u).of_iso i₁
    have hY₁ : IsNormalCrossingsSupport (e ≫ p) (e ⁻¹' Y) := hY.comp_etale e
    have htU : IsTameOn (e ≫ p) (e ⁻¹' Y) f₁ ((etalePullback e').obj (groupSheaf hF)) :=
      (isTameOn_ι hY hfin htame).of_weaklyEtale hY hfin e f₁ e' hsq.w
    have ht₁ : IsTameNear (ξ' ≫ gX) (aW ≫ e ≫ p) hi (groupSheaf hF₁) :=
      ((htU.of_iso i₀).isTameNear hY₁ hfinG aW hYW₁ hi u hui (ξ' ≫ gX)).of_iso i₁
    have hR (R : Torsor V₁.smallEtaleTopology (restrictGroup F e')) (hRt : IsTameOn (e ≫ p) (e ⁻¹' Y) f₁ R.toSheaf) :
        IsTameNear (ξ' ≫ gX) (aW ≫ e ≫ p) hi (etaleRestrictTorsor u R).toSheaf :=
      (hRt.isTameNear hY₁ (Scheme.isLocallyConstantFiniteSheaf_torsor hG₁ hfinG R) aW hYW₁ hi u hui (ξ' ≫ gX)).of_iso
        ((Scheme.etalePullbackIsoRestrict u).app R.toSheaf)
    -- the inverse images
    have hΘ (R : Torsor V₁.smallEtaleTopology (restrictGroup F e')) :=
      ((SectionMap.isEquivariant_unitTorsor (m := h₁) hG₁ R).restrictTarget vV (vV ≫ h₁) rfl).restrict u u₂ hW hWu
    let φ₂ : etaleRestrictTorsor u₂ (etaleRestrictTorsor vV (etalePullbackTorsor h₁ hG₁ Q)) ≅
        etaleRestrictTorsor u₂ (etaleRestrictTorsor vV (etalePullbackTorsor h₁ hG₁ P)) :=
      asIso ({ hom := { app := fun Z ↦ φ.inv.hom.app ((Scheme.Etale.map u₂).op.obj Z)
                        naturality := fun Z Z' c ↦ φ.inv.hom.naturality ((Scheme.Etale.map u₂).op.map c) }
               map_smul := fun Z g x ↦ φ.inv.map_smul ((Scheme.Etale.map u₂).op.obj Z) g x } :
        etaleRestrictTorsor u₂ (etaleRestrictTorsor vV (etalePullbackTorsor h₁ hG₁ Q)) ⟶
          etaleRestrictTorsor u₂ (etaleRestrictTorsor vV (etalePullbackTorsor h₁ hG₁ P)))
    obtain ⟨k, ⟨ψ⟩⟩ := exists_iso_near_of_isTamelyRamifiedSheaf gX ξ' hf₂ hf' hξ hi hi₂ hWi hF₁ hF' H hΦ hfin₁ ht₁
      (etaleRestrictTorsor u P) (etaleRestrictTorsor u Q) (hR P hP) (hR Q hQ) (hΘ P) ((hΘ Q).postcomp φ₂.hom)
    let Wk : Scheme.{u} := k.nbhd.left
    let wk : Wk ⟶ W₁ := k.nbhd.hom
    have hwk : Etale wk := k.nbhd.prop
    refine ⟨Wk, wk ≫ aW, inferInstance, ?_, ?_⟩
    · obtain ⟨z, hz⟩ := imagePoint_mem_range_nbhd (ξ' ≫ gX) k
      refine ⟨z, (Scheme.Hom.comp_apply wk aW z).trans ?_⟩
      have h₂ : wk z = w₁ := by
        refine hz.trans ?_
        rw [Scheme.Hom.imagePoint_comp, hξ', hx₂]
      rw [h₂, haw]
    · -- compare the two models of the open subset of the neighbourhood
      let c := pullback.fst f₁ (wk ≫ aW)
      let c' := pullback.snd f₁ (wk ≫ aW)
      have hcc : c ≫ f₁ = c' ≫ wk ≫ aW := pullback.condition
      let d : pullback f₁ (wk ≫ aW) ⟶ pullback f₁ aW := pullback.lift c (c' ≫ wk) (by rw [hcc, Category.assoc])
      have hd₁ : d ≫ u = c := pullback.lift_fst _ _ _
      have hd₂ : d ≫ i = c' ≫ wk := pullback.lift_snd _ _ _
      let s : pullback f₁ (wk ≫ aW) ⟶ ((ξ' ≫ gX).affineEtaleNbhdPullbackDiagram i).obj k := pullback.lift c' d hd₂.symm
      have hs : s ≫ nbhdSnd i k = d := pullback.lift_snd _ _ _
      have hs' : s ≫ nbhdSnd i k ≫ u = c := by rw [reassoc_of% hs, hd₁]
      have hset : Etale s := by
        have h₂ : Etale (s ≫ nbhdSnd i k ≫ u) := by rw [hs']; infer_instance
        exact Etale.of_comp s (nbhdSnd i k ≫ u)
      exact nonempty_etaleRestrictTorsor_iso_of_two_steps s hs' ψ

include hU hY hfin htame in
/-- **XIII 2.4 1) for sheaves of groups, case b)**: let `F` be a sheaf of groups on `U`, locally constant with finite values and tamely
ramified along `Y` relative to `S`. Then `Ψ : k^*(R¹_tame i_* F) ⟶ R¹_tame i'_* F'` is bijective on stalks, for every change of base
`S' ⟶ S`. SGA says that `Ψ` is an isomorphism of sheaves; as in the rest of §1, the sheaf `R¹` is replaced by the classes of torsors near
a point. -/
theorem isBijectiveTameBaseChangeR1 : IsInjectiveTameBaseChangeR1 p Y hF ∧ IsSurjectiveTameBaseChangeR1 p Y hF :=
  ⟨isInjectiveTameBaseChangeR1 hF hU hY hfin htame, isSurjectiveTameBaseChangeR1 hF hU hY hfin htame⟩

end Main

end SGA.SGA1.ExposeXIII
