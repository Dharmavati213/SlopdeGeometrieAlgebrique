/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.TamePrimeToPProper

/-!
# SGA 1, Exposé XIII, §1: restriction to a scheme étale over `Y`

Let `f : X ⟶ Y`, `F` a sheaf of groups on `X`, `Y₁` étale over `Y`, `X₁ = X ×_Y Y₁` and `F₁ = F|X₁`. If `(F, f)` is cohomologically proper
relative to `S` in dimension `≤ 0` or `≤ 1`, then so is `(F₁, f₁)`. SGA uses this without comment, as the definition is local on `Y`.

* `IsCohomologicallyProperLEZeroGroup.restrict`, `IsSurjectiveBaseChangeR1.restrict`, `IsCohomologicallyProperLEOneGroup.restrict`.
* `IsCohomologicallyProperLEZero.of_comp_etale_base`: for `S₁` étale over `S`, relative to `S` implies relative to `S₁`.
-/

universe w v u

open CategoryTheory Limits AlgebraicGeometry Opposite
open AlgebraicGeometry.Scheme (SectionMap etalePullback etaleBaseChangeMap etaleRestrictTorsor)

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA1.ExposeXIII

section HomSheaf

open CategoryTheory.Torsor

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {G₁ G : Cᵒᵖ ⥤ GrpCat.{w}} (ι : G₁ ⟶ G) [IsIso ι] (P Q : Torsor J G)

/-- The maps `P|T ⟶ Q|T` do not depend on whether `P` and `Q` are seen as torsors under `G` or under an isomorphic group `G₁`. -/
def overOfGroupHomEquiv (T : C) : (P.over T ⟶ Q.over T) ≃ ((P.ofGroupHom ι).over T ⟶ (Q.ofGroupHom ι).over T) where
  toFun φ := { hom := φ.hom, map_smul := fun U g x ↦ φ.map_smul U (ι.app (op U.unop.left) g) x }
  invFun φ :=
    { hom := φ.hom
      map_smul := fun U g x ↦ by
        obtain ⟨g₁, rfl⟩ : ∃ g₁ : G₁.obj (op U.unop.left), ι.app _ g₁ = g :=
          (ConcreteCategory.bijective_of_isIso (ι.app (op U.unop.left))).2 g
        exact φ.map_smul U g₁ x }
  left_inv φ := rfl
  right_inv φ := rfl

variable [∀ T : C, Small.{w} (P.over T ⟶ Q.over T)] [∀ T : C, Small.{w} ((P.ofGroupHom ι).over T ⟶ (Q.ofGroupHom ι).over T)]

/-- The sheaf `Hom(P, Q)` does not depend on whether `P` and `Q` are seen as torsors under `G` or under an isomorphic group `G₁`. -/
noncomputable def homSheafOfGroupHomIso : homSheaf P Q ≅ homSheaf (P.ofGroupHom ι) (Q.ofGroupHom ι) :=
  sheafIsoOfEquiv (fun T ↦ (homShrink P Q T).symm.trans ((overOfGroupHomEquiv ι P Q T).trans
      (homShrink (P.ofGroupHom ι) (Q.ofGroupHom ι) T))) (by
    intro T T' f φ
    obtain ⟨φ, rfl⟩ := (homShrink P Q T).surjective φ
    have h₁ := homPresheaf_map P Q f φ
    have h₂ := homPresheaf_map (P.ofGroupHom ι) (Q.ofGroupHom ι) f (overOfGroupHomEquiv ι P Q T φ)
    change homShrink _ _ T' (overOfGroupHomEquiv ι P Q T' ((homShrink P Q T').symm
      ((homPresheaf P Q).map f.op (homShrink P Q T φ)))) = (homPresheaf (P.ofGroupHom ι) (Q.ofGroupHom ι)).map f.op
        (homShrink (P.ofGroupHom ι) (Q.ofGroupHom ι) T (overOfGroupHomEquiv ι P Q T ((homShrink P Q T).symm
          (homShrink P Q T φ))))
    rw [h₁, Equiv.symm_apply_apply, Equiv.symm_apply_apply, h₂]
    rfl)

end HomSheaf

section TwoRestrictions

variable {X X₁ X₂ X₃ : Scheme.{u}} (G : X.Etaleᵒᵖ ⥤ GrpCat.{u}) {e₁ : X₁ ⟶ X} [Etale e₁] {e₂ : X₂ ⟶ X} [Etale e₂] {d₁ : X₃ ⟶ X₁} [Etale d₁]
  {d₂ : X₃ ⟶ X₂} [Etale d₂] (h : d₁ ≫ e₁ = d₂ ≫ e₂)

include h in
omit [Etale e₁] [Etale e₂] [Etale d₁] [Etale d₂] in
lemma map_map_hom_eq (W : X₃.Etale) : (W.hom ≫ d₂) ≫ e₂ = (W.hom ≫ d₁) ≫ e₁ := by rw [Category.assoc, Category.assoc, h]

/-- The same étale scheme, over `X` through `X₁` or through `X₂`. -/
noncomputable def mapSwapIso (W : X₃.Etale) :
    (Scheme.Etale.map e₂).obj ((Scheme.Etale.map d₂).obj W) ≅ (Scheme.Etale.map e₁).obj ((Scheme.Etale.map d₁).obj W) :=
  MorphismProperty.Over.isoMk (Iso.refl _) ((Category.id_comp _).trans (map_map_hom_eq h W).symm)

/-- `(F|X₁)|X₃` and `(F|X₂)|X₃`, for two ways `X₃ ⟶ X₁ ⟶ X` and `X₃ ⟶ X₂ ⟶ X` of writing the same étale morphism. -/
noncomputable def restrictGroupSwap : restrictGroup (restrictGroup G e₁) d₁ ≅ restrictGroup (restrictGroup G e₂) d₂ :=
  NatIso.ofComponents (fun W ↦ G.mapIso (mapSwapIso h W.unop).op) fun {U V} φ ↦ by
    change G.map _ ≫ G.map _ = G.map _ ≫ G.map _
    rw [← G.map_comp, ← G.map_comp]
    refine congrArg G.map (Quiver.Hom.unop_inj (MorphismProperty.Over.Hom.ext ?_))
    exact (Category.id_comp _).trans (Category.comp_id _).symm

end TwoRestrictions

section Equivariant

variable {X X' : Scheme.{u}} {h : X' ⟶ X} {G : X.Etaleᵒᵖ ⥤ GrpCat.{u}} (hG : Presieve.IsSheaf X.smallEtaleTopology (G ⋙ forget GrpCat))
  {T T₁ T' : Scheme.{u}} {e : T ⟶ X} [Etale e] {e₁ : T₁ ⟶ X'} [Etale e₁] {a : T' ⟶ T₁} [Etale a] {m : T' ⟶ T}
  (w : m ≫ e = a ≫ e₁ ≫ h) {P : Torsor T.smallEtaleTopology (restrictGroup G e)}
  {P' : Torsor T₁.smallEtaleTopology (restrictGroup (Scheme.etalePullbackGroup h hG) e₁)}

/-- The data that make a torsor an inverse image, as a map of sections. -/
noncomputable def TorsorInverseImageMap.sectionMap (Θ : TorsorInverseImageMap hG w P P') : SectionMap m P.obj (etaleRestrictTorsor a P').obj :=
  SectionMap.ofFamily (A' := (etaleRestrictTorsor a P').obj) Θ.app fun _ _ φ x ↦ Θ.naturality φ x

lemma TorsorInverseImageMap.isEquivariant_sectionMap (Θ : TorsorInverseImageMap hG w P P') :
    SectionMap.IsEquivariant (G := restrictGroup G e) (G' := (Scheme.Etale.map a).op ⋙ restrictGroup (Scheme.etalePullbackGroup h hG) e₁)
      ((unitGroupOn hG h e₁).restrict e a m w) (P := P) (P' := etaleRestrictTorsor a P') Θ.sectionMap := fun W V k hk g x ↦ by
  let Ψ := (unitGroupOn hG h e₁).restrict e a m w
  have h₁ := unitGroupOn_restrict_gapp hG w W g
  have h₂ : (restrictGroup (restrictGroup (Scheme.etalePullbackGroup h hG) e₁) a).map (Scheme.Etale.toPullback k hk).op
      (inverseImageGroupMap hG w W g) = SectionMap.gapp (G := restrictGroup G e)
        (G' := (Scheme.Etale.map a).op ⋙ restrictGroup (Scheme.etalePullbackGroup h hG) e₁) Ψ k hk g := by
    rw [← h₁]
    exact Ψ.map_family _ k hk (Scheme.Etale.toPullback_left_fst k hk) g
  refine (congrArg ((etaleRestrictTorsor a P').obj.map (Scheme.Etale.toPullback k hk).op) (Θ.map_smul W g x)).trans ?_
  refine ((etaleRestrictTorsor a P').map_smul' _ _ _).trans ?_
  exact congrArg (· • _) h₂

end Equivariant

section Restrict

variable {S X Y X₁ Y₁ : Scheme.{u}} {s : Y ⟶ S} {f : X ⟶ Y} {G : X.Etaleᵒᵖ ⥤ GrpCat.{u}}
  {hG : Presieve.IsSheaf X.smallEtaleTopology (G ⋙ forget GrpCat)} {e : Y₁ ⟶ Y} [Etale e] {e' : X₁ ⟶ X} [Etale e'] {f₁ : X₁ ⟶ Y₁}

/-- XIII §1: cohomological properness in dimension `≤ 0` passes to the schemes étale over `Y`. -/
theorem IsCohomologicallyProperLEZeroGroup.restrict (H : IsCohomologicallyProperLEZeroGroup s f G hG) (hsq : IsPullback e' f₁ f e) :
    IsCohomologicallyProperLEZeroGroup (e ≫ s) f₁ (restrictGroup G e') (isSheaf_restrictGroup hG e') := by
  rw [isCohomologicallyProperLEZeroGroup_iff_homSheaf] at H ⊢
  intro Y₂ X₂ e₂ _ e₂' _ f₂ hsq₂ P Q
  let ι := (restrictGroupComp G e' e₂').hom
  have h₁ := H (e₂ ≫ e) (e₂' ≫ e') f₂ (hsq₂.paste_horiz hsq) (P.ofGroupHom ι) (Q.ofGroupHom ι)
  have h₂ := h₁.of_iso (homSheafOfGroupHomIso ι P Q).symm
  rwa [Category.assoc] at h₂

/-- XIII §1: the surjectivity of `a₁` after every change of base passes to the schemes étale over `Y`. -/
theorem IsSurjectiveBaseChangeR1.restrict (H : IsSurjectiveBaseChangeR1 s f hG) (hsq : IsPullback e' f₁ f e) :
    IsSurjectiveBaseChangeR1 (e ≫ s) f₁ (isSheaf_restrictGroup hG e') := by
  intro S' Y' X' t s' g h f' hY hX Y'₁ X'₁ e₁ _ e'₁ _ f'₁ hsq₁ P' y'
  have hG₁ := isSheaf_restrictGroup hG e'
  -- the base change of `Y` and `X`
  let Y'' := pullback s t
  let g₀ : Y'' ⟶ Y := pullback.fst s t
  let X'' := pullback f g₀
  let h₀ : X'' ⟶ X := pullback.fst f g₀
  let f₀ : X'' ⟶ Y'' := pullback.snd f g₀
  have hY₀ : IsPullback g₀ (pullback.snd s t) s t := .of_hasPullback s t
  have hX₀ : IsPullback h₀ f₀ f g₀ := .of_hasPullback f g₀
  have hge : (g ≫ e) ≫ s = s' ≫ t := by rw [Category.assoc, hY.w]
  let ε : Y' ⟶ Y'' := pullback.lift (g ≫ e) s' hge
  have hε₁ : ε ≫ g₀ = g ≫ e := pullback.lift_fst _ _ _
  have hε₂ : ε ≫ pullback.snd s t = s' := pullback.lift_snd _ _ _
  have hε : IsPullback g ε e g₀ := IsPullback.of_bot (by rw [hε₂]; exact hY) hε₁.symm hY₀
  have hεe : Etale ε := MorphismProperty.of_isPullback hε inferInstance
  have hhe : (h ≫ e') ≫ f = (f' ≫ ε) ≫ g₀ := by rw [Category.assoc, hsq.w, ← Category.assoc, hX.w, Category.assoc, Category.assoc, hε₁]
  let ε' : X' ⟶ X'' := pullback.lift (h ≫ e') (f' ≫ ε) hhe
  have hε'₁ : ε' ≫ h₀ = h ≫ e' := pullback.lift_fst _ _ _
  have hε'₂ : ε' ≫ f₀ = f' ≫ ε := pullback.lift_snd _ _ _
  have hε' : IsPullback ε' f' f₀ ε := by
    refine IsPullback.of_right (h₁₂ := h₀) (h₂₂ := g₀) (v₁₃ := f) ?_ hε'₂ hX₀
    rw [hε'₁, hε₁]
    exact hX.paste_horiz hsq
  have hε'e : Etale ε' := MorphismProperty.of_isPullback hε'.flip inferInstance
  have hsq₂ : IsPullback (e'₁ ≫ ε') f'₁ f₀ (e₁ ≫ ε) := hsq₁.paste_horiz hε'
  -- the two inverse images of the group
  let n : X'₁ ⟶ X₁ := e'₁ ≫ h
  have hn : n ≫ e' = (e'₁ ≫ ε') ≫ h₀ := by rw [Category.assoc, Category.assoc, hε'₁]
  let Φ₀ := (unitGroupOn hG h₀ (e'₁ ≫ ε')).restrictSource e' n hn
  have H₀ : Φ₀.IsInverseImage := (isInverseImage_unitGroupOn hG (e'₁ ≫ ε')).restrictSource e' n hn
  have hΦ₀ : SectionMap.IsGroupMap (G := restrictGroup G e') Φ₀ := (isGroupMap_unitGroupOn hG (e'₁ ≫ ε')).restrictSource e' n hn
  let Φ₁ := unitGroupOn hG₁ h e'₁
  have hS₀ := isSheaf_restrictGroup (Scheme.isSheaf_etalePullbackGroup h₀ hG) (e'₁ ≫ ε')
  have hS₁ := isSheaf_restrictGroup (Scheme.isSheaf_etalePullbackGroup h hG₁) e'₁
  obtain ⟨ι, hι, hιΦ⟩ := SectionMap.exists_groupIso hG₁ hS₀ hS₁ H₀ hΦ₀ (isInverseImage_unitGroupOn hG₁ e'₁) (isGroupMap_unitGroupOn hG₁ e'₁)
  -- the torsor comes from a scheme étale over `Y`
  obtain ⟨Y₂, X₂, e₂, _, e₂', _, f₂, hsq₃, P, Y'₂, X'₂, a, _, b, hb, a', _, f'₂, hsq₄, b', hb', w, hy', ⟨Θ⟩⟩ :=
    H t _ _ _ _ hY₀ hX₀ (e₁ ≫ ε) (e'₁ ≫ ε') f'₁ hsq₂ (P'.ofGroupHom ι) y'
  -- restriction to `Y₁`
  let Y₃ := pullback e₂ e
  let c : Y₃ ⟶ Y₂ := pullback.fst e₂ e
  let d : Y₃ ⟶ Y₁ := pullback.snd e₂ e
  let X₃ := pullback e₂' e'
  let c' : X₃ ⟶ X₂ := pullback.fst e₂' e'
  let d' : X₃ ⟶ X₁ := pullback.snd e₂' e'
  have hcd : c ≫ e₂ = d ≫ e := pullback.condition
  have hcd' : c' ≫ e₂' = d' ≫ e' := pullback.condition
  have hf₃ : (c' ≫ f₂) ≫ e₂ = (d' ≫ f₁) ≫ e := by
    rw [Category.assoc, ← hsq₃.w, reassoc_of% hcd', hsq.w, Category.assoc]
  let f₃ : X₃ ⟶ Y₃ := pullback.lift (c' ≫ f₂) (d' ≫ f₁) hf₃
  have hf₃c : f₃ ≫ c = c' ≫ f₂ := pullback.lift_fst _ _ _
  have hf₃d : f₃ ≫ d = d' ≫ f₁ := pullback.lift_snd _ _ _
  have hsq₅ : IsPullback d' f₃ f₁ d := by
    have h₁ : IsPullback (c' ≫ f₂) d' e₂ (f₁ ≫ e) := by
      rw [← hsq.w]
      exact (IsPullback.of_hasPullback e₂' e').paste_horiz hsq₃.flip
    have h₂ : IsPullback f₃ d' d f₁ := by
      refine IsPullback.of_right (h₁₂ := c) (h₂₂ := e) (v₁₃ := e₂) ?_ hf₃d (IsPullback.of_hasPullback e₂ e)
      rw [hf₃c]
      exact h₁
    exact h₂.flip
  have hb₀ : b ≫ e₂ = (a ≫ e₁ ≫ g) ≫ e := by rw [hb, Category.assoc, Category.assoc, Category.assoc, hε₁]
  let b₃ : Y'₂ ⟶ Y₃ := pullback.lift b (a ≫ e₁ ≫ g) hb₀
  have hb₃c : b₃ ≫ c = b := pullback.lift_fst _ _ _
  have hb₃d : b₃ ≫ d = a ≫ e₁ ≫ g := pullback.lift_snd _ _ _
  have hb'₀ : b' ≫ e₂' = (a' ≫ e'₁ ≫ h) ≫ e' := by
    rw [w, Category.assoc, Category.assoc, Category.assoc, hε'₁]
  let b'₃ : X'₂ ⟶ X₃ := pullback.lift b' (a' ≫ e'₁ ≫ h) hb'₀
  have hb'₃c : b'₃ ≫ c' = b' := pullback.lift_fst _ _ _
  have hb'₃d : b'₃ ≫ d' = a' ≫ e'₁ ≫ h := pullback.lift_snd _ _ _
  have hb₃f : b'₃ ≫ f₃ = f'₂ ≫ b₃ := by
    apply pullback.hom_ext
    · change (b'₃ ≫ f₃) ≫ c = (f'₂ ≫ b₃) ≫ c
      rw [Category.assoc, hf₃c, reassoc_of% hb'₃c, hb', Category.assoc, hb₃c]
    · change (b'₃ ≫ f₃) ≫ d = (f'₂ ≫ b₃) ≫ d
      rw [Category.assoc, hf₃d, reassoc_of% hb'₃d, Category.assoc, hb₃d, hX.w, reassoc_of% hsq₁.w, reassoc_of% hsq₄.w]
  -- the torsor on `X₃`
  let ι' := restrictGroupSwap G hcd'.symm
  let P₃ : Torsor X₃.smallEtaleTopology (restrictGroup (restrictGroup G e') d') := (etaleRestrictTorsor c' P).ofGroupHom ι'.hom
  let Θ₃ : SectionMap b'₃ P₃.obj (etaleRestrictTorsor a' P').obj := Θ.sectionMap.restrictSource c' b'₃ hb'₃c
  have hΘ := Θ.isEquivariant_sectionMap
  have hΘ₃ : SectionMap.IsEquivariant (G := restrictGroup (restrictGroup G e') d')
      (G' := (Scheme.Etale.map a').op ⋙ restrictGroup (Scheme.etalePullbackGroup h hG₁) e'₁)
      ((unitGroupOn hG₁ h e'₁).restrict d' a' b'₃ hb'₃d) (P := P₃) (P' := etaleRestrictTorsor a' P') Θ₃ := fun W V k hk g x ↦ by
    have hk' : k ≫ ((Scheme.Etale.map c').obj W).hom = V.hom ≫ b' := by
      change k ≫ W.hom ≫ c' = _
      rw [reassoc_of% hk, hb'₃c]
    refine (hΘ (W := (Scheme.Etale.map c').obj W) k hk' (ι'.hom.app _ g) x).trans ?_
    refine congrArg (fun q ↦ (show (restrictGroup (Scheme.etalePullbackGroup h hG₁) e'₁).obj (op ((Scheme.Etale.map a').obj V)) from q) •
      (show P'.obj.obj (op ((Scheme.Etale.map a').obj V)) from Θ.sectionMap.app (W := (Scheme.Etale.map c').obj W) k hk' x)) ?_
    have hk₁ : k ≫ ((Scheme.Etale.map d').obj W).hom = ((Scheme.Etale.map a').obj V).hom ≫ n := by
      change k ≫ W.hom ≫ d' = (V.hom ≫ a') ≫ n
      rw [reassoc_of% hk, hb'₃d, Category.assoc]
    refine Eq.trans ?_ (hιΦ ((Scheme.Etale.map d').obj W) ((Scheme.Etale.map a').obj V) k hk₁ g)
    refine congrArg (ι.app _) ?_
    have hk₂ : k ≫ ((Scheme.Etale.map e').obj ((Scheme.Etale.map d').obj W)).hom =
        ((Scheme.Etale.map a').obj V).hom ≫ (e'₁ ≫ ε') ≫ h₀ := by
      rw [← hn, ← Category.assoc, ← hk₁, Category.assoc]
      rfl
    have hk₃ : k ≫ ((Scheme.Etale.map e₂').obj ((Scheme.Etale.map c').obj W)).hom =
        ((Scheme.Etale.map a').obj V).hom ≫ (e'₁ ≫ ε') ≫ h₀ := by
      rw [← hk₂]
      exact congrArg (k ≫ ·) (map_map_hom_eq hcd'.symm W)
    exact (unitGroupOn hG h₀ (e'₁ ≫ ε')).app_map (W := (Scheme.Etale.map e').obj ((Scheme.Etale.map d').obj W))
      (W' := (Scheme.Etale.map e₂').obj ((Scheme.Etale.map c').obj W)) (V := (Scheme.Etale.map a').obj V) k hk₃
      (mapSwapIso hcd'.symm W).hom k hk₂ (Category.comp_id k) g
  exact ⟨Y₃, X₃, d, inferInstance, d', inferInstance, f₃, hsq₅, P₃, Y'₂, X'₂, a, inferInstance, b₃, hb₃d, a', inferInstance, f'₂, hsq₄, b'₃,
    hb₃f, hb'₃d, hy', ⟨torsorInverseImageMapOfSectionMap hG₁ hb'₃d Θ₃ hΘ₃⟩⟩

/-- XIII §1: cohomological properness in dimension `≤ 1` passes to the schemes étale over `Y`. -/
theorem IsCohomologicallyProperLEOneGroup.restrict (H : IsCohomologicallyProperLEOneGroup s f hG) (hsq : IsPullback e' f₁ f e) :
    IsCohomologicallyProperLEOneGroup (e ≫ s) f₁ (isSheaf_restrictGroup hG e') :=
  ⟨H.1.restrict hsq, H.2.restrict hsq⟩

end Restrict

section Base

variable {S S₁ X Y : Scheme.{u}} {f : X ⟶ Y} {F : Sheaf X.smallEtaleTopology (Type u)}

/-- XIII §1: for `S₁` étale over `S` and `Y` over `S₁`, cohomological properness in dimension `≤ 0` relative to `S` implies the same relative
to `S₁`. -/
theorem IsCohomologicallyProperLEZero.of_comp_etale_base {s₁ : Y ⟶ S₁} {σ : S₁ ⟶ S} [Etale σ]
    (H : IsCohomologicallyProperLEZero (s₁ ≫ σ) f F) : IsCohomologicallyProperLEZero s₁ f F := by
  intro S' Y' X' t s' g h f' hY hX
  have hσ : g ≫ s₁ ≫ σ = s' ≫ t ≫ σ := by rw [← Category.assoc, hY.w, Category.assoc]
  have h₁ : pullback.lift g s' hσ = hY.isoPullback.hom ≫ pullback.mapDesc s₁ t σ := by
    apply pullback.hom_ext
    · rw [pullback.lift_fst, Category.assoc, pullback.lift_fst, Category.comp_id, hY.isoPullback_hom_fst]
    · rw [pullback.lift_snd, Category.assoc, pullback.lift_snd, Category.comp_id, hY.isoPullback_hom_snd]
  have h₂ : Etale (pullback.mapDesc s₁ t σ) :=
    MorphismProperty.of_isPullback (P := @Etale) (pullback_map_diagonal_isPullback s₁ t σ) inferInstance
  have het : Etale (pullback.lift g s' hσ) := by
    rw [h₁]
    infer_instance
  exact H.isIso_of_etale hσ hX

end Base

end SGA.SGA1.ExposeXIII
