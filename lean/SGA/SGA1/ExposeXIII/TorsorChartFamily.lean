/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.ProperComposition

/-!
# SGA 1, Exposé XIII, 1.8: charts of one torsor

The proof of XIII 1.8 describes a torsor `P'` near each point by a chart. `exists_hasInverseTorsor_of_isProper` asks that the sheaves of maps of all torsors commute with the
change of base. For tame torsors (XIII 2.7) this is known only for maps between tame torsors. So here the condition is asked only for the torsors which occur in the charts of `P'`.
The proofs are the same.

* `exists_torsorChart_iso_of_homOver`: the torsor of the chart is the given torsor.
* `exists_oneCocycle_of_family`, `exists_compatibleCharts_of_family`: the cocycle of a family of charts, and charts with trivial transitions.
* `exists_hasInverseTorsor_of_isProper_of_family`: XIII 1.8 for the torsor `P'`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite
open AlgebraicGeometry.Scheme (SectionMap section_eq_of_local existsUnique_section_of_cover IsIndFiniteGroup etalePullbackGroup etaleRestrictTorsor)

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace SGA.SGA1.ExposeXIII

section Chart

variable {X X' Y Y' : Scheme.{u}} {f : X ⟶ Y} {f' : X' ⟶ Y'} {m : X' ⟶ X} {k : Y' ⟶ Y} {w : m ≫ f = f' ≫ k}
  {F G : X.Etaleᵒᵖ ⥤ GrpCat.{u}} {φ : F ⟶ G} {hG : Presieve.IsSheaf X.smallEtaleTopology (G ⋙ forget GrpCat)}
  {A : Sheaf X.smallEtaleTopology (Type u)} {π : (Torsor.trivial X.smallEtaleTopology G hG).obj ⟶ A.obj}
  {F' : X'.Etaleᵒᵖ ⥤ GrpCat.{u}} {Φ : SectionMap m (F ⋙ forget GrpCat) (F' ⋙ forget GrpCat)} {P' : Torsor X'.smallEtaleTopology F'}
  {N : Y'.Etale} {V : Y.Etale} {n : N.left ⟶ V.left} {hn : n ≫ V.hom = N.hom ≫ k}

/-- A torsor `R` under `F` with an equivariant map to `G` and a map to `P'` gives a chart of `P'`, and `R` is the torsor of the chart. -/
theorem exists_torsorChart_iso_of_homOver (hA : Torsor.IsQuotient φ (Torsor.trivial X.smallEtaleTopology G hG) A π) (hφ : ∀ U, Function.Injective (φ.app U))
    (R : Torsor ((Scheme.Etale.pullback f).obj V).left.smallEtaleTopology (restrictGroup F ((Scheme.Etale.pullback f).obj V).hom))
    (Θ : SectionMap (SectionMap.directImageMap w n hn) R.obj (Scheme.etaleRestrictTorsor ((Scheme.Etale.pullback f').obj N).hom P').obj)
    (hΘ : SectionMap.IsEquivariant (G := restrictGroup F ((Scheme.Etale.pullback f).obj V).hom) (G' := restrictGroup F' ((Scheme.Etale.pullback f').obj N).hom)
      (P := R) (P' := Scheme.etaleRestrictTorsor ((Scheme.Etale.pullback f').obj N).hom P')
      (Φ.restrict ((Scheme.Etale.pullback f).obj V).hom ((Scheme.Etale.pullback f').obj N).hom (SectionMap.directImageMap w n hn)
        (SectionMap.directImageMap_hom w n hn)) Θ)
    (ι : Torsor.HomOver (Functor.whiskerLeft (Scheme.Etale.map ((Scheme.Etale.pullback f).obj V).hom).op φ) R
      (Scheme.etaleRestrictTorsor ((Scheme.Etale.pullback f).obj V).hom (Torsor.trivial X.smallEtaleTopology G hG))) :
    ∃ e : A.obj.obj (op ((Scheme.Etale.pullback f).obj V)), Nonempty (TorsorChart w φ π Φ P' n hn e) ∧ Nonempty (R ≅ chartTorsor hA hφ e) := by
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
  -- the torsor of the chart
  let T : R ⟶ chartTorsor hA hφ e :=
    { hom :=
        { app := fun K ↦ ↾fun x ↦ chartMk hA hφ (K := K.unop) (ι.hom.app K x) ((hP K x).trans (he K.unop))
          naturality := fun K K' a ↦ ConcreteCategory.hom_ext _ _ fun x ↦ Subtype.ext (NatTrans.naturality_apply ι.hom a x) }
      map_smul := fun K g x ↦ Subtype.ext (ι.map_smul K g x) }
  refine ⟨e, ⟨⟨val, fun b b' s₁ t₁ hs₁ ht₁ hst x hx hx' ↦ ?_, fun b g x hx hx' ↦ ?_⟩⟩, ⟨@asIso _ _ _ _ T (Torsor.isIso T)⟩⟩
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

section Translate

variable {X Y : Scheme.{u}} {f : X ⟶ Y} {F G : X.Etaleᵒᵖ ⥤ GrpCat.{u}} {φ : F ⟶ G} {hG : Presieve.IsSheaf X.smallEtaleTopology (G ⋙ forget GrpCat)}
  {A : Sheaf X.smallEtaleTopology (Type u)} {π : (Torsor.trivial X.smallEtaleTopology G hG).obj ⟶ A.obj}
  (hA : Torsor.IsQuotient φ (Torsor.trivial X.smallEtaleTopology G hG) A π) (hφ : ∀ U, Function.Injective (φ.app U)) {V : Y.Etale}
  {e e' : A.obj.obj (op ((Scheme.Etale.pullback f).obj V))} {y : G.obj (op ((Scheme.Etale.pullback f).obj V))}

/-- The translation of a section of `G/F` by a section of `G` does not change its torsor. -/
theorem nonempty_chartTorsor_translate_iso (he' : ∀ ⦃K : X.Etale⦄ (κ : K ⟶ (Scheme.Etale.pullback f).obj V) (x : G.obj (op K)),
      quo π x = A.obj.map κ.op e ↔ quo π (x * G.map κ.op y) = A.obj.map κ.op e') : Nonempty (chartTorsor hA hφ e ≅ chartTorsor hA hφ e') := by
  let E := (Scheme.Etale.pullback f).obj V
  have hK {K K' : E.left.Etale} (a : K' ⟶ K) : (Scheme.Etale.map E.hom).map a ≫ overHom (E := E) K = overHom (E := E) K' :=
    MorphismProperty.Over.Hom.ext (MorphismProperty.Over.w a)
  let T : chartTorsor hA hφ e ⟶ chartTorsor hA hφ e' :=
    { hom :=
        { app := fun K ↦ ↾fun x ↦ chartMk hA hφ (K := K.unop) (chartVal hA hφ x * G.map (overHom (E := E) K.unop).op y)
            ((he' (overHom (E := E) K.unop) (chartVal hA hφ x)).1 (quo_chartVal hA hφ x))
          naturality := fun K K' b ↦ ConcreteCategory.hom_ext _ _ fun x ↦ Subtype.ext (by
            change G.map ((Scheme.Etale.map E.hom).map b.unop).op (chartVal hA hφ x) * G.map (overHom (E := E) K'.unop).op y =
              G.map ((Scheme.Etale.map E.hom).map b.unop).op (chartVal hA hφ x * G.map (overHom (E := E) K.unop).op y)
            rw [map_mul, ← Functor.map_comp_apply, ← op_comp, hK]) }
      map_smul := fun K g x ↦ Subtype.ext (by
        change φ.app (op ((Scheme.Etale.map E.hom).obj K.unop)) g * chartVal hA hφ x * G.map (overHom (E := E) K.unop).op y =
          φ.app (op ((Scheme.Etale.map E.hom).obj K.unop)) g * (chartVal hA hφ x * G.map (overHom (E := E) K.unop).op y)
        rw [mul_assoc]) }
  exact ⟨@asIso _ _ _ _ T (Torsor.isIso T)⟩

end Translate

section Family

variable {X X' Y Y' : Scheme.{u}} {f : X ⟶ Y} {f' : X' ⟶ Y'} {m : X' ⟶ X} {k : Y' ⟶ Y} {w : m ≫ f = f' ≫ k}
  {F G : X.Etaleᵒᵖ ⥤ GrpCat.{u}} {φ : F ⟶ G} {hG : Presieve.IsSheaf X.smallEtaleTopology (G ⋙ forget GrpCat)}
  {A : Sheaf X.smallEtaleTopology (Type u)} {π : (Torsor.trivial X.smallEtaleTopology G hG).obj ⟶ A.obj}
  {F' : X'.Etaleᵒᵖ ⥤ GrpCat.{u}} {Φ : SectionMap m (F ⋙ forget GrpCat) (F' ⋙ forget GrpCat)} {P' : Torsor X'.smallEtaleTopology F'}

section Cocycle

variable {I : Type u} {N : I → Y'.Etale} {V : I → Y.Etale} {n : ∀ i, (N i).left ⟶ (V i).left} {hn : ∀ i, n i ≫ (V i).hom = (N i).hom ≫ k}
  {e : ∀ i, A.obj.obj (op ((Scheme.Etale.pullback f).obj (V i)))} (θ : ∀ i, TorsorChart w φ π Φ P' (n i) (hn i) (e i))

variable {θ} (hA : Torsor.IsQuotient φ (Torsor.trivial X.smallEtaleTopology G hG) A π) (hφ : ∀ U, Function.Injective (φ.app U))
  (HΦ : Φ.IsInverseImage) (hΦ : Φ.IsGroupMap)
  (HB : ∀ (i j : I) {N₁ : Y'.Etale} {V₁ : Y.Etale} (n₁ : N₁.left ⟶ V₁.left) (hn₁ : n₁ ≫ V₁.hom = N₁.hom ≫ k) (a : V₁ ⟶ V i) (a' : V₁ ⟶ V j),
    IsIso ((Scheme.etaleBaseChangeMap (SectionMap.directImageMap_fst w n₁ hn₁)).app (Torsor.homSheaf
      (chartTorsor hA hφ (A.obj.map ((Scheme.Etale.pullback f).map a).op (e i))) (chartTorsor hA hφ (A.obj.map ((Scheme.Etale.pullback f).map a').op (e j))))))

include hA hφ HΦ hΦ HB

/-- There is a transition near each point. -/
lemma exists_isTransitionOn_of_family (i j : I) {N₀ : Y'.Etale} (p : N₀ ⟶ N i) (q : N₀ ⟶ N j) (y : N₀.left) :
    ∃ (N₁ : Y'.Etale) (r : N₁ ⟶ N₀) (y₁ : N₁.left) (V₁ : Y.Etale) (a : V₁ ⟶ V i) (a' : V₁ ⟶ V j) (n₁ : N₁.left ⟶ V₁.left)
      (β : G.obj (op ((Scheme.Etale.pullback f).obj V₁))), r.left y₁ = y ∧ IsTransitionOn θ i j (r ≫ p) (r ≫ q) a a' n₁ β := by
  have h₁ : (p.left ≫ n i) ≫ (V i).hom = N₀.hom ≫ k := Scheme.Etale.comp_hom_eq p (hn i)
  have h₂ : (q.left ≫ n j) ≫ (V j).hom = N₀.hom ≫ k := Scheme.Etale.comp_hom_eq q (hn j)
  let l := Scheme.Etale.overProdLift _ h₁ _ h₂
  have hl := Scheme.Etale.overProdLift_hom _ h₁ _ h₂
  have hl₁ : l ≫ (Scheme.Etale.fibreFst (V i) (V j)).left = p.left ≫ n i := Scheme.Etale.overProdLift_fst _ h₁ _ h₂
  have hl₂ : l ≫ (Scheme.Etale.fibreSnd (V i) (V j)).left = q.left ≫ n j := Scheme.Etale.overProdLift_snd _ h₁ _ h₂
  have := HB i j l hl (Scheme.Etale.fibreFst (V i) (V j)) (Scheme.Etale.fibreSnd (V i) (V j))
  obtain ⟨N₁, r, V₁, a, n₁, hn₁, h, y₁, β, hy, hβ⟩ := TorsorChart.exists_isTransition hA hφ HΦ hΦ ((θ i).restrict (hn₁ := hl) p _ hl₁)
    ((θ j).restrict (hn₁ := hl) q _ hl₂) y
  have h₃ : n₁ ≫ (a ≫ Scheme.Etale.fibreFst (V i) (V j)).left = (r ≫ p).left ≫ n i := by
    change n₁ ≫ a.left ≫ _ = (r.left ≫ p.left) ≫ n i
    rw [reassoc_of% h, hl₁, Category.assoc]
  have h₄ : n₁ ≫ (a ≫ Scheme.Etale.fibreSnd (V i) (V j)).left = (r ≫ q).left ≫ n j := by
    change n₁ ≫ a.left ≫ _ = (r.left ≫ q.left) ≫ n j
    rw [reassoc_of% h, hl₂, Category.assoc]
  exact ⟨N₁, r, y₁, V₁, _, _, n₁, β, hy, hn₁, h₃, h₄, hβ.of_restrict_restrict _ rfl _ rfl _ rfl _ rfl h₃ h₄⟩

variable {B' : Y'.Etaleᵒᵖ ⥤ GrpCat.{u}} (hB' : Presieve.IsSheaf Y'.smallEtaleTopology (B' ⋙ forget GrpCat))
  {Ψ : SectionMap k (pushforwardGroup f G ⋙ forget GrpCat) (B' ⋙ forget GrpCat)} (HΨ : Ψ.IsInverseImage) (hΨ : Ψ.IsGroupMap)

include hB' in
/-- Two transitions have the same image in the inverse image of `f_* G`. -/
lemma IsTransitionOn.app_eq_of_family {i j : I} {N₁ : Y'.Etale} {p : N₁ ⟶ N i} {q : N₁ ⟶ N j} {V₁ V₂ : Y.Etale} {a : V₁ ⟶ V i} {a' : V₁ ⟶ V j}
    {c : V₂ ⟶ V i} {c' : V₂ ⟶ V j} {n₁ : N₁.left ⟶ V₁.left} {n₂ : N₁.left ⟶ V₂.left} {β : G.obj (op ((Scheme.Etale.pullback f).obj V₁))}
    {β₂ : G.obj (op ((Scheme.Etale.pullback f).obj V₂))} (hβ : IsTransitionOn θ i j p q a a' n₁ β) (hβ₂ : IsTransitionOn θ i j p q c c' n₂ β₂)
    (hn₁ : n₁ ≫ V₁.hom = N₁.hom ≫ k) (hn₂ : n₂ ≫ V₂.hom = N₁.hom ≫ k) : Ψ.gapp (G := pushforwardGroup f G) n₁ hn₁ β = Ψ.gapp (G := pushforwardGroup f G) n₂ hn₂ β₂ := by
  refine section_eq_of_local (PresheafOfGroups.toSheaf B' hB') fun y ↦ ?_
  have hn : n₁ ≫ (prodHom a a').left = n₂ ≫ (prodHom c c').left := by
    obtain ⟨_, h₁, h₂, -⟩ := hβ
    obtain ⟨_, h₃, h₄, -⟩ := hβ₂
    have E₁ : (prodHom a a').left ≫ (Scheme.Etale.fibreFst _ _).left = a.left := congrArg (fun r ↦ r.left) (prodHom_fst a a')
    have E₂ : (prodHom a a').left ≫ (Scheme.Etale.fibreSnd _ _).left = a'.left := congrArg (fun r ↦ r.left) (prodHom_snd a a')
    have E₃ : (prodHom c c').left ≫ (Scheme.Etale.fibreFst _ _).left = c.left := congrArg (fun r ↦ r.left) (prodHom_fst c c')
    have E₄ : (prodHom c c').left ≫ (Scheme.Etale.fibreSnd _ _).left = c'.left := congrArg (fun r ↦ r.left) (prodHom_snd c c')
    refine fibreProd_hom_ext ?_ ?_
    · rw [Category.assoc, Category.assoc, E₁, E₃, h₁, h₃]
    · rw [Category.assoc, Category.assoc, E₂, E₄, h₂, h₄]
  let V₃ := Scheme.Etale.fibreProdOver (prodHom a a') (prodHom c c')
  let u₁ : V₃ ⟶ V₁ := Scheme.Etale.overFst _ _
  let u₂ : V₃ ⟶ V₂ := Scheme.Etale.overSnd _ _
  let n₃ : N₁.left ⟶ V₃.left := Scheme.Etale.overLift n₁ n₂ hn
  have hn₃ : n₃ ≫ V₃.hom = N₁.hom ≫ k := Scheme.Etale.overLift_hom n₁ n₂ hn hn₂
  have hu : u₁ ≫ prodHom a a' = u₂ ≫ prodHom c c' := Scheme.Etale.over_condition _ _
  have hu₁ : u₂ ≫ c = u₁ ≫ a := by rw [← prodHom_fst a a', ← prodHom_fst c c', reassoc_of% hu]
  have hu₂ : u₂ ≫ c' = u₁ ≫ a' := by rw [← prodHom_snd a a', ← prodHom_snd c c', reassoc_of% hu]
  have hnu₁ : n₃ ≫ u₁.left = n₁ := Scheme.Etale.overLift_fst n₁ n₂ hn
  have hnu₂ : n₃ ≫ u₂.left = n₂ := Scheme.Etale.overLift_snd n₁ n₂ hn
  obtain ⟨_, h₁, h₂, t₁⟩ := hβ.restrict (𝟙 N₁) u₁ n₃ hn₃ (hnu₁.trans (Category.id_comp _).symm) (u₁ ≫ a) rfl (u₁ ≫ a') rfl
  obtain ⟨_, h₃, h₄, t₂⟩ := hβ₂.restrict (𝟙 N₁) u₂ n₃ hn₃ (hnu₂.trans (Category.id_comp _).symm) (u₁ ≫ a) hu₁ (u₁ ≫ a') hu₂
  have := HB i j n₃ hn₃ (u₁ ≫ a) (u₁ ≫ a')
  obtain ⟨V₄, b, v, hv, hb⟩ := TorsorChart.IsTransition.exists_map_eq hA hφ HΦ hΦ t₁ t₂ y
  obtain ⟨N₄, r, n₄, y₄, hn₄, hr, hy, -⟩ := Scheme.Etale.exists_lift_of_apply_eq n₃ hn₃ b y v hv
  refine ⟨N₄, r, y₄, hy, ?_⟩
  have hb₁ : n₄ ≫ (b ≫ u₁).left = r.left ≫ n₁ := by
    change n₄ ≫ b.left ≫ u₁.left = _
    rw [reassoc_of% hr, hnu₁]
  have hb₂ : n₄ ≫ (b ≫ u₂).left = r.left ≫ n₂ := by
    change n₄ ≫ b.left ≫ u₂.left = _
    rw [reassoc_of% hr, hnu₂]
  have e₁ := Ψ.map_app_eq n₁ hn₁ r (b ≫ u₁) n₄ hn₄ hb₁ β
  have e₂ := Ψ.map_app_eq n₂ hn₂ r (b ≫ u₂) n₄ hn₄ hb₂ β₂
  refine e₁.trans (Eq.trans ?_ e₂.symm)
  refine congrArg (Ψ.app n₄ hn₄) ?_
  have e₃ {V₅ : Y.Etale} (u : V₃ ⟶ V₅) (z : G.obj (op ((Scheme.Etale.pullback f).obj V₅))) : (pushforwardGroup f G).map (b ≫ u).op z =
      G.map ((Scheme.Etale.pullback f).map b).op (G.map ((Scheme.Etale.pullback f).map u).op z) := by
    rw [← Functor.map_comp_apply, ← op_comp, ← Functor.map_comp]
    rfl
  exact (e₃ u₁ β).trans (hb.trans (e₃ u₂ β₂).symm)

include hB' hΨ in
/-- The transitions of a family of charts give a cocycle with values in the inverse image of `f_* G`. -/
theorem exists_oneCocycle_of_family : ∃ γ : PresheafOfGroups.OneCocycle B' N, ∀ (i j : I) (N₁ : Y'.Etale) (p : N₁ ⟶ N i) (q : N₁ ⟶ N j) (V₁ : Y.Etale)
    (a : V₁ ⟶ V i) (a' : V₁ ⟶ V j) (n₁ : N₁.left ⟶ V₁.left) (hn₁ : n₁ ≫ V₁.hom = N₁.hom ≫ k) (β : G.obj (op ((Scheme.Etale.pullback f).obj V₁))),
      IsTransitionOn θ i j p q a a' n₁ β → γ.ev i j p q = Ψ.gapp (G := pushforwardGroup f G) n₁ hn₁ β := by
  let S := PresheafOfGroups.toSheaf B' hB'
  have key (i j : I) (N₀ : Y'.Etale) (p : N₀ ⟶ N i) (q : N₀ ⟶ N j) : ∃! x : B'.obj (op N₀), ∀ (N₁ : Y'.Etale) (r : N₁ ⟶ N₀) (V₁ : Y.Etale)
      (a : V₁ ⟶ V i) (a' : V₁ ⟶ V j) (n₁ : N₁.left ⟶ V₁.left) (hn₁ : n₁ ≫ V₁.hom = N₁.hom ≫ k) (β : G.obj (op ((Scheme.Etale.pullback f).obj V₁))),
        IsTransitionOn θ i j (r ≫ p) (r ≫ q) a a' n₁ β → B'.map r.op x = Ψ.gapp (G := pushforwardGroup f G) n₁ hn₁ β := by
    choose N₁ r y₁ V₁ a a' n₁ β hy hβ using exists_isTransitionOn_of_family (θ := θ) hA hφ HΦ hΦ HB i j p q
    have hn₁ (y : N₀.left) : n₁ y ≫ (V₁ y).hom = (N₁ y).hom ≫ k := (hβ y).choose
    -- the comparison of two transitions on a common refinement
    have hcomp {Z₁ Z₂ Z : Y'.Etale} {r₁ : Z₁ ⟶ N₀} {r₂ : Z₂ ⟶ N₀} {W₁ W₂ : Y.Etale} {d₁ : W₁ ⟶ V i} {d₁' : W₁ ⟶ V j} {d₂ : W₂ ⟶ V i} {d₂' : W₂ ⟶ V j}
        {l₁ : Z₁.left ⟶ W₁.left} {l₂ : Z₂.left ⟶ W₂.left} {β₁ : G.obj (op ((Scheme.Etale.pullback f).obj W₁))}
        {β₂ : G.obj (op ((Scheme.Etale.pullback f).obj W₂))} (h₁ : IsTransitionOn θ i j (r₁ ≫ p) (r₁ ≫ q) d₁ d₁' l₁ β₁)
        (h₂ : IsTransitionOn θ i j (r₂ ≫ p) (r₂ ≫ q) d₂ d₂' l₂ β₂) (hl₁ : l₁ ≫ W₁.hom = Z₁.hom ≫ k) (hl₂ : l₂ ≫ W₂.hom = Z₂.hom ≫ k)
        (u : Z ⟶ Z₁) (v : Z ⟶ Z₂) (huv : u ≫ r₁ = v ≫ r₂) :
        B'.map u.op (Ψ.gapp (G := pushforwardGroup f G) l₁ hl₁ β₁) = B'.map v.op (Ψ.gapp (G := pushforwardGroup f G) l₂ hl₂ β₂) := by
      have hid {W : Y.Etale} (z : G.obj (op ((Scheme.Etale.pullback f).obj W))) : G.map ((Scheme.Etale.pullback f).map (𝟙 W)).op z = z := by
        rw [CategoryTheory.Functor.map_id]
        exact map_id_op z
      have t₁ := h₁.restrict u (𝟙 W₁) (u.left ≫ l₁) (Scheme.Etale.comp_hom_eq u hl₁) (Category.comp_id _) d₁ (Category.id_comp _) d₁' (Category.id_comp _)
      have t₂ := h₂.restrict v (𝟙 W₂) (v.left ≫ l₂) (Scheme.Etale.comp_hom_eq v hl₂) (Category.comp_id _) d₂ (Category.id_comp _) d₂' (Category.id_comp _)
      rw [hid] at t₁ t₂
      rw [← Category.assoc, ← Category.assoc, huv] at t₁
      rw [← Category.assoc, ← Category.assoc] at t₂
      have e₁ := t₁.app_eq_of_family hA hφ HΦ hΦ HB hB' (Ψ := Ψ) t₂ (Scheme.Etale.comp_hom_eq u hl₁) (Scheme.Etale.comp_hom_eq v hl₂)
      exact (Ψ.map_app l₁ hl₁ u _ (Scheme.Etale.comp_hom_eq u hl₁) rfl β₁).trans
        (e₁.trans (Ψ.map_app l₂ hl₂ v _ (Scheme.Etale.comp_hom_eq v hl₂) rfl β₂).symm)
    obtain ⟨x, hx, hxu⟩ := existsUnique_section_of_cover S N₀ N₁ r (fun y ↦ ⟨y, y₁ y, hy y⟩)
      (fun y ↦ Ψ.gapp (G := pushforwardGroup f G) (n₁ y) (hn₁ y) (β y)) fun y y' Z u v huv ↦ hcomp (hβ y) (hβ y') (hn₁ y) (hn₁ y') u v huv
    refine ⟨x, fun Z rZ W d d' l hl β₀ hβ₀ ↦ section_eq_of_local S fun z ↦ ?_, fun x' hx' ↦ hxu x' fun y ↦ hx' _ _ _ _ _ _ (hn₁ y) _ (hβ y)⟩
    obtain ⟨t, ht₁, ht₂⟩ := Scheme.Etale.exists_over_point (a := r (rZ.left z)) (b := rZ) (y₁ _) z (hy _)
    refine ⟨_, Scheme.Etale.overSnd (r (rZ.left z)) rZ, t, ht₂, ?_⟩
    have hc := Scheme.Etale.over_condition (r (rZ.left z)) rZ
    have e₁ := hcomp (hβ (rZ.left z)) hβ₀ (hn₁ _) hl (Scheme.Etale.overFst (r (rZ.left z)) rZ) (Scheme.Etale.overSnd (r (rZ.left z)) rZ) hc
    refine Eq.trans ?_ e₁
    have e₂ : B'.map (r (rZ.left z)).op x = Ψ.gapp (G := pushforwardGroup f G) (n₁ (rZ.left z)) (hn₁ _) (β _) := hx (rZ.left z)
    rw [← e₂]
    change B'.map _ (B'.map _ x) = _
    rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp, hc]
  choose b hb hbu using key
  -- it is enough to compare near each point, on transitions
  have hloc (i j : I) {N₀ : Y'.Etale} (p : N₀ ⟶ N i) (q : N₀ ⟶ N j) {N₁ : Y'.Etale} (r : N₁ ⟶ N₀) : B'.map r.op (b i j N₀ p q) = b i j N₁ (r ≫ p) (r ≫ q) := by
    refine hbu i j N₁ _ _ _ fun N₂ r₂ V₂ a a' n₂ hn₂ β hβ ↦ ?_
    rw [← Functor.map_comp_apply, ← op_comp]
    rw [← Category.assoc, ← Category.assoc] at hβ
    exact hb i j N₀ p q N₂ (r₂ ≫ r) V₂ a a' n₂ hn₂ β hβ
  have hval (i j : I) (N₁ : Y'.Etale) (p : N₁ ⟶ N i) (q : N₁ ⟶ N j) (V₁ : Y.Etale) (a : V₁ ⟶ V i) (a' : V₁ ⟶ V j) (n₁ : N₁.left ⟶ V₁.left)
      (hn₁ : n₁ ≫ V₁.hom = N₁.hom ≫ k) (β : G.obj (op ((Scheme.Etale.pullback f).obj V₁))) (hβ : IsTransitionOn θ i j p q a a' n₁ β) :
      b i j N₁ p q = Ψ.gapp (G := pushforwardGroup f G) n₁ hn₁ β := by
    have h₁ := hb i j N₁ p q N₁ (𝟙 N₁) V₁ a a' n₁ hn₁ β (by rwa [Category.id_comp, Category.id_comp])
    rwa [op_id, Functor.map_id_apply] at h₁
  refine ⟨{ ev := fun i j N₀ p q ↦ b i j N₀ p q, ev_precomp := fun i j N₀ N₁ r p q ↦ hloc i j p q r, ev_trans := fun i j l N₀ p q t ↦ ?_ }, hval⟩
  refine section_eq_of_local S (V := N₀) fun y ↦ ?_
  obtain ⟨N₁, r, y₁, V₁, a, a', n₁, β, hy, hβ⟩ := exists_isTransitionOn_of_family (θ := θ) hA hφ HΦ hΦ HB i j p q y
  obtain ⟨N₂, r₂, y₂, V₂, c, c', n₂, β₂, hy₂, hβ₂⟩ := exists_isTransitionOn_of_family (θ := θ) hA hφ HΦ hΦ HB j l (r ≫ q) (r ≫ t) y₁
  have hn₁ : n₁ ≫ V₁.hom = N₁.hom ≫ k := hβ.choose
  have hn₂ : n₂ ≫ V₂.hom = N₂.hom ≫ k := hβ₂.choose
  have hna : n₁ ≫ a'.left = (r ≫ q).left ≫ n j := hβ.choose_spec.choose_spec.choose
  have hnc : n₂ ≫ c.left = (r₂ ≫ r ≫ q).left ≫ n j := hβ₂.choose_spec.choose
  -- the common part over `V j`
  let V₃ := Scheme.Etale.fibreProdOver a' c
  let u₁ : V₃ ⟶ V₁ := Scheme.Etale.overFst _ _
  let u₂ : V₃ ⟶ V₂ := Scheme.Etale.overSnd _ _
  have hu : u₁ ≫ a' = u₂ ≫ c := Scheme.Etale.over_condition _ _
  have hn : (r₂.left ≫ n₁) ≫ a'.left = n₂ ≫ c.left := by
    rw [Category.assoc, hna, hnc]
    exact (Category.assoc _ _ _).symm
  let n₃ : N₂.left ⟶ V₃.left := Scheme.Etale.overLift (r₂.left ≫ n₁) n₂ hn
  have hn₃ : n₃ ≫ V₃.hom = N₂.hom ≫ k := Scheme.Etale.overLift_hom _ n₂ hn hn₂
  have t₁ := hβ.restrict r₂ u₁ n₃ hn₃ (Scheme.Etale.overLift_fst _ n₂ hn) (u₁ ≫ a) rfl (u₁ ≫ a') rfl
  have t₂ := hβ₂.restrict (𝟙 N₂) u₂ n₃ hn₃ ((Scheme.Etale.overLift_snd _ n₂ hn).trans (Category.id_comp _).symm) (u₁ ≫ a') hu.symm (u₂ ≫ c') rfl
  rw [Category.id_comp, Category.id_comp] at t₂
  have t₃ : IsTransitionOn θ i l (r₂ ≫ r ≫ p) (r₂ ≫ r ≫ t) (u₁ ≫ a) (u₂ ≫ c') n₃
      (G.map ((Scheme.Etale.pullback f).map u₁).op β * G.map ((Scheme.Etale.pullback f).map u₂).op β₂) := by
    obtain ⟨_, h₁, h₂, s₁⟩ := t₁
    obtain ⟨_, h₃, h₄, s₂⟩ := t₂
    exact ⟨hn₃, h₁, h₄, s₁.mul s₂⟩
  refine ⟨N₂, r₂ ≫ r, y₂, ?_, ?_⟩
  · change (r₂.left ≫ r.left) y₂ = y
    rw [Scheme.Hom.comp_apply, hy₂, hy]
  · change B'.map (r₂ ≫ r).op (b i j N₀ p q * b j l N₀ q t) = B'.map (r₂ ≫ r).op (b i l N₀ p t)
    rw [map_mul, hloc, hloc, hloc, Category.assoc, Category.assoc, Category.assoc, hval _ _ _ _ _ _ _ _ _ hn₃ _ t₁, hval _ _ _ _ _ _ _ _ _ hn₃ _ t₂,
      hval _ _ _ _ _ _ _ _ _ hn₃ _ t₃]
    exact (hΨ n₃ hn₃ _ _).symm

include hA hφ HΦ hΦ HB HΨ hΨ in
/-- If the torsor of the cocycle of transitions has a section over `O`, the charts can be changed over `O` such that the transitions become `1`. -/
theorem exists_compatibleCharts_of_family (hN : Y'.smallEtaleTopology.CoversTop N) (hN' : ∀ y : Y', ∃ (i : I) (z : (N i).left), (N i).hom z = y)
    (γ : PresheafOfGroups.OneCocycle B' N) (hγ : ∀ (i j : I) (N₁ : Y'.Etale) (p : N₁ ⟶ N i) (q : N₁ ⟶ N j) (V₁ : Y.Etale)
      (a : V₁ ⟶ V i) (a' : V₁ ⟶ V j) (n₁ : N₁.left ⟶ V₁.left) (hn₁ : n₁ ≫ V₁.hom = N₁.hom ≫ k) (β : G.obj (op ((Scheme.Etale.pullback f).obj V₁))),
        IsTransitionOn θ i j p q a a' n₁ β → γ.ev i j p q = Ψ.gapp (G := pushforwardGroup f G) n₁ hn₁ β)
    {O : Y'.Etale} (t : (γ.torsor hB' hN).obj.obj (op O)) : ∃ ch : CompatibleCharts w φ π Φ P' O, ∀ j, ∃ (i : I) (a : ch.V j ⟶ V i),
      Nonempty (chartTorsor hA hφ (A.obj.map ((Scheme.Etale.pullback f).map a).op (e i)) ≅ chartTorsor hA hφ (ch.e j)) := by
  let T := γ.torsor hB' hN
  let s (i : I) := γ.torsorSection hB' hN i
  -- the coordinates of the section
  let M (i : I) : Y'.Etale := Scheme.Etale.fibreProd (N i) O
  let y (i : I) : B'.obj (op (M i)) := T.diff (T.obj.map (Scheme.Etale.fibreSnd (N i) O).op t) (T.obj.map (Scheme.Etale.fibreFst (N i) O).op (s i))
  have hy (i j : I) {Z : Y'.Etale} (p : Z ⟶ M i) (q : Z ⟶ M j) (hpq : p ≫ Scheme.Etale.fibreSnd (N i) O = q ≫ Scheme.Etale.fibreSnd (N j) O) :
      γ.ev i j (p ≫ Scheme.Etale.fibreFst (N i) O) (q ≫ Scheme.Etale.fibreFst (N j) O) * B'.map q.op (y j) = B'.map p.op (y i) := by
    rw [← γ.torsor_cocycle_ev hB' hN, Torsor.cocycle_ev]
    simp only [y]
    rw [T.map_diff, T.map_diff, ← Functor.map_comp_apply, ← Functor.map_comp_apply, ← Functor.map_comp_apply, ← Functor.map_comp_apply,
      ← op_comp, ← op_comp, ← op_comp, ← op_comp, hpq]
    exact T.diff_mul_diff _ _ _
  -- they come locally from sections of `f_* G`
  let J := Σ i, (M i).left
  have hloc (τ : J) := HΨ.exists_local (M τ.1) (y τ.1) τ.2
  choose Nτ r Vτ nτ hnτ yτ hr hyτ using hloc
  let W (τ : J) : Y.Etale := Scheme.Etale.fibreProd (V τ.1) (Vτ τ)
  have hl₁ (τ : J) : ((r τ ≫ Scheme.Etale.fibreFst (N τ.1) O).left ≫ n τ.1) ≫ (V τ.1).hom = (Nτ τ).hom ≫ k := Scheme.Etale.comp_hom_eq _ (hn τ.1)
  let l (τ : J) : (Nτ τ).left ⟶ (W τ).left := Scheme.Etale.overProdLift _ (hl₁ τ) _ (hnτ τ)
  have hl (τ : J) : l τ ≫ (W τ).hom = (Nτ τ).hom ≫ k := Scheme.Etale.overProdLift_hom _ (hl₁ τ) _ (hnτ τ)
  have hlf (τ : J) : l τ ≫ (Scheme.Etale.fibreFst (V τ.1) (Vτ τ)).left = (r τ ≫ Scheme.Etale.fibreFst (N τ.1) O).left ≫ n τ.1 :=
    Scheme.Etale.overProdLift_fst _ (hl₁ τ) _ (hnτ τ)
  have hls (τ : J) : l τ ≫ (Scheme.Etale.fibreSnd (V τ.1) (Vτ τ)).left = nτ τ := Scheme.Etale.overProdLift_snd _ (hl₁ τ) _ (hnτ τ)
  let x (τ : J) : G.obj (op ((Scheme.Etale.pullback f).obj (W τ))) := (pushforwardGroup f G).map (Scheme.Etale.fibreSnd (V τ.1) (Vτ τ)).op (yτ τ)
  have hx (τ : J) : B'.map (r τ).op (y τ.1) = Ψ.gapp (G := pushforwardGroup f G) (l τ) (hl τ) (x τ) :=
    (hyτ τ).trans (Ψ.app_map (l τ) (hl τ) (Scheme.Etale.fibreSnd (V τ.1) (Vτ τ)) (nτ τ) (hnτ τ) (hls τ) (yτ τ)).symm
  choose e' he' using fun τ : J ↦ TorsorChart.exists_quo_translate_iff hA
    (A.obj.map ((Scheme.Etale.pullback f).map (Scheme.Etale.fibreFst (V τ.1) (Vτ τ))).op (e τ.1)) (x τ)
  let θ₀ (τ : J) := (θ τ.1).restrict (hn₁ := hl τ) _ _ (hlf τ)
  let θ' (τ : J) : TorsorChart w φ π Φ P' (l τ) (hl τ) (e' τ) := (θ₀ τ).translate (he' τ)
  refine ⟨⟨J, Nτ, W, l, hl, e', θ', fun τ ↦ r τ ≫ Scheme.Etale.fibreSnd (N τ.1) O, ?_, fun z ↦ ?_⟩,
    fun τ ↦ ⟨τ.1, Scheme.Etale.fibreFst (V τ.1) (Vτ τ), nonempty_chartTorsor_translate_iso hA hφ (he' τ)⟩⟩
  · intro τ σ N₀ p q hpq z
    obtain ⟨N₁, r₁, z₁, V₁, a, a', n₁, β, hz₁, hβ⟩ := exists_isTransitionOn_of_family (θ := θ) hA hφ HΦ hΦ HB τ.1 σ.1
      ((p ≫ r τ) ≫ Scheme.Etale.fibreFst (N τ.1) O) ((q ≫ r σ) ≫ Scheme.Etale.fibreFst (N σ.1) O) z
    have hn₁ : n₁ ≫ V₁.hom = N₁.hom ≫ k := hβ.choose
    have hna : n₁ ≫ a.left = (r₁ ≫ (p ≫ r τ) ≫ Scheme.Etale.fibreFst (N τ.1) O).left ≫ n τ.1 := hβ.choose_spec.choose
    have hna' : n₁ ≫ a'.left = (r₁ ≫ (q ≫ r σ) ≫ Scheme.Etale.fibreFst (N σ.1) O).left ≫ n σ.1 := hβ.choose_spec.choose_spec.choose
    -- the common part of the étale schemes over `Y`
    let Va := Scheme.Etale.fibreProdOver a (Scheme.Etale.fibreFst (V τ.1) (Vτ τ))
    let ua : Va ⟶ V₁ := Scheme.Etale.overFst _ _
    let va : Va ⟶ W τ := Scheme.Etale.overSnd _ _
    have hua : ua ≫ a = va ≫ Scheme.Etale.fibreFst (V τ.1) (Vτ τ) := Scheme.Etale.over_condition _ _
    let V₂ := Scheme.Etale.fibreProdOver (ua ≫ a') (Scheme.Etale.fibreFst (V σ.1) (Vτ σ))
    let u : V₂ ⟶ Va := Scheme.Etale.overFst _ _
    let vσ : V₂ ⟶ W σ := Scheme.Etale.overSnd _ _
    have huσ : u ≫ ua ≫ a' = vσ ≫ Scheme.Etale.fibreFst (V σ.1) (Vτ σ) := Scheme.Etale.over_condition _ _
    have hna₂ : n₁ ≫ a.left = ((r₁ ≫ p).left ≫ l τ) ≫ (Scheme.Etale.fibreFst (V τ.1) (Vτ τ)).left := by
      refine hna.trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
      refine Eq.trans ?_ (congrArg ((r₁ ≫ p).left ≫ ·) (hlf τ)).symm
      change (r₁.left ≫ (p.left ≫ (r τ).left) ≫ _) ≫ _ = (r₁.left ≫ p.left) ≫ ((r τ).left ≫ _) ≫ _
      simp only [Category.assoc]
    let na : N₁.left ⟶ Va.left := Scheme.Etale.overLift _ _ hna₂
    have hna₃ : na ≫ ua.left = n₁ := Scheme.Etale.overLift_fst _ _ hna₂
    have hna₄ : na ≫ va.left = (r₁ ≫ p).left ≫ l τ := Scheme.Etale.overLift_snd _ _ hna₂
    have hnb : na ≫ (ua ≫ a').left = ((r₁ ≫ q).left ≫ l σ) ≫ (Scheme.Etale.fibreFst (V σ.1) (Vτ σ)).left := by
      change na ≫ ua.left ≫ a'.left = _
      rw [reassoc_of% hna₃]
      refine hna'.trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
      refine Eq.trans ?_ (congrArg ((r₁ ≫ q).left ≫ ·) (hlf σ)).symm
      change (r₁.left ≫ (q.left ≫ (r σ).left) ≫ _) ≫ _ = (r₁.left ≫ q.left) ≫ ((r σ).left ≫ _) ≫ _
      simp only [Category.assoc]
    let n₂ : N₁.left ⟶ V₂.left := Scheme.Etale.overLift _ _ hnb
    have hn₂u : n₂ ≫ u.left = na := Scheme.Etale.overLift_fst _ _ hnb
    have hn₂σ : n₂ ≫ vσ.left = (r₁ ≫ q).left ≫ l σ := Scheme.Etale.overLift_snd _ _ hnb
    have hn₂ : n₂ ≫ V₂.hom = N₁.hom ≫ k := Scheme.Etale.overLift_hom _ _ hnb (Scheme.Etale.comp_hom_eq (r₁ ≫ q) (hl σ))
    have hn₂τ : n₂ ≫ (u ≫ va).left = (r₁ ≫ p).left ≫ l τ := by
      change n₂ ≫ u.left ≫ va.left = _
      rw [reassoc_of% hn₂u, hna₄]
    have hn₂₁ : n₂ ≫ (u ≫ ua).left = (𝟙 N₁ : N₁ ⟶ N₁).left ≫ n₁ := by
      change n₂ ≫ u.left ≫ ua.left = 𝟙 _ ≫ n₁
      rw [reassoc_of% hn₂u, hna₃, Category.id_comp]
    -- the relation between the three sections
    have t₀ := hβ.restrict (𝟙 N₁) (u ≫ ua) n₂ hn₂ hn₂₁ _ rfl _ rfl
    rw [Category.id_comp, Category.id_comp] at t₀
    have e₁ := hγ _ _ _ _ _ _ _ _ _ hn₂ _ t₀
    have e₂ := hy τ.1 σ.1 (r₁ ≫ p ≫ r τ) (r₁ ≫ q ≫ r σ) (by
      simp only [Category.assoc]
      rw [hpq])
    have e₃ : B'.map (r₁ ≫ p ≫ r τ).op (y τ.1) = Ψ.gapp (G := pushforwardGroup f G) n₂ hn₂ ((pushforwardGroup f G).map (u ≫ va).op (x τ)) := by
      refine Eq.trans ?_ (Ψ.map_app_eq (l τ) (hl τ) (r₁ ≫ p) (u ≫ va) n₂ hn₂ hn₂τ (x τ))
      refine Eq.trans ?_ (congrArg (B'.map (r₁ ≫ p).op) (hx τ))
      rw [← Functor.map_comp_apply, ← op_comp, Category.assoc]
    have e₄ : B'.map (r₁ ≫ q ≫ r σ).op (y σ.1) = Ψ.gapp (G := pushforwardGroup f G) n₂ hn₂ ((pushforwardGroup f G).map vσ.op (x σ)) := by
      refine Eq.trans ?_ (Ψ.map_app_eq (l σ) (hl σ) (r₁ ≫ q) vσ n₂ hn₂ hn₂σ (x σ))
      refine Eq.trans ?_ (congrArg (B'.map (r₁ ≫ q).op) (hx σ))
      rw [← Functor.map_comp_apply, ← op_comp, Category.assoc]
    have e₅ : Ψ.gapp (G := pushforwardGroup f G) n₂ hn₂ ((pushforwardGroup f G).map (u ≫ ua).op β * (pushforwardGroup f G).map vσ.op (x σ)) =
        Ψ.gapp (G := pushforwardGroup f G) n₂ hn₂ ((pushforwardGroup f G).map (u ≫ va).op (x τ)) := by
      rw [hΨ, ← e₃, ← e₂, ← e₄]
      refine congrArg (· * _) (e₁.symm.trans ?_)
      simp only [Category.assoc]
    obtain ⟨N₃, r₃, V₃, b, n₃, z₃, hn₃, hnb₃, hz₃, e₆⟩ := HΨ.exists_map_eq e₅ z₁
    -- the conclusion
    have h₁ : n₃ ≫ (b ≫ u ≫ va).left = ((r₃ ≫ r₁) ≫ p).left ≫ l τ := by
      change n₃ ≫ b.left ≫ (u ≫ va).left = ((r₃.left ≫ r₁.left) ≫ p.left) ≫ l τ
      rw [reassoc_of% hnb₃, hn₂τ, Category.assoc, Category.assoc]
      exact congrArg (r₃.left ≫ ·) (Category.assoc _ _ _)
    have h₂ : n₃ ≫ (b ≫ vσ).left = ((r₃ ≫ r₁) ≫ q).left ≫ l σ := by
      change n₃ ≫ b.left ≫ vσ.left = ((r₃.left ≫ r₁.left) ≫ q.left) ≫ l σ
      rw [reassoc_of% hnb₃, hn₂σ, Category.assoc, Category.assoc]
      exact congrArg (r₃.left ≫ ·) (Category.assoc _ _ _)
    have h₃ : n₃ ≫ (b ≫ u ≫ ua).left = r₃.left ≫ n₁ := by
      change n₃ ≫ b.left ≫ (u ≫ ua).left = _
      rw [reassoc_of% hnb₃, hn₂₁]
      exact congrArg (r₃.left ≫ ·) (Category.id_comp n₁)
    obtain ⟨_, k₁, k₂, t₃⟩ := hβ.restrict r₃ (b ≫ u ≫ ua) n₃ hn₃ h₃ ((b ≫ u ≫ va) ≫ Scheme.Etale.fibreFst (V τ.1) (Vτ τ))
      (by simp only [Category.assoc, hua]) ((b ≫ vσ) ≫ Scheme.Etale.fibreFst (V σ.1) (Vτ σ)) (by simp only [Category.assoc, huσ])
    have t₁ := (TorsorChart.isTransition_translate_inv (θ₀ τ) (he' τ)).restrict (hn₁ := hn₃) ((r₃ ≫ r₁) ≫ p) (b ≫ u ≫ va) h₁
    have t₂ := ((θ τ.1).isTransition_restrict_restrict (hn₁ := hl τ) (hn₂ := hn₃) (h := hlf τ) (h₂ := h₁) (r₃ ≫ r₁ ≫ (p ≫ r τ) ≫ Scheme.Etale.fibreFst (N τ.1) O)
      (by simp only [Category.assoc]) _ rfl k₁).1
    have t₄ := ((θ σ.1).isTransition_restrict_restrict (hn₁ := hl σ) (hn₂ := hn₃) (h := hlf σ) (h₂ := h₂) (r₃ ≫ r₁ ≫ (q ≫ r σ) ≫ Scheme.Etale.fibreFst (N σ.1) O)
      (by simp only [Category.assoc]) _ rfl k₂).2
    have t₅ := (TorsorChart.isTransition_translate (θ₀ σ) (he' σ)).restrict (hn₁ := hn₃) ((r₃ ≫ r₁) ≫ q) (b ≫ vσ) h₂
    have t₆ := (((t₁.mul t₂).mul t₃).mul t₄).mul t₅
    refine ⟨N₃, r₃ ≫ r₁, z₃, V₃, b ≫ u ≫ va, b ≫ vσ, n₃, hn₃, h₁, h₂, ?_, ?_⟩
    · change (r₃.left ≫ r₁.left) z₃ = z
      rw [Scheme.Hom.comp_apply, hz₃, hz₁]
    · refine Eq.mp (congrArg _ ?_) t₆
      have e₇ : (pushforwardGroup f G).map (b ≫ u ≫ ua).op β * (pushforwardGroup f G).map (b ≫ vσ).op (x σ) =
          (pushforwardGroup f G).map (b ≫ u ≫ va).op (x τ) := by
        have e₈ : (pushforwardGroup f G).map b.op ((pushforwardGroup f G).map (u ≫ ua).op β * (pushforwardGroup f G).map vσ.op (x σ)) =
          (pushforwardGroup f G).map b.op ((pushforwardGroup f G).map (u ≫ va).op (x τ)) := e₆
        have hm {U₁ U₂ U₃ : Y.Etale} (c : U₁ ⟶ U₂) (d : U₂ ⟶ U₃) (z : (pushforwardGroup f G).obj (op U₃)) :
            (pushforwardGroup f G).map c.op ((pushforwardGroup f G).map d.op z) = (pushforwardGroup f G).map (c ≫ d).op z := by
          rw [← Functor.map_comp_apply, ← op_comp]
        rw [map_mul] at e₈
        refine (congrArg₂ (· * ·) (hm b (u ≫ ua) β) (hm b vσ (x σ))).symm.trans (e₈.trans ?_)
        exact hm b (u ≫ va) (x τ)
      rw [mul_one, mul_one, mul_assoc, map_inv, inv_mul_eq_one]
      exact e₇.symm
  · obtain ⟨i, z₀, hz₀⟩ := hN' (O.hom z)
    obtain ⟨z₁, hz₁, hz₁'⟩ := Scheme.Pullback.exists_preimage_pullback (f := (N i).hom) (g := O.hom) z₀ z hz₀
    obtain ⟨z₂, hz₂⟩ := hr ⟨i, z₁⟩
    refine ⟨⟨i, z₁⟩, z₂, ?_⟩
    change ((r ⟨i, z₁⟩).left ≫ (Scheme.Etale.fibreSnd (N i) O).left) z₂ = z
    rw [Scheme.Hom.comp_apply, hz₂]
    exact hz₁'

end Cocycle

end Family

section Restrict

variable {X Y : Scheme.{u}} (f : X ⟶ Y) {F : X.Etaleᵒᵖ ⥤ GrpCat.{u}} {V V₁ : Y.Etale} (a : V₁ ⟶ V)

/-- The map of the inverse images of étale schemes is étale. -/
instance etale_pullback_map_left : Etale ((Scheme.Etale.pullback f).map a).left := by
  have h₁ : ((Scheme.Etale.pullback f).map a).left ≫ ((Scheme.Etale.pullback f).obj V).hom = ((Scheme.Etale.pullback f).obj V₁).hom := MorphismProperty.Over.w _
  have h₂ : Etale (((Scheme.Etale.pullback f).map a).left ≫ ((Scheme.Etale.pullback f).obj V).hom) := by
    rw [h₁]
    infer_instance
  exact Etale.of_comp _ ((Scheme.Etale.pullback f).obj V).hom

/-- The restriction of a torsor, from the inverse image of `V` to the inverse image of `V₁`. -/
def restrictTorsorAlong (R : Torsor ((Scheme.Etale.pullback f).obj V).left.smallEtaleTopology (restrictGroup F ((Scheme.Etale.pullback f).obj V).hom)) :
    Torsor ((Scheme.Etale.pullback f).obj V₁).left.smallEtaleTopology (restrictGroup F ((Scheme.Etale.pullback f).obj V₁).hom) :=
  (etaleRestrictTorsor ((Scheme.Etale.pullback f).map a).left R).ofGroupHom
    (restrictGroupTwice F (MorphismProperty.Over.w ((Scheme.Etale.pullback f).map a))).hom

variable {f} {G : X.Etaleᵒᵖ ⥤ GrpCat.{u}} {φ : F ⟶ G} {hG : Presieve.IsSheaf X.smallEtaleTopology (G ⋙ forget GrpCat)}
  {A : Sheaf X.smallEtaleTopology (Type u)} {π : (Torsor.trivial X.smallEtaleTopology G hG).obj ⟶ A.obj}
  (hA : Torsor.IsQuotient φ (Torsor.trivial X.smallEtaleTopology G hG) A π) (hφ : ∀ U, Function.Injective (φ.app U))

/-- The torsor of the restriction of a section of `G/F` is the restriction of the torsor. -/
theorem nonempty_chartTorsor_map_iso (e : A.obj.obj (op ((Scheme.Etale.pullback f).obj V))) :
    Nonempty (chartTorsor hA hφ (A.obj.map ((Scheme.Etale.pullback f).map a).op e) ≅ restrictTorsorAlong f a (chartTorsor hA hφ e)) := by
  let E := (Scheme.Etale.pullback f).obj V
  let E₁ := (Scheme.Etale.pullback f).obj V₁
  let ρ : E₁ ⟶ E := (Scheme.Etale.pullback f).map a
  have hρ : ρ.left ≫ E.hom = E₁.hom := MorphismProperty.Over.w ρ
  let t (K : E₁.left.Etale) : (Scheme.Etale.map E.hom).obj ((Scheme.Etale.map ρ.left).obj K) ⟶ (Scheme.Etale.map E₁.hom).obj K :=
    MorphismProperty.Over.homMk (𝟙 _) (by
      refine (Category.id_comp _).trans ?_
      change K.hom ≫ E₁.hom = (K.hom ≫ ρ.left) ≫ E.hom
      rw [Category.assoc, hρ])
  have ht {K K' : E₁.left.Etale} (b : K' ⟶ K) : t K' ≫ (Scheme.Etale.map E₁.hom).map b = (Scheme.Etale.map E.hom).map ((Scheme.Etale.map ρ.left).map b) ≫ t K :=
    MorphismProperty.Over.Hom.ext ((Category.id_comp _).trans (Category.comp_id _).symm)
  have hmem (K : E₁.left.Etale) (x : (chartTorsor hA hφ (A.obj.map ρ.op e)).obj.obj (op K)) :
      quo π (G.map (t K).op (chartVal hA hφ x)) = A.obj.map (overHom (E := E) ((Scheme.Etale.map ρ.left).obj K)).op e := by
    rw [← map_quo, quo_chartVal, map_map_section, map_map_section]
    refine congrArg (fun r : _ ⟶ E ↦ A.obj.map r.op e) (MorphismProperty.Over.Hom.ext ?_)
    change 𝟙 _ ≫ K.hom ≫ ρ.left = K.hom ≫ ρ.left
    rw [Category.id_comp]
  let T : chartTorsor hA hφ (A.obj.map ρ.op e) ⟶ restrictTorsorAlong f a (chartTorsor hA hφ e) :=
    { hom :=
        { app := fun K ↦ ↾fun x ↦ chartMk hA hφ (K := (Scheme.Etale.map ρ.left).obj K.unop) (G.map (t K.unop).op (chartVal hA hφ x)) (hmem K.unop x)
          naturality := fun K K' b ↦ ConcreteCategory.hom_ext _ _ fun x ↦ Subtype.ext (by
            change G.map (t K'.unop).op (G.map ((Scheme.Etale.map E₁.hom).map b.unop).op (chartVal hA hφ x)) =
              G.map ((Scheme.Etale.map E.hom).map ((Scheme.Etale.map ρ.left).map b.unop)).op (G.map (t K.unop).op (chartVal hA hφ x))
            rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp, ht]) }
      map_smul := fun K g x ↦ Subtype.ext (by
        change G.map (t K.unop).op (φ.app (op ((Scheme.Etale.map E₁.hom).obj K.unop)) g * chartVal hA hφ x) =
          φ.app (op ((Scheme.Etale.map E.hom).obj ((Scheme.Etale.map ρ.left).obj K.unop))) (F.map (t K.unop).op g) * G.map (t K.unop).op (chartVal hA hφ x)
        rw [map_mul, NatTrans.naturality_apply]) }
  exact ⟨@asIso _ _ _ _ T (Torsor.isIso T)⟩

end Restrict

section Main

variable {X Y Z X' Y' Z' : Scheme.{u}} {f : X ⟶ Y} {g : Y ⟶ Z} {c : Z' ⟶ Z} {k : Y' ⟶ Y} {g' : Y' ⟶ Z'} (hY : IsPullback k g' g c)
  {m : X' ⟶ X} {f' : X' ⟶ Y'} (w : m ≫ f = f' ≫ k) [IsAffine Z] [IsProper g] [QuasiCompact f] [QuasiSeparated f]
  {F : X.Etaleᵒᵖ ⥤ GrpCat.{u}} (hF : Presieve.IsSheaf X.smallEtaleTopology (F ⋙ forget GrpCat)) (hfin : IsIndFiniteGroup F)
  {F' : X'.Etaleᵒᵖ ⥤ GrpCat.{u}} {Φ : SectionMap m (F ⋙ forget GrpCat) (F' ⋙ forget GrpCat)} (HΦ : Φ.IsInverseImage) (hΦ : Φ.IsGroupMap)
  (P' : Torsor X'.smallEtaleTopology F')

include hY hF hfin HΦ hΦ in
/-- **XIII 1.8 in dimension `≤ 1`, over an affine base.** Let `g : Y ⟶ Z` be proper, `F` an ind-finite sheaf of groups on `X`, and `P'` a torsor on `X'` under the
inverse image `F'` of `F`. Suppose that, near each point of `Y'`, the torsor `P'` comes from a torsor of the class `C`, and that the base change maps of the sheaves of maps of torsors
are isomorphisms, for the torsors in a class `C` which is stable under isomorphisms and restrictions. Then, near each point of `Z'`, the torsor `P'` comes from a torsor `R` over the inverse image of some `Z₁` étale over `Z`. The
torsor `R` is in the class `C`, étale locally near each point of `Y'` over `Z₃`. -/
theorem exists_hasInverseTorsor_of_isProper_of_family
    (C : ∀ ⦃V : Y.Etale⦄, Torsor ((Scheme.Etale.pullback f).obj V).left.smallEtaleTopology (restrictGroup F ((Scheme.Etale.pullback f).obj V).hom) → Prop)
    (Ciso : ∀ ⦃V : Y.Etale⦄ (R R' : Torsor ((Scheme.Etale.pullback f).obj V).left.smallEtaleTopology (restrictGroup F ((Scheme.Etale.pullback f).obj V).hom)),
      (R ≅ R') → C R → C R')
    (Cres : ∀ ⦃V V₁ : Y.Etale⦄ (a : V₁ ⟶ V) (R : Torsor ((Scheme.Etale.pullback f).obj V).left.smallEtaleTopology (restrictGroup F ((Scheme.Etale.pullback f).obj V).hom)),
      C R → C (restrictTorsorAlong f a R))
    (H₀ : ∀ {N : Y'.Etale} {V : Y.Etale} (n : N.left ⟶ V.left) (hn : n ≫ V.hom = N.hom ≫ k)
      (P Q : Torsor ((Scheme.Etale.pullback f).obj V).left.smallEtaleTopology (restrictGroup F ((Scheme.Etale.pullback f).obj V).hom)), C P → C Q →
        IsIso ((Scheme.etaleBaseChangeMap (SectionMap.directImageMap_fst w n hn)).app (Torsor.homSheaf P Q)))
    (H₁ : ∀ y : Y', ∃ (N : Y'.Etale) (z : N.left) (V : Y.Etale) (n : N.left ⟶ V.left) (hn : n ≫ V.hom = N.hom ≫ k)
      (R : Torsor ((Scheme.Etale.pullback f).obj V).left.smallEtaleTopology (restrictGroup F ((Scheme.Etale.pullback f).obj V).hom)),
        N.hom z = y ∧ IsAffine V.left ∧ C R ∧ HasInverseTorsor w Φ P' n hn R) (z' : Z') :
    ∃ (Z₃ : Z'.Etale) (z₃ : Z₃.left) (Z₁ : Z.Etale) (l : Z₃.left ⟶ Z₁.left) (hl : l ≫ Z₁.hom = Z₃.hom ≫ c)
      (R : Torsor ((Scheme.Etale.pullback f).obj ((Scheme.Etale.pullback g).obj Z₁)).left.smallEtaleTopology
        (restrictGroup F ((Scheme.Etale.pullback f).obj ((Scheme.Etale.pullback g).obj Z₁)).hom)),
      Z₃.hom z₃ = z' ∧ HasInverseTorsor w Φ P' (N := (Scheme.Etale.pullback g').obj Z₃) (V := (Scheme.Etale.pullback g).obj Z₁)
        (SectionMap.directImageMap hY.w l hl) (SectionMap.directImageMap_hom hY.w l hl) R ∧
        ∀ y : ((Scheme.Etale.pullback g').obj Z₃).left, ∃ (V₃ : Y.Etale) (d : V₃ ⟶ (Scheme.Etale.pullback g).obj Z₁) (v : V₃.left),
          d.left v = SectionMap.directImageMap hY.w l hl y ∧ C (restrictTorsorAlong f d R) := by
  have hYc : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace g
  have hXc : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have hYs : QuasiSeparatedSpace Y := quasiSeparatedSpace_of_quasiSeparated g
  have hXs : QuasiSeparatedSpace X := quasiSeparatedSpace_of_quasiSeparated f
  -- the product of geometric points
  obtain ⟨Λ, hΛa, u, hu, hΛ⟩ := Scheme.exists_surjective_isPointwiseSepClosed X
  have hΛY : IsAffineHom (u ≫ f) := by
    have : IsAffineHom ((u ≫ f) ≫ g) := inferInstance
    exact IsAffineHom.of_comp (u ≫ f) g
  have huq : QuasiCompact u := inferInstance
  let F₁ := etalePullbackGroup u hF
  have hF₁ := Scheme.isSheaf_etalePullbackGroup u hF
  let G := godementGroup u hF
  have hG := isSheaf_godementGroup u hF
  let φ : F ⟶ G := toGodementGroup u hF
  have hφ := injective_toGodementGroup u hF
  obtain ⟨A, π, hA⟩ := (Torsor.trivial X.smallEtaleTopology G hG).exists_isQuotient (φ := φ) hφ hF
  -- the charts
  have hchart (y : Y') : ∃ (N : Y'.Etale) (z : N.left) (V : Y.Etale) (n : N.left ⟶ V.left) (hn : n ≫ V.hom = N.hom ≫ k)
      (e : A.obj.obj (op ((Scheme.Etale.pullback f).obj V))), N.hom z = y ∧ Nonempty (TorsorChart w φ π Φ P' n hn e) ∧ C (chartTorsor hA hφ e) := by
    obtain ⟨N, z, V, n, hn, R, hz, hV, hR, Θ, hΘ⟩ := H₁ y
    have hVa : IsAffine (pullback V.hom (u ≫ f)) := by
      let vh : V.left ⟶ Y := V.hom
      have hV' : IsAffine V.left := hV
      have h₁ : IsAffineHom (pullback.fst vh (u ≫ f)) :=
        MorphismProperty.of_isPullback (P := @IsAffineHom) (IsPullback.of_hasPullback vh (u ≫ f)).flip hΛY
      exact isAffine_of_isAffineHom (pullback.fst vh (u ≫ f))
    have hMa := isAffine_pullback_pullback_of_isAffine (f := f) (u := u) V
    obtain ⟨ι⟩ := exists_homOver_godementGroup (u := u) (hF := hF) (E := (Scheme.Etale.pullback f).obj V) R (hΛ _ hMa)
    obtain ⟨e, θ, ⟨iR⟩⟩ := exists_torsorChart_iso_of_homOver hA hφ R Θ hΘ ι
    exact ⟨N, z, V, n, hn, e, hz, θ, Ciso _ _ iR hR⟩
  choose N z V n hn e hz hθ hC using hchart
  let θ (y : Y') : TorsorChart w φ π Φ P' (n y) (hn y) (e y) := (hθ y).some
  have hC' (y : Y') {V₁ : Y.Etale} (a : V₁ ⟶ V y) : C (chartTorsor hA hφ (A.obj.map ((Scheme.Etale.pullback f).map a).op (e y))) := by
    obtain ⟨i⟩ := nonempty_chartTorsor_map_iso a hA hφ (e y)
    exact Ciso _ _ i.symm (Cres a _ (hC y))
  have HB (i j : Y') {N₁ : Y'.Etale} {V₁ : Y.Etale} (n₁ : N₁.left ⟶ V₁.left) (hn₁ : n₁ ≫ V₁.hom = N₁.hom ≫ k) (a : V₁ ⟶ V i) (a' : V₁ ⟶ V j) :
      IsIso ((Scheme.etaleBaseChangeMap (SectionMap.directImageMap_fst w n₁ hn₁)).app (Torsor.homSheaf
        (chartTorsor hA hφ (A.obj.map ((Scheme.Etale.pullback f).map a).op (e i))) (chartTorsor hA hφ (A.obj.map ((Scheme.Etale.pullback f).map a').op (e j))))) :=
    H₀ n₁ hn₁ _ _ (hC' i a) (hC' j a')
  -- the sheaf of groups on `Y`
  let B := pushforwardGroup f G
  have hB : Presieve.IsSheaf Y.smallEtaleTopology (B ⋙ forget GrpCat) := isSheaf_pushforwardGroup hG f
  have hF₁fin : IsIndFiniteGroup F₁ := hfin.inverseImage (SectionMap.isInverseImage_unitGroup hF) (SectionMap.isGroupMap_unitGroup hF)
  have hGfin : IsIndFiniteGroup G := hF₁fin.pushforward hF₁ u
  have hBfin : IsIndFiniteGroup B := hGfin.pushforward hG f
  let B' := restrictGroup (etalePullbackGroup k hB) (𝟙 Y')
  have hB' : Presieve.IsSheaf Y'.smallEtaleTopology (B' ⋙ forget GrpCat) := isSheaf_restrictGroup (Scheme.isSheaf_etalePullbackGroup k hB) (𝟙 Y')
  let Ψ : SectionMap k (B ⋙ forget GrpCat) (B' ⋙ forget GrpCat) := (SectionMap.unitGroup k hB).restrictTarget (𝟙 Y') k (Category.id_comp k)
  have HΨ : Ψ.IsInverseImage := (SectionMap.isInverseImage_unitGroup hB).restrictTarget (𝟙 Y') k (Category.id_comp k)
  have hΨ : SectionMap.IsGroupMap (G := B) (G' := B') Ψ := (SectionMap.isGroupMap_unitGroup hB).restrictTarget (𝟙 Y') k (Category.id_comp k)
  obtain ⟨γ, hγ⟩ := exists_oneCocycle_of_family (θ := θ) hA hφ HΦ hΦ HB hB' hΨ
  have hcov (y : Y') : ∃ (i : Y') (t : (N i).left), (N i).hom t = y := ⟨y, z y, hz y⟩
  have hN : Y'.smallEtaleTopology.CoversTop N := by
    refine (GrothendieckTopology.coversTop_iff_of_isTerminal _ _ (Scheme.Etale.isTerminalTop Y') _).2 ((Scheme.mem_smallEtaleTopology_iff _ _).2 fun y ↦ ?_)
    have h₁ : ((Scheme.Etale.isTerminalTop Y').from (N y)).left = (N y).hom :=
      (Category.comp_id _).symm.trans (MorphismProperty.Over.w ((Scheme.Etale.isTerminalTop Y').from (N y)))
    exact ⟨N y, (Scheme.Etale.isTerminalTop Y').from (N y), z y, ⟨y, ⟨𝟙 _⟩⟩, (congr($h₁ (z y))).trans (hz y)⟩
  obtain ⟨Z₂, z₂, hz₂, ⟨t⟩⟩ := exists_section_of_torsor_pushforwardGroup hY hΛ hF₁ hB hBfin (γ.torsor hB' hN) z'
  obtain ⟨ch, hch⟩ := exists_compatibleCharts_of_family (θ := θ) hA hφ HΦ hΦ HB hB' HΨ hΨ hN hcov γ hγ t
  -- the sheaf of sets on `Y`
  let Es : Sheaf Y.smallEtaleTopology (Type u) := (Scheme.etalePushforward f).obj A
  let Ψs : SectionMap k Es.obj ((Scheme.etalePullback k).obj Es).obj := SectionMap.unitSheaf k Es
  have HΨs : Ψs.IsInverseImage := SectionMap.isInverseImage_unitSheaf k Es
  obtain ⟨ε₀, hε₀⟩ := exists_section_of_isCompatibleFamily (Ψ := Ψs) hA ch.compatible ch.covers
  have hiso : IsIso ((Scheme.etaleBaseChangeMap hY.w).app Es) :=
    isCohomologicallyProperLEZero_of_isProper' g Es (𝟙 Z) c (𝟙 Z') c k g' (IsPullback.of_vert_isIso ⟨by simp⟩) hY
  obtain ⟨Z₃, b, Z₁, l, hl, ε, ⟨z₃, hz₃⟩, hε⟩ := (HΨs.pushSquare hY.w).exists_local Z₂ ε₀ z₂
  obtain ⟨θs⟩ := exists_torsorChart_of_isCompatibleFamily (Ψ := Ψs) hA ch.compatible ch.covers HΨs hε₀ (b := (Scheme.Etale.pullback g').map b) (ε := ε)
    (hns := SectionMap.directImageMap_hom hY.w l hl) hε
  -- the torsor is in the class `C`, near each point over `Z₃`
  have key (y : ((Scheme.Etale.pullback g').obj Z₃).left) : ∃ (V₃ : Y.Etale) (d : V₃ ⟶ (Scheme.Etale.pullback g).obj Z₁) (v : V₃.left),
      d.left v = SectionMap.directImageMap hY.w l hl y ∧ C (restrictTorsorAlong f d (chartTorsor hA hφ ε)) := by
    let b' := (Scheme.Etale.pullback g').map b
    obtain ⟨j, z₀, hz₀⟩ := ch.covers (b'.left y)
    obtain ⟨w₀, hw₁, hw₂⟩ := Scheme.Etale.exists_over_point (a := ch.c j) (b := b') z₀ y hz₀
    let M := Scheme.Etale.fibreProdOver (ch.c j) b'
    let pM : M ⟶ ch.N j := Scheme.Etale.overFst _ _
    let qM : M ⟶ (Scheme.Etale.pullback g').obj Z₃ := Scheme.Etale.overSnd _ _
    have hpq : pM ≫ ch.c j = qM ≫ b' := Scheme.Etale.over_condition _ _
    let dI := SectionMap.directImageMap hY.w l hl
    have hdI : dI ≫ ((Scheme.Etale.pullback g).obj Z₁).hom = ((Scheme.Etale.pullback g').obj Z₃).hom ≫ k := SectionMap.directImageMap_hom hY.w l hl
    have h₁ : (pM.left ≫ ch.n j) ≫ (ch.V j).hom = M.hom ≫ k := Scheme.Etale.comp_hom_eq pM (ch.hn j)
    have h₂ : (qM.left ≫ dI) ≫ ((Scheme.Etale.pullback g).obj Z₁).hom = M.hom ≫ k := Scheme.Etale.comp_hom_eq qM hdI
    let nM := Scheme.Etale.overProdLift _ h₁ _ h₂
    have hnM := Scheme.Etale.overProdLift_hom _ h₁ _ h₂
    have hnM₁ : nM ≫ (Scheme.Etale.fibreFst (ch.V j) ((Scheme.Etale.pullback g).obj Z₁)).left = pM.left ≫ ch.n j := Scheme.Etale.overProdLift_fst _ h₁ _ h₂
    have hnM₂ : nM ≫ (Scheme.Etale.fibreSnd (ch.V j) ((Scheme.Etale.pullback g).obj Z₁)).left = qM.left ≫ dI := Scheme.Etale.overProdLift_snd _ h₁ _ h₂
    -- the two sections have the same image
    have e₁ : Ψs.app nM hnM (Es.obj.map (Scheme.Etale.fibreFst (ch.V j) ((Scheme.Etale.pullback g).obj Z₁)).op (ch.e j)) =
        ((Scheme.etalePullback k).obj Es).obj.map (pM ≫ ch.c j).op ε₀ := by
      rw [op_comp, Functor.map_comp_apply, hε₀ j]
      exact (Ψs.map_app_eq (ch.n j) (ch.hn j) pM (Scheme.Etale.fibreFst (ch.V j) ((Scheme.Etale.pullback g).obj Z₁)) nM hnM hnM₁ (ch.e j)).symm
    have e₂ : Ψs.app nM hnM (Es.obj.map (Scheme.Etale.fibreSnd (ch.V j) ((Scheme.Etale.pullback g).obj Z₁)).op ε) =
        ((Scheme.etalePullback k).obj Es).obj.map (qM ≫ b').op ε₀ := by
      rw [op_comp, Functor.map_comp_apply]
      refine (Ψs.map_app_eq dI hdI qM (Scheme.Etale.fibreSnd (ch.V j) ((Scheme.Etale.pullback g).obj Z₁)) nM hnM hnM₂ ε).symm.trans ?_
      exact congrArg (((Scheme.etalePullback k).obj Es).obj.map qM.op) hε.symm
    obtain ⟨N₃, r₃, V₃, c₃, n₃, z₃', hn₃, hnc₃, hz₃', e₃⟩ := HΨs.exists_map_eq
      (e₁.trans ((congrArg (fun r : M ⟶ _ ↦ ((Scheme.etalePullback k).obj Es).obj.map r.op ε₀) hpq).trans e₂.symm)) w₀
    refine ⟨V₃, c₃ ≫ Scheme.Etale.fibreSnd (ch.V j) ((Scheme.Etale.pullback g).obj Z₁), n₃ z₃', ?_, ?_⟩
    · have e₄ : n₃ ≫ c₃.left ≫ (Scheme.Etale.fibreSnd (ch.V j) ((Scheme.Etale.pullback g).obj Z₁)).left = r₃.left ≫ qM.left ≫ dI := by
        rw [reassoc_of% hnc₃, hnM₂]
      have e₅ := congr($e₄ z₃')
      have e₆ : (r₃.left ≫ qM.left ≫ dI) z₃' = dI y := by
        refine (Scheme.Hom.comp_apply r₃.left (qM.left ≫ dI) z₃').trans ?_
        rw [hz₃']
        exact (Scheme.Hom.comp_apply qM.left dI w₀).trans (congrArg dI hw₂)
      exact (Scheme.Hom.comp_apply n₃ _ z₃').symm.trans (e₅.trans e₆)
    · obtain ⟨i, a, ⟨iC⟩⟩ := hch j
      have hCj : C (chartTorsor hA hφ (ch.e j)) := Ciso _ _ iC (hC' i a)
      obtain ⟨i₁⟩ := nonempty_chartTorsor_map_iso (c₃ ≫ Scheme.Etale.fibreSnd (ch.V j) ((Scheme.Etale.pullback g).obj Z₁)) hA hφ ε
      obtain ⟨i₂⟩ := nonempty_chartTorsor_map_iso (c₃ ≫ Scheme.Etale.fibreFst (ch.V j) ((Scheme.Etale.pullback g).obj Z₁)) hA hφ (ch.e j)
      have e₇ : A.obj.map ((Scheme.Etale.pullback f).map (c₃ ≫ Scheme.Etale.fibreSnd (ch.V j) ((Scheme.Etale.pullback g).obj Z₁))).op ε =
          A.obj.map ((Scheme.Etale.pullback f).map (c₃ ≫ Scheme.Etale.fibreFst (ch.V j) ((Scheme.Etale.pullback g).obj Z₁))).op (ch.e j) := by
        rw [Functor.map_comp, Functor.map_comp, op_comp, op_comp, Functor.map_comp_apply, Functor.map_comp_apply]
        exact e₃.symm
      rw [e₇] at i₁
      exact Ciso _ _ i₁ (Ciso _ _ i₂.symm (Cres _ _ hCj))
  refine ⟨Z₃, z₃, Z₁, l, hl, chartTorsor hA hφ ε, ?_, ⟨θs.sectionMap hA hφ, θs.isEquivariant_sectionMap hA hφ⟩, fun y ↦ ?_⟩
  swap
  · exact key y
  have hb : b.left ≫ Z₂.hom = Z₃.hom := MorphismProperty.Over.w b
  refine (congr($hb.symm z₃)).trans ((Scheme.Hom.comp_apply _ _ _).trans ?_)
  rw [hz₃]
  exact hz₂

end Main

end SGA.SGA1.ExposeXIII
