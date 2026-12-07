/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA2.ExposeXIV.WeaklyEtaleOpenPart
import SGA.Foundations.Etale.WeaklyEtaleFibres

/-!
# SGA 2, XIV.1: étale depth of sheaves of sets, point by point

Let `U` be a retrocompact open subset of `X`, with complement `Y`, and `F` an étale sheaf of sets on `X`.

* `hasEtaleDepth_iff_strictLocalization` (XIV.1.1 1°, (i) ⇔ (iii)): `F` has étale `Y`-depth `≥ n` if and
  only if `Γ(X̄, F̄) → Γ(Ū, F̄)` is injective (`n ≥ 1`) and bijective (`n ≥ 2`) for the strict
  localizations `X̄` at the geometric points of `Y`.
* `HasEtaleDepthAt` (XIV.1.7): étale depth `≥ n` at a point.
* `hasEtaleDepth_iff_hasEtaleDepthAt` (XIV.1.8): the étale `Y`-depth is the infimum of the étale depths at
  the points of `Y`.

The proofs use only that the strict localizations are weakly étale over `X`, and that their rings are
strictly henselian. This is how the results are stated first.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry AlgebraicGeometry.Scheme IsLocalRing

namespace SGA.SGA2.ExposeXIV

-- As in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

variable {X : Scheme.{u}}

/-- The complement of the closed point of a local scheme. -/
def puncturedSpec (A : CommRingCat.{u}) [IsLocalRing A] : (Spec A).Opens :=
  ⟨{closedPoint A}ᶜ, (isClosed_singleton_closedPoint A).isOpen_compl⟩

theorem mem_puncturedSpec {A : CommRingCat.{u}} [IsLocalRing A] {z : Spec A} :
    z ∈ puncturedSpec A ↔ z ≠ closedPoint A := Iff.rfl

theorem le_puncturedSpec {A : CommRingCat.{u}} [IsLocalRing A] {V : (Spec A).Opens}
    (h : closedPoint A ∉ V) : V ≤ puncturedSpec A := by
  intro z hz hc
  rw [Set.mem_singleton_iff] at hc
  exact h (hc ▸ hz)

/-! ### Points of étale schemes -/

theorem isOpen_exists_map {W : X.Etale} (P : ∀ V : X.Etale, (V ⟶ W) → Prop) :
    IsOpen {w : W.left | ∃ (V : X.Etale) (a : V ⟶ W), P V a ∧ w ∈ Set.range a.left} := by
  have h : {w : W.left | ∃ (V : X.Etale) (a : V ⟶ W), P V a ∧ w ∈ Set.range a.left} =
      ⋃ (V : X.Etale) (a : V ⟶ W) (_ : P V a), Set.range a.left := by
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
  rw [h]
  refine isOpen_iUnion fun V ↦ isOpen_iUnion fun a ↦ isOpen_iUnion fun _ ↦ ?_
  have hV : Etale V.hom := V.prop
  have hW : Etale W.hom := W.prop
  have h₁ : Etale (a.left ≫ W.hom) := by rw [MorphismProperty.Over.w a]; exact hV
  have h₂ : Etale a.left := Etale.of_comp a.left W.hom
  exact a.left.isOpenMap.isOpen_range

/-- A nonempty closed subset of a scheme has a point which is not a specialization of another point of
the subset. -/
theorem exists_maximal_point {T : Scheme.{u}} {C : Set T} (hC : IsClosed C) (hne : C.Nonempty) :
    ∃ w ∈ C, ∀ w' ∈ C, w' ⤳ w → w' = w := by
  obtain ⟨z, hz⟩ := hne
  have hs : QuasiSober C := hC.isClosedEmbedding_subtypeVal.quasiSober
  let Z : Set C := irreducibleComponent ⟨z, hz⟩
  have hZ : IsIrreducible Z := isIrreducible_irreducibleComponent
  obtain ⟨g, hg⟩ := QuasiSober.sober hZ isClosed_irreducibleComponent
  refine ⟨g.1, g.2, fun w' hw' h ↦ ?_⟩
  let g' : C := ⟨w', hw'⟩
  have h₁ : g' ⤳ g := (Topology.IsInducing.subtypeVal.specializes_iff).1 h
  have h₂ : Z ⊆ closure {g'} := by
    rw [← hg.def]
    exact closure_minimal (Set.singleton_subset_iff.2 h₁.mem_closure) isClosed_closure
  have h₃ : closure {g'} = Z :=
    eq_irreducibleComponent isIrreducible_singleton.closure.isPreirreducible h₂
  have h₄ : g ⤳ g' := by
    rw [specializes_iff_mem_closure, hg.def, ← h₃]
    exact subset_closure rfl
  exact congrArg Subtype.val (h₁.antisymm h₄).eq

/-! ### Sections near a point and sections on a strictly henselian local scheme -/

section Local

variable {A : CommRingCat.{u}} [IsStrictlyHenselian A] {p : Spec A ⟶ X}
  {B : X.Etaleᵒᵖ ⥤ Type u} {B' : (Spec A).Etaleᵒᵖ ⥤ Type u} {Θ : SectionMap p B B'}

omit [IsStrictlyHenselian A] in
theorem comp_hom_eq_top_hom_comp {W : X.Etale} {k : Spec A ⟶ W.left} (hk : k ≫ W.hom = p) :
    k ≫ W.hom = (Etale.top (Spec A)).hom ≫ p := hk.trans (Category.id_comp p).symm

/-- A section over the local scheme comes from a section on an étale neighbourhood, which may be chosen
over a given one. -/
theorem exists_app_eq_of_section (H : Θ.IsInverseImage) (x' : B'.obj (op (Etale.top (Spec A))))
    {W : X.Etale} (k : Spec A ⟶ W.left) (hk : k ≫ W.hom = p) :
    ∃ (W₁ : X.Etale) (b : W₁ ⟶ W) (k₁ : Spec A ⟶ W₁.left) (hk₁ : k₁ ≫ W₁.hom = p) (x : B.obj (op W₁)),
      k₁ ≫ b.left = k ∧ Θ.app k₁ (comp_hom_eq_top_hom_comp hk₁) x = x' := by
  obtain ⟨N, a, W₂, l, hl, x₂, ⟨v, hv⟩, hx⟩ := H.exists_local _ x' (closedPoint A)
  have hN : Etale N.hom := N.prop
  have haN : a.left = N.hom := (Category.comp_id _).symm.trans (MorphismProperty.Over.w a)
  obtain ⟨σ, hσ, -⟩ := exists_lift_of_closedPoint (𝟙 (Spec A)) N.hom v
    (congr($haN.symm v).trans hv)
  let s : Etale.top (Spec A) ⟶ N := MorphismProperty.Over.homMk σ hσ
  have hs : s ≫ a = 𝟙 _ := (Etale.isTerminalTop (Spec A)).hom_ext _ _
  have hσl : (σ ≫ l) ≫ W₂.hom = p := by
    rw [Category.assoc, hl, reassoc_of% hσ]
  let W₁ : X.Etale := Etale.fibreProd W W₂
  let k₁ : Spec A ⟶ W₁.left := pullback.lift k (σ ≫ l) (hk.trans hσl.symm)
  have h₁ : k₁ ≫ (Etale.fibreFst W W₂).left = k := pullback.lift_fst _ _ _
  have h₂ : k₁ ≫ (Etale.fibreSnd W W₂).left = σ ≫ l := pullback.lift_snd _ _ _
  have hk₁ : k₁ ≫ W₁.hom = p := by
    rw [← MorphismProperty.Over.w (Etale.fibreFst W W₂)]
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ W.hom) h₁).trans hk)
  refine ⟨W₁, Etale.fibreFst W W₂, k₁, hk₁, B.map (Etale.fibreSnd W W₂).op x₂, h₁, ?_⟩
  refine (Θ.app_map (V := Etale.top (Spec A)) k₁ _ (Etale.fibreSnd W W₂) (σ ≫ l)
    (comp_hom_eq_top_hom_comp hσl) h₂ x₂).trans ?_
  refine (Θ.map_app l hl s (σ ≫ l) (comp_hom_eq_top_hom_comp hσl) rfl x₂).symm.trans ?_
  rw [← hx, ← Functor.map_comp_apply, ← op_comp, hs, op_id, Functor.map_id_apply]

omit [IsStrictlyHenselian A] in
/-- Restriction of a section along a further map of étale neighbourhoods. -/
theorem app_comp_eq {W W₁ : X.Etale} (b : W₁ ⟶ W) {k : Spec A ⟶ W.left} (hk : k ≫ W.hom = p)
    {k₁ : Spec A ⟶ W₁.left} (hk₁ : k₁ ≫ W₁.hom = p) (h : k₁ ≫ b.left = k) (x : B.obj (op W)) :
    Θ.app k₁ (comp_hom_eq_top_hom_comp hk₁) (B.map b.op x) =
      Θ.app (V := Etale.top (Spec A)) k (comp_hom_eq_top_hom_comp hk) x :=
  Θ.app_map (V := Etale.top (Spec A)) k₁ _ b k _ h x

end Local

/-- If two sections agree on an étale neighbourhood of the image of a point, their images agree near the
point. -/
theorem exists_map_app_eq {X' : Scheme.{u}} {p : X' ⟶ X} {B : X.Etaleᵒᵖ ⥤ Type u}
    {B' : X'.Etaleᵒᵖ ⥤ Type u} (Θ : SectionMap p B B') {W W₁ : X.Etale} {V : X'.Etale}
    (k : V.left ⟶ W.left) (hk : k ≫ W.hom = V.hom ≫ p) (b : W₁ ⟶ W) (v : V.left) (w : W₁.left)
    (hw : b.left w = k v) {x y : B.obj (op W)} (h : B.map b.op x = B.map b.op y) :
    ∃ (V₁ : X'.Etale) (c : V₁ ⟶ V), v ∈ Set.range c.left ∧
      B'.map c.op (Θ.app k hk x) = B'.map c.op (Θ.app k hk y) := by
  obtain ⟨V₂, c, l, hv, hl⟩ := exists_etale_lift_of_left_eq (Etale.toPullback k hk) b v w (hw.trans
    ((congr($((Etale.toPullback_left_fst k hk).symm) v)).trans (Scheme.Hom.comp_apply _ _ _)))
  have hl₁ : c.left ≫ k = (l.left ≫ pullback.fst W₁.hom p) ≫ b.left := by
    have h₂ : l.left ≫ ((Etale.pullback p).map b).left = c.left ≫ (Etale.toPullback k hk).left :=
      congrArg (·.left) hl
    refine (congrArg (c.left ≫ ·) (Etale.toPullback_left_fst k hk).symm).trans ?_
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ pullback.fst W.hom p) h₂.symm).trans ?_)
    refine (Category.assoc _ _ _).trans
      ((congrArg (l.left ≫ ·) (Etale.pullback_map_left_fst p b)).trans ?_)
    exact (Category.assoc _ _ _).symm
  have hl₂ : (l.left ≫ pullback.fst W₁.hom p) ≫ W₁.hom = V₂.hom ≫ p := by
    have h₁ : l.left ≫ pullback.snd W₁.hom p = V₂.hom := MorphismProperty.Over.w l
    rw [Category.assoc, pullback.condition, reassoc_of% h₁]
  have hl₃ : (c.left ≫ k) ≫ W.hom = V₂.hom ≫ p := by
    rw [hl₁, Category.assoc, MorphismProperty.Over.w b, hl₂]
  refine ⟨V₂, c, hv, ?_⟩
  rw [Θ.map_app k hk c _ hl₃ rfl, Θ.map_app k hk c _ hl₃ rfl, ← Θ.app_map _ hl₂ b _ hl₃ hl₁.symm,
    ← Θ.app_map _ hl₂ b _ hl₃ hl₁.symm, h]

/-! ### The local conditions -/

/-- A strictly henselian local scheme, weakly étale over `X`, with closed point over `y`, and the inverse
image of the sheaf `F` on it. For example: the strict localization at a geometric point over `y`. -/
structure LocalModel (F : Sheaf X.smallEtaleTopology (Type u)) (y : X) where
  /-- The local ring. -/
  ring : CommRingCat.{u}
  [isStrictlyHenselian : IsStrictlyHenselian ring]
  /-- The morphism to `X`. -/
  toX : Spec ring ⟶ X
  [weaklyEtale : WeaklyEtale toX]
  toX_closedPoint : toX (closedPoint ring) = y
  /-- The inverse image of `F`. -/
  sheaf : Sheaf (Spec ring).smallEtaleTopology (Type u)
  /-- The inverse image of sections. -/
  map : SectionMap toX F.obj sheaf.obj
  isInverseImage : map.IsInverseImage

attribute [instance] LocalModel.isStrictlyHenselian LocalModel.weaklyEtale

variable {U : X.Opens} {F : Sheaf X.smallEtaleTopology (Type u)} {y : X}

/-- The condition `n ≥ 1`: the restriction of global sections to the part over `V` is injective. The
condition `n ≥ 2`: it is bijective. -/
def HasSectionDepth {T : Scheme.{u}} (V : T.Opens) (G : Sheaf T.smallEtaleTopology (Type u)) (n : ℕ) :
    Prop :=
  (1 ≤ n → Function.Injective (G.obj.map (openPartι V (Etale.top T)).op)) ∧
    (2 ≤ n → Function.Bijective (G.obj.map (openPartι V (Etale.top T)).op))

theorem HasEtaleDepth.hasSectionDepth {T : Scheme.{u}} {V : T.Opens}
    {G : Sheaf T.smallEtaleTopology (Type u)} {n : ℕ} (h : HasEtaleDepth V G n) : HasSectionDepth V G n :=
  (hasEtaleDepth_iff V G n).1 h _

theorem HasSectionDepth.mono {T : Scheme.{u}} {V : T.Opens} {G : Sheaf T.smallEtaleTopology (Type u)}
    {m n : ℕ} (hmn : m ≤ n) (h : HasSectionDepth V G n) : HasSectionDepth V G m :=
  ⟨fun hm ↦ h.1 (hm.trans hmn), fun hm ↦ h.2 (hm.trans hmn)⟩

namespace LocalModel

variable (M : LocalModel F y)

/-- The condition of XIV.1.1 1° (iii), at one point. -/
def HasDepthAlong (U : X.Opens) (n : ℕ) : Prop := HasSectionDepth (M.toX ⁻¹ᵁ U) M.sheaf n

/-- The condition of XIV.1.7 at one point: restriction to the complement of the closed point. -/
def HasPointDepth (n : ℕ) : Prop := HasSectionDepth (puncturedSpec M.ring) M.sheaf n

theorem preimage_le_puncturedSpec (hy : y ∉ U) : M.toX ⁻¹ᵁ U ≤ puncturedSpec M.ring :=
  le_puncturedSpec fun h ↦ hy (M.toX_closedPoint ▸ h)

theorem exists_lift {W : X.Etale} {w : W.left} (hw : W.hom w = y) :
    ∃ k : Spec M.ring ⟶ W.left, k ≫ W.hom = M.toX ∧ k (closedPoint M.ring) = w := by
  have hW : Etale W.hom := W.prop
  exact exists_lift_of_closedPoint M.toX W.hom w (hw.trans M.toX_closedPoint.symm)

/-- If two sections have the same image on the local scheme, they agree near the point. -/
theorem exists_map_eq {W : X.Etale} {k : Spec M.ring ⟶ W.left} (hk : k ≫ W.hom = M.toX)
    {x x' : F.obj.obj (op W)} (h : M.map.app k (comp_hom_eq_top_hom_comp hk) x =
      M.map.app (V := Etale.top (Spec M.ring)) k (comp_hom_eq_top_hom_comp hk) x') :
    ∃ (V : X.Etale) (a : V ⟶ W), k (closedPoint M.ring) ∈ Set.range a.left ∧
      F.obj.map a.op x = F.obj.map a.op x' := by
  obtain ⟨V, a, v, hv, ha⟩ := M.isInverseImage.eq_local W x x' (Etale.top (Spec M.ring)) k _ h
    (closedPoint M.ring)
  exact ⟨V, a, ⟨v, hv⟩, ha⟩

/-- A section `z` over `W ×_X U` extends to a neighbourhood of the point, if its image on the local scheme
extends. -/
theorem exists_extension [QuasiCompact U.ι] {W : X.Etale} {k : Spec M.ring ⟶ W.left}
    (hk : k ≫ W.hom = M.toX) (z : F.obj.obj (op (openPart U W)))
    (x' : M.sheaf.obj.obj (op (Etale.top (Spec M.ring))))
    (h : M.sheaf.obj.map (openPartι (M.toX ⁻¹ᵁ U) _).op x' =
      (openSectionMap U M.map).app k (comp_hom_eq_top_hom_comp hk) z) :
    ∃ (V : X.Etale) (a : V ⟶ W) (x : F.obj.obj (op V)), k (closedPoint M.ring) ∈ Set.range a.left ∧
      (toOpenSections U F.obj).app (op V) x = (openSections U F.obj).map a.op z := by
  obtain ⟨W₁, b, k₁, hk₁, x, hb, hx⟩ := exists_app_eq_of_section M.isInverseImage x' k hk
  have H₂ := isInverseImage_openSectionMap U M.isInverseImage
  have h₁ : (openSectionMap U M.map).app k₁ (comp_hom_eq_top_hom_comp hk₁)
        ((toOpenSections U F.obj).app (op W₁) x) =
      (openSectionMap U M.map).app (V := Etale.top (Spec M.ring)) k₁ (comp_hom_eq_top_hom_comp hk₁)
        ((openSections U F.obj).map b.op z) := by
    refine Eq.trans ?_ (app_comp_eq (Θ := openSectionMap U M.map) b hk hk₁ hb z).symm
    refine Eq.trans ?_ h
    rw [← hx]
    exact openSectionMap_map U M.map (V := Etale.top (Spec M.ring)) k₁ _ x
  obtain ⟨V, a, v, hv, ha⟩ := H₂.eq_local W₁ _ _ (Etale.top (Spec M.ring)) k₁ _ h₁ (closedPoint M.ring)
  refine ⟨V, a ≫ b, F.obj.map a.op x, ⟨v, ?_⟩, ?_⟩
  · refine (Scheme.Hom.comp_apply a.left b.left v).trans ((congrArg b.left hv).trans ?_)
    exact (Scheme.Hom.comp_apply _ _ _).symm.trans congr($hb (closedPoint M.ring))
  · refine (NatTrans.naturality_apply (toOpenSections U F.obj) a.op x).trans (ha.trans ?_)
    exact (Functor.map_comp_apply (openSections U F.obj) b.op a.op z).symm

end LocalModel

/-- Over a point of `U` every section over `W ×_X U` extends. -/
theorem openPart_map_eq (W : X.Etale) (z : F.obj.obj (op (openPart U W))) :
    (toOpenSections U F.obj).app (op (openPart U W)) z = (openSections U F.obj).map (openPartι U W).op z := by
  have h : openPartι U (openPart U W) = (openPartFunctor U).map (openPartι U W) := by
    have := (isOpenPart_openPartι U W).isOpenImmersion
    refine MorphismProperty.Over.Hom.ext ((cancel_mono (openPartι U W).left).1 ?_)
    exact congrArg (·.left) (openPartFunctor_map_comp_openPartι U (openPartι U W)).symm
  exact congrArg (fun r : openPart U (openPart U W) ⟶ openPart U W ↦ F.obj.map r.op z) h

theorem mem_range_openPartι {W : X.Etale} {w : W.left} (hw : W.hom w ∈ U) :
    w ∈ Set.range (openPartι U W).left := (isOpenPart_openPartι U W).range_eq ▸ hw

/-! ### XIV.1.1 1°, (iii) ⇒ (ii) -/

/-- If near each point of the complement of `U` global sections on a local model are determined by their
restriction to `U`, then `F` has étale depth `≥ 1` (`U` need not be retrocompact). -/
theorem hasEtaleDepth_one_of_localModel (h : ∀ y, y ∉ U → ∃ M : LocalModel F y, M.HasDepthAlong U 1) :
    HasEtaleDepth U F 1 := by
  refine (hasEtaleDepth_iff U F 1).2 fun W ↦ ⟨fun _ ↦ ?_, fun h2 ↦ absurd h2 (by norm_num)⟩
  intro x x' hxx
  refine eq_of_forall_exists_map_eq (isSheaf_type F) fun w ↦ ?_
  by_cases hw : W.hom w ∈ U
  · exact ⟨_, openPartι U W, mem_range_openPartι hw, hxx⟩
  · obtain ⟨M, hM⟩ := h _ hw
    obtain ⟨k, hk, hkw⟩ := M.exists_lift rfl
    rw [← hkw]
    refine M.exists_map_eq hk (hM.1 le_rfl ?_)
    refine (openSectionMap_map U M.map (V := Etale.top (Spec M.ring)) k _ x).symm.trans ?_
    exact (congrArg ((openSectionMap U M.map).app (V := Etale.top (Spec M.ring)) k _) hxx).trans
      (openSectionMap_map U M.map (V := Etale.top (Spec M.ring)) k _ x')

/-- **XIV.1.1 1°, (iii) ⇒ (ii)**, with local models instead of strict localizations. -/
theorem hasEtaleDepth_of_localModel [QuasiCompact U.ι] {n : ℕ}
    (h : ∀ y, y ∉ U → ∃ M : LocalModel F y, M.HasDepthAlong U n) : HasEtaleDepth U F n := by
  refine (hasEtaleDepth_iff U F n).2 fun W ↦ ⟨fun hn ↦ ?_, fun hn ↦ ?_⟩
  · have h₁ := hasEtaleDepth_one_of_localModel fun y hy ↦ (h y hy).imp fun M hM ↦ hM.mono hn
    exact ((hasEtaleDepth_iff U F 1).1 h₁ W).1 le_rfl
  · have h₁ := hasEtaleDepth_one_of_localModel fun y hy ↦
      (h y hy).imp fun M hM ↦ hM.mono (one_le_two.trans hn)
    have hinj := fun W ↦ ((hasEtaleDepth_iff U F 1).1 h₁ W).1 le_rfl
    refine ⟨hinj W, fun z ↦ ?_⟩
    refine exists_app_eq_of_forall_exists (isSheaf_type F) (isSheaf_type_openSections U F)
      (toOpenSections U F.obj) hinj (W := W) z fun w ↦ ?_
    by_cases hw : W.hom w ∈ U
    · exact ⟨_, openPartι U W, z, mem_range_openPartι hw, openPart_map_eq W z⟩
    · obtain ⟨M, hM⟩ := h _ hw
      obtain ⟨k, hk, hkw⟩ := M.exists_lift rfl
      obtain ⟨x', hx'⟩ := (hM.2 hn).2 ((openSectionMap U M.map).app k (comp_hom_eq_top_hom_comp hk) z)
      obtain ⟨V, a, x, ha, hx⟩ := M.exists_extension hk z x' hx'
      exact ⟨V, a, x, hkw ▸ ha, hx⟩

/-! ### XIV.1.8, the local to global part -/

namespace LocalModel

variable (M : LocalModel F y)

/-- A point of the local scheme other than the closed point does not go to the image of the closed
point. -/
theorem eq_closedPoint {W : X.Etale} {k : Spec M.ring ⟶ W.left} (hk : k ≫ W.hom = M.toX)
    {z : Spec M.ring} (h : k z = k (closedPoint M.ring)) : z = closedPoint M.ring := by
  have h₁ : WeaklyEtale (k ≫ W.hom) := by
    rw [hk]
    exact M.weaklyEtale
  have h₂ : WeaklyEtale W.hom := by
    have : Etale W.hom := W.prop
    infer_instance
  have h₃ : WeaklyEtale k := WeaklyEtale.of_comp k W.hom
  exact WeaklyEtale.eq_of_specializes k (IsLocalRing.specializes_closedPoint z) h

/-- If the image of the closed point is a maximal point of a closed set, the other points of the local
scheme go to its complement. -/
theorem notMem_of_ne {W : X.Etale} {k : Spec M.ring ⟶ W.left} (hk : k ≫ W.hom = M.toX)
    {C : Set W.left} (hC : ∀ w' ∈ C, w' ⤳ k (closedPoint M.ring) → w' = k (closedPoint M.ring))
    {z : Spec M.ring} (hz : z ≠ closedPoint M.ring) : k z ∉ C := fun h ↦
  hz (M.eq_closedPoint hk (hC _ h
    ((IsLocalRing.specializes_closedPoint z).map k.continuous)))

end LocalModel

/-- **XIV.1.8, case `n = 1`**: if `F` has depth `≥ 1` at each point of the complement of `U`, then it has
étale depth `≥ 1` along this complement (`U` need not be retrocompact). -/
theorem hasEtaleDepth_one_of_hasPointDepth
    (h : ∀ y, y ∉ U → ∃ M : LocalModel F y, M.HasPointDepth 1) : HasEtaleDepth U F 1 := by
  refine (hasEtaleDepth_iff U F 1).2 fun W ↦ ⟨fun _ ↦ ?_, fun h2 ↦ absurd h2 (by norm_num)⟩
  intro x x' hxx
  let E : Set W.left := {w | ∃ (V : X.Etale) (a : V ⟶ W),
    F.obj.map a.op x = F.obj.map a.op x' ∧ w ∈ Set.range a.left}
  have hE : IsOpen E := isOpen_exists_map fun V a ↦ F.obj.map a.op x = F.obj.map a.op x'
  have hU : ∀ w : W.left, W.hom w ∈ U → w ∈ E := fun w hw ↦
    ⟨_, openPartι U W, hxx, mem_range_openPartι hw⟩
  have hall : ∀ w, w ∈ E := by
    by_contra hne
    push Not at hne
    obtain ⟨w₀, hw₀⟩ := hne
    obtain ⟨w, hw, hmax⟩ := exists_maximal_point hE.isClosed_compl ⟨w₀, hw₀⟩
    obtain ⟨M, hM⟩ := h (W.hom w) fun hU' ↦ hw (hU w hU')
    obtain ⟨k, hk, hkw⟩ := M.exists_lift rfl
    rw [← hkw] at hw
    simp only [← hkw] at hmax
    refine hw ?_
    have h₁ : M.map.app k (comp_hom_eq_top_hom_comp hk) x =
        M.map.app (V := Etale.top (Spec M.ring)) k (comp_hom_eq_top_hom_comp hk) x' := by
      refine hM.1 le_rfl ?_
      refine eq_of_forall_exists_map_eq (isSheaf_type M.sheaf) fun v ↦ ?_
      let z : Spec M.ring := (openPartι (puncturedSpec M.ring) (Etale.top (Spec M.ring))).left v
      have hz : z ≠ closedPoint M.ring := by
        have h₂ : z ∈ (Etale.top (Spec M.ring)).hom ⁻¹' (puncturedSpec M.ring : Set (Spec M.ring)) :=
          (isOpenPart_openPartι _ _).range_eq ▸ ⟨v, rfl⟩
        exact h₂
      obtain ⟨V, a, ha, v', hv'⟩ : k z ∈ E := not_not.1 (M.notMem_of_ne hk hmax hz)
      obtain ⟨V₁, c, ⟨v₁, hv₁⟩, hc⟩ := exists_map_app_eq M.map (V := Etale.top (Spec M.ring)) k
        (comp_hom_eq_top_hom_comp hk) a z v' hv' ha
      obtain ⟨Z, p₁, p₂, t, ht, ht₁, -⟩ := Etale.exists_fibreProd_of_left_eq
        (openPartι (puncturedSpec M.ring) (Etale.top (Spec M.ring))) c v v₁ hv₁.symm
      refine ⟨Z, p₁, ⟨t, ht₁⟩, ?_⟩
      rw [map_map_eq_of_comp_eq ht, map_map_eq_of_comp_eq ht, hc]
    obtain ⟨V, a, ha, hV⟩ := M.exists_map_eq hk h₁
    exact ⟨V, a, hV, ha⟩
  refine eq_of_forall_exists_map_eq (isSheaf_type F) fun w ↦ ?_
  obtain ⟨V, a, ha, hw⟩ := hall w
  exact ⟨V, a, hw, ha⟩

/-- A morphism into an étale `X`-scheme `W`, with image over `U`, factors through the open part of `W`
over `U`. -/
theorem exists_openPart_fac {W : X.Etale} {T : Scheme.{u}} (g : T ⟶ W.left)
    (hg : ∀ t : T, W.hom (g t) ∈ U) : ∃ q : T ⟶ (openPart U W).left, q ≫ (openPartι U W).left = g := by
  have := (isOpenPart_openPartι U W).isOpenImmersion
  have hr : Set.range g ⊆ Set.range (openPartι U W).left := by
    rw [(isOpenPart_openPartι U W).range_eq]
    rintro _ ⟨t, rfl⟩
    exact hg t
  exact ⟨IsOpenImmersion.lift (openPartι U W).left g hr, IsOpenImmersion.lift_fac _ _ _⟩

/-- A section over `W ×_X U` extends to the largest open subset of `W` near each point of which it
extends, if `F` has étale depth `≥ 1`. -/
theorem exists_extension_of_forall (hF : HasEtaleDepth U F 1) {W : X.Etale}
    (z : F.obj.obj (op (openPart U W))) {E : W.left.Opens}
    (hE : ∀ w ∈ E, ∃ (V : X.Etale) (a : V ⟶ W) (x : F.obj.obj (op V)),
      (toOpenSections U F.obj).app (op V) x = (openSections U F.obj).map a.op z ∧ w ∈ Set.range a.left) :
    ∃ (E' : X.Etale) (e : E' ⟶ W) (x : F.obj.obj (op E')), IsOpenImmersion e.left ∧
      Set.range e.left = E ∧ (toOpenSections U F.obj).app (op E') x = (openSections U F.obj).map e.op z := by
  have hW : Etale W.hom := W.prop
  let E' : X.Etale := Etale.mk (E.ι ≫ W.hom)
  let e : E' ⟶ W := MorphismProperty.Over.homMk E.ι rfl
  have hr : Set.range e.left = E := E.range_ι
  obtain ⟨x, hx⟩ := exists_app_eq_of_forall_exists (isSheaf_type F) (isSheaf_type_openSections U F)
    (toOpenSections U F.obj) (fun V ↦ ((hasEtaleDepth_iff U F 1).1 hF V).1 le_rfl) (W := E')
    ((openSections U F.obj).map e.op z) fun v ↦ by
      have hv : e.left v ∈ E := by
        have h₁ : e.left v ∈ Set.range e.left := ⟨v, rfl⟩
        rw [hr] at h₁
        exact h₁
      obtain ⟨V, a, x, hx, v', hv'⟩ := hE _ hv
      obtain ⟨Z, p₁, p₂, t, ht, ht₁, -⟩ := Etale.exists_fibreProd_of_left_eq e a v v' hv'.symm
      refine ⟨Z, p₁, F.obj.map p₂.op x, ⟨t, ht₁⟩, ?_⟩
      have k₁ := NatTrans.naturality_apply (toOpenSections U F.obj) p₂.op x
      refine k₁.trans ((congrArg ((openSections U F.obj).map p₂.op) hx).trans ?_)
      exact (map_map_eq_of_comp_eq (A := openSections U F.obj) ht z).symm
  exact ⟨E', e, x, inferInstanceAs (IsOpenImmersion E.ι), hr, hx⟩

/-- **XIV.1.8, the local to global part**: if `F` has depth `≥ n` at each point of the complement of the
retrocompact open set `U`, then it has étale depth `≥ n` along this complement. -/
theorem hasEtaleDepth_of_hasPointDepth [QuasiCompact U.ι] {n : ℕ}
    (h : ∀ y, y ∉ U → ∃ M : LocalModel F y, M.HasPointDepth n) : HasEtaleDepth U F n := by
  refine (hasEtaleDepth_iff U F n).2 fun W ↦ ⟨fun hn ↦ ?_, fun hn ↦ ?_⟩
  · have h₁ := hasEtaleDepth_one_of_hasPointDepth fun y hy ↦ (h y hy).imp fun M hM ↦ hM.mono hn
    exact ((hasEtaleDepth_iff U F 1).1 h₁ W).1 le_rfl
  have hF := hasEtaleDepth_one_of_hasPointDepth fun y hy ↦
    (h y hy).imp fun M hM ↦ hM.mono (one_le_two.trans hn)
  have hinj := fun W ↦ ((hasEtaleDepth_iff U F 1).1 hF W).1 le_rfl
  refine ⟨hinj W, fun z ↦ ?_⟩
  let E : W.left.Opens := ⟨{w | ∃ (V : X.Etale) (a : V ⟶ W), (∃ x : F.obj.obj (op V),
      (toOpenSections U F.obj).app (op V) x = (openSections U F.obj).map a.op z) ∧ w ∈ Set.range a.left},
    isOpen_exists_map fun V a ↦ ∃ x : F.obj.obj (op V),
      (toOpenSections U F.obj).app (op V) x = (openSections U F.obj).map a.op z⟩
  have hU : ∀ w : W.left, W.hom w ∈ U → w ∈ E := fun w hw ↦
    ⟨_, openPartι U W, ⟨z, openPart_map_eq W z⟩, mem_range_openPartι hw⟩
  obtain ⟨E', e, xE, he, heE, hxE⟩ := exists_extension_of_forall hF z (E := E) (by
    rintro w ⟨V, a, ⟨x, hx⟩, hw⟩
    exact ⟨V, a, x, hx, hw⟩)
  have hall : ∀ w, w ∈ E := by
    by_contra hne
    push Not at hne
    obtain ⟨w₀, hw₀⟩ := hne
    obtain ⟨w, hw, hmax⟩ := exists_maximal_point E.isOpen.isClosed_compl ⟨w₀, hw₀⟩
    have hwU : W.hom w ∉ U := fun hU' ↦ hw (hU w hU')
    obtain ⟨M, hM⟩ := h (W.hom w) hwU
    obtain ⟨k, hk, hkw⟩ := M.exists_lift rfl
    rw [← hkw] at hw
    simp only [← hkw] at hmax
    refine hw ?_
    let N : (Spec M.ring).Etale := Etale.top (Spec M.ring)
    let P := openPart (puncturedSpec M.ring) N
    let ιP : P ⟶ N := openPartι (puncturedSpec M.ring) N
    have hιP : IsOpenImmersion ιP.left := (isOpenPart_openPartι _ N).isOpenImmersion
    have hrP : Set.range ιP.left = (puncturedSpec M.ring : Set (Spec M.ring)) :=
      (isOpenPart_openPartι (puncturedSpec M.ring) N).range_eq
    -- the punctured local scheme goes to `E`
    obtain ⟨κ, hκ⟩ : ∃ κ : P.left ⟶ E'.left, κ ≫ e.left = ιP.left ≫ k := by
      have hr : Set.range (ιP.left ≫ k) ⊆ Set.range e.left := by
        rw [heE]
        rintro _ ⟨v, rfl⟩
        have hv : ιP.left v ≠ closedPoint M.ring := by
          have h₂ : ιP.left v ∈ (puncturedSpec M.ring : Set (Spec M.ring)) := hrP ▸ ⟨v, rfl⟩
          exact h₂
        rw [Scheme.Hom.comp_apply]
        exact not_not.1 (M.notMem_of_ne hk hmax hv)
      exact ⟨IsOpenImmersion.lift e.left _ hr, IsOpenImmersion.lift_fac _ _ _⟩
    have hPw : P.hom = ιP.left := by
      have h₁ : ιP.left ≫ N.hom = P.hom := MorphismProperty.Over.w ιP
      exact h₁.symm.trans (Category.comp_id _)
    have hκ' : κ ≫ E'.hom = P.hom ≫ M.toX := by
      have h₁ : e.left ≫ W.hom = E'.hom := MorphismProperty.Over.w e
      rw [← h₁, reassoc_of% hκ, hk, hPw]
    obtain ⟨x', hx'⟩ := (hM.2 hn).2 (M.map.app κ hκ' xE)
    obtain ⟨V, a, x, ha, hx⟩ := M.exists_extension hk z x' (by
      let Q := openPart (M.toX ⁻¹ᵁ U) N
      let ιQ : Q ⟶ N := openPartι (M.toX ⁻¹ᵁ U) N
      have hrQ : Set.range ιQ.left = (M.toX ⁻¹ᵁ U : Set (Spec M.ring)) :=
        (isOpenPart_openPartι (M.toX ⁻¹ᵁ U) N).range_eq
      have hle : Set.range ιQ.left ⊆ Set.range ιP.left := by
        rw [hrQ, hrP]
        exact M.preimage_le_puncturedSpec hwU
      let j₀ : Q.left ⟶ P.left := IsOpenImmersion.lift ιP.left ιQ.left hle
      have hj₀ : j₀ ≫ ιP.left = ιQ.left := IsOpenImmersion.lift_fac _ _ _
      have hQw : Q.hom = ιQ.left := by
        have h₁ : ιQ.left ≫ N.hom = Q.hom := MorphismProperty.Over.w ιQ
        exact h₁.symm.trans (Category.comp_id _)
      let j : Q ⟶ P := MorphismProperty.Over.homMk j₀ (by rw [hPw, hj₀, hQw])
      have hj : j ≫ ιP = ιQ := MorphismProperty.Over.Hom.ext hj₀
      have hjκ : (j₀ ≫ κ) ≫ E'.hom = Q.hom ≫ M.toX := by
        rw [Category.assoc, hκ', ← Category.assoc, hPw, hj₀, hQw]
      have h₁ : M.sheaf.obj.map ιQ.op x' = M.map.app (j₀ ≫ κ) hjκ xE := by
        rw [← hj, op_comp, Functor.map_comp_apply, hx']
        exact M.map.map_app κ hκ' j (j₀ ≫ κ) hjκ rfl xE
      obtain ⟨q, hq⟩ := exists_openPart_fac (U := U) (W := E') (j₀ ≫ κ) fun t ↦ by
        have h₂ : E'.hom ((j₀ ≫ κ) t) = M.toX (ιQ.left t) := by
          refine (Scheme.Hom.comp_apply (j₀ ≫ κ) E'.hom t).symm.trans (congr($hjκ t).trans ?_)
          rw [hQw]
          exact Scheme.Hom.comp_apply _ _ _
        rw [h₂]
        have h₃ : ιQ.left t ∈ (M.toX ⁻¹ᵁ U : Set (Spec M.ring)) := hrQ ▸ ⟨t, rfl⟩
        exact h₃
      have hq' : q ≫ (openPart U E').hom = Q.hom ≫ M.toX := by
        have h₂ : (openPartι U E').left ≫ E'.hom = (openPart U E').hom :=
          MorphismProperty.Over.w (openPartι U E')
        rw [← h₂, reassoc_of% hq, ← hjκ, Category.assoc]
      have hfe : ((openPartFunctor U).map e).left ≫ (openPartι U W).left =
          (openPartι U E').left ≫ e.left :=
        congrArg (·.left) (openPartFunctor_map_comp_openPartι U e)
      have hqe : q ≫ ((openPartFunctor U).map e).left =
          openPartLift U (V := N) k (comp_hom_eq_top_hom_comp hk) := by
        refine eq_openPartLift U _ _ _ ?_
        refine (Category.assoc _ _ _).trans ((congrArg (q ≫ ·) hfe).trans ?_)
        rw [← Category.assoc, hq, Category.assoc, hκ, ← Category.assoc, hj₀]
      refine h₁.trans ?_
      refine (M.map.app_map (W := E') (W' := openPart U E') (V := Q) q hq' (openPartι U E') (j₀ ≫ κ) hjκ hq
        xE).symm.trans ?_
      refine (congrArg (M.map.app (W := openPart U E') (V := Q) q hq') hxE).trans ?_
      exact M.map.app_map (W := openPart U W) (W' := openPart U E') (V := Q) q hq'
        ((openPartFunctor U).map e) _ (openPartLift_hom U (V := N) k _) hqe z)
    exact ⟨V, a, ⟨x, hx⟩, ha⟩
  refine exists_app_eq_of_forall_exists (isSheaf_type F) (isSheaf_type_openSections U F)
    (toOpenSections U F.obj) hinj (W := W) z fun w ↦ ?_
  obtain ⟨V, a, ⟨x, hx⟩, hw⟩ := hall w
  exact ⟨V, a, x, hw, hx⟩

/-! ### Strict localizations -/

/-- On a strictly henselian local scheme, étale depth along the closed point can be read on global
sections (no finiteness is needed). -/
theorem hasEtaleDepth_puncturedSpec_iff {A : CommRingCat.{u}} [IsStrictlyHenselian A]
    (G : Sheaf (Spec A).smallEtaleTopology (Type u)) (n : ℕ) :
    HasEtaleDepth (puncturedSpec A) G n ↔ HasSectionDepth (puncturedSpec A) G n := by
  refine ⟨HasEtaleDepth.hasSectionDepth, fun h ↦ ?_⟩
  -- near a point over the closed point, an étale scheme has a section
  have key : ∀ (W : (Spec A).Etale) (w : W.left), W.hom w ∉ puncturedSpec A →
      ∃ a : Etale.top (Spec A) ⟶ W, w ∈ Set.range a.left := by
    intro W w hw
    have hW : Etale W.hom := W.prop
    obtain ⟨k, hk, hkw⟩ := exists_lift_of_closedPoint (𝟙 (Spec A)) W.hom w (not_not.1 hw)
    exact ⟨MorphismProperty.Over.homMk k hk, closedPoint A, hkw⟩
  have hinj : 1 ≤ n → ∀ W, Function.Injective ((toOpenSections (puncturedSpec A) G.obj).app (op W)) := by
    intro hn W x x' hxx
    refine eq_of_forall_exists_map_eq (isSheaf_type G) fun w ↦ ?_
    by_cases hw : W.hom w ∈ puncturedSpec A
    · exact ⟨_, openPartι _ W, mem_range_openPartι hw, hxx⟩
    · obtain ⟨a, ha⟩ := key W w hw
      refine ⟨_, a, ha, h.1 hn ?_⟩
      have k₁ := NatTrans.naturality_apply (toOpenSections (puncturedSpec A) G.obj) a.op x
      have k₂ := NatTrans.naturality_apply (toOpenSections (puncturedSpec A) G.obj) a.op x'
      exact k₁.trans ((congrArg _ hxx).trans k₂.symm)
  refine (hasEtaleDepth_iff _ G n).2 fun W ↦ ⟨fun hn ↦ hinj hn W, fun hn ↦
    ⟨hinj (one_le_two.trans hn) W, fun z ↦ ?_⟩⟩
  refine exists_app_eq_of_forall_exists (isSheaf_type G) (isSheaf_type_openSections _ G)
    (toOpenSections _ G.obj) (hinj (one_le_two.trans hn)) (W := W) z fun w ↦ ?_
  by_cases hw : W.hom w ∈ puncturedSpec A
  · exact ⟨_, openPartι _ W, z, mem_range_openPartι hw, openPart_map_eq W z⟩
  · obtain ⟨a, ha⟩ := key W w hw
    obtain ⟨x, hx⟩ := (h.2 hn).2 ((openSections _ G.obj).map a.op z)
    exact ⟨_, a, x, ha, hx⟩

variable {Ω : Type u} [Field Ω] [IsSepClosed Ω]

variable (F) in
/-- The strict localization at a geometric point, with the inverse image of `F`. -/
def LocalModel.ofGeometricPoint (ξ : Spec (.of Ω) ⟶ X) : LocalModel F ξ.imagePoint where
  ring := ξ.strictLocalization
  toX := ξ.fromSpecStrictLocalization
  toX_closedPoint := ξ.fromSpecStrictLocalization_closedPoint
  sheaf := (etalePullback ξ.fromSpecStrictLocalization).obj F
  map := SectionMap.ofFamily (etaleUnitApp _ F) (isInverseImageMap_unit _ F).naturality
  isInverseImage := SectionMap.isInverseImage_ofFamily (isInverseImageMap_unit _ F)

theorem imagePoint_fromSpecAlgClosure (y : X) : (X.fromSpecAlgClosure y).imagePoint = y := by
  refine Eq.trans ?_ (X.fromSpecAlgClosure_apply y)
  exact congrArg (X.fromSpecAlgClosure y) (Subsingleton.elim _ _)

variable (F) in
theorem LocalModel.exists_ofGeometricPoint {P : ∀ y, LocalModel F y → Prop} {y : X}
    (h : ∀ (Ω : Type u) [Field Ω] [IsSepClosed Ω] (ξ : Spec (.of Ω) ⟶ X), ξ.imagePoint = y →
      P ξ.imagePoint (.ofGeometricPoint F ξ)) : ∃ M : LocalModel F y, P y M := by
  have hy := imagePoint_fromSpecAlgClosure y
  have h₁ := h _ (X.fromSpecAlgClosure y) hy
  obtain ⟨y', hy', M, hM⟩ : ∃ y', y' = y ∧ ∃ M : LocalModel F y', P y' M := ⟨_, hy, _, h₁⟩
  subst hy'
  exact ⟨M, hM⟩

variable (U F)

/-- **XIV.1.1 1°, (i) ⇔ (iii)**, for `U` retrocompact: `F` has étale `Y`-depth `≥ n` (`Y` the complement
of `U`, `n ≤ 2`) if and only if, for every geometric point of `Y`, with strict localization `X̄`, inverse
image `F̄` of `F` and `Ū` of `U` on `X̄`, the map `Γ(X̄, F̄) → Γ(Ū, F̄)` is injective if `n ≥ 1` and
bijective if `n ≥ 2`. Geometric points have values in separably closed fields. -/
theorem hasEtaleDepth_iff_strictLocalization [QuasiCompact U.ι] (n : ℕ) :
    HasEtaleDepth U F n ↔ ∀ (Ω : Type u) [Field Ω] [IsSepClosed Ω] (ξ : Spec (.of Ω) ⟶ X),
      ξ.imagePoint ∉ U → HasSectionDepth (ξ.fromSpecStrictLocalization ⁻¹ᵁ U)
        ((etalePullback ξ.fromSpecStrictLocalization).obj F) n := by
  constructor
  · intro h Ω _ _ ξ _
    exact (h.of_weaklyEtale U (LocalModel.ofGeometricPoint F ξ).isInverseImage).hasSectionDepth
  · intro h
    refine hasEtaleDepth_of_localModel fun y hy ↦ ?_
    exact LocalModel.exists_ofGeometricPoint F (P := fun _ M ↦ M.HasDepthAlong U n)
      fun Ω _ _ ξ hξ ↦ h Ω ξ (hξ ▸ hy)

variable {U}

/-- **XIV.1.7**, sheaves of sets: `F` has étale depth `≥ n` at the point `x` if, for every geometric point
`x̄` over `x`, the inverse image of `F` on the strict localization `X̄` at `x̄` has étale depth `≥ n` along
the closed point. (SGA takes one geometric point over `x`. It prints `prof_x̄(F̄) > n`; this must be `≥ n`,
as in 1.8.1.) -/
def HasEtaleDepthAt (x : X) (n : ℕ) : Prop :=
  ∀ (Ω : Type u) [Field Ω] [IsSepClosed Ω] (ξ : Spec (.of Ω) ⟶ X), ξ.imagePoint = x →
    HasEtaleDepth (puncturedSpec ξ.strictLocalization)
      ((etalePullback ξ.fromSpecStrictLocalization).obj F) n

/-- The depth at a point, on global sections: `Γ(X̄, F̄) → Γ(X̄ - x̄, F̄)` is injective if `n ≥ 1`, bijective
if `n ≥ 2`. -/
theorem hasEtaleDepthAt_iff (x : X) (n : ℕ) : HasEtaleDepthAt F x n ↔
    ∀ (Ω : Type u) [Field Ω] [IsSepClosed Ω] (ξ : Spec (.of Ω) ⟶ X), ξ.imagePoint = x →
      HasSectionDepth (puncturedSpec ξ.strictLocalization)
        ((etalePullback ξ.fromSpecStrictLocalization).obj F) n := by
  refine forall_congr' fun Ω ↦ forall_congr' fun _ ↦ forall_congr' fun _ ↦ forall_congr' fun ξ ↦
    forall_congr' fun _ ↦ ?_
  exact hasEtaleDepth_puncturedSpec_iff _ _

variable (U)

/-- **XIV.1.8.1**, sheaves of sets: étale depth along the complement of a retrocompact open set gives étale
depth at its points. -/
theorem HasEtaleDepth.hasEtaleDepthAt [QuasiCompact U.ι] {n : ℕ} {F : Sheaf X.smallEtaleTopology (Type u)}
    (h : HasEtaleDepth U F n) {y : X} (hy : y ∉ U) : HasEtaleDepthAt F y n := by
  intro Ω _ _ ξ hξ
  have h₁ := h.of_weaklyEtale U (LocalModel.ofGeometricPoint F ξ).isInverseImage
  exact h₁.of_le ((LocalModel.ofGeometricPoint F ξ).preimage_le_puncturedSpec (hξ ▸ hy))

/-- **XIV.1.8**, sheaves of sets: if `U` is retrocompact, `F` has étale depth `≥ n` along the complement of
`U` if and only if it has étale depth `≥ n` at each of its points. -/
theorem hasEtaleDepth_iff_hasEtaleDepthAt [QuasiCompact U.ι] (n : ℕ) :
    HasEtaleDepth U F n ↔ ∀ y, y ∉ U → HasEtaleDepthAt F y n := by
  refine ⟨fun h y hy ↦ h.hasEtaleDepthAt U hy, fun h ↦ ?_⟩
  refine hasEtaleDepth_of_hasPointDepth fun y hy ↦ ?_
  exact LocalModel.exists_ofGeometricPoint F (P := fun _ M ↦ M.HasPointDepth n)
    fun Ω _ _ ξ hξ ↦ (h y hy Ω ξ hξ).hasSectionDepth

/-- **XIV.1.8 for `n ≤ 1`**, sheaves of sets: here the part "depth at each point gives depth along the
complement" needs no hypothesis on `U`. -/
theorem hasEtaleDepth_one_of_hasEtaleDepthAt (h : ∀ y, y ∉ U → HasEtaleDepthAt F y 1) :
    HasEtaleDepth U F 1 := by
  refine hasEtaleDepth_one_of_hasPointDepth fun y hy ↦ ?_
  exact LocalModel.exists_ofGeometricPoint F (P := fun _ M ↦ M.HasPointDepth 1)
    fun Ω _ _ ξ hξ ↦ (h y hy Ω ξ hξ).hasSectionDepth

end SGA.SGA2.ExposeXIV
