/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Etale.TorsorHomLift
import SGA.SGA1.ExposeXIII.ConstantAlongSpecializations

/-!
# SGA 1, Exposé XIII, 2.4 2): morphisms that are connected over the strict localizations

Let `q : N ⟶ X` be a morphism and `T` a set of points of `X`.

* `IsConnectedAlong q T`: for each geometric point of `X` in `T`, the scheme `N ×_X Spec 𝒪^{sh}` is connected.
* `IsConnectedAlong.exists_constant_nbhd`: then a locally constant function on `N ×_X W` is constant near each point of `W` over `T`.
* `IsConnectedAlong.exists_eq_nbhd`: let `V` be étale over `U`, and `U ⟶ X`. If `V` is connected along `T`, and if sections `s e` of a sheaf over
  `V ×_X W₀` represent each germ exactly once, then each section over `V ×_X W` is one of the `s e`, near each point of `W` over `T`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite TopologicalSpace IsLocalRing
open AlgebraicGeometry.Scheme (section_eq_of_local)

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA1.ExposeXIII

open SGA.SGA1.ExposeV (geometricPointAt)

section Def

variable {X N : Scheme.{u}}

/-- For each geometric point of `X` in `T`, the scheme `N ×_X Spec 𝒪^{sh}` is connected. -/
def IsConnectedAlong (q : N ⟶ X) (T : Set X) : Prop :=
  ∀ (Ω : Type u) [Field Ω] [IsSepClosed Ω] (ξ : Spec (.of Ω) ⟶ X), ξ.imagePoint ∈ T →
    ConnectedSpace ↥(pullback ξ.fromSpecStrictLocalization q)

lemma IsConnectedAlong.mono {q : N ⟶ X} {T T' : Set X} (h : IsConnectedAlong q T) (hT : T' ⊆ T) : IsConnectedAlong q T' :=
  fun Ω _ _ ξ hξ ↦ h Ω ξ (hT hξ)

/-- The base change along an étale morphism. -/
theorem IsConnectedAlong.etale {q : N ⟶ X} {T : Set X} (h : IsConnectedAlong q T) {W : Scheme.{u}} (b : W ⟶ X) [Etale b] :
    IsConnectedAlong (pullback.fst b q) (b ⁻¹' T) := fun Ω _ _ ξ hξ ↦ by
  have hx : (ξ ≫ b).imagePoint ∈ T := by
    rw [Scheme.Hom.imagePoint_comp]
    exact hξ
  have hc := h Ω (ξ ≫ b) hx
  let σ := b.strictLocalizationMap ξ
  have hσ : IsIso σ := Scheme.Hom.isIso_strictLocalizationMap _ _
  have hσb : σ ≫ (ξ ≫ b).fromSpecStrictLocalization = ξ.fromSpecStrictLocalization ≫ b :=
    Scheme.Hom.strictLocalizationMap_fromSpecStrictLocalization _ _
  let r : pullback ξ.fromSpecStrictLocalization (pullback.fst b q) ⟶ pullback (ξ ≫ b).fromSpecStrictLocalization q :=
    pullback.lift (pullback.fst _ _ ≫ σ) (pullback.snd _ _ ≫ pullback.snd b q) (by
      rw [Category.assoc, hσb, pullback.condition_assoc, Category.assoc, pullback.condition])
  have sq : IsPullback r (pullback.fst ξ.fromSpecStrictLocalization (pullback.fst b q)) (pullback.fst (ξ ≫ b).fromSpecStrictLocalization q) σ := by
    refine IsPullback.of_right (h₁₂ := pullback.snd _ q) (h₂₂ := (ξ ≫ b).fromSpecStrictLocalization) (v₁₃ := q) ?_ (pullback.lift_fst _ _ _)
      (IsPullback.of_hasPullback (ξ ≫ b).fromSpecStrictLocalization q).flip
    rw [pullback.lift_snd, hσb]
    exact (IsPullback.of_hasPullback ξ.fromSpecStrictLocalization (pullback.fst b q)).flip.paste_horiz (IsPullback.of_hasPullback b q).flip
  have hr : IsIso r := sq.isIso_fst_of_isIso
  exact (asIso r).hom.homeomorph.symm.surjective.connectedSpace (asIso r).hom.homeomorph.symm.continuous

end Def

section Nbhd

variable {X N : Scheme.{u}}

lemma quasiCompact_ι_of_isClosed (O : N.Opens) (hO : IsClosed (O : Set N)) : QuasiCompact O.ι := by
  refine ⟨fun K _ hc ↦ ?_⟩
  rw [O.ι.isOpenEmbedding.isInducing.isCompact_iff, Set.image_preimage_eq_inter_range, Scheme.Opens.range_ι]
  exact hc.inter_right hO

/-- If `N ×_X Spec 𝒪^{sh}` is connected, a locally constant function on `N` is constant on `N ×_X W`, for an étale neighbourhood `W` of the
point. -/
theorem exists_constant_nbhd (q : N ⟶ X) [QuasiCompact q] [QuasiSeparated q] {Ω : Type u} [Field Ω] [IsSepClosed Ω] (ξ : Spec (.of Ω) ⟶ X)
    (hK : ConnectedSpace ↥(pullback ξ.fromSpecStrictLocalization q)) {C : Type*} {f : N → C} (hf : IsLocallyConstant f) :
    ∃ (c : C) (l : ξ.AffineEtaleNbhd), (∀ p : ↥(pullback l.nbhd.hom q), f (pullback.snd l.nbhd.hom q p) = c) ∧
      ∀ k : ↥(pullback ξ.fromSpecStrictLocalization q), f (pullback.snd ξ.fromSpecStrictLocalization q k) = c := by
  let j : pullback ξ.fromSpecStrictLocalization q ⟶ N := pullback.snd _ _
  obtain ⟨k₀⟩ := hK.toNonempty
  have hc (k) : f (j k) = f (j k₀) := (hf.comp_continuous j.continuous).apply_eq_of_preconnectedSpace k k₀
  let O : N.Opens := ⟨f ⁻¹' {f (j k₀)}ᶜ, hf _⟩
  have hO : IsClosed (O : Set N) := isOpen_compl_iff.1 (by
    change IsOpen (f ⁻¹' {f (j k₀)}ᶜ)ᶜ
    rw [← Set.preimage_compl, compl_compl]
    exact hf _)
  have hOq := quasiCompact_ι_of_isClosed O hO
  obtain ⟨l, hl⟩ := exists_isEmpty_nbhd (O.ι ≫ q) ξ ⟨fun ω ↦ by
    let o : (O : Scheme.{u}) := pullback.snd ξ.fromSpecStrictLocalization (O.ι ≫ q) ω
    obtain ⟨z, -, hz⟩ := Scheme.Pullback.exists_preimage_pullback (f := ξ.fromSpecStrictLocalization) (g := q)
      (pullback.fst ξ.fromSpecStrictLocalization (O.ι ≫ q) ω) (O.ι o) (by
        rw [← Scheme.Hom.comp_apply, pullback.condition, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply])
    exact o.2 (Set.mem_singleton_iff.2 ((congrArg f hz).symm.trans (hc z)))⟩
  refine ⟨f (j k₀), l, fun p ↦ ?_, hc⟩
  by_contra hne
  let o : (O : Scheme.{u}) := ⟨pullback.snd l.nbhd.hom q p, hne⟩
  obtain ⟨y, -, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := l.nbhd.hom) (g := O.ι ≫ q) (pullback.fst l.nbhd.hom q p) o (by
    rw [← Scheme.Hom.comp_apply, pullback.condition, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply]
    rfl)
  exact hl.elim y

end Nbhd

section Cover

variable {X U : Scheme.{u}} (i : U ⟶ X) (V : U.Etale)

/-- The functor `W ↦ V ×_X W`, for `V` étale over `U` and `U ⟶ X`. -/
noncomputable abbrev overCover : X.Etale ⥤ U.Etale := Scheme.Etale.pullback (V.hom ≫ i) ⋙ Scheme.Etale.map V.hom

/-- The projection `V ×_X W ⟶ V`. -/
noncomputable def overCoverFst (W : X.Etale) : (overCover i V).obj W ⟶ V :=
  MorphismProperty.Over.homMk (pullback.snd W.hom (V.hom ≫ i)) rfl

lemma overCover_map_fst {W W' : X.Etale} (a : W' ⟶ W) : (overCover i V).map a ≫ overCoverFst i V W = overCoverFst i V W' :=
  MorphismProperty.Over.Hom.ext (pullback.lift_snd _ _ _)

/-- The projection `V ×_X W ⟶ U ×_X W`. -/
noncomputable def overCoverSnd (W : X.Etale) : (overCover i V).obj W ⟶ (Scheme.Etale.pullback i).obj W :=
  MorphismProperty.Over.homMk (pullback.lift (pullback.fst _ _) (pullback.snd W.hom (V.hom ≫ i) ≫ V.hom) (by
    rw [pullback.condition, Category.assoc])) (pullback.lift_snd _ _ _)

lemma overCover_map_snd {W W' : X.Etale} (a : W' ⟶ W) :
    (overCover i V).map a ≫ overCoverSnd i V W = overCoverSnd i V W' ≫ (Scheme.Etale.pullback i).map a := by
  refine MorphismProperty.Over.Hom.ext (pullback.hom_ext ?_ ?_)
  · change (((overCover i V).map a).left ≫ (overCoverSnd i V W).left) ≫ pullback.fst W.hom i =
      ((overCoverSnd i V W').left ≫ ((Scheme.Etale.pullback i).map a).left) ≫ pullback.fst W.hom i
    have h₁ : (overCoverSnd i V W).left ≫ pullback.fst W.hom i = pullback.fst W.hom (V.hom ≫ i) := pullback.lift_fst _ _ _
    have h₂ : ((Scheme.Etale.pullback i).map a).left ≫ pullback.fst W.hom i = pullback.fst W'.hom i ≫ a.left := pullback.lift_fst _ _ _
    have h₃ : (overCoverSnd i V W').left ≫ pullback.fst W'.hom i = pullback.fst W'.hom (V.hom ≫ i) := pullback.lift_fst _ _ _
    rw [Category.assoc, Category.assoc, h₁, h₂, reassoc_of% h₃]
    exact pullback.lift_fst _ _ _
  · have h₁ := MorphismProperty.Over.w ((overCover i V).map a ≫ overCoverSnd i V W)
    have h₂ := MorphismProperty.Over.w (overCoverSnd i V W' ≫ (Scheme.Etale.pullback i).map a)
    exact h₁.trans h₂.symm

variable {i V} [QuasiCompact (V.hom ≫ i)] [QuasiSeparated (V.hom ≫ i)] {T : Set X} (hT : IsConnectedAlong (V.hom ≫ i) T)

include hT

omit [QuasiCompact (V.hom ≫ i)] [QuasiSeparated (V.hom ≫ i)] in
/-- A scheme over a point of `T` has a point in `V`. -/
lemma IsConnectedAlong.nonempty {W : X.Etale} (w : W.left) (hw : W.hom w ∈ T) : Nonempty ((overCover i V).obj W).left := by
  let ξ := geometricPointAt W.left w
  have hW : Etale W.hom := W.prop
  have h := hT.etale W.hom _ ξ ((imagePoint_geometricPointAt w).symm ▸ hw)
  obtain ⟨z⟩ := h.toNonempty
  exact ⟨pullback.snd ξ.fromSpecStrictLocalization (pullback.fst W.hom (V.hom ≫ i)) z⟩

/-- A locally constant function on `V ×_X W` is constant near each point of `W` over `T`. -/
theorem IsConnectedAlong.exists_constant {W : X.Etale} (w : W.left) (hw : W.hom w ∈ T) {C : Type*} {f : ((overCover i V).obj W).left → C}
    (hf : IsLocallyConstant f) : ∃ (c : C) (W' : X.Etale) (a : W' ⟶ W), w ∈ Set.range a.left ∧
      (∀ p, f (((overCover i V).map a).left p) = c) ∧ ∀ k : ↥(pullback (geometricPointAt W.left w).fromSpecStrictLocalization
        (pullback.fst W.hom (V.hom ≫ i))), f (pullback.snd _ (pullback.fst W.hom (V.hom ≫ i)) k) = c := by
  let ξ := geometricPointAt W.left w
  have hW : Etale W.hom := W.prop
  obtain ⟨c, l, hl, hk⟩ := exists_constant_nbhd (pullback.fst W.hom (V.hom ≫ i)) ξ
    (hT.etale W.hom _ ξ ((imagePoint_geometricPointAt w).symm ▸ hw)) hf
  let a : (Scheme.Etale.map W.hom).obj l.nbhd ⟶ W := MorphismProperty.Over.homMk l.nbhd.hom rfl
  refine ⟨c, (Scheme.Etale.map W.hom).obj l.nbhd, a, ⟨l.point.left (closedPoint _), ?_⟩, fun p ↦ ?_, hk⟩
  · have h₁ : l.point.left ≫ l.nbhd.hom = ξ := Over.w l.point
    refine (Scheme.Hom.comp_apply l.point.left l.nbhd.hom _).symm.trans ?_
    rw [h₁]
    exact (ξ.apply_eq_imagePoint _).trans (imagePoint_geometricPointAt w)
  · let r : ((overCover i V).obj ((Scheme.Etale.map W.hom).obj l.nbhd)).left ⟶ pullback l.nbhd.hom (pullback.fst W.hom (V.hom ≫ i)) :=
      pullback.lift (pullback.fst _ _) ((overCover i V).map a).left (by
        have h₁ : ((overCover i V).map a).left ≫ pullback.fst W.hom (V.hom ≫ i) = pullback.fst _ _ ≫ a.left := pullback.lift_fst _ _ _
        exact h₁.symm)
    have h₁ : r ≫ pullback.snd _ _ = ((overCover i V).map a).left := pullback.lift_snd _ _ _
    rw [← h₁, Scheme.Hom.comp_apply]
    exact hl (r p)

/-- Let the sections `s e` of `A` over `V ×_X W₀` represent each germ exactly once. Then a section over `V ×_X W` is one of them, near each point
of `W` over `T`. -/
theorem IsConnectedAlong.exists_eq_nbhd {A : Sheaf U.smallEtaleTopology (Type u)} {W₀ : X.Etale} {E : Type u}
    {s : E → A.obj.obj (op ((overCover i V).obj W₀))} (hs : ∀ p, IsGoodAt s p) {W : X.Etale} (b : W ⟶ W₀) (w : W.left) (hw : W.hom w ∈ T)
    (y : A.obj.obj (op ((overCover i V).obj W))) : ∃ (e : E) (W' : X.Etale) (a : W' ⟶ W), w ∈ Set.range a.left ∧
      A.obj.map ((overCover i V).map a).op y = A.obj.map ((overCover i V).map (a ≫ b)).op (s e) := by
  let D := (overCover i V).obj W
  let D₀ := (overCover i V).obj W₀
  let β : D ⟶ D₀ := (overCover i V).map b
  let P (p : D.left) (e : E) : Prop := ∃ (Z : U.Etale) (c : Z ⟶ D) (_ : p ∈ Set.range c.left), A.obj.map c.op y = A.obj.map (c ≫ β).op (s e)
  have hex (p : D.left) : ∃ e, P p e := by
    obtain ⟨e, Z, c, hc, h⟩ := (hs (β.left p)).2 D β p y rfl
    exact ⟨e, Z, c, hc, h⟩
  have huniq {p : D.left} {e e' : E} (h : P p e) (h' : P p e') : e = e' := by
    obtain ⟨Z, c, ⟨z, hz⟩, h⟩ := h
    obtain ⟨Z', c', ⟨z', hz'⟩, h'⟩ := h'
    obtain ⟨x, hx₁, hx₂⟩ := Scheme.Pullback.exists_preimage_pullback (f := c.left) (g := c'.left) z z' (hz.trans hz'.symm)
    let N : U.Etale := Scheme.Etale.fibreOver c c'
    let p₁ : N ⟶ Z := Scheme.Etale.fibreOverFst c c'
    let p₂ : N ⟶ Z' := Scheme.Etale.fibreOverSnd c c'
    have hp : p₁ ≫ c = p₂ ≫ c' := Scheme.Etale.fibreOver_condition c c'
    refine (hs (β.left p)).1 e e' N (p₁ ≫ c ≫ β) x ?_ ?_
    · rw [← hz, ← hx₁]
      rfl
    · have h₁ := congrArg (A.obj.map p₁.op) h
      have h₂ := congrArg (A.obj.map p₂.op) h'
      rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp] at h₁ h₂
      rw [← h₁, hp, h₂, reassoc_of% hp]
  choose val hval using hex
  have hlc : IsLocallyConstant val := (IsLocallyConstant.iff_eventually_eq _).2 fun p ↦ by
    obtain ⟨Z, c, hc, h⟩ := hval p
    have hce := etale_left c
    exact Filter.eventually_of_mem (c.left.isOpenMap.isOpen_range.mem_nhds hc) fun p' hp' ↦ huniq (hval p') ⟨Z, c, hp', h⟩
  obtain ⟨e, W', a, ha, hae, -⟩ := hT.exists_constant w hw hlc
  refine ⟨e, W', a, ha, section_eq_of_local A fun p ↦ ?_⟩
  obtain ⟨Z, c, ⟨z, hz⟩, h⟩ := hae p ▸ hval (((overCover i V).map a).left p)
  let N : U.Etale := Scheme.Etale.fibreOver ((overCover i V).map a) c
  let p₁ : N ⟶ (overCover i V).obj W' := Scheme.Etale.fibreOverFst _ c
  let p₂ : N ⟶ Z := Scheme.Etale.fibreOverSnd _ c
  have hp : p₁ ≫ (overCover i V).map a = p₂ ≫ c := Scheme.Etale.fibreOver_condition _ c
  obtain ⟨x, hx₁, hx₂⟩ := Scheme.Pullback.exists_preimage_pullback (f := ((overCover i V).map a).left) (g := c.left) p z hz.symm
  refine ⟨N, p₁, x, hx₁, ?_⟩
  have h₁ := congrArg (A.obj.map p₂.op) h
  rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp] at h₁ ⊢
  rw [hp, h₁]
  refine congrArg (fun k : N ⟶ D₀ ↦ A.obj.map k.op (s e)) ?_
  rw [Functor.map_comp]
  exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ β) hp.symm)).trans (Category.assoc _ _ _)

end Cover

end SGA.SGA1.ExposeXIII
