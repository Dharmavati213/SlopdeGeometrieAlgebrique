/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.SectionsSpread
import SGA.SGA1.ExposeXIII.StratumSections

/-!
# SGA 1, Exposé XIII, 2.4 2): charts exist

Let `i : U ⟶ X` be quasi-compact and quasi-separated, `V ⟶ U` a finite étale covering, connected along a set `T` of points of `X`, and `A` a locally
constant sheaf of finite sets on `U`.

* `exists_stratumChart`: if `A` and `V` become constant on `V ×_X Spec 𝒪^{sh}` at a geometric point in `T`, there is a `StratumChart` near this point.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite TopologicalSpace IsLocalRing
open AlgebraicGeometry.Scheme (SectionMap section_eq_of_local etalePullback etaleYoneda IsLocallyConstantFiniteSheaf)

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA1.ExposeXIII

open SGA.SGA1.ExposeV (geometricPointAt)

section IsGoodAt

variable {S : Scheme.{u}} {A A' : Sheaf S.smallEtaleTopology (Type u)} {V V' : S.Etale} {E : Type u} {x : E → A.obj.obj (op V)}

/-- The restriction of a good family is good. -/
lemma IsGoodAt.map (a : V' ⟶ V) {p : V'.left} (h : IsGoodAt x (a.left p)) : IsGoodAt (fun e ↦ A.obj.map a.op (x e)) p := by
  refine ⟨fun e e' W b w hw hee ↦ h.1 e e' W (b ≫ a) w ?_ ?_, fun W b w y hw ↦ ?_⟩
  · rw [← hw]
    rfl
  · rw [op_comp, Functor.map_comp_apply, Functor.map_comp_apply]
    exact hee
  · obtain ⟨e, W', c, hc, hy⟩ := h.2 W (b ≫ a) w y (by rw [← hw]; rfl)
    refine ⟨e, W', c, hc, hy.trans ?_⟩
    rw [← Category.assoc, op_comp, Functor.map_comp_apply]

/-- The image of a good family by an isomorphism is good. -/
lemma IsGoodAt.of_iso (φ : A ≅ A') {p : V.left} (h : IsGoodAt x p) : IsGoodAt (fun e ↦ φ.hom.hom.app (op V) (x e)) p := by
  have hinv (W : S.Etale) (y : A.obj.obj (op W)) : φ.inv.hom.app (op W) (φ.hom.hom.app (op W) y) = y :=
    congr($(φ.hom_inv_id).hom.app (op W) y)
  have hinv' (W : S.Etale) (y : A'.obj.obj (op W)) : φ.hom.hom.app (op W) (φ.inv.hom.app (op W) y) = y :=
    congr($(φ.inv_hom_id).hom.app (op W) y)
  have hn {W W' : S.Etale} (b : W' ⟶ W) (y : A.obj.obj (op W)) :
      A'.obj.map b.op (φ.hom.hom.app (op W) y) = φ.hom.hom.app (op W') (A.obj.map b.op y) := (φ.hom.hom.naturality_apply b.op y).symm
  have hn' {W W' : S.Etale} (b : W' ⟶ W) (y : A'.obj.obj (op W)) :
      A.obj.map b.op (φ.inv.hom.app (op W) y) = φ.inv.hom.app (op W') (A'.obj.map b.op y) := (φ.inv.hom.naturality_apply b.op y).symm
  refine ⟨fun e e' W b w hw hee ↦ h.1 e e' W b w hw ?_, fun W b w y hw ↦ ?_⟩
  · rw [hn, hn] at hee
    rw [← hinv W (A.obj.map b.op (x e)), hee, hinv]
  · obtain ⟨e, W', c, hc, hy⟩ := h.2 W b w (φ.inv.hom.app (op W) y) hw
    refine ⟨e, W', c, hc, ?_⟩
    rw [hn, ← hy, hn', hinv']

/-- A good family, indexed by its image. -/
lemma IsGoodAt.range {p : V.left} (h : IsGoodAt x p) : IsGoodAt (fun s : Set.range x ↦ s.1) p := by
  refine ⟨?_, fun W b w y hw ↦ ?_⟩
  · rintro ⟨_, e, rfl⟩ ⟨_, e', rfl⟩ W b w hw hee
    obtain rfl := h.1 e e' W b w hw hee
    rfl
  · obtain ⟨e, W', c, hc, hy⟩ := h.2 W b w y hw
    exact ⟨⟨x e, e, rfl⟩, W', c, hc, hy⟩

end IsGoodAt

/-- Let `G ⟶ U` be a finite étale covering with a section through each point over `D`. An element of the fibre at a geometric point of `D` is the value
of a section. -/
lemma exists_etaleYoneda_app_eq {U : Scheme.{u}} {D G : U.Etale} [IsFinite G.hom] {K : Type u} [Field K] [IsSepClosed K] {m : Spec (.of K) ⟶ U}
    {A' : Sheaf (Spec (.of K)).smallEtaleTopology (Type u)} {Θ : SectionMap m ((etaleYoneda U).obj G).obj A'.obj} (HΘ : Θ.IsInverseImage)
    (h : HasSections (pullback.snd G.hom D.hom)) (τ : Spec (.of K) ⟶ D.left) (hτ : τ ≫ D.hom = (Scheme.Etale.top (Spec (.of K))).hom ≫ m)
    (e : A'.obj.obj (op (Scheme.Etale.top (Spec (.of K))))) :
    ∃ s : D ⟶ G, Θ.app (W := D) (V := Scheme.Etale.top (Spec (.of K))) τ hτ s = e := by
  have hG : Etale G.hom := G.prop
  obtain ⟨V', a, N, k, hk, z, ⟨v', hv'⟩, hz⟩ := HΘ.exists_local (Scheme.Etale.top (Spec (.of K))) e (closedPoint K)
  have hV' : Etale V'.hom := V'.prop
  obtain ⟨σ, hσ, -⟩ := Scheme.exists_fac_of_etale_of_isSepClosed V'.hom (𝟙 (Spec (.of K))) v' (Subsingleton.elim (α := ↥(Spec (.of K))) _ _)
  let r : Scheme.Etale.top (Spec (.of K)) ⟶ V' := MorphismProperty.Over.homMk σ hσ
  have hr : r ≫ a = 𝟙 _ := (Scheme.Etale.isTerminalTop _).hom_ext _ _
  have hσk : (σ ≫ k) ≫ N.hom = (Scheme.Etale.top (Spec (.of K))).hom ≫ m := by
    rw [Category.assoc, hk, reassoc_of% hσ]
    exact (Category.id_comp m).symm
  have he : Θ.app (W := N) (V := Scheme.Etale.top (Spec (.of K))) (σ ≫ k) hσk z = e := by
    refine (Θ.map_app k hk r (σ ≫ k) hσk rfl z).symm.trans ?_
    rw [← hz, ← Functor.map_comp_apply, ← op_comp, hr, op_id, Functor.map_id_apply]
  change N ⟶ G at z
  let g : Spec (.of K) ⟶ G.left := (σ ≫ k) ≫ z.left
  have hg : g ≫ G.hom = τ ≫ D.hom := by
    rw [Category.assoc, MorphismProperty.Over.w z]
    exact hσk.trans hτ.symm
  let γ : Spec (.of K) ⟶ pullback G.hom D.hom := pullback.lift g τ hg
  obtain ⟨t, ht, hmem⟩ := h (γ (closedPoint K))
  have htγ : τ ≫ t = γ := comp_eq_of_mem_range (pullback.snd G.hom D.hom) ht (pullback.lift_snd _ _ _) (closedPoint K) hmem
  let s : D ⟶ G := MorphismProperty.Over.homMk (t ≫ pullback.fst G.hom D.hom) (by
    refine (Category.assoc _ _ _).trans ?_
    rw [pullback.condition, reassoc_of% ht])
  have hs : τ ≫ s.left = g := by
    change τ ≫ t ≫ pullback.fst G.hom D.hom = g
    rw [reassoc_of% htγ]
    exact pullback.lift_fst _ _ _
  refine ⟨s, ?_⟩
  have e₁ := Θ.app_map (V := Scheme.Etale.top (Spec (.of K))) τ hτ s g (hg.trans hτ) hs (𝟙 G)
  have e₂ := Θ.app_map (V := Scheme.Etale.top (Spec (.of K))) (σ ≫ k) hσk z g (hg.trans hτ) rfl (𝟙 G)
  have e₃ : ((etaleYoneda U).obj G).obj.map s.op (𝟙 G) = s := Category.comp_id s
  have e₄ : ((etaleYoneda U).obj G).obj.map z.op (𝟙 G) = z := Category.comp_id z
  rw [e₃] at e₁
  rw [e₄] at e₂
  exact e₁.trans (e₂.symm.trans he)

variable {X U : Scheme.{u}} {i : U ⟶ X} {V : U.Etale} [QuasiCompact (V.hom ≫ i)] [QuasiSeparated (V.hom ≫ i)] {T : Set X}
  (hT : IsConnectedAlong (V.hom ≫ i) T)

include hT

/-- Let `G ⟶ U` be a finite étale covering with a section through each point over `V ×_X W`. Near a point over `T`, a finite family of sections
represents each germ exactly once. -/
theorem IsConnectedAlong.exists_family_etaleYoneda {G : U.Etale} [IsFinite G.hom] {W : X.Etale} (w : W.left) (hw : W.hom w ∈ T)
    (h : HasSections (pullback.snd G.hom ((overCover i V).obj W).hom)) :
    ∃ (E : Type u) (_ : Finite E) (W' : X.Etale) (a : W' ⟶ W) (s : E → ((overCover i V).obj W' ⟶ G)), w ∈ Set.range a.left ∧
      ∀ p, IsGoodAt (A := (etaleYoneda U).obj G) s p := by
  have hG : Etale G.hom := G.prop
  have hW : Etale W.hom := W.prop
  let D := (overCover i V).obj W
  let A := (etaleYoneda U).obj G
  have hA : IsLocallyConstantFiniteSheaf A := Scheme.isLocallyConstantFiniteSheaf_etaleYoneda G
  let η := geometricPointAt W.left w
  have hK : ConnectedSpace ↥(pullback η.fromSpecStrictLocalization (pullback.fst W.hom (V.hom ≫ i))) :=
    hT.etale W.hom _ η ((imagePoint_geometricPointAt w).symm ▸ hw)
  obtain ⟨k₀⟩ := hK.toNonempty
  let κ := geometricPointAt _ k₀
  have hκ : κ (closedPoint _) = k₀ := (κ.apply_eq_imagePoint _).trans (imagePoint_geometricPointAt k₀)
  let τ : Spec (.of _) ⟶ D.left := κ ≫ pullback.snd η.fromSpecStrictLocalization (pullback.fst W.hom (V.hom ≫ i))
  let m := τ ≫ D.hom
  let Θ := sheafUnitMap m A
  have HΘ : Θ.IsInverseImage := isInverseImage_sheafUnitMap m A
  let E := ((etalePullback m).obj A).obj.obj (op (Scheme.Etale.top (Spec (.of (AlgebraicClosure _)))))
  have hE : Finite E := finite_sections_of_isLocallyConstantFiniteSheaf (hA.etalePullback m)
  have hτ : τ ≫ D.hom = (Scheme.Etale.top (Spec (.of _))).hom ≫ m := (Category.id_comp m).symm
  have hex (e : E) := exists_etaleYoneda_app_eq HΘ h τ hτ e
  choose s hs using hex
  have hg₀ : IsGoodAt (A := A) s (τ (closedPoint _)) := isGoodAt_of_bijective HΘ τ hτ (by
    have : (fun e ↦ Θ.app (W := D) (V := Scheme.Etale.top (Spec (.of _))) τ hτ (s e)) = id := funext hs
    rw [this]
    exact Function.bijective_id) rfl
  have hcl : IsClopen {p : D.left | IsGoodAt (A := A) s p} := isClopen_isGoodAt (z := 𝟙 U) (hA.etalePullback (𝟙 U)) D.hom (𝟙 D.left)
    ((Category.id_comp _).trans (Category.comp_id _).symm)
  have hlc : IsLocallyConstant fun p : D.left ↦ IsGoodAt (A := A) s p := (IsLocallyConstant.iff_eventually_eq _).2 fun p ↦ by
    by_cases hp : IsGoodAt (A := A) s p
    · exact Filter.mem_of_superset (hcl.2.mem_nhds hp) fun p' hp' ↦ propext ⟨fun _ ↦ hp, fun _ ↦ hp'⟩
    · exact Filter.mem_of_superset (hcl.compl.2.mem_nhds hp) fun p' hp' ↦ propext ⟨fun q ↦ (hp' q).elim, fun q ↦ (hp q).elim⟩
  obtain ⟨c, W', a, ha, hc, hk⟩ := hT.exists_constant w hw hlc
  have hc' : c := by
    rw [← hk k₀, ← hκ, ← Scheme.Hom.comp_apply]
    exact hg₀
  exact ⟨E, hE, W', a, fun e ↦ (overCover i V).map a ≫ s e, ha, fun p ↦ IsGoodAt.map (A := A) ((overCover i V).map a) ((hc p).symm ▸ hc')⟩

omit [QuasiCompact (V.hom ≫ i)] [QuasiSeparated (V.hom ≫ i)] hT in
/-- A map to `V ×_X W` is given by a map to `V` and a map to `U ×_X W`. -/
lemma exists_overCover_lift_fst {W : X.Etale} {Z : U.Etale} (r : Z ⟶ (Scheme.Etale.pullback i).obj W) (v : Z ⟶ V) :
    ∃ m : Z ⟶ (overCover i V).obj W, m ≫ overCoverSnd i V W = r ∧ m ≫ overCoverFst i V W = v := by
  have hv : v.left ≫ V.hom = Z.hom := MorphismProperty.Over.w v
  have hr : r.left ≫ pullback.snd W.hom i = Z.hom := MorphismProperty.Over.w r
  have hf : (r.left ≫ pullback.fst W.hom i) ≫ W.hom = v.left ≫ V.hom ≫ i := by
    rw [Category.assoc, pullback.condition, reassoc_of% hr, reassoc_of% hv]
  let m : Z ⟶ (overCover i V).obj W := MorphismProperty.Over.homMk (pullback.lift (r.left ≫ pullback.fst W.hom i) v.left hf) (by
    change pullback.lift _ _ _ ≫ pullback.snd W.hom (V.hom ≫ i) ≫ V.hom = Z.hom
    rw [pullback.lift_snd_assoc, hv])
  refine ⟨m, MorphismProperty.Over.Hom.ext (pullback.hom_ext ?_ ?_), MorphismProperty.Over.Hom.ext (pullback.lift_snd _ _ _)⟩
  · change (m.left ≫ (overCoverSnd i V W).left) ≫ pullback.fst W.hom i = _
    rw [Category.assoc]
    exact (congrArg (m.left ≫ ·) (pullback.lift_fst _ _ _)).trans (pullback.lift_fst _ _ _)
  · exact (MorphismProperty.Over.w (m ≫ overCoverSnd i V W)).trans (MorphismProperty.Over.w r).symm

omit [QuasiCompact (V.hom ≫ i)] [QuasiSeparated (V.hom ≫ i)] hT in
lemma overCover_hom_ext {W : X.Etale} {Z : U.Etale} {a b : Z ⟶ (overCover i V).obj W} (h₁ : a ≫ overCoverSnd i V W = b ≫ overCoverSnd i V W)
    (h₂ : a ≫ overCoverFst i V W = b ≫ overCoverFst i V W) : a = b := by
  refine MorphismProperty.Over.Hom.ext (pullback.hom_ext ?_ ?_)
  · have e : (overCoverSnd i V W).left ≫ pullback.fst W.hom i = pullback.fst W.hom (V.hom ≫ i) := pullback.lift_fst _ _ _
    have e' : a.left ≫ (overCoverSnd i V W).left = b.left ≫ (overCoverSnd i V W).left :=
      congrArg (fun q : Z ⟶ (Scheme.Etale.pullback i).obj W ↦ q.left) h₁
    change a.left ≫ pullback.fst W.hom (V.hom ≫ i) = b.left ≫ pullback.fst W.hom (V.hom ≫ i)
    rw [← e, reassoc_of% e']
  · exact congrArg (fun q : Z ⟶ V ↦ q.left) h₂

omit [QuasiCompact (V.hom ≫ i)] [QuasiSeparated (V.hom ≫ i)] hT in
/-- Finitely many properties which hold near a point hold on a common neighbourhood. -/
lemma exists_common_nbhd {J : Type*} [Finite J] {W : X.Etale} (w : W.left) {P : J → ∀ W' : X.Etale, (W' ⟶ W) → Prop}
    (hP : ∀ (j) (W' W'' : X.Etale) (a : W' ⟶ W) (b : W'' ⟶ W'), P j W' a → P j W'' (b ≫ a))
    (h : ∀ j, ∃ (W' : X.Etale) (a : W' ⟶ W), w ∈ Set.range a.left ∧ P j W' a) :
    ∃ (W' : X.Etale) (a : W' ⟶ W), w ∈ Set.range a.left ∧ ∀ j, P j W' a := by
  classical
  have := Fintype.ofFinite J
  suffices ∀ s : Finset J, ∃ (W' : X.Etale) (a : W' ⟶ W), w ∈ Set.range a.left ∧ ∀ j ∈ s, P j W' a by
    obtain ⟨W', a, ha, h'⟩ := this Finset.univ
    exact ⟨W', a, ha, fun j ↦ h' j (Finset.mem_univ j)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨W, 𝟙 W, ⟨w, rfl⟩, fun j hj ↦ (Finset.notMem_empty j hj).elim⟩
  | insert j s _ ih =>
    obtain ⟨W₁, a₁, ⟨w₁, hw₁⟩, h₁⟩ := ih
    obtain ⟨W₂, a₂, ⟨w₂, hw₂⟩, h₂⟩ := h j
    obtain ⟨x, hx₁, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := a₁.left) (g := a₂.left) w₁ w₂ (hw₁.trans hw₂.symm)
    let p₁ := Scheme.Etale.fibreOverFst a₁ a₂
    let p₂ := Scheme.Etale.fibreOverSnd a₁ a₂
    have hp : p₁ ≫ a₁ = p₂ ≫ a₂ := Scheme.Etale.fibreOver_condition a₁ a₂
    refine ⟨Scheme.Etale.fibreOver a₁ a₂, p₁ ≫ a₁, ⟨x, ?_⟩, fun k hk ↦ ?_⟩
    · refine (Scheme.Hom.comp_apply _ _ _).trans ?_
      exact (congrArg a₁.left hx₁).trans hw₁
    · rcases Finset.mem_insert.1 hk with rfl | hk
      · rw [hp]
        exact hP k _ _ a₂ p₂ h₂
      · exact hP k _ _ a₁ p₁ (h₁ k hk)

/-- **Charts exist**: let `A` be represented by a finite étale covering `B` of `U`. If `B` and `V` have sections through each point over `V ×_X W`,
there is a chart near each point of `W` over `T`. -/
theorem IsConnectedAlong.exists_stratumChart [IsFinite V.hom] {A : Sheaf U.smallEtaleTopology (Type u)} {B : U.Etale} [IsFinite B.hom]
    (φ : (etaleYoneda U).obj B ≅ A) {W : X.Etale} (w : W.left) (hw : W.hom w ∈ T)
    (hB : HasSections (pullback.snd B.hom ((overCover i V).obj W).hom)) (hV : HasSections (pullback.snd V.hom ((overCover i V).obj W).hom)) :
    ∃ (W₀ : X.Etale) (a : W₀ ⟶ W), w ∈ Set.range a.left ∧ Nonempty (StratumChart i V A W₀) := by
  have hwa {W' : X.Etale} (a : W' ⟶ W) (w' : W'.left) (h : a.left w' = w) : W'.hom w' ∈ T := by
    have h₁ : a.left ≫ W.hom = W'.hom := MorphismProperty.Over.w a
    rw [← h₁]
    exact (Scheme.Hom.comp_apply _ _ _).trans (congrArg W.hom h) ▸ hw
  obtain ⟨E, hE, W₁, a₁, s₁, ⟨w₁, hw₁⟩, hs₁⟩ := hT.exists_family_etaleYoneda w hw hB
  have hV₁ : HasSections (pullback.snd V.hom ((overCover i V).obj W₁).hom) :=
    hV.pullback_snd_of_comp ((overCover i V).map a₁).left (MorphismProperty.Over.w _)
  obtain ⟨E', hE', W₂, a₂, ζ, ⟨w₂, hw₂⟩, hζ⟩ := hT.exists_family_etaleYoneda w₁ (hwa a₁ w₁ hw₁) hV₁
  have hw₂' : (a₂ ≫ a₁).left w₂ = w := (Scheme.Hom.comp_apply _ _ _).trans ((congrArg a₁.left hw₂).trans hw₁)
  let s (e : E) : A.obj.obj (op ((overCover i V).obj W₂)) := A.obj.map ((overCover i V).map a₂).op (φ.hom.hom.app _ (s₁ e))
  have hs (p) : IsGoodAt s p := IsGoodAt.map ((overCover i V).map a₂) (IsGoodAt.of_iso φ (hs₁ _))
  choose ζ' hζ'₁ hζ'₂ using fun l ↦ exists_overCover_lift_fst (overCoverSnd i V W₂) (ζ l)
  let P : (E' × E) ⊕ (E' × E') → ∀ W' : X.Etale, (W' ⟶ W₂) → Prop
    | .inl (l, e), _, a => ∃ e', A.obj.map ((overCover i V).map a ≫ ζ' l).op (s e) = A.obj.map ((overCover i V).map a).op (s e')
    | .inr (l, m), _, a => ∃ n, (overCover i V).map a ≫ ζ' l ≫ ζ m = (overCover i V).map a ≫ ζ n
  obtain ⟨W₀, a, ⟨w₀, hw₀⟩, hP⟩ := exists_common_nbhd (P := P) w₂ (by
    rintro (⟨l, e⟩ | ⟨l, m⟩) W' W'' a b ⟨e', h⟩
    · refine ⟨e', ?_⟩
      rw [Functor.map_comp, Category.assoc, op_comp, Functor.map_comp_apply, h, ← Functor.map_comp_apply, ← op_comp]
    · refine ⟨e', ?_⟩
      rw [Functor.map_comp, Category.assoc, h, Category.assoc]) (by
    rintro (⟨l, e⟩ | ⟨l, m⟩)
    · obtain ⟨e', W', a, ha, h⟩ := hT.exists_eq_nbhd hs (𝟙 W₂) w₂ (hwa (a₂ ≫ a₁) w₂ hw₂') (A.obj.map (ζ' l).op (s e))
      refine ⟨W', a, ha, e', ?_⟩
      rw [op_comp, Functor.map_comp_apply, h, Category.comp_id]
    · obtain ⟨n, W', a, ha, h⟩ := hT.exists_eq_nbhd (A := (etaleYoneda U).obj V) hζ (𝟙 W₂) w₂ (hwa (a₂ ≫ a₁) w₂ hw₂') (ζ' l ≫ ζ m)
      refine ⟨W', a, ha, n, ?_⟩
      rw [Category.comp_id] at h
      exact h)
  let D := (overCover i V).obj W₀
  let α : D ⟶ (overCover i V).obj W₂ := (overCover i V).map a
  let t (e : E) : A.obj.obj (op D) := A.obj.map α.op (s e)
  let L : Set (D ⟶ D) := {m | m ≫ overCoverSnd i V W₀ = overCoverSnd i V W₀ ∧ ∃ l, m ≫ overCoverFst i V W₀ = α ≫ ζ l}
  have hLα {m : D ⟶ D} (hm : m ≫ overCoverSnd i V W₀ = overCoverSnd i V W₀) {l : E'} (hl : m ≫ overCoverFst i V W₀ = α ≫ ζ l) :
      m ≫ α = α ≫ ζ' l := by
    refine overCover_hom_ext ?_ ?_
    · rw [Category.assoc, Category.assoc, hζ'₁]
      change m ≫ (overCover i V).map a ≫ _ = (overCover i V).map a ≫ _
      rw [overCover_map_snd, reassoc_of% hm]
    · rw [Category.assoc, Category.assoc, hζ'₂, ← hl]
      exact congrArg (m ≫ ·) (overCover_map_fst i V a)
  have hLeq {m m' : D ⟶ D} (hm : m ≫ overCoverSnd i V W₀ = overCoverSnd i V W₀) (hm' : m' ≫ overCoverSnd i V W₀ = overCoverSnd i V W₀) {l : E'}
      (hl : m ≫ overCoverFst i V W₀ = α ≫ ζ l) (hl' : m' ≫ overCoverFst i V W₀ = α ≫ ζ l) : m = m' :=
    overCover_hom_ext (hm.trans hm'.symm) (hl.trans hl'.symm)
  refine ⟨W₀, a ≫ a₂ ≫ a₁, ⟨w₀, ?_⟩, ⟨{
    S := Set.range t
    finS := Set.finite_range t
    goodS := fun p ↦ IsGoodAt.range (IsGoodAt.map α (hs _))
    L := L
    finL := ?_
    comp_snd := fun l hl ↦ hl.1
    cover := fun Z b c hbc z ↦ ?_
    uniq := ?_
    map_mem := ?_
    comp_mem := ?_ }⟩⟩
  · exact (Scheme.Hom.comp_apply _ _ _).trans ((congrArg (a₂ ≫ a₁).left hw₀).trans hw₂')
  · choose f hf using fun m : L ↦ m.2.2
    have hfin : Finite L := (Finite.of_injective f fun m m' h ↦ Subtype.ext (hLeq m.2.1 m'.2.1 (hf m) ((hf m').trans (by rw [h]))))
    exact Set.toFinite L
  · obtain ⟨l, Z', k, hk, h⟩ := (hζ ((b ≫ α).left z)).2 Z (b ≫ α) z (c ≫ overCoverFst i V W₀) rfl
    obtain ⟨m, hm₁, hm₂⟩ := exists_overCover_lift_fst (overCoverSnd i V W₀) (α ≫ ζ l)
    refine ⟨m, ⟨hm₁, l, hm₂⟩, Z', k, hk, overCover_hom_ext ?_ ?_⟩
    · rw [Category.assoc, Category.assoc, Category.assoc, hm₁, hbc]
    · rw [Category.assoc, Category.assoc, Category.assoc, hm₂]
      refine Eq.trans h ?_
      exact (Category.assoc _ _ _).trans (congrArg (k ≫ ·) (Category.assoc _ _ _))
  · rintro Z b ⟨z⟩ m ⟨hm, l, hl⟩ m' ⟨hm', l', hl'⟩ h
    obtain rfl : l = l' := (hζ ((b ≫ α).left z)).1 l l' Z (b ≫ α) z rfl (by
      change (b ≫ α) ≫ ζ l = (b ≫ α) ≫ ζ l'
      rw [Category.assoc, Category.assoc, ← hl, ← hl', ← Category.assoc, ← Category.assoc, h])
    exact hLeq hm hm' hl hl'
  · rintro m ⟨hm, l, hl⟩ _ ⟨e, rfl⟩
    obtain ⟨e', h⟩ := hP (.inl (l, e))
    refine ⟨e', ?_⟩
    change A.obj.map α.op (s e') = A.obj.map m.op (A.obj.map α.op (s e))
    refine Eq.trans h.symm ?_
    have h₁ : A.obj.map (α ≫ ζ' l).op (s e) = A.obj.map (m ≫ α).op (s e) := by rw [hLα hm hl]
    exact h₁.trans (Functor.map_comp_apply A.obj α.op m.op (s e))
  · rintro m ⟨hm, l, hl⟩ m' ⟨hm', l', hl'⟩
    obtain ⟨n, h⟩ := hP (.inr (l, l'))
    refine ⟨by rw [Category.assoc, hm', hm], n, ?_⟩
    rw [Category.assoc, hl', ← Category.assoc, hLα hm hl, Category.assoc]
    exact h

end SGA.SGA1.ExposeXIII
