/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.StratumTorsorSections

/-!
# SGA 1, Exposé XIII, 2.4 2): classes of torsors along a stratum

Let `i : U ⟶ X`, `V ⟶ U` an étale covering which is connected along a set `T` of points of `X`, and `F` a sheaf of groups on `U`, with a chart
over an étale `W₀ ⟶ X`.

* `StratumChart.exists_representatives`: there are finitely many torsors under `F` on `U ×_X W₀`, with sections over `V ×_X W₀`, whose classes represent
  each germ at a point over `T` of a class of torsors, exactly once. The torsors must have a section over `V ×_X W`, for a neighbourhood `W` of the point.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite TopologicalSpace
open AlgebraicGeometry.Scheme (SectionMap section_eq_of_local)

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA1.ExposeXIII

variable {X U : Scheme.{u}} {i : U ⟶ X} {V : U.Etale} {F : U.Etaleᵒᵖ ⥤ GrpCat.{u}}
  {hF : Presieve.IsSheaf U.smallEtaleTopology (F ⋙ forget GrpCat)} {W₀ : X.Etale}

namespace StratumChart

section Covered

variable {A : Sheaf U.smallEtaleTopology (Type u)} (C : StratumChart i V A W₀)

/-- The endomorphisms of `V ×_X W` given by the endomorphisms of the chart. -/
def lifts {W : X.Etale} (b : W ⟶ W₀) : Set (coverObj i V W ⟶ coverObj i V W) :=
  {l | ∃ m ∈ C.L, ∃ (n : (overCover i V).obj W ⟶ (overCover i V).obj W) (hn : n ≫ overCoverSnd i V W = overCoverSnd i V W),
    n ≫ (overCover i V).map b = (overCover i V).map b ≫ m ∧ l = coverEndo i V n hn}

lemma isCoveredByEndos_lifts {W : X.Etale} (b : W ⟶ W₀) : IsCoveredByEndos (C.lifts b) := fun T c d t ↦ by
  let T' : U.Etale := (Scheme.Etale.map (overProj i W)).obj T
  obtain ⟨c', hcl⟩ : ∃ c' : T' ⟶ (overCover i V).obj W, c'.left = c.left :=
    ⟨(Scheme.Etale.map (overProj i W)).map c ≫ coverObjHom i V W, Category.comp_id c.left⟩
  obtain ⟨d', hdl⟩ : ∃ d' : T' ⟶ (overCover i V).obj W, d'.left = d.left :=
    ⟨(Scheme.Etale.map (overProj i W)).map d ≫ coverObjHom i V W, Category.comp_id d.left⟩
  have hs : c' ≫ overCoverSnd i V W = d' ≫ overCoverSnd i V W := MorphismProperty.Over.Hom.ext (by
    change c'.left ≫ (coverObj i V W).hom = d'.left ≫ (coverObj i V W).hom
    rw [hcl, hdl, MorphismProperty.Over.w c, MorphismProperty.Over.w d])
  obtain ⟨m, hm, N, k, hk, h⟩ := C.cover (c' ≫ (overCover i V).map b) (d' ≫ (overCover i V).map b) (by
    rw [Category.assoc, Category.assoc, overCover_map_snd, reassoc_of% hs]) t
  obtain ⟨n, hn, hnb⟩ := C.exists_lift hm b
  have hkc : k ≫ d' = k ≫ c' ≫ n := by
    refine overCover_hom_ext' i V b ?_ ?_
    · rw [Category.assoc, Category.assoc, Category.assoc, hn, hs]
    · rw [Category.assoc, Category.assoc, Category.assoc, hnb, h, Category.assoc]
  have hke : Etale k.left := etale_left k
  have hT : Etale T.hom := T.prop
  refine ⟨coverEndo i V n hn, ⟨m, hm, n, hn, hnb, rfl⟩, Scheme.Etale.mk (show N.left ⟶ overEtale i W from k.left ≫ T.hom),
    MorphismProperty.Over.homMk k.left rfl, hk, MorphismProperty.Over.Hom.ext ?_⟩
  have h₁ : k.left ≫ d'.left = k.left ≫ c'.left ≫ n.left := congrArg (fun q : N ⟶ (overCover i V).obj W ↦ q.left) hkc
  rw [hcl, hdl] at h₁
  exact h₁

end Covered

variable (C : StratumChart i V (groupSheaf hF) W₀)

/-- An element of the chart, as an element of the group. -/
def gval (s : C.S) : F.obj (op ((overCover i V).obj W₀)) := s.1

/-- The elements of the chart form a group. -/
structure IsGroup : Prop where
  one_mem : (1 : F.obj (op ((overCover i V).obj W₀))) ∈ C.S
  mul_mem {x y : F.obj (op ((overCover i V).obj W₀))} (hx : x ∈ C.S) (hy : y ∈ C.S) : x * y ∈ C.S

variable {C} (hC : C.IsGroup)

include hC

lemma IsGroup.inv_mem {x : F.obj (op ((overCover i V).obj W₀))} (hx : x ∈ C.S) : x⁻¹ ∈ C.S := by
  have hfin : Finite C.S := C.finS
  let f : C.S → C.S := fun y ↦ ⟨show F.obj (op ((overCover i V).obj W₀)) from x * C.gval y, hC.mul_mem hx y.2⟩
  have hf : Function.Injective f := fun y y' h ↦ Subtype.ext (mul_left_cancel (a := x) (b := C.gval y) (c := C.gval y') (congrArg Subtype.val h))
  obtain ⟨y, hy⟩ := Finite.injective_iff_surjective.1 hf ⟨1, hC.one_mem⟩
  have h₁ : x * C.gval y = 1 := congrArg Subtype.val hy
  rw [inv_eq_of_mul_eq_one_right h₁]
  exact y.2

/-- The elements of the chart, as a subgroup. -/
def IsGroup.toSubgroup : Subgroup (F.obj (op ((overCover i V).obj W₀))) where
  carrier := C.S
  one_mem' := hC.one_mem
  mul_mem' := hC.mul_mem
  inv_mem' := hC.inv_mem

variable (C) in
omit hC in
/-- The cocycle condition. -/
def IsCocycle (c : C.L → C.S) : Prop :=
  ∀ l l' : C.L, C.gval (c ⟨l.1 ≫ l'.1, C.comp_mem _ l.2 _ l'.2⟩) =
    C.gval (c l) * F.map l.1.op (C.gval (c l'))

variable [Surjective V.hom]

omit hC in
lemma surjective_coverObj_hom (W : X.Etale) : Surjective (coverObj i V W).hom := ⟨fun u ↦ exists_overCoverSnd_eq W u⟩

/-- A family which satisfies the cocycle condition is the family of differences of a torsor. -/
theorem IsGroup.exists_torsor {c : C.L → C.S} (hc : C.IsCocycle c) : ∃ (P : R1Torsor i F W₀) (σ : P.obj.obj (op (coverObj i V W₀))),
    ∀ l : C.L, torsorDiff P σ l.1 (C.comp_snd _ l.2) = C.gval (c l) := by
  let D := coverObj i V W₀
  let G := restrictGroup F (overProj i W₀)
  have hL {l : D ⟶ D} (hl : l ∈ C.lifts (𝟙 W₀)) : ∃ (m : C.L), l = coverEndo i V m.1 (C.comp_snd _ m.2) := by
    obtain ⟨m, hm, n, hn, h, rfl⟩ := hl
    rw [CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp] at h
    subst h
    exact ⟨⟨n, hm⟩, rfl⟩
  have hL' (m : C.L) : coverEndo i V m.1 (C.comp_snd _ m.2) ∈ C.lifts (𝟙 W₀) :=
    ⟨m.1, m.2, m.1, C.comp_snd _ m.2, by rw [CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp], rfl⟩
  let Γ : CocycleChart G D :=
    { S := hC.toSubgroup.comap (coverVal W₀)
      L := C.lifts (𝟙 W₀)
      cover := C.isCoveredByEndos_lifts (𝟙 W₀)
      uniq := by
        intro T a hT l hl l' hl' h
        obtain ⟨m, rfl⟩ := hL hl
        obtain ⟨m', rfl⟩ := hL hl'
        have hmm : m = m' := Subtype.ext (C.uniq ((Scheme.Etale.map (overProj i W₀)).map a ≫ coverObjHom i V W₀) hT _ m.2 _ m'.2
          (MorphismProperty.Over.Hom.ext (by
            have h₁ : a.left ≫ m.1.left = a.left ≫ m'.1.left := congrArg (fun q : T ⟶ D ↦ q.left) h
            change (a.left ≫ 𝟙 _) ≫ m.1.left = (a.left ≫ 𝟙 _) ≫ m'.1.left
            rw [Category.comp_id]
            exact h₁)))
        rw [hmm]
      sep := by
        intro T a hT s hs s' hs' h
        refine injective_coverVal W₀ (C.eq_of_map_eq hs hs' ((Scheme.Etale.map (overProj i W₀)).map a ≫ coverObjHom i V W₀) hT ?_)
        have e (x : G.obj (op D)) : F.map ((Scheme.Etale.map (overProj i W₀)).map a ≫ coverObjHom i V W₀).op (coverVal W₀ x) = G.map a.op x := by
          rw [coverVal_apply, ← Functor.map_comp_apply, ← op_comp, Category.assoc, coverObjHom_inv, Category.comp_id]
          rfl
        exact (e s).trans (h.trans (e s').symm)
      map_mem := by
        intro l hl s hs
        obtain ⟨m, rfl⟩ := hL hl
        change coverVal W₀ _ ∈ C.S
        rw [coverVal_map]
        exact C.map_mem _ m.2 _ hs
      comp_mem := by
        intro l hl l' hl'
        obtain ⟨m, rfl⟩ := hL hl
        obtain ⟨m', rfl⟩ := hL hl'
        exact hL' ⟨m.1 ≫ m'.1, C.comp_mem _ m.2 _ m'.2⟩ }
  choose f hf using fun l : Γ.L ↦ hL l.2
  let c' (l : Γ.L) : Γ.S := ⟨(show G.obj (op D) from F.map (coverObjHom i V W₀).op (C.gval (c (f l)))), by
    change coverVal W₀ _ ∈ C.S
    rw [coverVal_hom]
    exact (c (f l)).2⟩
  have hc'v (l : Γ.L) : coverVal W₀ (c' l : G.obj (op D)) = C.gval (c (f l)) := coverVal_hom _
  have hinj {m m' : C.L} (h : coverEndo i V m.1 (C.comp_snd _ m.2) = coverEndo i V m'.1 (C.comp_snd _ m'.2)) : m = m' :=
    Subtype.ext (MorphismProperty.Over.Hom.ext (congrArg (fun q : D ⟶ D ↦ q.left) h))
  have hcc : Γ.IsCocycle c' := fun l l' ↦ by
    refine injective_coverVal W₀ ?_
    have e₁ : f ⟨l.1 ≫ l'.1, Γ.comp_mem _ l.2 _ l'.2⟩ = ⟨(f l).1 ≫ (f l').1, C.comp_mem _ (f l).2 _ (f l').2⟩ := by
      refine hinj ((hf _).symm.trans ?_)
      rw [coverEndo_comp i V _ _ (C.comp_snd _ (f l).2) (C.comp_snd _ (f l').2), ← hf l, ← hf l']
    have e₂ : coverVal W₀ (G.map l.1.op (c' l' : G.obj (op D))) = F.map (f l).1.op (C.gval (c (f l'))) := by
      rw [hf l, coverVal_map, hc'v]
    rw [hc'v, e₁, map_mul, hc'v, e₂]
    exact hc (f l) (f l')
  obtain ⟨P, σ, hP⟩ := Γ.exists_torsor (isSheaf_restrictGroup hF (overProj i W₀)) (surjective_coverObj_hom W₀) hcc
  refine ⟨P, σ, fun m ↦ ?_⟩
  have h₁ := congrArg (coverVal W₀) (hP ⟨_, hL' m⟩)
  rw [hc'v] at h₁
  have e₁ : f ⟨_, hL' m⟩ = m := hinj (hf _).symm
  rw [e₁] at h₁
  exact h₁

omit hC in
variable (C) in
include hF in
/-- Two torsors on `U ×_X W` with sections over `V ×_X W` are isomorphic, if the differences given by the chart agree. -/
lemma nonempty_iso_of_torsorDiff {W : X.Etale} (b : W ⟶ W₀) {P Q : R1Torsor i F W} (σ : P.obj.obj (op (coverObj i V W)))
    (τ : Q.obj.obj (op (coverObj i V W))) (h : ∀ m ∈ C.L, ∀ (n : (overCover i V).obj W ⟶ (overCover i V).obj W)
      (hn : n ≫ overCoverSnd i V W = overCoverSnd i V W), n ≫ (overCover i V).map b = (overCover i V).map b ≫ m →
        torsorDiff P σ n hn = torsorDiff Q τ n hn) : Nonempty (P ≅ Q) := by
  refine nonempty_iso_of_diff_endo (isSheaf_restrictGroup hF (overProj i W)) (surjective_coverObj_hom W) (C.isCoveredByEndos_lifts b) σ τ ?_
  rintro _ ⟨m, hm, n, hn, hnb, rfl⟩
  exact injective_coverVal W (h m hm n hn hnb)

variable (C) in
omit hC [Surjective V.hom] in
/-- Two families which differ by an element of the chart. -/
def AreCohomologous (c c' : C.L → C.S) : Prop :=
  ∃ d : C.S, ∀ l : C.L, C.gval (c l) * F.map l.1.op (C.gval d) = C.gval d * C.gval (c' l)

omit hC in
/-- The torsors of cohomologous families are isomorphic. -/
lemma AreCohomologous.nonempty_iso {c c' : C.L → C.S} (h : C.AreCohomologous c c') {P P' : R1Torsor i F W₀}
    {σ : P.obj.obj (op (coverObj i V W₀))} {σ' : P'.obj.obj (op (coverObj i V W₀))}
    (hP : ∀ l : C.L, torsorDiff P σ l.1 (C.comp_snd _ l.2) = C.gval (c l))
    (hP' : ∀ l : C.L, torsorDiff P' σ' l.1 (C.comp_snd _ l.2) = C.gval (c' l)) : Nonempty (P ≅ P') := by
  obtain ⟨d, hd⟩ := h
  let τ : P'.obj.obj (op (coverObj i V W₀)) :=
    (show (restrictGroup F (overProj i W₀)).obj (op (coverObj i V W₀)) from F.map (coverObjHom i V W₀).op (C.gval d)) • σ'
  have hτ : sectionDiff P' σ' τ = C.gval d := by
    unfold sectionDiff
    rw [P'.diff_smul_self]
    exact coverVal_hom _
  refine C.nonempty_iso_of_torsorDiff (𝟙 W₀) σ τ fun m hm n hn hnm ↦ ?_
  rw [CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp] at hnm
  subst hnm
  have h₁ := torsorDiff_smul (P := P') (σ := σ') (τ := τ) hn
  rw [hτ] at h₁
  have h₂ := hP' ⟨n, hm⟩
  have h₃ := hP ⟨n, hm⟩
  have h₄ := hd ⟨n, hm⟩
  change torsorDiff P' σ' n hn = _ at h₂
  change torsorDiff P σ n hn = _ at h₃
  rw [h₂, ← h₄] at h₁
  rw [h₃]
  exact (mul_right_cancel h₁).symm

variable [QuasiCompact (V.hom ≫ i)] [QuasiSeparated (V.hom ≫ i)] {T : Set X} (hT : IsConnectedAlong (V.hom ≫ i) T)

include hT

omit [Surjective V.hom] in
/-- If the restrictions of two torsors to a neighbourhood of a point over `T` are isomorphic, their families are cohomologous. -/
theorem IsGroup.areCohomologous {c c' : C.L → C.S} {P P' : R1Torsor i F W₀}
    {σ : P.obj.obj (op (coverObj i V W₀))} {σ' : P'.obj.obj (op (coverObj i V W₀))}
    (hP : ∀ l : C.L, torsorDiff P σ l.1 (C.comp_snd _ l.2) = C.gval (c l))
    (hP' : ∀ l : C.L, torsorDiff P' σ' l.1 (C.comp_snd _ l.2) = C.gval (c' l)) {W : X.Etale} (b : W ⟶ W₀) {w : W.left} (hw : W.hom w ∈ T)
    {Q Q' : R1Torsor i F W} (hQ : IsRestriction b P Q) (hQ' : IsRestriction b P' Q') (θ : Q ≅ Q') : C.AreCohomologous c c' := by
  obtain ⟨τ, hτ⟩ := hQ.exists_section b σ
  obtain ⟨τ', hτ'⟩ := hQ'.exists_section b σ'
  let h := sectionDiff Q' τ' (θ.hom.hom.app _ τ)
  obtain ⟨d, W', a, ⟨w', hw'⟩, hd⟩ := hT.exists_eq_nbhd C.goodS b w hw h
  have hwT : W'.hom w' ∈ T := by
    have h₁ : a.left ≫ W.hom = W'.hom := MorphismProperty.Over.w a
    rw [← h₁]
    exact (Scheme.Hom.comp_apply _ _ _).trans (congrArg W.hom hw') ▸ hw
  let β := (overCover i V).map (a ≫ b)
  have hβ : β = (overCover i V).map a ≫ (overCover i V).map b := Functor.map_comp _ _ _
  refine ⟨d, fun l ↦ ?_⟩
  obtain ⟨n, hn, hnb⟩ := C.exists_lift l.2 b
  obtain ⟨n', hn', hnb'⟩ := C.exists_lift l.2 (a ≫ b)
  have hnn : n' ≫ (overCover i V).map a = (overCover i V).map a ≫ n := by
    refine overCover_hom_ext' i V b ?_ ?_
    · rw [Category.assoc, overCover_map_snd, reassoc_of% hn', Category.assoc, hn, overCover_map_snd]
    · have h₁ : n' ≫ β = β ≫ l.1 := hnb'
      rw [Category.assoc, ← hβ, h₁, hβ, Category.assoc, Category.assoc, hnb]
  have h₁ := torsorDiff_smul (P := Q') (σ := τ') (τ := θ.hom.hom.app _ τ) hn
  rw [torsorDiff_hom, hτ l.1 (C.comp_snd _ l.2) n hn hnb, hτ' l.1 (C.comp_snd _ l.2) n hn hnb, hP, hP'] at h₁
  have h₂ := congrArg (F.map ((overCover i V).map a).op) h₁
  rw [map_mul, map_mul] at h₂
  have hd' : F.map ((overCover i V).map a).op h = F.map β.op (C.gval d) := hd
  have e (x : F.obj (op ((overCover i V).obj W₀))) : F.map ((overCover i V).map a).op (F.map ((overCover i V).map b).op x) = F.map β.op x := by
    rw [← Functor.map_comp_apply, ← op_comp, ← hβ]
  have e' : F.map ((overCover i V).map a).op (F.map n.op h) = F.map β.op (F.map l.1.op (C.gval d)) := by
    rw [← Functor.map_comp_apply, ← op_comp, ← hnn, op_comp, Functor.map_comp_apply, hd', ← Functor.map_comp_apply, ← Functor.map_comp_apply,
      ← op_comp, ← op_comp, hnb']
  rw [e, e] at h₂
  change F.map β.op (C.gval (c l)) * F.map ((overCover i V).map a).op (F.map n.op h) =
    F.map ((overCover i V).map a).op h * F.map β.op (C.gval (c' l)) at h₂
  rw [e', hd', ← map_mul, ← map_mul] at h₂
  exact C.eq_of_map_eq (hC.mul_mem (c l).2 (C.map_mem _ l.2 _ d.2)) (hC.mul_mem d.2 (c' l).2) β (hT.nonempty (W := W') w' hwT) h₂

/-- A torsor with a section over `V ×_X W` is given by a family, near each point over `T`. -/
theorem IsGroup.exists_cocycle {W : X.Etale} (b : W ⟶ W₀) {w : W.left} (hw : W.hom w ∈ T) (Q : R1Torsor i F W)
    (σ : Q.obj.obj (op (coverObj i V W))) : ∃ (c : C.L → C.S) (_ : C.IsCocycle c) (W' : X.Etale) (a : W' ⟶ W), w ∈ Set.range a.left ∧
      ∀ (P : R1Torsor i F W₀) (τ : P.obj.obj (op (coverObj i V W₀))), (∀ l : C.L, torsorDiff P τ l.1 (C.comp_snd _ l.2) = C.gval (c l)) →
        ∀ R R' : R1Torsor i F W', IsRestriction a Q R → IsRestriction (a ≫ b) P R' → Nonempty (R ≅ R') := by
  have hfin : Finite C.L := C.finL
  choose n hn hnb using fun l : C.L ↦ C.exists_lift l.2 b
  obtain ⟨W', a, ha, hP⟩ := exists_common_nbhd (J := C.L)
    (P := fun l W' a ↦ ∃ s : C.S, F.map ((overCover i V).map a).op (torsorDiff Q σ (n l) (hn l)) = F.map ((overCover i V).map (a ≫ b)).op (C.gval s)) w
    (by
      rintro l W' W'' a k ⟨s, hs⟩
      refine ⟨s, ?_⟩
      rw [Functor.map_comp, op_comp, Functor.map_comp_apply, hs, ← Functor.map_comp_apply, ← op_comp, ← Functor.map_comp, Category.assoc])
    (fun l ↦ by
      obtain ⟨s, W', a, ha, hs⟩ := hT.exists_eq_nbhd C.goodS b w hw (torsorDiff Q σ (n l) (hn l))
      exact ⟨W', a, ha, s, hs⟩)
  choose c hc using hP
  obtain ⟨w', hw'⟩ := ha
  have hwT : W'.hom w' ∈ T := by
    have h₁ : a.left ≫ W.hom = W'.hom := MorphismProperty.Over.w a
    rw [← h₁]
    exact (Scheme.Hom.comp_apply _ _ _).trans (congrArg W.hom hw') ▸ hw
  obtain ⟨β, hβ⟩ : ∃ β, β = (overCover i V).map (a ≫ b) := ⟨_, rfl⟩
  rw [← hβ] at hc
  have hβ' : β = (overCover i V).map a ≫ (overCover i V).map b := hβ.trans (Functor.map_comp _ _ _)
  have hlift (l : C.L) {n' : (overCover i V).obj W' ⟶ (overCover i V).obj W'} (hn' : n' ≫ overCoverSnd i V W' = overCoverSnd i V W')
      (hnb' : n' ≫ β = β ≫ l.1) : n' ≫ (overCover i V).map a = (overCover i V).map a ≫ n l := by
    refine overCover_hom_ext' i V b ?_ ?_
    · rw [Category.assoc, overCover_map_snd, reassoc_of% hn', Category.assoc, hn, overCover_map_snd]
    · rw [Category.assoc, ← hβ', hnb', hβ', Category.assoc, Category.assoc, hnb]
  refine ⟨c, fun l l' ↦ ?_, W', a, ⟨w', hw'⟩, fun P τ hP R R' hR hR' ↦ ?_⟩
  · refine C.eq_of_map_eq (c _).2 (hC.mul_mem (c l).2 (C.map_mem _ l.2 _ (c l').2)) β (hT.nonempty (W := W') w' hwT) ?_
    have hll : n ⟨l.1 ≫ l'.1, C.comp_mem _ l.2 _ l'.2⟩ = n l ≫ n l' := by
      refine overCover_hom_ext' i V b ?_ ?_
      · rw [hn, Category.assoc, hn, hn]
      · rw [hnb, Category.assoc, hnb l', ← Category.assoc (n l), hnb l, Category.assoc]
    have hsnd : (n l ≫ n l') ≫ overCoverSnd i V W = overCoverSnd i V W := by rw [Category.assoc, hn, hn]
    have h₁ : torsorDiff Q σ (n ⟨l.1 ≫ l'.1, C.comp_mem _ l.2 _ l'.2⟩) (hn _) =
        torsorDiff Q σ (n l) (hn l) * F.map (n l).op (torsorDiff Q σ (n l') (hn l')) := by
      rw [← torsorDiff_comp (hn l) (hn l') hsnd]
      congr 1
    have h₂ := congrArg (F.map ((overCover i V).map a).op) h₁
    rw [map_mul, hc, hc] at h₂
    obtain ⟨n', hn', hnb'⟩ := C.exists_lift l.2 (a ≫ b)
    rw [← hβ] at hnb'
    have h₃ : F.map ((overCover i V).map a).op (F.map (n l).op (torsorDiff Q σ (n l') (hn l'))) = F.map β.op (F.map l.1.op (C.gval (c l'))) := by
      rw [← Functor.map_comp_apply, ← op_comp, ← hlift l hn' hnb', op_comp, Functor.map_comp_apply, hc, ← Functor.map_comp_apply,
        ← Functor.map_comp_apply, ← op_comp, ← op_comp, hnb']
    rw [h₃, ← map_mul] at h₂
    exact h₂
  · obtain ⟨ρ, hρ⟩ := hR.exists_section a σ
    obtain ⟨ρ', hρ'⟩ := hR'.exists_section (a ≫ b) τ
    refine C.nonempty_iso_of_torsorDiff (a ≫ b) ρ ρ' fun m hm n' hn' hnb' ↦ ?_
    have h₁ := hlift ⟨m, hm⟩ hn' (by rw [hβ]; exact hnb')
    rw [hρ (n ⟨m, hm⟩) (hn _) n' hn' h₁, hρ' m (C.comp_snd m hm) n' hn' hnb', hc, hP ⟨m, hm⟩, hβ]

/-- **Classes of torsors along a stratum**: finitely many torsors on `U ×_X W₀` represent each germ at a point over `T` of a class of torsors exactly once. -/
theorem IsGroup.exists_representatives {A : Sheaf X.smallEtaleTopology (Type u)} {cl : ∀ W : X.Etale, R1Torsor i F W → A.obj.obj (op W)}
    (hA : IsDirectImageR1 i F A cl) : ∃ (E : Type u) (_ : Finite E) (P : E → R1Torsor i F W₀), (∀ e, Nonempty ((P e).obj.obj (op (coverObj i V W₀)))) ∧
      (∀ (e e' : E) (W : X.Etale) (b : W ⟶ W₀) (w : W.left), W.hom w ∈ T → A.obj.map b.op (cl W₀ (P e)) = A.obj.map b.op (cl W₀ (P e')) → e = e') ∧
      ∀ (W : X.Etale) (b : W ⟶ W₀) (w : W.left) (Q : R1Torsor i F W), W.hom w ∈ T → Nonempty (Q.obj.obj (op (coverObj i V W))) →
        ∃ (e : E) (W' : X.Etale) (a : W' ⟶ W), w ∈ Set.range a.left ∧ A.obj.map a.op (cl W Q) = A.obj.map (a ≫ b).op (cl W₀ (P e)) := by
  have hfinL : Finite C.L := C.finL
  have hfinS : Finite C.S := C.finS
  let E₀ := {c : C.L → C.S // C.IsCocycle c}
  choose P σ hP using fun c : E₀ ↦ hC.exists_torsor c.2
  let r : Setoid E₀ :=
    { r c c' := Nonempty (P c ≅ P c')
      iseqv := ⟨fun c ↦ ⟨Iso.refl _⟩, fun ⟨θ⟩ ↦ ⟨θ.symm⟩, fun ⟨θ⟩ ⟨θ'⟩ ↦ ⟨θ ≪≫ θ'⟩⟩ }
  refine ⟨Quotient r, inferInstance, fun e ↦ P e.out, fun e ↦ ⟨σ _⟩, fun e e' W b w hw h ↦ ?_, fun W b w Q hw ⟨τ⟩ ↦ ?_⟩
  · obtain ⟨Q, hQ⟩ := exists_isRestriction hF b (P e.out)
    obtain ⟨Q', hQ'⟩ := exists_isRestriction hF b (P e'.out)
    rw [hA.map_eq b _ Q hQ, hA.map_eq b _ Q' hQ'] at h
    obtain ⟨V₀, v, hv, ⟨v₀, hv₀⟩, ⟨φ⟩⟩ := hA.eq_local W Q Q' h w
    let W' := etaleOver W v
    let a : W' ⟶ W := etaleOverHom W v
    obtain ⟨R, hR⟩ := exists_isRestriction hF a Q
    obtain ⟨R', hR'⟩ := exists_isRestriction hF a Q'
    obtain ⟨θ⟩ := IsRestriction.nonempty_iso_of_etaleRestrictTorsor hR hR' φ
    have hwT : W'.hom v₀ ∈ T := by
      change (v ≫ W.hom) v₀ ∈ T
      rw [Scheme.Hom.comp_apply, hv₀]
      exact hw
    have hcoh := hC.areCohomologous hT (hP e.out) (hP e'.out) (a ≫ b) hwT (hQ.comp hR) (hQ'.comp hR') θ
    have hiso : e.out ≈ e'.out := hcoh.nonempty_iso (hP e.out) (hP e'.out)
    rw [← Quotient.out_eq e, ← Quotient.out_eq e']
    exact Quotient.sound hiso
  · obtain ⟨c, hc, W', a, ha, h⟩ := hC.exists_cocycle hT b hw Q τ
    let e : Quotient r := ⟦⟨c, hc⟩⟧
    have hiso : e.out ≈ ⟨c, hc⟩ := Quotient.mk_out _
    obtain ⟨R, hR⟩ := exists_isRestriction hF a Q
    obtain ⟨R', hR'⟩ := exists_isRestriction hF (a ≫ b) (P ⟨c, hc⟩)
    obtain ⟨θ⟩ := h (P ⟨c, hc⟩) (σ _) (hP _) R R' hR hR'
    refine ⟨e, W', a, ha, ?_⟩
    obtain ⟨θ'⟩ := hiso
    rw [hA.map_eq a Q R hR, hA.eq_of_iso (hF := hF) θ', hA.map_eq (a ≫ b) _ R' hR']
    exact hA.eq_of_iso (hF := hF) θ

end StratumChart

end SGA.SGA1.ExposeXIII
