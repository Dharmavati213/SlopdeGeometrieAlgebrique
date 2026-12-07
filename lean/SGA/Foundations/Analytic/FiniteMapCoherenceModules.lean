/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Analytic.FiniteMapCoherence
import SGA.Foundations.Analytic.StructureSheafCoherentStacksBridge
import SGA.Foundations.Analytic.StructureSheafCoherentStacksClosure
import SGA.Foundations.Analytic.Modules

/-!
# From coherence of `p_* 𝒪_Y` in the sense of fibres to modules of finite presentation

Let `p : Y → X` be closed. If `p_* 𝒪_Y` is coherent at every point in the sense of fibres
(`LocallyRingedSpace.IsDirectImageCoherentAt`), then the `𝒪_X`-module `p_* 𝒪_Y` is coherent in the
sense of the Stacks library (`LocallyRingedSpace.isCoherent_pushforward_unit_of_fibers`), hence of
finite presentation when `𝒪_X` is coherent
(`LocallyRingedSpace.isFinitePresentation_pushforward_unit_of_fibers`).

A section of `p_* 𝒪_Y` near `x` is determined by its germs at the points of the fibre `p⁻¹(x)`,
because `p` is closed (`exists_map_eq_of_fiberGerm_eq`). So generators and relations given on fibres
are generators and relations near each point. The proof follows
`isCoherent_unit_of_hasLocallyFiniteRelations`.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory Limits TopologicalSpace Opposite

namespace AlgebraicGeometry.LocallyRingedSpace

variable {X Y : LocallyRingedSpace.{0}} {p : Y ⟶ X}

/-- If `p` is closed, two sections of `p_* 𝒪_Y` with the same germs on the fibre over `x` agree near
`x`. -/
theorem exists_map_eq_of_fiberGerm_eq (hp : IsClosedMap p.base) {W : Opens X} {x : X} (hx : x ∈ W)
    (s t : Y.presheaf.obj (op ((Opens.map p.base).obj W)))
    (h : fiberGerm p hx s = fiberGerm p hx t) :
    ∃ (O : Opens X) (g : O ⟶ W), x ∈ O ∧
      Y.presheaf.map ((Opens.map p.base).map g).op s =
        Y.presheaf.map ((Opens.map p.base).map g).op t := by
  have key (y : p.base ⁻¹' {x}) : ∃ (N : Opens Y) (_ : y.1 ∈ N)
      (i : N ⟶ (Opens.map p.base).obj W), Y.presheaf.map i.op s = Y.presheaf.map i.op t := by
    obtain ⟨N, hN, i, i', e⟩ := Y.presheaf.germ_eq y.1 (mem_map_obj_of_mem_fiber hx y)
      (mem_map_obj_of_mem_fiber hx y) s t (congrFun h y)
    rw [Subsingleton.elim i' i] at e
    exact ⟨N, hN, i, e⟩
  choose N hN i hi using key
  obtain ⟨O, hO, hxO, hOW⟩ := hp.exists_isOpen_preimage_subset (y := x) (⨆ y, N y).isOpen
    fun y hy ↦ Opens.mem_iSup.mpr ⟨⟨y, hy⟩, hN _⟩
  refine ⟨W ⊓ ⟨O, hO⟩, homOfLE inf_le_left, ⟨hx, hxO⟩, ?_⟩
  refine TopCat.Presheaf.section_ext Y.sheaf _ _ _ fun z hz ↦ ?_
  obtain ⟨y, hy⟩ := Opens.mem_iSup.mp (hOW hz.2)
  change Y.presheaf.germ _ z hz (Y.presheaf.map _ s) = Y.presheaf.germ _ z hz (Y.presheaf.map _ t)
  rw [TopCat.Presheaf.germ_res_apply, TopCat.Presheaf.germ_res_apply,
    ← Y.presheaf.germ_res_apply (i y) z hy, hi, Y.presheaf.germ_res_apply]

variable (p) in
/-- The module `p_* 𝒪_Y`. -/
abbrev directImageModule : X.Modules :=
  (Modules.pushforward p).obj (SheafOfModules.unit Y.ringCatSheaf)

/-- A combination `∑ aₖ vₖ` of sections of `p_* 𝒪_Y`, with coefficients in `𝒪_X`. -/
def directImageCombination (p : Y ⟶ X) {n : ℕ} {O U : Opens X} (g : O ⟶ U)
    (a : Fin n → X.presheaf.obj (op O))
    (v : Fin n → Y.presheaf.obj (op ((Opens.map p.base).obj U))) :
    Y.presheaf.obj (op ((Opens.map p.base).obj O)) :=
  ∑ k, (show Y.presheaf.obj (op ((Opens.map p.base).obj O)) from p.c.app (op O) (a k)) *
    Y.presheaf.map ((Opens.map p.base).map g).op (v k)

lemma map_directImageCombination {n : ℕ} {O O' U : Opens X} (h : O' ⟶ O) (g : O ⟶ U)
    (a : Fin n → X.presheaf.obj (op O))
    (v : Fin n → Y.presheaf.obj (op ((Opens.map p.base).obj U))) :
    Y.presheaf.map ((Opens.map p.base).map h).op (directImageCombination p g a v) =
      directImageCombination p (h ≫ g) (fun k ↦ X.presheaf.map h.op (a k)) v := by
  rw [directImageCombination, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_mul]
  congr 1
  · exact (congrArg (fun k' ↦ k'.hom (a k)) (p.c.naturality h.op)).symm
  · rw [← CommRingCat.comp_apply, ← Functor.map_comp]
    rfl

lemma fiberGerm_directImageCombination {n : ℕ} {O U : Opens X} (g : O ⟶ U)
    (a : Fin n → X.presheaf.obj (op O))
    (v : Fin n → Y.presheaf.obj (op ((Opens.map p.base).obj U))) {x : X} (hx : x ∈ O) :
    fiberGerm p hx (directImageCombination p g a v) =
      ∑ k, fiberHom p x (X.presheaf.germ O x hx (a k)) * fiberGerm p (g.le hx) (v k) := by
  rw [directImageCombination, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_mul, fiberHom_germ]
  congr 1
  exact fiberGerm_map p g.le hx (v k)

/-- `p_* 𝒪_Y` is of finite type in the sheafification-free sense of the Stacks library, if it is
of finite type in the sense of fibres. -/
theorem isFiniteTypeSections_pushforward_unit (hp : IsClosedMap p.base)
    (H : ∀ x : X, IsDirectImageFiniteAt p x) :
    Stacks.SheafOfModules.IsFiniteTypeSections (Opens.grothendieckTopology X)
      (directImageModule p).val := by
  choose W hW ι hι v hv using H
  refine ⟨X, W, ?_, fun x ↦ ⟨Fintype.card (ι x), fun k ↦ v x ((Fintype.equivFin (ι x)).symm k), ?_⟩⟩
  · rw [Opens.coversTop_iff]
    exact eq_top_iff.mpr fun x _ ↦ Opens.mem_iSup.mpr ⟨x, hW x⟩
  · intro V f t
    let t' : Y.presheaf.obj (op ((Opens.map p.base).obj V)) := t
    let e := (Fintype.equivFin (ι x)).symm
    let w : Fin (Fintype.card (ι x)) → Y.presheaf.obj (op ((Opens.map p.base).obj (W x))) :=
      fun k ↦ v x (e k)
    let S₀ : Sieve V :=
      { arrows := fun O g ↦ ∃ a : Fin (Fintype.card (ι x)) → X.presheaf.obj (op O),
          directImageCombination p (g ≫ f) a w = Y.presheaf.map ((Opens.map p.base).map g).op t'
        downward_closed := by
          rintro O O' g ⟨a, ha⟩ h
          refine ⟨fun k ↦ X.presheaf.map h.op (a k), ?_⟩
          have h1 := congrArg (Y.presheaf.map ((Opens.map p.base).map h).op) ha
          rw [map_directImageCombination] at h1
          refine h1.trans ?_
          rw [← CommRingCat.comp_apply, ← Functor.map_comp]
          rfl }
    refine ⟨S₀, ?_, fun O g hg ↦ ?_⟩
    · rw [Opens.mem_grothendieckTopology]
      intro y hy
      obtain ⟨c, hc⟩ := hv x y (f.le hy) (fiberGerm p hy t')
      -- represent the coefficients by sections
      choose O hOV hyO a ha using fun k ↦ X.presheaf.exists_le_germ_eq (c (e k)) hy
      let O₀ : Opens X := V ⊓ ⨅ k, O k
      have hyO₀ : y ∈ O₀ := by
        refine ⟨hy, ?_⟩
        have : y ∈ ⨅ k, O k := by
          rw [← SetLike.mem_coe, Opens.coe_iInf, Set.mem_iInter]
          exact hyO
        exact this
      have hO₀ : ∀ k, O₀ ≤ O k := fun k ↦ inf_le_right.trans (iInf_le _ k)
      let a₀ (k) : X.presheaf.obj (op O₀) := X.presheaf.map (homOfLE (hO₀ k)).op (a k)
      let g₀ : O₀ ⟶ V := homOfLE inf_le_left
      obtain ⟨O', g', hyO', hg'⟩ := exists_map_eq_of_fiberGerm_eq hp hyO₀
        (directImageCombination p (g₀ ≫ f) a₀ w)
        (Y.presheaf.map ((Opens.map p.base).map g₀).op t') (by
          rw [fiberGerm_directImageCombination]
          refine Eq.trans ?_ (fiberGerm_map p inf_le_left hyO₀ t').symm
          rw [hc, ← e.sum_comp]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          congr 2
          exact (X.presheaf.germ_res_apply (homOfLE (hO₀ k)) y hyO₀ (a k)).trans (ha k))
      refine ⟨O', g' ≫ g₀, ⟨fun k ↦ X.presheaf.map g'.op (a₀ k), ?_⟩, hyO'⟩
      rw [map_directImageCombination] at hg'
      refine hg'.trans ?_
      rw [← CommRingCat.comp_apply, ← Functor.map_comp]
      rfl
    · obtain ⟨a, ha⟩ := hg
      exact ⟨a, ha⟩

/-- The relations between finitely many sections of `p_* 𝒪_Y` are of finite type in the
sheafification-free sense of the Stacks library, if they are in the sense of fibres. -/
theorem isFiniteTypeSections_relationsPresheaf_pushforward_unit
    (H : ∀ x : X, HasDirectImageRelationsAt p x) (U : Opens X) (n : ℕ)
    (s : Fin n → ToType ((directImageModule p).val.obj (op U))) :
    Stacks.SheafOfModules.IsFiniteTypeSections ((Opens.grothendieckTopology X).over U)
      (Stacks.SheafOfModules.relationsPresheaf (directImageModule p).val s) := by
  classical
  let s' : Fin n → Y.presheaf.obj (op ((Opens.map p.base).obj U)) := s
  choose W' hW' hxW' μ hμ r₀ hr₀ using fun x : U ↦ H x.1 U x.2 (Fin n) Unit fun i _ ↦ s' i
  let m (x : U) : ℕ := Fintype.card (μ x)
  let r (x : U) (k : Fin (m x)) (i : Fin n) : X.presheaf.obj (op (W' x)) :=
    r₀ x ((Fintype.equivFin (μ x)).symm k) i
  have hr (x : U) (y : X) (hy : y ∈ W' x) (c : Fin n → X.presheaf.stalk y) :
      ∑ i, fiberHom p y (c i) * fiberGerm p (hW' x hy) (s' i) = 0 ↔
        c ∈ Submodule.span (X.presheaf.stalk y)
          (Set.range fun k i ↦ X.presheaf.germ (W' x) y hy (r x k i)) := by
    have h := hr₀ x y hy c
    rw [forall_const] at h
    rw [h]
    have hrange : Set.range (fun k i ↦ X.presheaf.germ (W' x) y hy (r x k i)) =
        Set.range fun k i ↦ X.presheaf.germ (W' x) y hy (r₀ x k i) :=
      (Fintype.equivFin (μ x)).symm.surjective.range_comp
        fun k i ↦ X.presheaf.germ (W' x) y hy (r₀ x k i)
    rw [hrange]
  let Uc : U → Over U := fun x ↦ Over.mk (homOfLE (hW' x))
  have hrel : ∀ x k, directImageCombination p (homOfLE (hW' x)) (r x k) s' = 0 := by
    intro x k
    refine TopCat.Presheaf.section_ext Y.sheaf _ _ _ fun z hz ↦ ?_
    have hy : p.base z ∈ W' x := hz
    have h1 := fiberGerm_directImageCombination (p := p) (homOfLE (hW' x)) (r x k) s' hy
    rw [(hr x (p.base z) hy _).mpr (Submodule.subset_span ⟨k, rfl⟩)] at h1
    exact (congrFun h1 ⟨z, rfl⟩).trans (map_zero _).symm
  refine ⟨U, Uc, ?_, fun x ↦ ⟨m x, fun k ↦ ⟨r x k, ?_⟩, ?_⟩⟩
  · intro V
    rw [GrothendieckTopology.mem_over_iff, Opens.mem_grothendieckTopology]
    intro y hy
    let y' : U := ⟨y, V.hom.le hy⟩
    refine ⟨V.left ⊓ W' y', homOfLE inf_le_left, ?_, ⟨hy, hxW' y'⟩⟩
    rw [Sieve.overEquiv_iff, Sieve.mem_ofObjects_iff]
    exact ⟨y', ⟨Over.homMk (homOfLE inf_le_right) (Subsingleton.elim _ _)⟩⟩
  · exact LinearMap.mem_ker.mpr ((Fintype.linearCombination_apply _ _ _).trans (hrel x k))
  · intro V f t
    let tv : Fin n → X.presheaf.obj (op V.left) := fun i ↦ t.1 i
    have ht : directImageCombination p V.hom tv s' = 0 :=
      (Fintype.linearCombination_apply _ _ _).symm.trans (LinearMap.mem_ker.mp t.2)
    let S₀ : Sieve V.left :=
      { arrows := fun O g ↦ ∃ a : Fin (m x) → X.presheaf.obj (op O),
          ∀ i, X.presheaf.map g.op (tv i) = ∑ k, a k * X.presheaf.map (g ≫ f.left).op (r x k i)
        downward_closed := by
          rintro O O' g ⟨a, ha⟩ h
          refine ⟨fun k ↦ X.presheaf.map h.op (a k), fun i ↦ ?_⟩
          rw [op_comp, Functor.map_comp, CommRingCat.comp_apply, ha i, map_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [map_mul, ← CommRingCat.comp_apply, ← Functor.map_comp, ← op_comp,
            Category.assoc] }
    refine ⟨(Sieve.overEquiv V).symm S₀,
      GrothendieckTopology.overEquiv_symm_mem_over _ V S₀ ?_, fun W g hg ↦ ?_⟩
    · rw [Opens.mem_grothendieckTopology]
      intro y hy
      have hmem : (fun i ↦ X.presheaf.germ V.left y hy (tv i)) ∈
          Submodule.span (X.presheaf.stalk y)
            (Set.range fun k i ↦ X.presheaf.germ (W' x) y (f.left.le hy) (r x k i)) := by
        rw [← hr x y (f.left.le hy)]
        have h1 := fiberGerm_directImageCombination (p := p) V.hom tv s' hy
        rw [ht, map_zero] at h1
        exact h1.symm
      obtain ⟨O, g, hyO, a, ha⟩ := exists_map_eq_sum_of_germ_mem_span f.left hy tv (r x) hmem
      exact ⟨O, g, ⟨a, ha⟩, hyO⟩
    · obtain ⟨a, ha⟩ := hg
      refine ⟨a, Subtype.ext (funext fun i ↦ ?_)⟩
      have hcoe : ∀ (P : Submodule (X.presheaf.obj (op W.left))
          (Fin n → X.presheaf.obj (op W.left))) (a : Fin (m x) → X.presheaf.obj (op W.left))
          (e : Fin (m x) → P), ((∑ k, a k • e k : P) : Fin n → X.presheaf.obj (op W.left)) i =
            ∑ k, a k * (e k : Fin n → X.presheaf.obj (op W.left)) i := by
        intro P a e
        simp [Finset.sum_apply]
      exact (hcoe _ a _).trans
        ((Finset.sum_congr rfl fun k _ ↦ rfl).trans (ha i).symm)

/-- If `p` is closed and `p_* 𝒪_Y` is coherent at every point in the sense of fibres, it is a
coherent `𝒪_X`-module in the sense of the Stacks library (Tag 01BV). -/
theorem isCoherent_pushforward_unit_of_fibers (hp : IsClosedMap p.base)
    (H : ∀ x : X, IsDirectImageCoherentAt p x) :
    Stacks.SheafOfModules.IsCoherent (directImageModule p) := by
  have h : Stacks.SheafOfModules.Site.IsCoherent.{0, 0, 0} (directImageModule p) :=
    Stacks.SheafOfModules.Site.isCoherent_of_isFiniteTypeSections (C := Opens X)
      (J := Opens.grothendieckTopology X) (R := X.ringCatSheaf) (M := directImageModule p)
      (isFiniteTypeSections_pushforward_unit hp fun x ↦ (H x).1)
      (fun U n s ↦ isFiniteTypeSections_relationsPresheaf_pushforward_unit (fun x ↦ (H x).2) U n s)
  exact ⟨h.isFiniteType, h.kernel_isFiniteType⟩

/-- If `𝒪_X` is coherent, `p` is closed, and `p_* 𝒪_Y` is coherent at every point in the sense of
fibres, then `p_* 𝒪_Y` is of finite presentation. -/
theorem isFinitePresentation_pushforward_unit_of_fibers
    [Stacks.SheafOfModules.IsCoherent (SheafOfModules.unit X.ringCatSheaf)]
    (hp : IsClosedMap p.base) (H : ∀ x : X, IsDirectImageCoherentAt p x) :
    SheafOfModules.IsFinitePresentation.{0} (directImageModule p) :=
  have := isCoherent_pushforward_unit_of_fibers hp H
  Modules.isFinitePresentation_of_isCoherent (directImageModule p)

end AlgebraicGeometry.LocallyRingedSpace
