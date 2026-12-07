/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Analytic.FiniteMapCoherenceModules
import SGA.Foundations.Analytic.StructureSheafMatrixRelations

/-!
# Direct images with a finite presentation near a point are coherent there

Let `p : Y → X` be closed and let `𝒪_X` be coherent (`HasLocallyFiniteRelations`). If, on an open
set `W`, finitely many sections `v_l` of `p_* 𝒪_Y` generate the fibre algebras
`∏_{p(y) = x} 𝒪_{Y,y}` and finitely many vectors `e_m` of sections of `𝒪_X` generate their relations
at each `x ∈ W`, then `p_* 𝒪_Y` is coherent at the points of `W`, in the sense of fibres
(`isDirectImageCoherentAt_of_presentation`).
-/

noncomputable section

open CategoryTheory TopologicalSpace Opposite

namespace AlgebraicGeometry.LocallyRingedSpace

variable {X Y : LocallyRingedSpace.{0}} {p : Y ⟶ X}

/-- A section of `p_* 𝒪_Y` whose germs on the fibre over `x₀` are a combination of those of the
`v_l` is a combination of the `v_l` near `x₀`. -/
theorem exists_map_eq_sum_of_fiberGerm_eq (hp : IsClosedMap p.base) {W : Opens X} {x₀ : X}
    (hx₀ : x₀ ∈ W) {ι : Type} [Fintype ι]
    (v : ι → Y.presheaf.obj (op ((Opens.map p.base).obj W)))
    (s : Y.presheaf.obj (op ((Opens.map p.base).obj W))) (c : ι → X.presheaf.stalk x₀)
    (hc : fiberGerm p hx₀ s = ∑ l, fiberHom p x₀ (c l) * fiberGerm p hx₀ (v l)) :
    ∃ (W' : Opens X) (h : W' ≤ W) (_ : x₀ ∈ W') (a : ι → X.presheaf.obj (op W')),
      ∀ (x : X) (hx : x ∈ W'), fiberGerm p (h hx) s =
        ∑ l, fiberHom p x (X.presheaf.germ W' x hx (a l)) * fiberGerm p (h hx) (v l) := by
  choose O hOW hxO a ha using fun l ↦ X.presheaf.exists_le_germ_eq (c l) hx₀
  let O₀ : Opens X := W ⊓ ⨅ l, O l
  have hxO₀ : x₀ ∈ O₀ := by
    refine ⟨hx₀, ?_⟩
    have : x₀ ∈ ⨅ l, O l := by
      rw [← SetLike.mem_coe, Opens.coe_iInf, Set.mem_iInter]
      exact hxO
    exact this
  have hO₀ : ∀ l, O₀ ≤ O l := fun l ↦ inf_le_right.trans (iInf_le _ l)
  let a₀ (l : ι) : X.presheaf.obj (op O₀) := X.presheaf.map (homOfLE (hO₀ l)).op (a l)
  have hres (t : Y.presheaf.obj (op ((Opens.map p.base).obj W))) {x : X} (hx : x ∈ O₀) :
      fiberGerm p hx (Y.presheaf.map ((Opens.map p.base).map
        (homOfLE (inf_le_left : O₀ ≤ W))).op t) = fiberGerm p hx.1 t :=
    fiberGerm_map p inf_le_left hx t
  let T : Y.presheaf.obj (op ((Opens.map p.base).obj O₀)) :=
    ∑ l, (show Y.presheaf.obj (op ((Opens.map p.base).obj O₀)) from p.c.app (op O₀) (a₀ l)) *
      Y.presheaf.map ((Opens.map p.base).map (homOfLE (inf_le_left : O₀ ≤ W))).op (v l)
  have hT {x : X} (hx : x ∈ O₀) : fiberGerm p hx T =
      ∑ l, fiberHom p x (X.presheaf.germ O₀ x hx (a₀ l)) * fiberGerm p hx.1 (v l) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [map_mul, hres, fiberHom_germ]
  obtain ⟨O', g, hxO', hg⟩ := exists_map_eq_of_fiberGerm_eq hp hxO₀
    (Y.presheaf.map ((Opens.map p.base).map (homOfLE (inf_le_left : O₀ ≤ W))).op s) T (by
      rw [hres, hT hxO₀, hc]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      congr 2
      exact ((X.presheaf.germ_res_apply (homOfLE (hO₀ l)) x₀ hxO₀ (a l)).trans (ha l)).symm)
  refine ⟨O', g.le.trans inf_le_left, hxO', fun l ↦ X.presheaf.map g.op (a₀ l), fun x hx ↦ ?_⟩
  have h := congrArg (fiberGerm p hx) hg
  have h₁ := fiberGerm_map p g.le hx
    (Y.presheaf.map ((Opens.map p.base).map (homOfLE (inf_le_left : O₀ ≤ W))).op s)
  have h₂ := fiberGerm_map p g.le hx T
  rw [hres] at h₁
  rw [hT] at h₂
  refine h₁.symm.trans (h.trans (h₂.trans (Finset.sum_congr rfl fun l _ ↦ ?_)))
  congr 2
  exact (X.presheaf.germ_res_apply g x hx (a₀ l)).symm

/-- **A finite presentation near a point gives coherence at that point**, in the sense of fibres. -/
theorem isDirectImageCoherentAt_of_presentation (hX : X.HasLocallyFiniteRelations)
    (hp : IsClosedMap p.base) {W : Opens X} {x₀ : X} (hx₀ : x₀ ∈ W) {ι₀ lam : Type} [Fintype ι₀]
    [Finite lam] (v : ι₀ → Y.presheaf.obj (op ((Opens.map p.base).obj W)))
    (e : lam → ι₀ → X.presheaf.obj (op W))
    (hv : ∀ (x : X) (hx : x ∈ W) (g : ∀ y : p.base ⁻¹' {x}, Y.presheaf.stalk y.1),
      ∃ c : ι₀ → X.presheaf.stalk x, g = ∑ l, fiberHom p x (c l) * fiberGerm p hx (v l))
    (he : ∀ (x : X) (hx : x ∈ W) (c : ι₀ → X.presheaf.stalk x),
      ∑ l, fiberHom p x (c l) * fiberGerm p hx (v l) = 0 ↔
        c ∈ Submodule.span (X.presheaf.stalk x)
          (Set.range fun m l ↦ X.presheaf.germ W x hx (e m l))) :
    IsDirectImageCoherentAt p x₀ := by
  classical
  have := Fintype.ofFinite lam
  refine ⟨⟨W, hx₀, ι₀, inferInstance, v, hv⟩, fun W₀ hW₀ ι κ _ _ s ↦ ?_⟩
  -- write the sections as combinations of the generators near `x₀`
  let v₀ (l : ι₀) := Y.presheaf.map ((Opens.map p.base).map
    (homOfLE (inf_le_left : W ⊓ W₀ ≤ W))).op (v l)
  let s₀ (i : ι) (k : κ) := Y.presheaf.map ((Opens.map p.base).map
    (homOfLE (inf_le_right : W ⊓ W₀ ≤ W₀))).op (s i k)
  have hv₀ {x : X} (hx : x ∈ W ⊓ W₀) (l : ι₀) : fiberGerm p hx (v₀ l) = fiberGerm p hx.1 (v l) :=
    fiberGerm_map p inf_le_left hx (v l)
  have hs₀ {x : X} (hx : x ∈ W ⊓ W₀) (i : ι) (k : κ) :
      fiberGerm p hx (s₀ i k) = fiberGerm p hx.2 (s i k) :=
    fiberGerm_map p inf_le_right hx (s i k)
  have hcomb (i : ι) (k : κ) : ∃ (W' : Opens X) (h : W' ≤ W ⊓ W₀) (_ : x₀ ∈ W')
      (a : ι₀ → X.presheaf.obj (op W')), ∀ (x : X) (hx : x ∈ W'), fiberGerm p (h hx) (s₀ i k) =
        ∑ l, fiberHom p x (X.presheaf.germ W' x hx (a l)) * fiberGerm p (h hx) (v₀ l) := by
    have hx₀₀ : x₀ ∈ W ⊓ W₀ := ⟨hx₀, hW₀⟩
    obtain ⟨c, hc⟩ := hv x₀ hx₀ (fiberGerm p hx₀₀ (s₀ i k))
    exact exists_map_eq_sum_of_fiberGerm_eq hp hx₀₀ v₀ (s₀ i k) c
      (hc.trans (Finset.sum_congr rfl fun l _ ↦ by rw [hv₀ hx₀₀ l]))
  choose O hO hxO a ha using hcomb
  let W₁ : Opens X := (W ⊓ W₀) ⊓ ⨅ i, ⨅ k, O i k
  have hx₁ : x₀ ∈ W₁ := by
    refine ⟨⟨hx₀, hW₀⟩, ?_⟩
    have : x₀ ∈ ⨅ i, ⨅ k, O i k := by
      rw [← SetLike.mem_coe, Opens.coe_iInf, Set.mem_iInter]
      intro i
      rw [Opens.coe_iInf, Set.mem_iInter]
      exact hxO i
    exact this
  have hW₁O (i : ι) (k : κ) : W₁ ≤ O i k := inf_le_right.trans ((iInf_le _ i).trans (iInf_le _ k))
  have hW₁W : W₁ ≤ W := inf_le_left.trans inf_le_left
  have hW₁W₀ : W₁ ≤ W₀ := inf_le_left.trans inf_le_right
  let a₁ (i : ι) (k : κ) (l : ι₀) : X.presheaf.obj (op W₁) :=
    X.presheaf.map (homOfLE (hW₁O i k)).op (a i k l)
  let e₁ (m : lam) (l : ι₀) : X.presheaf.obj (op W₁) := X.presheaf.map (homOfLE hW₁W).op (e m l)
  have ha₁ {x : X} (hx : x ∈ W₁) (i : ι) (k : κ) : fiberGerm p (hW₁W₀ hx) (s i k) =
      ∑ l, fiberHom p x (X.presheaf.germ W₁ x hx (a₁ i k l)) * fiberGerm p (hW₁W hx) (v l) := by
    have h := ha i k x (hW₁O i k hx)
    rw [hs₀] at h
    refine h.trans (Finset.sum_congr rfl fun l _ ↦ ?_)
    rw [hv₀]
    congr 2
    exact (X.presheaf.germ_res_apply (homOfLE (hW₁O i k)) x hx (a i k l)).symm
  -- the vectors whose relations over `𝒪_X` we take
  let w : ι ⊕ (κ × lam) → κ × ι₀ → X.presheaf.obj (op W₁) :=
    Sum.elim (fun i kl ↦ a₁ i kl.1 kl.2) fun km kl ↦ if km.1 = kl.1 then -e₁ km.2 kl.2 else 0
  obtain ⟨W₂, hW₂, hx₂, μ, hμ, r, hr⟩ := hX.matrix hx₁ w
  have hw (x : X) (hx : x ∈ W₂) (c : ι → X.presheaf.stalk x) (d : κ × lam → X.presheaf.stalk x)
      (k : κ) (l : ι₀) :
      ∑ j, Sum.elim c d j * X.presheaf.germ W₁ x (hW₂ hx) (w j (k, l)) =
        ∑ i, c i * X.presheaf.germ W₁ x (hW₂ hx) (a₁ i k l) -
          ∑ m, d (k, m) * X.presheaf.germ W₁ x (hW₂ hx) (e₁ m l) := by
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    rw [Fintype.sum_eq_single k]
    · refine Finset.sum_congr rfl fun m _ ↦ ?_
      simp [w]
    · intro k' hk'
      refine Finset.sum_eq_zero fun m _ ↦ ?_
      simp [w, hk']
  refine ⟨W₂, hW₂.trans hW₁W₀, hx₂, μ, hμ, fun n i ↦ r n (Sum.inl i), fun x hx c ↦ ?_⟩
  have hx' : x ∈ W := hW₁W (hW₂ hx)
  -- a relation over `p` is a family of relations between the `v`
  have hrel (k : κ) : ∑ i, fiberHom p x (c i) * fiberGerm p (hW₁W₀ (hW₂ hx)) (s i k) = 0 ↔
      (fun l ↦ ∑ i, c i * X.presheaf.germ W₁ x (hW₂ hx) (a₁ i k l)) ∈
        Submodule.span (X.presheaf.stalk x)
          (Set.range fun m l ↦ X.presheaf.germ W x hx' (e m l)) := by
    rw [← he x hx']
    refine Eq.congr ?_ rfl
    simp only [ha₁ (hW₂ hx), Finset.mul_sum, map_sum, map_mul, Finset.sum_mul, mul_assoc]
    exact Finset.sum_comm
  have hee (m : lam) (l : ι₀) : X.presheaf.germ W₁ x (hW₂ hx) (e₁ m l) =
      X.presheaf.germ W x hx' (e m l) :=
    X.presheaf.germ_res_apply (homOfLE hW₁W) x (hW₂ hx) (e m l)
  constructor
  · intro hc
    have key (k : κ) := (Submodule.mem_span_range_iff_exists_fun _).mp ((hrel k).mp (hc k))
    choose d hd using key
    have hmem := (hr x hx (Sum.elim c fun km ↦ d km.1 km.2)).mp fun kl ↦ by
      obtain ⟨k, l⟩ := kl
      rw [hw x hx, sub_eq_zero]
      have h := congrFun (hd k) l
      rw [Finset.sum_apply] at h
      refine h.symm.trans (Finset.sum_congr rfl fun m _ ↦ ?_)
      rw [hee]
      rfl
    have hmap := Submodule.mem_map_of_mem (f := LinearMap.funLeft (X.presheaf.stalk x)
      (X.presheaf.stalk x) (Sum.inl : ι → ι ⊕ (κ × lam))) hmem
    rw [Submodule.map_span, ← Set.range_comp] at hmap
    exact hmap
  · intro hc k
    obtain ⟨b, hb⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp hc
    let d (km : κ × lam) : X.presheaf.stalk x :=
      ∑ n, b n * X.presheaf.germ W₂ x hx (r n (Sum.inr km))
    have hcd : Sum.elim c d = ∑ n, b n • fun j ↦ X.presheaf.germ W₂ x hx (r n j) := by
      funext j
      rw [Finset.sum_apply]
      rcases j with i | km
      · exact (congrFun hb i).symm.trans (Finset.sum_apply _ _ _)
      · rfl
    have hrel' := (hr x hx (Sum.elim c d)).mpr (by
      rw [hcd]
      exact Submodule.sum_mem _ fun n _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨n, rfl⟩))
    rw [hrel k]
    refine (Submodule.mem_span_range_iff_exists_fun _).mpr ⟨fun m ↦ d (k, m), funext fun l ↦ ?_⟩
    have h := hrel' (k, l)
    rw [hw x hx, sub_eq_zero] at h
    rw [Finset.sum_apply, h]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [hee]
    rfl

end AlgebraicGeometry.LocallyRingedSpace
