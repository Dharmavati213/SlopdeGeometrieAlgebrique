/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXII.RiemannFull

/-!
# SGA 4, Exposé XI, 4.3 (ii): étale schemes are seen by their complex points

Let `S` be a scheme over `ℂ`, and let `Y₁` and `Y'` be `S`-schemes, with `Y₁` locally of finite type
over `ℂ` and `Y' → S` étale. 4.3 (ii) says: every continuous map `Y₁(ℂ) → Y'(ℂ)` over `S(ℂ)` comes
from exactly one `S`-morphism `Y₁ → Y'`.

This is false as printed (example in `SGA.SGA4.ExposeXI.GrauertRemmert`): SGA's proof takes all
schemes affine, but `Y'` cannot be replaced by an affine piece. It is true when `Y' → S` is
separated, by SGA's own proof: `SchemePoints.existsUnique_hom_map_eq`.
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits Topology Set AlgebraicGeometry
open SGA.SGA1.ExposeXII

namespace SGA.SGA4.ExposeXI

namespace SchemePoints

open SGA.SGA1.ExposeXII.SchemePoints

section IsIso

variable {K : Type u} [Field K] [IsAlgClosed K] {W Y : Scheme.{u}} [W.Over (Spec (.of K))]
  [Y.Over (Spec (.of K))] [LocallyOfFiniteType (W ↘ Spec (.of K))]
  [LocallyOfFiniteType (Y ↘ Spec (.of K))]

omit [LocallyOfFiniteType (W ↘ Spec (.of K))] in
/-- An open morphism which is surjective on `K`-points is surjective. -/
theorem surjective_of_isOpenMap (q : W ⟶ Y) [q.IsOver (Spec (.of K))] (hq : IsOpenMap q)
    (h : Function.Surjective (map (K := K) q)) : Function.Surjective q := by
  have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian (Y ↘ Spec (.of K))
  have := jacobsonSpace (K := K) (X := Y)
  have hO : IsOpen (range q) := hq.isOpen_range
  rw [← Set.range_eq_univ]
  by_contra hne
  have hc : closure ((range q)ᶜ ∩ closedPoints Y) = (range q)ᶜ :=
    JacobsonSpace.closure_inter_closedPoints hO.isClosed_compl
  obtain ⟨x, hxq, hx⟩ : ((range q)ᶜ ∩ closedPoints Y).Nonempty := by
    rw [← closure_nonempty_iff, hc]
    exact nonempty_compl.2 hne
  refine hxq ?_
  obtain ⟨p, hp⟩ : ∃ p : SchemePoints K Y, p.pt = x :=
    ⟨equivClosedPoints.symm ⟨x, hx⟩, by rw [← coe_equivClosedPoints, Equiv.apply_symm_apply]⟩
  obtain ⟨r, rfl⟩ := h p
  exact ⟨r.pt, by rw [← hp, pt_map]⟩

attribute [local instance] pullbackOver isOver_pullback_fst isOver_pullback_snd

/-- Let `K` be an algebraically closed field. An étale morphism `q : W → Y` of schemes locally of
finite type over `K` is an isomorphism if it is bijective on `K`-points. (SGA 1 XII's
`SchemePoints.isIso_of_bijective_map` also asks that `q` is quasi-compact and quasi-separated.) -/
theorem isIso_of_bijective_map_of_etale (q : W ⟶ Y) [q.IsOver (Spec (.of K))] [Etale q]
    (h : Function.Bijective (map (K := K) q)) : IsIso q := by
  have : Surjective q := ⟨surjective_of_isOpenMap q q.isOpenMap h.2⟩
  have : LocallyOfFiniteType (pullback.fst q q ≫ W ↘ Spec (.of K)) := by
    have : LocallyOfFiniteType (pullback.fst q q) := inferInstance
    infer_instance
  have : LocallyOfFiniteType (pullback q q ↘ Spec (.of K)) := this
  have : UniversallyInjective q := by
    rw [UniversallyInjective.iff_diagonal]
    refine ⟨surjective_of_isOpenMap (K := K) (pullback.diagonal q)
      (pullback.diagonal q).isOpenEmbedding.isOpenMap fun r ↦ ?_⟩
    have h₁ : map (pullback.fst q q) r = map (pullback.snd q q) r := h.1 <| ext (by
      change (r.1 ≫ pullback.fst q q) ≫ q = (r.1 ≫ pullback.snd q q) ≫ q
      rw [Category.assoc, Category.assoc, pullback.condition])
    refine ⟨map (pullback.fst q q) r, ext (pullback.hom_ext ?_ ?_)⟩
    · change ((r.1 ≫ pullback.fst q q) ≫ pullback.diagonal q) ≫ pullback.fst q q =
        r.1 ≫ pullback.fst q q
      rw [Category.assoc, pullback.diagonal_fst, Category.comp_id]
    · have h₁' := congrArg Subtype.val h₁
      change ((r.1 ≫ pullback.fst q q) ≫ pullback.diagonal q) ≫ pullback.snd q q =
        r.1 ≫ pullback.snd q q
      rw [Category.assoc, pullback.diagonal_snd, Category.comp_id]
      exact h₁'
  exact SGA.SGA1.ExposeIX.isIso_of_etale_of_universallyInjective_of_surjective q

end IsIso

section Hom

variable {S Y₁ Y' : Scheme.{0}} [S.Over (Spec (.of ℂ))] [Y₁.Over (Spec (.of ℂ))]
  [Y'.Over (Spec (.of ℂ))] [LocallyOfFiniteType (Y₁ ↘ Spec (.of ℂ))] (f : Y₁ ⟶ S) (q : Y' ⟶ S)
  [f.IsOver (Spec (.of ℂ))] [q.IsOver (Spec (.of ℂ))] [IsSeparated q] [Etale q]

attribute [local instance] pullbackOver isOver_pullback_fst isOver_pullback_snd

/-- The existence part of XI 4.3 (ii), for `q` separated. -/
theorem exists_hom_map_eq_of_isSeparated (u : SchemePoints ℂ Y₁ → SchemePoints ℂ Y')
    (hu : Continuous u) (hpu : ∀ y, map q (u y) = map f y) :
    ∃ g : Y₁ ⟶ Y', g ≫ q = f ∧ ∃ _ : g.IsOver (Spec (.of ℂ)), ∀ y, map g y = u y := by
  let Z := pullback f q
  have : LocallyOfFiniteType (Z ↘ Spec (.of ℂ)) := by
    change LocallyOfFiniteType (pullback.fst f q ≫ Y₁ ↘ Spec (.of ℂ))
    infer_instance
  let Γ : Set (SchemePoints ℂ Z) :=
    {r | map (pullback.snd f q) r = u (map (pullback.fst f q) r)}
  have he : map (K := ℂ) q ∘ map (pullback.snd f q) =
      map q ∘ (u ∘ map (pullback.fst f q)) := by
    funext r
    simp only [Function.comp_apply]
    rw [hpu]
    exact ext (by
      change (r.1 ≫ pullback.snd _ _) ≫ q = (r.1 ≫ pullback.fst _ _) ≫ f
      rw [Category.assoc, Category.assoc, pullback.condition])
  have hΓ : IsClopen Γ :=
    ⟨(isSeparatedMap_map q).isClosed_eqLocus (continuous_map _) (hu.comp (continuous_map _)) he,
      (isLocalHomeomorph_map_of_etale q).isLocallyInjective.isOpen_eqLocus (continuous_map _)
        (hu.comp (continuous_map _)) he⟩
  obtain ⟨W, hW, hWΓ⟩ := exists_isClopen_preimage_pt_eq hΓ
  let V : Z.Opens := ⟨W, hW.isOpen⟩
  let : V.toScheme.Over (Spec (.of ℂ)) := .ofHom (V.ι ≫ Z ↘ Spec (.of ℂ))
  have : V.ι.IsOver (Spec (.of ℂ)) := ⟨rfl⟩
  have : LocallyOfFiniteType (V.toScheme ↘ Spec (.of ℂ)) := by
    change LocallyOfFiniteType (V.ι ≫ Z ↘ Spec (.of ℂ))
    infer_instance
  let p : V.toScheme ⟶ Y₁ := V.ι ≫ pullback.fst f q
  have : p.IsOver (Spec (.of ℂ)) := ⟨by
    change (V.ι ≫ pullback.fst _ _) ≫ Y₁ ↘ Spec (.of ℂ) = V.ι ≫ Z ↘ Spec (.of ℂ)
    rw [Category.assoc]
    rfl⟩
  have hmemV (r : SchemePoints ℂ Z) : r.pt ∈ W ↔ r ∈ Γ := by
    rw [← hWΓ]
    rfl
  have hΓι (a : SchemePoints ℂ V.toScheme) : map V.ι a ∈ Γ := (hmemV _).mp (by
    rw [pt_map]
    change V.ι a.pt ∈ (V : Set Z)
    rw [← Scheme.Opens.range_ι]
    exact mem_range_self _)
  have hp (c : SchemePoints ℂ V.toScheme) :
      map (pullback.fst f q) (map V.ι c) = map p c := rfl
  have hbij : Function.Bijective (map (K := ℂ) p) := by
    constructor
    · intro a b hab
      apply map_injective V.ι
      apply (pullbackEquiv (K := ℂ) f q).injective
      refine Subtype.ext (Prod.ext ?_ ?_)
      · change map (pullback.fst _ _) (map V.ι a) = map (pullback.fst _ _) (map V.ι b)
        rw [hp, hp, hab]
      · change map (pullback.snd _ _) (map V.ι a) = map (pullback.snd _ _) (map V.ι b)
        rw [hΓι a, hΓι b, hp, hp, hab]
    · intro y
      let r : SchemePoints ℂ Z := (pullbackEquiv (K := ℂ) f q).symm ⟨(y, u y), (hpu y).symm⟩
      have hr := (pullbackEquiv (K := ℂ) f q).apply_symm_apply ⟨(y, u y), (hpu y).symm⟩
      have hr₁ : map (pullback.fst f q) r = y := congrArg (fun x ↦ x.1.1) hr
      have hr₂ : map (pullback.snd f q) r = u y := congrArg (fun x ↦ x.1.2) hr
      have hrΓ : r ∈ Γ := by
        change map (pullback.snd _ _) r = u (map (pullback.fst _ _) r)
        rw [hr₁, hr₂]
      obtain ⟨a, ha⟩ := exists_map_eq V.ι r (by
        rw [Scheme.Opens.range_ι]
        exact (hmemV r).mpr hrΓ)
      refine ⟨a, ?_⟩
      rw [← hp, ha, hr₁]
  have : IsIso p := isIso_of_bijective_map_of_etale p hbij
  let g : Y₁ ⟶ Y' := inv p ≫ V.ι ≫ pullback.snd f q
  have hg : g ≫ q = f := by
    change inv p ≫ (V.ι ≫ pullback.snd _ _) ≫ q = f
    rw [Category.assoc, ← pullback.condition, ← Category.assoc V.ι]
    exact IsIso.inv_hom_id_assoc p f
  have hgo : g.IsOver (Spec (.of ℂ)) := ⟨by
    rw [← comp_over q (Spec (.of ℂ)), ← Category.assoc, hg, comp_over]⟩
  refine ⟨g, hg, hgo, fun y ↦ ?_⟩
  obtain ⟨a, rfl⟩ := hbij.2 y
  have h1 : map g (map p a) = map (pullback.snd f q) (map V.ι a) := ext (by
    change a.1 ≫ p ≫ inv p ≫ V.ι ≫ pullback.snd _ _ = (a.1 ≫ V.ι) ≫ pullback.snd _ _
    rw [IsIso.hom_inv_id_assoc, Category.assoc])
  rw [h1, hΓι a, hp]

/-- XI 4.3 (ii), corrected: let `q : Y' → S` be étale and separated, and `f : Y₁ → S` any morphism
with `Y₁` locally of finite type over `ℂ`. Every continuous map `Y₁(ℂ) → Y'(ℂ)` over `S(ℂ)` comes
from exactly one `S`-morphism `Y₁ → Y'`. SGA does not say "separated"; without it the statement is
false. SGA also asks that `f` is étale, which is not needed. Schemes are in universe `0`. -/
theorem existsUnique_hom_map_eq (u : SchemePoints ℂ Y₁ → SchemePoints ℂ Y')
    (hu : Continuous u) (hpu : ∀ y, map q (u y) = map f y) :
    ∃! g : Y₁ ⟶ Y', g ≫ q = f ∧ ∃ _ : g.IsOver (Spec (.of ℂ)), ∀ y, map g y = u y := by
  obtain ⟨g, hg, hgo, h⟩ := exists_hom_map_eq_of_isSeparated f q u hu hpu
  refine ⟨g, ⟨hg, hgo, h⟩, fun g' ⟨hg', hgo', h'⟩ => ?_⟩
  refine eq_of_forall_comp_eq (K := ℂ) q g' g (hg'.trans hg.symm) fun p => ?_
  exact congrArg Subtype.val ((h' p).trans (h p).symm)

end Hom

end SchemePoints

end SGA.SGA4.ExposeXI
