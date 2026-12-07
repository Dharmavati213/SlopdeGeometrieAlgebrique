/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.CocycleChart
import SGA.SGA1.ExposeXIII.DirectImageR1

/-!
# SGA 1, Exposé XIII, 2.4 2): differences of sections of a torsor

Let `i : U ⟶ X`, `V ⟶ U` étale, `F` a sheaf of groups on `U`, `W` étale over `X`, and `P` a torsor under `F` on `U ×_X W`.

* `coverObj`: the scheme `V ×_X W`, étale over `U ×_X W`.
* `torsorDiff P σ m`, for a section `σ` of `P` over `V ×_X W` and an endomorphism `m` of `V ×_X W`: the element `g` of `F(V ×_X W)` with `g • m^* σ = σ`.
* Lemmas for restrictions of torsors, isomorphisms, changes of `σ`, and composites of endomorphisms.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite TopologicalSpace
open AlgebraicGeometry.Scheme (SectionMap section_eq_of_local)

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA1.ExposeXIII

variable {X U : Scheme.{u}} (i : U ⟶ X) (V : U.Etale)

instance etale_overCoverSnd (W : X.Etale) : Etale (overCoverSnd i V W).left := etale_left _

instance etale_overCoverSnd' (W : X.Etale) : Etale (show ((overCover i V).obj W).left ⟶ overEtale i W from (overCoverSnd i V W).left) :=
  etale_left _

/-- The scheme `V ×_X W`, étale over `U ×_X W`. -/
noncomputable def coverObj (W : X.Etale) : (overEtale i W).Etale := 
  Scheme.Etale.mk (show ((overCover i V).obj W).left ⟶ overEtale i W from (overCoverSnd i V W).left)

/-- The identity of `V ×_X W`, as a map of schemes étale over `U`. -/
noncomputable def coverObjHom (W : X.Etale) : (Scheme.Etale.map (overProj i W)).obj (coverObj i V W) ⟶ (overCover i V).obj W :=
  MorphismProperty.Over.homMk (𝟙 _) ((Category.id_comp _).trans (MorphismProperty.Over.w (overCoverSnd i V W)).symm)

/-- The identity of `V ×_X W`, as a map of schemes étale over `U`. -/
noncomputable def coverObjInv (W : X.Etale) : (overCover i V).obj W ⟶ (Scheme.Etale.map (overProj i W)).obj (coverObj i V W) :=
  MorphismProperty.Over.homMk (𝟙 _) ((Category.id_comp _).trans (MorphismProperty.Over.w (overCoverSnd i V W)))

lemma coverObjInv_hom (W : X.Etale) : coverObjInv i V W ≫ coverObjHom i V W = 𝟙 _ :=
  MorphismProperty.Over.Hom.ext (Category.id_comp _)

lemma coverObjHom_inv (W : X.Etale) : coverObjHom i V W ≫ coverObjInv i V W = 𝟙 _ :=
  MorphismProperty.Over.Hom.ext (Category.id_comp _)

/-- An endomorphism of `V ×_X W` over `U ×_X W`. -/
noncomputable def coverEndo {W : X.Etale} (m : (overCover i V).obj W ⟶ (overCover i V).obj W) (hm : m ≫ overCoverSnd i V W = overCoverSnd i V W) :
    coverObj i V W ⟶ coverObj i V W :=
  MorphismProperty.Over.homMk m.left (congrArg (fun q : (overCover i V).obj W ⟶ (Scheme.Etale.pullback i).obj W ↦ q.left) hm)

lemma map_coverEndo {W : X.Etale} (m : (overCover i V).obj W ⟶ (overCover i V).obj W) (hm : m ≫ overCoverSnd i V W = overCoverSnd i V W) :
    coverObjInv i V W ≫ (Scheme.Etale.map (overProj i W)).map (coverEndo i V m hm) = m ≫ coverObjInv i V W :=
  MorphismProperty.Over.Hom.ext ((Category.id_comp m.left).trans (Category.comp_id m.left).symm)

lemma coverEndo_comp {W : X.Etale} (m m' : (overCover i V).obj W ⟶ (overCover i V).obj W) (hm : m ≫ overCoverSnd i V W = overCoverSnd i V W)
    (hm' : m' ≫ overCoverSnd i V W = overCoverSnd i V W) (h : (m ≫ m') ≫ overCoverSnd i V W = overCoverSnd i V W) :
    coverEndo i V (m ≫ m') h = coverEndo i V m hm ≫ coverEndo i V m' hm' := rfl

lemma overCover_hom_ext' {W W₀ : X.Etale} (b : W ⟶ W₀) {Z : U.Etale} {c d : Z ⟶ (overCover i V).obj W}
    (h₁ : c ≫ overCoverSnd i V W = d ≫ overCoverSnd i V W) (h₂ : c ≫ (overCover i V).map b = d ≫ (overCover i V).map b) : c = d := by
  refine overCover_hom_ext h₁ ?_
  rw [← overCover_map_fst i V b, ← Category.assoc, h₂, Category.assoc]

variable {i V} {F : U.Etaleᵒᵖ ⥤ GrpCat.{u}}

/-- The sections of `F` over `V ×_X W`, as a scheme étale over `U ×_X W` and as a scheme étale over `U`. -/
noncomputable def coverVal (W : X.Etale) :
    (restrictGroup F (overProj i W)).obj (op (coverObj i V W)) →* F.obj (op ((overCover i V).obj W)) :=
  (F.map (coverObjInv i V W).op).hom

lemma coverVal_apply {W : X.Etale} (x : (restrictGroup F (overProj i W)).obj (op (coverObj i V W))) :
    coverVal W x = F.map (coverObjInv i V W).op x := rfl

lemma coverVal_map {W : X.Etale} {m : (overCover i V).obj W ⟶ (overCover i V).obj W} (hm : m ≫ overCoverSnd i V W = overCoverSnd i V W)
    (x : (restrictGroup F (overProj i W)).obj (op (coverObj i V W))) :
    coverVal W ((restrictGroup F (overProj i W)).map (coverEndo i V m hm).op x) = F.map m.op (coverVal W x) := by
  change F.map (coverObjInv i V W).op (F.map ((Scheme.Etale.map (overProj i W)).map (coverEndo i V m hm)).op x) =
    F.map m.op (F.map (coverObjInv i V W).op x)
  rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp, map_coverEndo]

lemma injective_coverVal (W : X.Etale) : Function.Injective (coverVal (i := i) (V := V) (F := F) W) := fun x y h ↦ by
  have h₁ := congrArg (F.map (coverObjHom i V W).op) h
  rw [coverVal_apply, coverVal_apply, ← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, coverObjHom_inv, op_id] at h₁
  exact (Functor.map_id_apply _ _ _).symm.trans (h₁.trans (Functor.map_id_apply _ _ _))

lemma coverVal_hom {W : X.Etale} (x : F.obj (op ((overCover i V).obj W))) :
    coverVal W (show (restrictGroup F (overProj i W)).obj (op (coverObj i V W)) from F.map (coverObjHom i V W).op x) = x := by
  change F.map (coverObjInv i V W).op (F.map (coverObjHom i V W).op x) = x
  rw [← Functor.map_comp_apply, ← op_comp, coverObjInv_hom, op_id, Functor.map_id_apply]

/-- The element `g` of `F(V ×_X W)` with `g • m^* σ = σ`. -/
noncomputable def torsorDiff {W : X.Etale} (P : R1Torsor i F W) (σ : P.obj.obj (op (coverObj i V W)))
    (m : (overCover i V).obj W ⟶ (overCover i V).obj W) (hm : m ≫ overCoverSnd i V W = overCoverSnd i V W) : F.obj (op ((overCover i V).obj W)) :=
  coverVal W (P.diff (P.obj.map (coverEndo i V m hm).op σ) σ)

/-- The difference of two sections over `V ×_X W`. -/
noncomputable def sectionDiff {W : X.Etale} (P : R1Torsor i F W) (σ τ : P.obj.obj (op (coverObj i V W))) : F.obj (op ((overCover i V).obj W)) :=
  coverVal W (P.diff σ τ)

section Lemmas

variable {W : X.Etale} {P Q : R1Torsor i F W} {σ τ : P.obj.obj (op (coverObj i V W))} {m m' : (overCover i V).obj W ⟶ (overCover i V).obj W}
  (hm : m ≫ overCoverSnd i V W = overCoverSnd i V W) (hm' : m' ≫ overCoverSnd i V W = overCoverSnd i V W)

lemma torsorDiff_comp (h : (m ≫ m') ≫ overCoverSnd i V W = overCoverSnd i V W) :
    torsorDiff P σ (m ≫ m') h = torsorDiff P σ m hm * F.map m.op (torsorDiff P σ m' hm') := by
  unfold torsorDiff
  rw [coverEndo_comp i V m m' hm hm' h, diff_comp P σ, map_mul, coverVal_map]

/-- The difference for another section. -/
lemma torsorDiff_smul : torsorDiff P τ m hm * F.map m.op (sectionDiff P σ τ) = sectionDiff P σ τ * torsorDiff P σ m hm := by
  unfold torsorDiff sectionDiff
  rw [← coverVal_map hm, P.map_diff, ← map_mul, ← map_mul, P.diff_mul_diff, P.diff_mul_diff]

lemma torsorDiff_hom (θ : P ≅ Q) : torsorDiff Q (θ.hom.hom.app _ σ) m hm = torsorDiff P σ m hm := by
  unfold torsorDiff
  refine congrArg (coverVal W) (Eq.trans ?_ (P.diff_hom_app θ.hom _ _))
  exact congrArg (fun y ↦ Q.diff y _) (θ.hom.hom.naturality_apply (coverEndo i V m hm).op σ).symm

end Lemmas

section Restriction

variable {W W₀ : X.Etale} (b : W ⟶ W₀) {P : R1Torsor i F W₀} {Q : R1Torsor i F W}

variable (i V) in
lemma overCover_map_left : ((overCover i V).map b).left ≫ (coverObj i V W₀).hom = (coverObj i V W).hom ≫ overMap i b :=
  congrArg (fun q : (overCover i V).obj W ⟶ (Scheme.Etale.pullback i).obj W₀ ↦ q.left) (overCover_map_snd i V b)

/-- The restriction of a torsor to `U ×_X W`. A section over `V ×_X W₀` gives a section over `V ×_X W`, with the same differences. -/
lemma IsRestriction.exists_section (h : IsRestriction b P Q) (σ : P.obj.obj (op (coverObj i V W₀))) : ∃ τ : Q.obj.obj (op (coverObj i V W)),
    ∀ (m : (overCover i V).obj W₀ ⟶ (overCover i V).obj W₀) (hm : m ≫ overCoverSnd i V W₀ = overCoverSnd i V W₀)
      (n : (overCover i V).obj W ⟶ (overCover i V).obj W) (hn : n ≫ overCoverSnd i V W = overCoverSnd i V W),
      n ≫ (overCover i V).map b = (overCover i V).map b ≫ m → torsorDiff Q τ n hn = F.map ((overCover i V).map b).op (torsorDiff P σ m hm) := by
  obtain ⟨Θ, hΘ⟩ := h
  let k : (coverObj i V W).left ⟶ (coverObj i V W₀).left := ((overCover i V).map b).left
  have hk : k ≫ (coverObj i V W₀).hom = (coverObj i V W).hom ≫ overMap i b := overCover_map_left i V b
  refine ⟨Θ.app k hk σ, fun m hm n hn hmn ↦ ?_⟩
  have hmn' : n.left ≫ k = k ≫ m.left := congrArg (fun q : (overCover i V).obj W ⟶ (overCover i V).obj W₀ ↦ q.left) hmn
  have hk' : (k ≫ m.left) ≫ (coverObj i V W₀).hom = (coverObj i V W).hom ≫ overMap i b := by
    rw [Category.assoc, ← hk]
    exact congrArg (k ≫ ·) (MorphismProperty.Over.w (coverEndo i V m hm))
  have e₁ : Q.obj.map (coverEndo i V n hn).op (Θ.app k hk σ) = Θ.app k hk (P.obj.map (coverEndo i V m hm).op σ) :=
    (Θ.map_app k hk (coverEndo i V n hn) (k ≫ m.left) hk' hmn' σ).trans (Θ.app_map k hk (coverEndo i V m hm) (k ≫ m.left) hk' rfl σ).symm
  unfold torsorDiff
  let Φ := (idOn F (overProj i W)).restrictSource (overProj i W₀) (overMap i b) (overMap_proj i b)
  let g := P.diff (P.obj.map (coverEndo i V m hm).op σ) σ
  let g' : (restrictGroup F (overProj i W)).obj (op (coverObj i V W)) :=
    Φ.gapp (G := restrictGroup F (overProj i W₀)) (G' := restrictGroup F (overProj i W)) k hk g
  have e₂ : Q.diff (Q.obj.map (coverEndo i V n hn).op (Θ.app k hk σ)) (Θ.app k hk σ) = g' := by
    refine Q.diff_eq_iff.2 ?_
    rw [e₁]
    refine (hΘ k hk g (P.obj.map (coverEndo i V m hm).op σ)).symm.trans ?_
    exact congrArg (Θ.app k hk) (P.diff_smul _ _)
  rw [e₂]
  let x : (Scheme.Etale.map (overProj i W)).obj (coverObj i V W) ⟶ (Scheme.Etale.map (overProj i W₀)).obj (coverObj i V W₀) :=
    MorphismProperty.Over.homMk k (by
      change k ≫ (coverObj i V W₀).hom ≫ overProj i W₀ = (coverObj i V W).hom ≫ overProj i W
      rw [reassoc_of% hk, overMap_proj])
  have e₃ : g' = F.map x.op g := rfl
  change F.map (coverObjInv i V W).op g' = F.map ((overCover i V).map b).op (F.map (coverObjInv i V W₀).op g)
  rw [e₃, ← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp]
  exact congrArg (fun q : (overCover i V).obj W ⟶ (Scheme.Etale.map (overProj i W₀)).obj (coverObj i V W₀) ↦ F.map q.op g)
    (MorphismProperty.Over.Hom.ext ((Category.id_comp k).trans (Category.comp_id k).symm))

end Restriction

end SGA.SGA1.ExposeXIII
