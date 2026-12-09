/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.GroupScheme.GroupFunctorDualLocal
import SGA.Foundations.GroupScheme.DiagonalizableCharacters
import SGA.SGA3.ExposeVIII.DiagonalizableGroups

/-!
# SGA 3, Exposé VIII, 1.4: a locally diagonalizable group is reflexive

* `isReflexive_of_isLocallyDiagonalizable`: **1.4**, first sentence, for locally diagonalizable
  groups: `G ⟶ D(D(G))` is an isomorphism, with `D(G) = Hom_gr(G, 𝔾_m)`.

Over an open `U` where `G ≅ D_U(M)`, the map `β_G` is bijective at every `T` over `U`
(`bijective_bidualHom_of_range_subset`): `D_U(M)` is reflexive (1.2), and `β` commutes with
restriction to `Over U` (`bijective_bidualHom_overMap_iff`). For any `T`, cover `T` by the preimages
of such `U`: injectivity because morphisms to `G` are determined locally, surjectivity because they
glue, and the glued point has the right image because units of `𝒪_T` are determined locally
(`units_eq_of_forall_appTop`).
-/

set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry

namespace SGA.SGA3.ExposeVIII

variable {S : Scheme.{u}}

/-- Two units of `Γ(X, 𝒪_X)` which agree on an open cover are equal. -/
lemma units_eq_of_forall_appTop {X : Scheme.{u}} {a b : Γ(X, ⊤)ˣ} (W : X → X.Opens)
    (hW : ∀ x, x ∈ W x)
    (h : ∀ x, Units.map (W x).ι.appTop.hom.toMonoidHom a =
      Units.map (W x).ι.appTop.hom.toMonoidHom b) :
    a = b := by
  refine Units.ext (TopCat.Sheaf.eq_of_locally_eq' X.sheaf W ⊤ (fun x ↦ homOfLE le_top)
    (fun y _ ↦ TopologicalSpace.Opens.mem_iSup.mpr ⟨y, hW y⟩) _ _ fun x ↦ ?_)
  have hx : ((W x).ι.appTop.hom : Γ(X, ⊤) → Γ(W x, ⊤)) a = (W x).ι.appTop.hom b :=
    congrArg Units.val (h x)
  rw [Scheme.Opens.ι_appTop] at hx
  have e : W x ⟶ (W x).ι ''ᵁ ⊤ := homOfLE (by simp)
  have h2 := congrArg (X.presheaf.map e.op).hom hx
  change (X.presheaf.map (homOfLE le_top : W x ⟶ ⊤).op).hom a.1 =
    (X.presheaf.map (homOfLE le_top : W x ⟶ ⊤).op).hom b.1
  rw [show (homOfLE le_top : W x ⟶ ⊤) = e ≫ homOfLE le_top from Subsingleton.elim _ _, op_comp,
    Functor.map_comp, CommRingCat.hom_comp, RingHom.comp_apply, RingHom.comp_apply]
  exact h2

lemma bijective_bidualHom_of_isDiagonalizable (G : Grp (Over S)) (U : S.Opens)
    (hU : IsDiagonalizable ((GroupScheme.baseChange U.ι).obj G)) (T₀ : Over U.toScheme) :
    Function.Bijective
      (bidualHom (yonedaGrpObj G.X) (unitsFunctor S) (op ((Over.map U.ι).obj T₀))) := by
  obtain ⟨M, _, ⟨e⟩⟩ := hU
  have h1 : Function.Bijective (bidualHom (characterFunctor U M) (unitsFunctor U) (op T₀)) :=
    isReflexive_characterFunctor U M (op T₀)
  let e' : characterFunctor U M ≅ (Over.map U.ι).op ⋙ yonedaGrpObj G.X :=
    yonedaGrpObjDiagonalizableGroupIso.symm ≪≫ (yonedaGrp.mapIso e).symm ≪≫
      GroupScheme.yonedaGrpObjPullbackIso U.ι G.X
  have h2 := bijective_bidualHom_of_iso (unitsFunctor U) e' h1
  exact (bijective_bidualHom_overMap_iff U.ι (yonedaGrpObj G.X) (unitsFunctor S) (op T₀)).mp h2

lemma bijective_bidualHom_of_range_subset (G : Grp (Over S)) (U : S.Opens)
    (hU : IsDiagonalizable ((GroupScheme.baseChange U.ι).obj G)) (T : Over S)
    (hT : Set.range T.hom ⊆ U) :
    Function.Bijective (bidualHom (yonedaGrpObj G.X) (unitsFunctor S) (op T)) := by
  let t : T.left ⟶ U := IsOpenImmersion.lift U.ι T.hom (by rwa [Scheme.Opens.range_ι])
  let T₀ : Over U.toScheme := Over.mk t
  let e : (Over.map U.ι).obj T₀ ≅ T :=
    Over.isoMk (Iso.refl _) (by simp [T₀, t])
  exact bijective_bidualHom_of_objIso (G := yonedaGrpObj G.X) (unitsFunctor S) e.op.symm
    (bijective_bidualHom_of_isDiagonalizable G U hU T₀)

/-- **VIII 1.4**, first sentence, for locally diagonalizable groups: a group scheme over `S` which
is diagonalizable locally on `S` is reflexive, `G ≅ D(D(G))`. The map `β_G` is bijective over every
open subset where `G` is diagonalizable (`isReflexive_characterFunctor`, with
`bijective_bidualHom_overMap_iff`); it is bijective in general since `G` is a sheaf (morphisms glue)
and units of `𝒪` are determined locally. -/
theorem isReflexive_of_isLocallyDiagonalizable (G : Grp (Over S))
    (hG : IsLocallyDiagonalizable G) : IsReflexive (yonedaGrpObj G.X) (unitsFunctor S) := by
  choose U hsU hU using hG
  have hloc (T : Over S) (s : S) (hT : Set.range T.hom ⊆ U s) :
      Function.Bijective (bidualHom (yonedaGrpObj G.X) (unitsFunctor S) (op T)) :=
    bijective_bidualHom_of_range_subset G (U s) (hU s) T hT
  intro T'
  obtain ⟨T⟩ := T'
  let V (t : T.left) : T.left.Opens := T.hom ⁻¹ᵁ U (T.hom t)
  have hV (t : T.left) : t ∈ V t := hsU (T.hom t)
  let P (t : T.left) : Over S := Over.mk ((V t).ι ≫ T.hom)
  let j (t : T.left) : P t ⟶ T := Over.homMk (V t).ι
  have hP (t : T.left) : Set.range (P t).hom ⊆ U (T.hom t) := by
    rintro _ ⟨y, rfl⟩
    change T.hom ((V t).ι y) ∈ U (T.hom t)
    exact y.2
  let β := bidualHom (yonedaGrpObj G.X) (unitsFunctor S)
  have hres {T₁ T₂ : Over S} (g : T₂ ⟶ T₁) (x : T₁ ⟶ G.X) :
      β (op T₂) (g ≫ x) = dualSubgroup.restrict g.op (β (op T₁) x) :=
    bidualHom_map (yonedaGrpObj G.X) (unitsFunctor S) g.op x
  have hinj : Function.Injective (β (op T)) := by
    intro x y hxy
    refine Over.OverMorphism.ext (Scheme.hom_ext_of_forall _ _ fun t ↦ ⟨V t, hV t, ?_⟩)
    have := (hloc (P t) _ (hP t)).1
      ((hres (j t) x).trans ((congrArg _ hxy).trans (hres (j t) y).symm))
    exact congrArg CommaMorphism.left this
  refine ⟨hinj, fun ψ ↦ ?_⟩
  choose x hx using fun t ↦ (hloc (P t) _ (hP t)).2 (dualSubgroup.restrict (j t).op ψ)
  let 𝒰 : T.left.OpenCover :=
    { I₀ := T.left
      X t := V t
      f t := (V t).ι
      mem₀ := by
        rw [Scheme.presieve₀_mem_precoverage_iff]
        refine ⟨fun y ↦ ⟨y, by simpa using hV y⟩, inferInstance⟩ }
  have hcompat (t t' : T.left) : pullback.fst (𝒰.f t) (𝒰.f t') ≫ (x t).left =
      pullback.snd (𝒰.f t) (𝒰.f t') ≫ (x t').left := by
    let Q : Over S := Over.mk (pullback.fst (V t).ι (V t').ι ≫ (V t).ι ≫ T.hom)
    let a : Q ⟶ P t := Over.homMk (pullback.fst _ _)
    let b : Q ⟶ P t' := Over.homMk (pullback.snd _ _) (by simp [Q, P, pullback.condition_assoc])
    have hab : a ≫ j t = b ≫ j t' :=
      Over.OverMorphism.ext (by simp [a, b, j, pullback.condition])
    have hQ : Set.range Q.hom ⊆ U (T.hom t) := by
      rintro _ ⟨y, rfl⟩
      exact hP t ⟨a.left y, rfl⟩
    have hrr {T₁ T₂ T₃ : Over S} (g : T₂ ⟶ T₁) (g' : T₃ ⟶ T₂)
        (Ψ : dualSubgroup (dualGroup' (yonedaGrpObj G.X) (unitsFunctor S)) (unitsFunctor S)
          (op T₁)) :
        dualSubgroup.restrict g'.op (dualSubgroup.restrict g.op Ψ) =
          dualSubgroup.restrict (g' ≫ g).op Ψ := by
      refine dualSubgroup.ext fun T₄ k φ ↦ ?_
      change Ψ.1 T₄ (g.op ≫ g'.op ≫ k) φ = Ψ.1 T₄ ((g' ≫ g).op ≫ k) φ
      rw [op_comp, Category.assoc]
    have : a ≫ x t = b ≫ x t' := (hloc Q _ hQ).1 (by
      rw [hres a, hx t, hres b, hx t', hrr, hrr, hab])
    exact congrArg CommaMorphism.left this
  let g := 𝒰.glueMorphisms (fun t ↦ (x t).left) hcompat
  have hg (t : T.left) : (V t).ι ≫ g = (x t).left := 𝒰.ι_glueMorphisms _ hcompat t
  have hgw : g ≫ G.X.hom = T.hom := Scheme.hom_ext_of_forall _ _ fun t ↦
    ⟨V t, hV t, by rw [reassoc_of% (hg t), Over.w (x t)]; rfl⟩
  let X : T ⟶ G.X := Over.homMk g hgw
  have hjX (t : T.left) : j t ≫ X = x t := Over.OverMorphism.ext (hg t)
  have hr (t : T.left) : dualSubgroup.restrict (j t).op (β (op T) X) =
      dualSubgroup.restrict (j t).op ψ :=
    (hres (j t) X).symm.trans ((congrArg _ (hjX t)).trans (hx t))
  refine ⟨X, dualSubgroup.ext fun T'' f φ ↦ ?_⟩
  refine units_eq_of_forall_appTop (fun r ↦ f.unop.left ⁻¹ᵁ V (f.unop.left r)) (fun r ↦ hV _)
    fun r ↦ ?_
  let t := f.unop.left r
  let W := f.unop.left ⁻¹ᵁ V t
  let Q : Over S := Over.mk (W.ι ≫ T''.unop.hom)
  let ρ : Q ⟶ T''.unop := Over.homMk W.ι
  let c : Q ⟶ P t := Over.homMk (f.unop.left ∣_ V t) (by
    simp [Q, P, W, morphismRestrict_ι_assoc, Over.w f.unop])
  have key : f ≫ ρ.op = (j t).op ≫ c.op :=
    Quiver.Hom.unop_inj (Over.OverMorphism.ext (by simp [ρ, c, j, W, morphismRestrict_ι]))
  have e1 := dualSubgroup.map_apply (β (op T) X) f ρ.op φ
  have e2 := dualSubgroup.map_apply ψ f ρ.op φ
  change ((unitsFunctor S).map ρ.op).hom _ = ((unitsFunctor S).map ρ.op).hom _
  rw [e1, e2, key, ← dualSubgroup.restrict_apply, ← dualSubgroup.restrict_apply, hr t]

end SGA.SGA3.ExposeVIII

