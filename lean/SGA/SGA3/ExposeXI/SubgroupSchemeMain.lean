/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeXI.SubgroupSchemeBase

/-!
# SGA 3, Exposé XI, 4.1 and 5.8 a)

Let `G` be a smooth affine group over a scheme `S`.

* `exists_subgroupScheme`: 4.1. The functor of the subgroups of multiplicative type of `G` is represented by a scheme, smooth and separated over `S`.
* `exists_etale_lift_subgroup`: 5.8 a). A subgroup of multiplicative type of the fibre `G_s` extends to an étale neighbourhood of `s`.
-/

set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory IsLocalRing
open MonObj SGA.SGA3.ExposeVIII SGA.SGA3.ExposeIX SGA.SGA3.ExposeX GroupScheme

namespace SGA.SGA3.ExposeXI

section Properties

variable {S : Scheme.{u}} {G : Grp (Over S)} {Y : Over S} (y : (multSubgroupFunctor G).obj (op Y))
  (hy : ∀ T : Over S, Function.Bijective fun f : T ⟶ Y ↦ (multSubgroupFunctor G).map f.op y)
include hy

/-- A scheme that represents the functor of subgroups of multiplicative type of a smooth group is smooth, if it is locally of finite presentation. -/
lemma smooth_of_subgroupScheme [Smooth G.X.hom] [LocallyOfFinitePresentation Y.hom] : Smooth Y.hom := by
  refine (smooth_iff_isFormallySmooth Y.hom).mpr fun A _ J hJ t (x₀ : nilOver t J ⟶ Y) ↦ ?_
  obtain ⟨K, hK⟩ := isFormallySmooth_multSubgroupFunctor (G := G) J hJ t ((multSubgroupFunctor G).map x₀.op y)
  obtain ⟨x, hx⟩ := (hy (Over.mk t)).2 K
  refine ⟨x, (hy _).1 ?_⟩
  dsimp only at hx ⊢
  rw [← hK, ← hx]
  exact (map_map_op (multSubgroupFunctor G) (nilIncl t J) x y).symm

/-- A scheme that represents the functor of subgroups of multiplicative type of an affine group is separated. -/
lemma isSeparated_of_subgroupScheme [IsAffineHom G.X.hom] : IsSeparated Y.hom := by
  obtain ⟨E, t, ht, hE⟩ := exists_closed_eq (y.2.res (fst Y Y)) (y.2.res (snd Y Y))
  have hdiag {W : Over S} (x : W ⟶ Y ⊗ Y) : x ≫ fst _ _ = x ≫ snd _ _ ↔ ∃ x' : W ⟶ E, x' ≫ t = x := by
    rw [← hE, ← SubgroupSections.res_comp, ← SubgroupSections.res_comp]
    exact ⟨fun e ↦ by rw [e], fun e ↦ (hy W).1 (Subtype.ext e)⟩
  let δ : Y ⟶ Y ⊗ Y := lift (𝟙 Y) (𝟙 Y)
  obtain ⟨e, he⟩ := (hdiag δ).mp (by rw [lift_fst, lift_snd])
  have hm : Mono t := (Over.forget S).mono_of_mono_map (inferInstanceAs (Mono t.left))
  have h1 : e ≫ t ≫ fst _ _ = 𝟙 Y := by rw [reassoc_of% he, lift_fst]
  have h2 : (t ≫ fst _ _) ≫ e = 𝟙 E := by
    rw [← cancel_mono t, Category.assoc, he, Category.id_comp]
    have h3 : t ≫ fst _ _ = t ≫ snd _ _ := (hdiag t).mpr ⟨𝟙 E, Category.id_comp _⟩
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, lift_fst, Category.comp_id]
    · rw [Category.assoc, lift_snd, Category.comp_id, h3]
  have hiso : IsIso e.left := ⟨(t ≫ fst _ _).left, congrArg CommaMorphism.left h1, congrArg CommaMorphism.left h2⟩
  refine ⟨?_⟩
  have e1 : pullback.diagonal Y.hom = e.left ≫ t.left := by
    have h4 : δ.left = e.left ≫ t.left := (congrArg CommaMorphism.left he).symm
    rw [← h4]
    refine pullback.hom_ext ?_ ?_
    · rw [pullback.diagonal_fst]
      exact (congrArg CommaMorphism.left (lift_fst (𝟙 Y) (𝟙 Y))).symm
    · rw [pullback.diagonal_snd]
      exact (congrArg CommaMorphism.left (lift_snd (𝟙 Y) (𝟙 Y))).symm
  rw [e1]
  infer_instance

end Properties

section Representability

/-- The functor of subgroups of multiplicative type of `G` is represented by a scheme, locally of finite presentation. -/
def HasSubgroupScheme {S : Scheme.{u}} (G : Grp (Over S)) : Prop :=
  ∃ (Y : Over S) (y : (multSubgroupFunctor G).obj (op Y)), LocallyOfFinitePresentation Y.hom ∧
    ∀ T : Over S, Function.Bijective fun f : T ⟶ Y ↦ (multSubgroupFunctor G).map f.op y

variable {S : Scheme.{u}} {G : Grp (Over S)} [IsAffineHom G.X.hom]

/-- The functor is represented by a scheme if it is so over the members of an open covering of the base. -/
lemma hasSubgroupScheme_of_cover [LocallyOfFiniteType G.X.hom] {J : Type u} {U : J → Scheme.{u}} (q : ∀ j, U j ⟶ S)
    (hq : ∀ j, IsOpenImmersion (q j)) (hcov : ∀ s : S, ∃ j, s ∈ Set.range (q j))
    (h : ∀ j, HasSubgroupScheme ((GroupScheme.baseChange (q j)).obj G)) : HasSubgroupScheme G := by
  choose Y y hfp hy using h
  let v (j : J) : (multSubgroupFunctor G).obj (op ((Over.map (q j)).obj (Y j))) := ⟨pullSubgroup (q j) (y j).1, (y j).2.pull (q j)⟩
  have hv (j : J) : IsOpenChart (F := multSubgroupFunctor G) (v j) :=
    have := hq j
    isOpenChart_pullSubgroup (q j) (y j) (hy j)
  obtain ⟨Z, z, hz, hopen, hcovZ⟩ := exists_representing_of_charts (F := multSubgroupFunctor G) isSheaf_multSubgroupFunctor
    (fun j ↦ (Over.map (q j)).obj (Y j)) v hv fun T K t ↦ by
      obtain ⟨j, hj⟩ := hcov (T.hom t)
      have := hq j
      have hr : Set.range (T.left.fromSpecResidueField t ≫ T.hom) ⊆ Set.range (q j) := by
        rintro _ ⟨w, rfl⟩
        rw [Scheme.Hom.comp_apply, T.left.fromSpecResidueField_apply]
        exact hj
      let W : Over (U j) := Over.mk (IsOpenImmersion.lift (q j) (T.left.fromSpecResidueField t ≫ T.hom) hr)
      have hW : W.hom ≫ q j = T.left.fromSpecResidueField t ≫ T.hom := IsOpenImmersion.lift_fac _ _ _
      let d : (Over.map (q j)).obj W ⟶ T := Over.homMk (T.left.fromSpecResidueField t) hW.symm
      let c : Over.mk (T.left.fromSpecResidueField t ≫ T.hom) ⟶ (Over.map (q j)).obj W := Over.homMk (𝟙 _) ((Category.id_comp _).trans hW)
      have hcd : c ≫ d = residuePoint t := Over.OverMorphism.ext (Category.id_comp _)
      obtain ⟨g, hg⟩ := (hy j W).2 ⟨pushSubgroup (q j) d K.1, K.2.push (q j) d⟩
      have hg' : (y j).1.res g = pushSubgroup (q j) d K.1 := congrArg Subtype.val hg
      refine ⟨j, c ≫ (Over.map (q j)).map g, Subtype.ext ?_⟩
      change (pullSubgroup (q j) (y j).1).res (c ≫ (Over.map (q j)).map g) = K.1.res (residuePoint t)
      rw [SubgroupSections.res_comp, res_pullSubgroup, hg', pullSubgroup_pushSubgroup, ← SubgroupSections.res_comp, hcd]
  refine ⟨Z, z, ?_, hz⟩
  choose j g x hx hg using hcovZ
  have hgo (p : Z.left) : IsOpenImmersion (g p).left := by
    obtain ⟨g', hg', h'⟩ := hopen (j p)
    have : g p = g' := (hz _).1 ((hg p).trans h'.symm)
    rw [this]
    exact hg'
  refine (IsZariskiLocalAtSource.iff_of_iSup_eq_top (P := @LocallyOfFinitePresentation) (fun p : Z.left ↦ (g p).left.opensRange)
    (top_unique fun p _ ↦ TopologicalSpace.Opens.mem_iSup.mpr ⟨p, x p, hx p⟩)).mpr fun p ↦ ?_
  have h1 : (g p).left.opensRange.ι ≫ Z.hom = (g p).left.isoOpensRange.inv ≫ ((Over.map (q (j p))).obj (Y (j p))).hom := by
    rw [← Over.w (g p), ← Category.assoc, Scheme.Hom.isoOpensRange_inv_comp]
  rw [h1]
  have := hfp (j p)
  have := hq (j p)
  have h2 : LocallyOfFinitePresentation ((Over.map (q (j p))).obj (Y (j p))).hom :=
    inferInstanceAs (LocallyOfFinitePresentation ((Y (j p)).hom ≫ q (j p)))
  infer_instance

/-- Representability over an isomorphic group. -/
lemma HasSubgroupScheme.of_iso [LocallyOfFiniteType G.X.hom] {G₁ : Grp (Over S)} [IsAffineHom G₁.X.hom] [LocallyOfFiniteType G₁.X.hom]
    (h : HasSubgroupScheme G) (e : G ≅ G₁) : HasSubgroupScheme G₁ := by
  obtain ⟨Y, y, hfp, hy⟩ := h
  obtain ⟨y', hy'⟩ := bijective_transSubgroup e y hy
  exact ⟨Y, y', hfp, hy'⟩

/-- Representability after a base change. -/
lemma HasSubgroupScheme.baseChange [LocallyOfFiniteType G.X.hom] (h : HasSubgroupScheme G) {S' : Scheme.{u}} (q : S' ⟶ S) :
    HasSubgroupScheme ((GroupScheme.baseChange q).obj G) := by
  obtain ⟨Y, y, hfp, hy⟩ := h
  obtain ⟨y', hy'⟩ := bijective_pushSubgroup q y hy
  exact ⟨(Over.pullback q).obj Y, y', inferInstanceAs (LocallyOfFinitePresentation (pullback.snd Y.hom q)), hy'⟩

/-- 4.1 over the spectrum of a noetherian ring. -/
lemma hasSubgroupScheme_of_noetherianRing {R : CommRingCat.{u}} [IsNoetherianRing R] (G : Grp (Over (Spec R))) [Smooth G.X.hom] [IsAffineHom G.X.hom] :
    HasSubgroupScheme G := by
  obtain ⟨C, _, _, ⟨eG⟩⟩ := exists_specGrp_iso (R := R) G
  have hiso : IsIso eG.inv.hom.hom.left := by
    have : IsIso eG.inv.hom.hom := inferInstanceAs (IsIso ((Grp.forget _).mapIso eG).inv)
    exact inferInstanceAs (IsIso ((Over.forget (Spec R)).map eG.inv.hom.hom))
  have hsm : Smooth (specGrp R C).X.hom := by
    have h1 : eG.inv.hom.hom.left ≫ G.X.hom = (specGrp R C).X.hom := Over.w _
    rw [← h1]
    infer_instance
  have hft : Algebra.FiniteType R C := by
    have h1 : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap R C))) := by
      have : LocallyOfFiniteType (specGrp R C).X.hom := inferInstance
      exact this
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)] at h1
    exact (RingHom.finiteType_algebraMap (A := R) (B := C)).mp h1
  have haff : IsAffineHom (specGrp R C).X.hom := inferInstanceAs (IsAffineHom (Spec.map _))
  have h : HasSubgroupScheme (specGrp R C) := exists_subgroupScheme_spec R C
  exact h.of_iso eG.symm

/-- 4.1 over an affine scheme. -/
lemma hasSubgroupScheme_spec (A : CommRingCat.{u}) (G : Grp (Over (Spec A))) [Smooth G.X.hom] [IsAffineHom G.X.hom] : HasSubgroupScheme G := by
  obtain ⟨S₀, π, G₀, h1, h2, h3, h4, ⟨eG⟩⟩ := exists_noetherian_model A G
  have hS₀ : HasSubgroupScheme G₀ := by
    let R : CommRingCat.{u} := Γ(S₀, ⊤)
    have hR : IsNoetherianRing R := IsLocallyNoetherian.component_noetherian ⟨⊤, isAffineOpen_top S₀⟩
    let q : Spec R ⟶ S₀ := S₀.isoSpec.inv
    refine hasSubgroupScheme_of_cover (J := PUnit.{u + 1}) (fun _ ↦ q) (fun _ ↦ inferInstance) (fun s ↦ ⟨⟨⟩, q.surjective s⟩) fun _ ↦ ?_
    have i1 : Smooth ((GroupScheme.baseChange q).obj G₀).X.hom := inferInstanceAs (Smooth (pullback.snd G₀.X.hom q))
    have i2 : IsAffineHom ((GroupScheme.baseChange q).obj G₀).X.hom := MorphismProperty.pullback_snd (P := @IsAffineHom) G₀.X.hom q inferInstance
    exact hasSubgroupScheme_of_noetherianRing _
  have i2 : IsAffineHom ((GroupScheme.baseChange π).obj G₀).X.hom := MorphismProperty.pullback_snd (P := @IsAffineHom) G₀.X.hom π inferInstance
  have i3 : LocallyOfFiniteType ((GroupScheme.baseChange π).obj G₀).X.hom := inferInstanceAs (LocallyOfFiniteType (pullback.snd G₀.X.hom π))
  exact (hS₀.baseChange π).of_iso eG.symm

variable (G) in
/-- 4.1, without the properties of the scheme. -/
theorem hasSubgroupScheme [Smooth G.X.hom] : HasSubgroupScheme G := by
  let q (V : S.affineOpens) : Spec Γ(S, V.1) ⟶ S := V.2.fromSpec
  refine hasSubgroupScheme_of_cover q (fun V ↦ inferInstanceAs (IsOpenImmersion V.2.fromSpec)) (fun s ↦ ?_) fun V ↦ ?_
  · obtain ⟨_, ⟨V, hV, rfl⟩, hsV, -⟩ := S.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ s) isOpen_univ
    refine ⟨⟨V, hV⟩, ?_⟩
    rw [show Set.range (q ⟨V, hV⟩) = V from IsAffineOpen.range_fromSpec hV]
    exact hsV
  · have i1 : Smooth ((GroupScheme.baseChange (q V)).obj G).X.hom := inferInstanceAs (Smooth (pullback.snd G.X.hom (q V)))
    have i2 : IsAffineHom ((GroupScheme.baseChange (q V)).obj G).X.hom :=
      MorphismProperty.pullback_snd (P := @IsAffineHom) G.X.hom (q V) inferInstance
    exact hasSubgroupScheme_spec _ _

variable (G) in
/-- XI 4.1: let `G` be a smooth affine group over `S`. The functor of the subgroups of multiplicative type of `G` is represented by a scheme `Y`, smooth
and separated over `S`. (A subgroup is given by a monomorphism from a group of multiplicative type and of finite type, see `multSubgroupFunctor`.
This is the same as in SGA, see `IsMultSubgroup.exists_mono`.) -/
theorem exists_subgroupScheme [Smooth G.X.hom] : ∃ (Y : Over S) (y : (multSubgroupFunctor G).obj (op Y)), Smooth Y.hom ∧ IsSeparated Y.hom ∧
    ∀ T : Over S, Function.Bijective fun f : T ⟶ Y ↦ (multSubgroupFunctor G).map f.op y := by
  obtain ⟨Y, y, hfp, hy⟩ := hasSubgroupScheme G
  exact ⟨Y, y, smooth_of_subgroupScheme y hy, isSeparated_of_subgroupScheme y hy, hy⟩

/-- XI 5.8 a): let `G` be a smooth affine group over `S`, and `s` a point of `S`. A subgroup of multiplicative type of the fibre of `G` at `s` extends to
an étale neighbourhood `U` of `s`. Here `c` is a point of `U` over `s` with the same residue field, and the subgroup `K` over `U` has the given value at
`c`. -/
theorem exists_etale_lift_subgroup [Smooth G.X.hom] (s : S) (K₀ : SubgroupSections G (Over.mk (S.fromSpecResidueField s))) (hK₀ : IsMultSubgroup K₀) :
    ∃ (U : Scheme.{u}) (f : U ⟶ S) (c : Over.mk (S.fromSpecResidueField s) ⟶ Over.mk f) (K : SubgroupSections G (Over.mk f)),
      Etale f ∧ IsMultSubgroup K ∧ K.res c = K₀ := by
  obtain ⟨Y, y, hs, hsep, hy⟩ := exists_subgroupScheme G
  obtain ⟨x, hx⟩ := (hy _).2 ⟨K₀, hK₀⟩
  have hx' : y.1.res x = K₀ := congrArg Subtype.val hx
  obtain ⟨U, i, c, het, hc⟩ := exists_etale_of_rational_point Y.hom s x.left (Over.w x)
  let i' : Over.mk (i ≫ Y.hom) ⟶ Y := Over.homMk i rfl
  let c' : Over.mk (S.fromSpecResidueField s) ⟶ Over.mk (i ≫ Y.hom) := Over.homMk c (by
    change c ≫ i ≫ Y.hom = S.fromSpecResidueField s
    rw [← Category.assoc, hc]
    exact Over.w x)
  have hci : c' ≫ i' = x := Over.OverMorphism.ext hc
  exact ⟨U, i ≫ Y.hom, c', y.1.res i', het, y.2.res i', by rw [← SubgroupSections.res_comp, hci, hx']⟩

end Representability

end SGA.SGA3.ExposeXI
