/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeIII.LiftBandRestrict
import SGA.SGA1.ExposeIII.CechObstruction

/-!
# The band of local flat lifts, as a `CechBand` (III.6.1–III.6.3)

SGA 1 III.6.3 chooses local lifts `Xⁱ` of the members `Uᵢ` of a cover of `X₀`; the isomorphisms
between the restrictions of `Xⁱ` and `Xʲ` to opens `V ⊆ Uᵢ ∩ Uⱼ` form a principal homogeneous
sheaf under `𝒢` (III.6.1, III.6.2), compatibly with restriction and composition. This file
assembles the band axioms of `CechObstruction.lean` from `LiftBand.lean` and
`LiftBandRestrict.lean`:

* `liftBandPresheaf hst f`: the presheaf of groups `V ↦ Hom(Ω_{V/S}, (V.ι ≫ f)^*𝒞_{S/S'})` on `X`,
  with restriction `pullHom`;
* `localLift hst D hV`: the restriction of the `i`-th local lift `D i` (a flat lift of `Uᵢ`) to
  an open `V ≤ Uᵢ`;
* `FlatDeformation.Iso` operations: composition `isoComp`, the action `isoAct` of the band by
  `liftAut`, and restriction `isoRestrict` through open immersions (`isoAlong`);
* `liftCechBand hst D : CechBand U (liftBandPresheaf hst f)`: the band of local flat lifts.
-/

universe w u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace
open Stacks.Thickenings

namespace SGA.SGA1.ExposeIII

variable {X S S' : Scheme.{u}} {t : S ⟶ S'} [IsClosedImmersion t] (hst : t.ker ^ 2 = ⊥)

section Presheaf

variable (f : X ⟶ S)

include hst in
lemma liftBandPresheaf_map_id (V : X.Opens)
    (α : Scheme.Hom.relativeDifferentials (V.ι ≫ f) ⟶ pullbackConormalModule (V.ι ≫ f) t) :
    pullHom (X.homOfLE (le_refl V)) (X.homOfLE_ι_assoc (le_refl V) f) α = α :=
  pullHom_eq_self hst _ (X.homOfLE_rfl _) _ α

include hst in
lemma liftBandPresheaf_map_comp {V W W' : X.Opens} (h : W ≤ V) (h' : W' ≤ W)
    (α : Scheme.Hom.relativeDifferentials (V.ι ≫ f) ⟶ pullbackConormalModule (V.ι ≫ f) t) :
    pullHom (X.homOfLE (h'.trans h)) (X.homOfLE_ι_assoc (h'.trans h) f) α =
      pullHom (X.homOfLE h') (X.homOfLE_ι_assoc h' f)
        (pullHom (X.homOfLE h) (X.homOfLE_ι_assoc h f) α) := by
  rw [pullHom_comp hst (X.homOfLE h') (X.homOfLE h) _ _
    (by rw [Category.assoc, X.homOfLE_ι_assoc, X.homOfLE_ι_assoc])]
  exact pullHom_congr (X.homOfLE_homOfLE _ _).symm _ _ α

/-- The group `Hom(Ω_{V/S}, (V.ι ≫ f)^*𝒞_{S/S'})` of the band over an open `V`. -/
noncomputable def liftBandObj (V : X.Opens) : AddCommGrpCat.{u} :=
  AddCommGrpCat.of (Scheme.Hom.relativeDifferentials (V.ι ≫ f) ⟶
    pullbackConormalModule (V.ι ≫ f) t)

/-- Restriction in the band: `pullHom` along the open immersion `W ⟶ V`. -/
noncomputable def liftBandMap {V W : X.Opens} (h : W ≤ V) :
    liftBandObj (t := t) f V ⟶ liftBandObj (t := t) f W :=
  AddCommGrpCat.ofHom (AddMonoidHom.mk' (pullHom (X.homOfLE h) (X.homOfLE_ι_assoc h f))
    (pullHom_add _ _))

lemma liftBandMap_apply {V W : X.Opens} (h : W ≤ V) (α : liftBandObj (t := t) f V) :
    liftBandMap f h α = pullHom (X.homOfLE h) (X.homOfLE_ι_assoc h f) α :=
  rfl

include hst in
lemma liftBandMap_id (V : X.Opens) : liftBandMap (t := t) f (le_refl V) = 𝟙 _ :=
  AddCommGrpCat.ext fun α ↦ (liftBandMap_apply f _ α).trans (liftBandPresheaf_map_id hst f V α)

include hst in
lemma liftBandMap_comp {V W W' : X.Opens} (h : W ≤ V) (h' : W' ≤ W) :
    liftBandMap (t := t) f (h'.trans h) = liftBandMap f h ≫ liftBandMap f h' :=
  AddCommGrpCat.ext fun α ↦ (liftBandMap_apply f _ α).trans
    (liftBandPresheaf_map_comp hst f h h' α)

include hst in
/-- The band of III.6.1 as a presheaf of groups on `X`: over an open `V`, the group
`Hom(Ω_{V/S}, (V.ι ≫ f)^*𝒞_{S/S'})` of `LiftBand.lean`, with restriction along `W ≤ V` given by
`pullHom` (pullback along the open immersion `W ⟶ V`). -/
noncomputable def liftBandPresheaf : TopCat.Presheaf AddCommGrpCat.{u} X where
  obj V := liftBandObj (t := t) f V.unop
  map i := liftBandMap f i.unop.le
  map_id V := liftBandMap_id hst f V.unop
  map_comp i i' := liftBandMap_comp hst f i.unop.le i'.unop.le

lemma liftBandPresheaf_map_apply {V W : X.Opens} (h : W ≤ V)
    (α : (liftBandPresheaf hst f).obj (op V)) :
    (liftBandPresheaf hst f).map (homOfLE h).op α =
      pullHom (X.homOfLE h) (X.homOfLE_ι_assoc h f) α :=
  liftBandMap_apply f h α

end Presheaf

section IsoOps

variable {Z : Scheme.{u}} {g : Z ⟶ S}

omit [IsClosedImmersion t] in
lemma flatDeformationIso_ext {A B : FlatDeformation t g} {φ ψ : FlatDeformation.Iso A B}
    (h : φ.e.hom = ψ.e.hom) : φ = ψ := by
  obtain ⟨e, _, _⟩ := φ
  obtain ⟨e', _, _⟩ := ψ
  obtain rfl : e = e' := CategoryTheory.Iso.ext h
  rfl

/-- Composition of isomorphisms of flat lifts. -/
@[simps]
def isoComp {A B C : FlatDeformation t g} (φ : FlatDeformation.Iso A B)
    (ψ : FlatDeformation.Iso B C) : FlatDeformation.Iso A C where
  e := φ.e ≪≫ ψ.e
  comm_i := by rw [CategoryTheory.Iso.trans_hom, ← Category.assoc, φ.comm_i, ψ.comm_i]
  comm_f' := by rw [CategoryTheory.Iso.trans_hom, Category.assoc, ψ.comm_f', φ.comm_f']

/-- The action of `α : Ω_{Z/S} ⟶ g^*𝒞_{S/S'}` on isomorphisms of flat lifts, by the automorphism
`liftAut α` of the source (III.6.2). -/
noncomputable def isoAct {A B : FlatDeformation t g}
    (α : Scheme.Hom.relativeDifferentials g ⟶ pullbackConormalModule g t)
    (φ : FlatDeformation.Iso A B) : FlatDeformation.Iso A B where
  e := (haveI := isIso_liftAut hst A α; asIso (liftAut hst A α)) ≪≫ φ.e
  comm_i := by
    rw [CategoryTheory.Iso.trans_hom, asIso_hom, ← Category.assoc, comm_liftAut, φ.comm_i]
  comm_f' := by
    rw [CategoryTheory.Iso.trans_hom, asIso_hom, Category.assoc, φ.comm_f', liftAut_comp_f']

lemma isoAct_e_hom {A B : FlatDeformation t g}
    (α : Scheme.Hom.relativeDifferentials g ⟶ pullbackConormalModule g t)
    (φ : FlatDeformation.Iso A B) : (isoAct hst α φ).e.hom = liftAut hst A α ≫ φ.e.hom :=
  rfl

include hst in
/-- Two maps from flat lifts of the same `Z` that agree on `Z` have the same range. -/
lemma range_subset_of_i_comp {A B : FlatDeformation t g} {P : Scheme.{u}} (u : A.X' ⟶ P)
    (v : B.X' ⟶ P) (h : A.i ≫ u = B.i ≫ v) : Set.range u ⊆ Set.range v := by
  have := A.surjective hst
  rintro _ ⟨x, rfl⟩
  obtain ⟨z, rfl⟩ := A.i.surjective x
  exact ⟨B.i z, by rw [← Scheme.Hom.comp_apply, ← h, Scheme.Hom.comp_apply]⟩

/-- A map of flat lifts `A ⟶ B` obtained by lifting `u : A.X' ⟶ P` through an open immersion
`v : B.X' ⟶ P` agreeing with `u` on `Z`. -/
noncomputable def homAlong {A B : FlatDeformation t g} {P : Scheme.{u}} (u : A.X' ⟶ P)
    (v : B.X' ⟶ P) [IsOpenImmersion v] (h : A.i ≫ u = B.i ≫ v) : A.X' ⟶ B.X' :=
  IsOpenImmersion.lift v u (range_subset_of_i_comp hst u v h)

lemma homAlong_fac {A B : FlatDeformation t g} {P : Scheme.{u}} (u : A.X' ⟶ P)
    (v : B.X' ⟶ P) [IsOpenImmersion v] (h : A.i ≫ u = B.i ≫ v) :
    homAlong hst u v h ≫ v = u :=
  IsOpenImmersion.lift_fac _ _ _

/-- The isomorphism of flat lifts `A ≅ B` obtained from open immersions `u : A.X' ⟶ P`,
`v : B.X' ⟶ P` over `S'` agreeing on `Z`. -/
noncomputable def isoAlong {A B : FlatDeformation t g} {P : Scheme.{u}} (u : A.X' ⟶ P)
    (v : B.X' ⟶ P) [IsOpenImmersion u] [IsOpenImmersion v] (q : P ⟶ S')
    (hu : u ≫ q = A.f') (hv : v ≫ q = B.f') (h : A.i ≫ u = B.i ≫ v) :
    FlatDeformation.Iso A B where
  e :=
    { hom := homAlong hst u v h
      inv := homAlong hst v u h.symm
      hom_inv_id := by
        rw [← cancel_mono u, Category.assoc, homAlong_fac, homAlong_fac, Category.id_comp]
      inv_hom_id := by
        rw [← cancel_mono v, Category.assoc, homAlong_fac, homAlong_fac, Category.id_comp] }
  comm_i := by
    change A.i ≫ homAlong hst u v h = B.i
    rw [← cancel_mono v, Category.assoc, homAlong_fac, h]
  comm_f' := by
    change homAlong hst u v h ≫ B.f' = A.f'
    rw [← hv, ← Category.assoc, homAlong_fac, hu]

lemma isoAlong_e_hom_comp {A B : FlatDeformation t g} {P : Scheme.{u}} (u : A.X' ⟶ P)
    (v : B.X' ⟶ P) [IsOpenImmersion u] [IsOpenImmersion v] (q : P ⟶ S')
    (hu : u ≫ q = A.f') (hv : v ≫ q = B.f') (h : A.i ≫ u = B.i ≫ v) :
    (isoAlong hst u v q hu hv h).e.hom ≫ v = u :=
  homAlong_fac hst u v h

end IsoOps

section LocalLift

variable {f : X ⟶ S} {ι : Type w} {U : ι → X.Opens} (D : ∀ i, FlatDeformation t ((U i).ι ≫ f))

/-- The open subscheme of the `i`-th local lift lying over an open `V ≤ Uᵢ`. -/
noncomputable abbrev localOpen {i : ι} {V : X.Opens} (hV : V ≤ U i) : (D i).X'.Opens :=
  deformationOpen hst (D i) (X.homOfLE hV)

/-- The restriction of the `i`-th local lift (a flat lift of `Uᵢ`) to an open `V ≤ Uᵢ`
(`deformationRestrict`, with its scheme and structure morphism spelled out so that they unfold
reducibly). -/
noncomputable abbrev localLift {i : ι} {V : X.Opens} (hV : V ≤ U i) :
    FlatDeformation t (V.ι ≫ f) where
  X' := (localOpen hst D hV).toScheme
  f' := (localOpen hst D hV).ι ≫ (D i).f'
  i := (deformationRestrict hst (D i) (X.homOfLE hV) (V.ι ≫ f) (X.homOfLE_ι_assoc hV f)).i
  isPullback :=
    (deformationRestrict hst (D i) (X.homOfLE hV) (V.ι ≫ f) (X.homOfLE_ι_assoc hV f)).isPullback

lemma localLift_X' {i : ι} {V : X.Opens} (hV : V ≤ U i) :
    (localLift hst D hV).X' = (localOpen hst D hV).toScheme :=
  rfl

lemma localLift_f' {i : ι} {V : X.Opens} (hV : V ≤ U i) :
    (localLift hst D hV).f' = (localOpen hst D hV).ι ≫ (D i).f' :=
  rfl

lemma localLift_i_ι {i : ι} {V : X.Opens} (hV : V ≤ U i) :
    (localLift hst D hV).i ≫ (localOpen hst D hV).ι = X.homOfLE hV ≫ (D i).i :=
  deformationRestrict_i_ι hst (D i) (X.homOfLE hV) (V.ι ≫ f) (X.homOfLE_ι_assoc hV f)

lemma localLift_i_ι_assoc {i : ι} {V : X.Opens} (hV : V ≤ U i) {Y : Scheme.{u}}
    (g : (D i).X' ⟶ Y) :
    (localLift hst D hV).i ≫ (localOpen hst D hV).ι ≫ g = X.homOfLE hV ≫ (D i).i ≫ g := by
  rw [← Category.assoc, localLift_i_ι, Category.assoc]

lemma localOpen_mono {i : ι} {V W : X.Opens} (hV : V ≤ U i) (h : W ≤ V) :
    localOpen hst D (h.trans hV) ≤ localOpen hst D hV := by
  have := (D i).isIso_base hst
  refine FlatDeformation.toAmbient_mono (D i).i ?_
  rw [Scheme.opensRange_homOfLE, Scheme.opensRange_homOfLE]
  exact Scheme.Hom.preimage_mono _ h

/-- The inclusion of the restriction of the `i`-th local lift to `W` into its restriction to
`V ⊇ W`. -/
noncomputable abbrev localIncl {i : ι} {V W : X.Opens} (hV : V ≤ U i) (h : W ≤ V) :
    (localLift hst D (h.trans hV)).X' ⟶ (localLift hst D hV).X' :=
  (D i).X'.homOfLE (localOpen_mono hst D hV h)

lemma localLift_i_localIncl {i : ι} {V W : X.Opens} (hV : V ≤ U i) (h : W ≤ V) :
    (localLift hst D (h.trans hV)).i ≫ localIncl hst D hV h =
      X.homOfLE h ≫ (localLift hst D hV).i := by
  refine (cancel_mono (localOpen hst D hV).ι).mp ?_
  rw [Category.assoc, Category.assoc, Scheme.homOfLE_ι, localLift_i_ι, localLift_i_ι,
    X.homOfLE_homOfLE_assoc]

lemma localIncl_f' {i : ι} {V W : X.Opens} (hV : V ≤ U i) (h : W ≤ V) :
    localIncl hst D hV h ≫ (localLift hst D hV).f' = (localLift hst D (h.trans hV)).f' := by
  exact Scheme.homOfLE_ι_assoc _ _ _

lemma localIncl_trans {i : ι} {V W W' : X.Opens} (hV : V ≤ U i) (h : W ≤ V) (h' : W' ≤ W) :
    localIncl hst D (h.trans hV) h' ≫ localIncl hst D hV h = localIncl hst D hV (h'.trans h) :=
  Scheme.homOfLE_homOfLE _ _ _

/-- Restriction of an isomorphism of restricted local lifts to a smaller open. -/
noncomputable def isoRestrict {i j : ι} {V W : X.Opens} {hi : V ≤ U i} {hj : V ≤ U j}
    (h : W ≤ V) (φ : FlatDeformation.Iso (localLift hst D hi) (localLift hst D hj)) :
    FlatDeformation.Iso (localLift hst D (h.trans hi)) (localLift hst D (h.trans hj)) :=
  isoAlong hst (localIncl hst D hi h ≫ φ.e.hom) (localIncl hst D hj h) (localLift hst D hj).f'
    (by rw [Category.assoc, φ.comm_f', localIncl_f']) (localIncl_f' hst D hj h)
    (by rw [← Category.assoc, localLift_i_localIncl, Category.assoc, φ.comm_i,
      localLift_i_localIncl])

lemma isoRestrict_e_hom_comp {i j : ι} {V W : X.Opens} {hi : V ≤ U i} {hj : V ≤ U j}
    (h : W ≤ V) (φ : FlatDeformation.Iso (localLift hst D hi) (localLift hst D hj)) :
    (isoRestrict hst D h φ).e.hom ≫ localIncl hst D hj h = localIncl hst D hi h ≫ φ.e.hom :=
  isoAlong_e_hom_comp hst _ _ _ _ _ _

/-- An isomorphism over `W` is the restriction of `φ` iff it is compatible with `φ` through the
inclusions of the restricted lifts. -/
lemma eq_isoRestrict_iff {i j : ι} {V W : X.Opens} {hi : V ≤ U i} {hj : V ≤ U j} (h : W ≤ V)
    (φ : FlatDeformation.Iso (localLift hst D hi) (localLift hst D hj))
    (ψ : FlatDeformation.Iso (localLift hst D (h.trans hi)) (localLift hst D (h.trans hj))) :
    ψ = isoRestrict hst D h φ ↔ ψ.e.hom ≫ localIncl hst D hj h = localIncl hst D hi h ≫ φ.e.hom :=
  ⟨fun e ↦ e ▸ isoRestrict_e_hom_comp hst D h φ, fun e ↦ flatDeformationIso_ext <|
    (cancel_mono (localIncl hst D hj h)).mp (e.trans (isoRestrict_e_hom_comp hst D h φ).symm)⟩

/-- III.6.1–III.6.3: the local flat lifts `D i` of the members `Uᵢ` of a family of opens of `X`
form a `CechBand` for the band `liftBandPresheaf`: the isomorphisms over `V ≤ Uᵢ ∩ Uⱼ` between
the restrictions of `D i` and `D j`, with restriction, composition, and the action of
`Hom(Ω_{V/S}, (V.ι ≫ f)^*𝒞_{S/S'})` by `liftAut` (simply transitive by III.6.2,
`existsUnique_liftAut_comp`; compatible with composition by the remark after III.6.1,
`liftAut_comp`, and with restriction by `liftAut_comp_of_isOpenImmersion`). -/
noncomputable def liftCechBand : CechBand.{u} U (liftBandPresheaf hst f) where
  Hom i j V hi hj := FlatDeformation.Iso (localLift hst D hi) (localLift hst D hj)
  res h φ := isoRestrict hst D h φ
  comp φ ψ := isoComp φ ψ
  act g φ := isoAct hst g φ
  res_res {i j V W W' hi hj} h h' φ := by
    refine (eq_isoRestrict_iff hst D (h'.trans h) φ _).mpr ?_
    calc _ = (isoRestrict hst D h' (isoRestrict hst D h φ)).e.hom ≫
          localIncl hst D (h.trans hj) h' ≫ localIncl hst D hj h := by
            rw [localIncl_trans]
      _ = localIncl hst D (h.trans hi) h' ≫ (isoRestrict hst D h φ).e.hom ≫
          localIncl hst D hj h := by
            rw [← Category.assoc, isoRestrict_e_hom_comp, Category.assoc]
      _ = localIncl hst D (h.trans hi) h' ≫ localIncl hst D hi h ≫ φ.e.hom := by
            rw [isoRestrict_e_hom_comp]
      _ = _ := by rw [← Category.assoc, localIncl_trans]
  res_comp {i j k V W hi hj hk} h φ ψ := by
    refine ((eq_isoRestrict_iff hst D h (isoComp φ ψ) _).mpr ?_).symm
    change ((isoRestrict hst D h φ).e.hom ≫ (isoRestrict hst D h ψ).e.hom) ≫ _ =
      _ ≫ φ.e.hom ≫ ψ.e.hom
    rw [Category.assoc, isoRestrict_e_hom_comp, ← Category.assoc, isoRestrict_e_hom_comp,
      Category.assoc]
  res_act {i j V W hi hj} h g φ := by
    refine ((eq_isoRestrict_iff hst D h (isoAct hst g φ) _).mpr ?_).symm
    change (liftAut hst (localLift hst D (h.trans hi))
        (pullHom (X.homOfLE h) (X.homOfLE_ι_assoc h f) g) ≫ (isoRestrict hst D h φ).e.hom) ≫
          localIncl hst D hj h = localIncl hst D hi h ≫ liftAut hst (localLift hst D hi) g ≫ φ.e.hom
    rw [Category.assoc, isoRestrict_e_hom_comp, ← Category.assoc,
      liftAut_comp_of_isOpenImmersion hst (localLift hst D (h.trans hi))
      (localLift hst D hi) (X.homOfLE h) (X.homOfLE_ι_assoc h f) (localIncl hst D hi h)
      (localLift_i_localIncl hst D hi h) (localIncl_f' hst D hi h) g, Category.assoc]
  act_zero φ := flatDeformationIso_ext <| by
    change liftAut hst _ 0 ≫ φ.e.hom = φ.e.hom
    exact (congrArg (· ≫ φ.e.hom) (liftAut_zero hst _)).trans (Category.id_comp _)
  act_add g g' φ := flatDeformationIso_ext <| by
    change liftAut hst _ (g + g') ≫ φ.e.hom = liftAut hst _ g ≫ liftAut hst _ g' ≫ φ.e.hom
    exact (congrArg (· ≫ φ.e.hom) (liftAut_add hst _ g g')).trans (Category.assoc _ _ _)
  comp_act g φ ψ := flatDeformationIso_ext <| by
    change (liftAut hst _ g ≫ φ.e.hom) ≫ ψ.e.hom = liftAut hst _ g ≫ φ.e.hom ≫ ψ.e.hom
    rw [Category.assoc]
  act_comp g φ ψ := flatDeformationIso_ext <| by
    change φ.e.hom ≫ liftAut hst _ g ≫ ψ.e.hom = liftAut hst _ g ≫ φ.e.hom ≫ ψ.e.hom
    rw [← Category.assoc, ← liftAut_comp hst _ _ φ.comm_i φ.comm_f' g, Category.assoc]
  comp_assoc φ ψ χ := flatDeformationIso_ext <| by
    change (φ.e.hom ≫ ψ.e.hom) ≫ χ.e.hom = φ.e.hom ≫ ψ.e.hom ≫ χ.e.hom
    rw [Category.assoc]
  existsUnique_act φ ψ := by
    obtain ⟨g, hg, hu⟩ := existsUnique_liftAut_comp hst _ _ φ.e φ.comm_i φ.comm_f' ψ.e.hom
      ψ.comm_i ψ.comm_f'
    exact ⟨g, flatDeformationIso_ext hg, fun g' hg' ↦ hu g' (congrArg (fun χ ↦ χ.e.hom) hg')⟩

end LocalLift

end SGA.SGA1.ExposeIII
