/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeXIX.RootSpaceDimension
import SGA.SGA3.ExposeXIX.CartanSubgroups
import SGA.SGA3.ExposeXIX.ReductiveRankFormula
import SGA.SGA3.ExposeXIX.TorusDimension

/-!
# SGA 3, Exposé XIX, 1.10: `dim G - rgred G = Σ_{α ∈ R} dim 𝔤^α`

Let `G` be a reductive group over an algebraically closed field `k` and `K` a maximal torus.

* `exists_finrank_weightSpace_one`: `dim 𝔤^0 = rgred G`. By 1.10.2 and 1.6.2 (ii), `𝔤^0 = Lie(Centr_G(K)) = Lie(K)`, and
  `K ≅ D(ℤ ^ r)` with `r = rgred G` has a Lie algebra of dimension `r`.
* `topologicalKrullDim_eq_reductiveRank_add_sum`: `dim G = rgred G + Σ_{α ∈ R} dim 𝔤^α`.

The dimension of `𝔤^α` is the dimension of the weight space `weightSpace ψ α` that corresponds to it under
`Lie(G) ≃ Der_k(C, k)` (`exists_hopf_weightSpace`), where `G ≅ Spec C` and `ψ : C → k[ℤ ^ r]` is the map of Hopf algebras of the
torus.

SGA's 1.10.4 adds `dim 𝔤^α = 1` for every root (BIBLE 13.18), which gives `dim G - rgred G = Card R`. That is not proved here.
-/

universe u

open CategoryTheory Opposite SquareZero AlgebraicGeometry HopfAdjoint LieAffineScheme MonObj
open SGA.SGA3.ExposeIX (specGrp)
open SGA.SGA3.ExposeXI (SubgroupSections)

namespace SGA.SGA3.ExposeXIX

section Functoriality

variable {R : Type u} [CommRing R] {B C : Type u} [CommRing B] [HopfAlgebra R B] [CommRing C] [HopfAlgebra R C]

/-- An element of the group of points `X(Z)` as a map `Z ⟶ X`. -/
def ofPoint {Z X : Over (Spec (.of R))} [GrpObj X] (x : (yonedaGrpObj X).obj (op Z)) : Z ⟶ X := x

omit [HopfAlgebra R C] in
/-- The point of the functor `A ↦ Hom(B, A)` given by a point of `Spec B` is its map of algebras. -/
lemma ringMap_pointsIso {Z : Over (Spec (.of R))} (y : (yonedaGrpObj (group R B)).obj (op Z)) :
    AffineLie.ringMap ((pointsIso.hom.app (op Z)).hom y) = toAlgHom (ofPoint y) := rfl

lemma ofPoint_yonedaMap (v : specGrp R B ⟶ specGrp R C) {Z : Over (Spec (.of R))}
    (y : (yonedaGrpObj (group R B)).obj (op Z)) :
    ofPoint (((yonedaGrp.map v : yonedaGrpObj (group R B) ⟶ yonedaGrpObj (group R C)).app (op Z)).hom y) =
      ofPoint y ≫ v.hom.hom := rfl

/-- A homomorphism `Spec B ⟶ Spec C` given by a map of Hopf algebras `ψ : C → B` sends a derivation `D` at the unit to
`D ∘ ψ`. -/
lemma lieEquiv_mapHom (v : specGrp R B ⟶ specGrp R C) (ψ : C →ₐc[R] B)
    (hv : ∀ (Z : Over (Spec (.of R))) (t : Z ⟶ group R B),
      toAlgHom (t ≫ v.hom.hom) = (toAlgHom t).comp (ψ : C →ₐ[R] B))
    {T : Over (Spec (.of R))}
    (Y : Lie (structureRing (Spec (.of R))) (yonedaGrpObj (group R B)) T ((structureRing (Spec (.of R))).obj (op T))) :
    (lieEquiv (Lie.mapHom (yonedaGrp.map v : yonedaGrpObj (group R B) ⟶ yonedaGrpObj (group R C)) Y)).1 =
      (lieEquiv Y).1 ∘ₗ (ψ : C →ₐ[R] B).toLinearMap := by
  refine LinearMap.ext fun a ↦ ?_
  change AffineLie.pointDerivationFun (Lie.mapHom pointsIso.hom (Lie.mapHom (yonedaGrp.map v :
      yonedaGrpObj (group R B) ⟶ yonedaGrpObj (group R C)) Y)) a =
    AffineLie.pointDerivationFun (Lie.mapHom pointsIso.hom Y) (ψ a)
  refine AffineLie.pointDerivationFun_eq ?_
  have hc : Coalgebra.counit (R := R) (ψ a) = Coalgebra.counit (R := R) a := congr($(CoalgHomClass.counit_comp ψ) a)
  erw [Lie.val_mapHom, Lie.val_mapHom, ringMap_pointsIso, ofPoint_yonedaMap, hv, AlgHom.comp_apply,
    ← ringMap_pointsIso, ← Lie.val_mapHom, AffineLie.ringMap_val, hc]
  rfl

/-- Composition with a map of Hopf algebras `ψ : C → B`: a derivation at the unit of `B` gives one of `C`. -/
noncomputable def pointDerivationsComap (ψ : C →ₐc[R] B) : pointDerivations R B R →ₗ[R] pointDerivations R C R where
  toFun D := ⟨D.1 ∘ₗ (ψ : C →ₐ[R] B).toLinearMap, fun a b ↦ by
    have hc (x : C) : Coalgebra.counit (R := R) (ψ x) = Coalgebra.counit (R := R) x :=
      congr($(CoalgHomClass.counit_comp ψ) x)
    change D.1 (ψ (a * b)) = _ * D.1 (ψ b) + _ * D.1 (ψ a)
    rw [map_mul, D.2 (ψ a) (ψ b), hc, hc]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma pointDerivationsComap_apply (ψ : C →ₐc[R] B) (D : pointDerivations R B R) (a : C) :
    (pointDerivationsComap ψ D).1 a = D.1 (ψ a) := rfl

end Functoriality

section Torus

variable {k : Type u} [Field k] [IsAlgClosed k] {G : Grp (Over (Spec (.of k)))}

/-- A torus `K` of an affine group over an algebraically closed field is the image of a homomorphism `j : D(ℤ ^ r) ⟶ G` that is
injective on points, where `r` is the rank of `K`. -/
lemma exists_torusHom {K : SubgroupSections G (base k)} (hK : ExposeXII.IsTorusSubgroup K) :
    ∃ (r : ℕ) (j : specGrp k (MonoidAlgebra k (ExposeXII.TorusChar.{u} r)) ⟶ G),
      ExposeXII.HasRankAt K (IsLocalRing.closedPoint k) r ∧
      (∀ (Z : Over (Spec (.of k))) (x : Z ⟶ G.X), x ∈ K.carrier (toBase Z) ↔ ∃ t, t ≫ j.hom.hom = x) ∧
      ∀ (Z : Over (Spec (.of k))) (t t' : Z ⟶ group k (MonoidAlgebra k (ExposeXII.TorusChar.{u} r))),
        t ≫ j.hom.hom = t' ≫ j.hom.hom → t = t' := by
  obtain ⟨r, φ, hmono, rfl⟩ := ExposeXII.exists_torusSections_mono hK
  have hrank : ExposeXII.HasRankAt (ExposeXI.imageSections φ) (IsLocalRing.closedPoint k) r :=
    ExposeXII.hasTypeAt_of_imageSections (K := ExposeXI.imageSections φ) (𝟙 (base k)) hmono
      (SubgroupSections.res_id (ExposeXI.imageSections φ)) (IsLocalRing.closedPoint k)
  let j₀ := ExposeX.homOfSections φ
  let iso := diagonalizableGroupSpecIso (M := ExposeXII.TorusChar.{u} r) k
  let j : specGrp k (MonoidAlgebra k (ExposeXII.TorusChar.{u} r)) ⟶ G := iso.inv ≫ j₀
  have e (Z : Over (Spec (.of k))) (y : Z ⟶ (diagonalizableGroup (Spec (.of k)) (ExposeXII.TorusChar.{u} r))) :
      φ.app (toBase Z) y = y ≫ j₀.hom.hom := by
    have h1 : toBase Z = CartesianMonoidalCategory.toUnit Z := CartesianMonoidalCategory.toUnit_unique _ _
    rw [h1]
    exact (ExposeX.comp_homOfSections φ y).symm
  have hj {Z : Over (Spec (.of k))} (t : Z ⟶ group k (MonoidAlgebra k (ExposeXII.TorusChar.{u} r))) :
      t ≫ j.hom.hom = (t ≫ iso.inv.hom.hom) ≫ j₀.hom.hom := by
    rw [Category.assoc, ← Grp.comp_hom_hom]
  refine ⟨r, j, hrank, fun Z x ↦ ?_, fun Z t t' htt ↦ ?_⟩
  · rw [ExposeXI.mem_imageSections]
    constructor
    · rintro ⟨y, rfl⟩
      refine ⟨y ≫ iso.hom.hom.hom, ?_⟩
      rw [e]
      change (y ≫ iso.hom.hom.hom) ≫ (iso.inv ≫ j₀).hom.hom = y ≫ j₀.hom.hom
      rw [Category.assoc, ← Grp.comp_hom_hom, ← Category.assoc, Iso.hom_inv_id, Category.id_comp]
    · rintro ⟨t, rfl⟩
      exact ⟨t ≫ iso.inv.hom.hom, by rw [e, hj]⟩
  · have h1 : φ.app (toBase Z) (t ≫ iso.inv.hom.hom) = φ.app (toBase Z) (t' ≫ iso.inv.hom.hom) := by
      rw [e, e, ← hj, ← hj, htt]
    have h2 := hmono (toBase Z) h1
    have h3 (s : Z ⟶ group k (MonoidAlgebra k (ExposeXII.TorusChar.{u} r))) :
        s = (s ≫ iso.inv.hom.hom) ≫ iso.hom.hom.hom := by
      rw [Category.assoc, ← Grp.comp_hom_hom, Iso.inv_hom_id]
      exact (Category.comp_id s).symm
    rw [h3 t, h3 t', h2]

variable [IsAffineHom G.X.hom] [Smooth G.X.hom] [ConnectedSpace G.X.left]

/-- The Lie algebra of the split torus `D(ℤ ^ r)` over a field has dimension `r`. -/
lemma finrank_pointDerivations_torusChar (r : ℕ) :
    Module.finrank k (pointDerivations k (MonoidAlgebra k (ExposeXII.TorusChar.{u} r)) k) = r := by
  let H := specGrp k (MonoidAlgebra k (ExposeXII.TorusChar.{u} r))
  let iso := diagonalizableGroupSpecIso (M := ExposeXII.TorusChar.{u} r) k
  have : Smooth H.X.hom := by
    have h2 : iso.hom.hom.hom.left ≫ H.X.hom = (diagonalizableGroup (Spec (.of k)) (ExposeXII.TorusChar.{u} r)).hom :=
      Over.w _
    have : Smooth (diagonalizableGroup (Spec (.of k)) (ExposeXII.TorusChar.{u} r)).hom := ExposeXII.smooth_torusChar _ r
    have hiso : IsIso iso.inv.hom.hom.left :=
      ⟨iso.hom.hom.hom.left, congr(($(iso.inv_hom_id)).hom.hom.left), congr(($(iso.hom_inv_id)).hom.hom.left)⟩
    have h3 : iso.inv.hom.hom.left ≫ (diagonalizableGroup (Spec (.of k)) (ExposeXII.TorusChar.{u} r)).hom = H.X.hom :=
      Over.w _
    rw [← h3]
    infer_instance
  have : ConnectedSpace H.X.left := by
    change ConnectedSpace (PrimeSpectrum (MonoidAlgebra k (ExposeXII.TorusChar.{u} r)))
    infer_instance
  have h := topologicalKrullDim_eq_finrank (G := H) (Iso.refl H)
  change topologicalKrullDim (PrimeSpectrum (MonoidAlgebra k (ExposeXII.TorusChar.{u} r))) = _ at h
  rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim, ringKrullDim_torusChar] at h
  exact_mod_cast h.symm

set_option maxHeartbeats 1000000 in
omit [IsAffineHom G.X.hom] [Smooth G.X.hom] [ConnectedSpace G.X.left] in
/-- XIX 1.10, `dim 𝔤^0 = rgred G`: let `G` be reductive over an algebraically closed field and `K` a maximal torus. Then `K` is
the image of `j : D(ℤ ^ r) ⟶ G` with `r = rgred G`, and the space `𝔤^0` has dimension `r`: under `Lie(G) ≃ Der_k(C, k)` it is
`weightSpace ψ 1`, and this is the image of `Lie(D(ℤ ^ r))` by `D ↦ D ∘ ψ`. The proof uses 1.10.2 and 1.6.2 (ii)
(`𝔤^0 = Lie(Centr_G(K)) = Lie(K)`). -/
theorem exists_finrank_weightSpace_one (hG : IsReductiveGroup G) {K : SubgroupSections G (base k)}
    (hK : Maximal ExposeXII.IsTorusSubgroup K) :
    ∃ (r : ℕ) (j : specGrp k (MonoidAlgebra k (ExposeXII.TorusChar.{u} r)) ⟶ G),
      (∀ (Z : Over (Spec (.of k))) (x : Z ⟶ G.X), x ∈ K.carrier (toBase Z) ↔ ∃ t, t ≫ j.hom.hom = x) ∧
      r = ExposeXII.reductiveRank G (IsLocalRing.closedPoint k) ∧
      ∃ (C : Type u) (_ : CommRing C) (_ : HopfAlgebra k C) (eG : G ≅ specGrp k C)
        (ψ : C →ₐc[k] MonoidAlgebra k (ExposeXII.TorusChar.{u} r)),
        (∀ (α : ExposeXII.TorusChar.{u} r) (X : GroupLie G), X ∈ weightSubgroup j α ↔ lieTransport eG X ∈ weightSpace ψ α) ∧
        Module.finrank k (weightSpace ψ 1) = r := by
  have := hG.isAffineHom
  have := hG.smooth
  have := hG.connectedSpace
  obtain ⟨r, j, hrank, hj, hjmono⟩ := exists_torusHom hK.1
  have hr : r = ExposeXII.reductiveRank G (IsLocalRing.closedPoint k) := hrank.eq (hasRankAt_of_maximal hK)
  obtain ⟨C, _, _, ⟨eG⟩⟩ := ExposeIX.exists_specGrp_iso G
  obtain ⟨ψ, hψ⟩ := exists_bialgHom_toAlgHom (j ≫ eG.hom)
  have h (α : ExposeXII.TorusChar.{u} r) (X : GroupLie G) : X ∈ weightSubgroup j α ↔ lieTransport eG X ∈ weightSpace ψ α :=
    mem_weightSubgroup_iff j eG ψ (fun Z t ↦ hψ Z t) α X
  refine ⟨r, j, hj, hr, C, _, _, eG, ψ, h, ?_⟩
  let H := specGrp k (MonoidAlgebra k (ExposeXII.TorusChar.{u} r))
  let J : yonedaGrpObj H.X ⟶ yonedaGrpObj G.X := yonedaGrp.map j
  -- the Lie algebra of `D(ℤ ^ r)` maps to `𝔤` by `j`, and on derivations this is `D ↦ D ∘ ψ`
  have key (Y : GroupLie H) :
      lieTransport eG (Lie.mapHom J Y) = pointDerivationsComap ψ (lieTransport (Iso.refl H) Y) := by
    refine Subtype.ext (LinearMap.ext fun a ↦ ?_)
    rw [lieTransport_apply, lieTransport_apply, pointDerivationsComap_apply]
    have e1 : Lie.mapHom (yonedaIsoSpec eG).hom (Lie.mapHom J Y) =
        Lie.mapHom (yonedaGrp.map (j ≫ eG.hom) : yonedaGrpObj (group k _) ⟶ yonedaGrpObj (group k C)) Y := by
      refine Lie.ext ?_
      change (Y.val ≫ j.hom.hom) ≫ eG.hom.hom.hom = Y.val ≫ (j ≫ eG.hom).hom.hom
      rw [Grp.comp_hom_hom]
      exact Category.assoc _ _ _
    have e2 : Lie.mapHom (yonedaIsoSpec (Iso.refl H)).hom Y = Y := Lie.ext rfl
    rw [e1, e2]
    change (baseRingEquiv k).symm ((lieEquiv _).1 a) = (baseRingEquiv k).symm ((lieEquiv Y).1 (ψ a))
    rw [lieEquiv_mapHom (j ≫ eG.hom) ψ hψ Y]
    rfl
  have hJapp (U : (Over (Spec (.of k)))ᵒᵖ) (t : U.unop ⟶ H.X) : J.app U t = t ≫ j.hom.hom := rfl
  have hJ : Function.Injective (Lie.mapHom J (O := structureRing (Spec (.of k))) (T := base k)
      (M := (structureRing (Spec (.of k))).obj (op (base k)))) :=
    Lie.mapHom_injective J fun U t t' htt ↦ hjmono U.unop t t' ((hJapp U t).symm.trans (htt.trans (hJapp U t')))
  -- `D ↦ D ∘ ψ` is injective
  have hinj : Function.Injective (pointDerivationsComap ψ) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro D hD
    obtain ⟨Y, rfl⟩ := (lieTransport (Iso.refl H)).surjective D
    have h1 : lieTransport eG (Lie.mapHom J Y) = lieTransport eG 0 := ((key Y).trans hD).trans (map_zero _).symm
    have h2 : Lie.mapHom J Y = Lie.mapHom J 0 := ((lieTransport eG).injective h1).trans (map_zero _).symm
    rw [hJ h2, map_zero]
  -- its image is `𝔤^0`
  have hcen := hG.centralizer_eq hK
  have hrange : LinearMap.range (pointDerivationsComap ψ) = weightSpace ψ 1 := by
    refine le_antisymm ?_ fun D hD ↦ ?_
    · rintro _ ⟨D', rfl⟩
      obtain ⟨Y, rfl⟩ := (lieTransport (Iso.refl H)).surjective D'
      rw [← key, ← h]
      refine (mem_weightSubgroup_one_iff j K hj _).mpr ?_
      rw [hcen]
      exact (hj _ _).mpr ⟨Y.val, rfl⟩
    · obtain ⟨X, rfl⟩ := (lieTransport eG).surjective D
      have hX := (mem_weightSubgroup_one_iff j K hj X).mp ((h 1 X).mpr hD)
      rw [hcen] at hX
      obtain ⟨t, ht⟩ := (hj _ _).mp hX
      have ht0 : gres (yonedaGrpObj H.X) (zero (structureRing (Spec (.of k))) (base k)
          ((structureRing (Spec (.of k))).obj (op (base k)))) t = 1 := by
        refine hjmono _ _ _ ?_
        change (_ ≫ t) ≫ j.hom.hom = (1 : _ ⟶ H.X) ≫ j.hom.hom
        rw [MonObj.one_comp, Category.assoc, ht]
        exact X.res_zero_val
      refine ⟨lieTransport (Iso.refl H) (Lie.mk t ht0), ?_⟩
      rw [← key]
      exact congrArg (lieTransport eG) (Lie.ext ht)
  rw [← hrange, ← (LinearEquiv.ofInjective _ hinj).finrank_eq, finrank_pointDerivations_torusChar]

omit [IsAffineHom G.X.hom] [Smooth G.X.hom] [ConnectedSpace G.X.left] in
/-- XIX 1.10, the count of dimensions for a reductive group: let `G` be reductive over an algebraically closed field `k` and `K`
a maximal torus, the image of `j : D(ℤ ^ r) ⟶ G`. Then `dim G = rgred G + Σ_{α ∈ R} dim 𝔤^α`, that is
`dim G - rgred G = Σ_{α ∈ R} dim 𝔤^α`. The dimension of `𝔤^α` is that of `weightSpace ψ α`, which corresponds to `𝔤^α` under
`Lie(G) ≃ Der_k(C, k)`. SGA's 1.10.4, `dim G - rgred G = Card R`, needs moreover `dim 𝔤^α = 1` (BIBLE 13.18), not proved here. -/
theorem topologicalKrullDim_eq_reductiveRank_add_sum (hG : IsReductiveGroup G) {K : SubgroupSections G (base k)}
    (hK : Maximal ExposeXII.IsTorusSubgroup K) :
    ∃ (r : ℕ) (j : specGrp k (MonoidAlgebra k (ExposeXII.TorusChar.{u} r)) ⟶ G),
      (∀ (Z : Over (Spec (.of k))) (x : Z ⟶ G.X), x ∈ K.carrier (toBase Z) ↔ ∃ t, t ≫ j.hom.hom = x) ∧
      ∃ (C : Type u) (_ : CommRing C) (_ : HopfAlgebra k C) (eG : G ≅ specGrp k C)
        (ψ : C →ₐc[k] MonoidAlgebra k (ExposeXII.TorusChar.{u} r)) (hR : (groupRoots j).Finite),
        (∀ (α : ExposeXII.TorusChar.{u} r) (X : GroupLie G), X ∈ weightSubgroup j α ↔ lieTransport eG X ∈ weightSpace ψ α) ∧
        topologicalKrullDim G.X.left = ((ExposeXII.reductiveRank G (IsLocalRing.closedPoint k) +
          ∑ α ∈ hR.toFinset, Module.finrank k (weightSpace ψ α) : ℕ) : WithBot ℕ∞) := by
  classical
  have := hG.isAffineHom
  have := hG.smooth
  have := hG.connectedSpace
  obtain ⟨r, j, hj, hr, C, _, _, eG, ψ, h, hdim⟩ := exists_finrank_weightSpace_one hG hK
  have : Algebra.FiniteType k C := finiteType_of_grpIso eG
  have : Module.Finite k (pointDerivations k C k) := finite_pointDerivations
  obtain ⟨hint, hfin⟩ := isInternal_weightSpace_and_finite_roots ψ
  have hroots := groupRoots_eq j eG ψ h
  have hR : (groupRoots j).Finite := hroots ▸ hfin
  refine ⟨r, j, hj, C, _, _, eG, ψ, hR, h, ?_⟩
  have h1 : (1 : ExposeXII.TorusChar.{u} r) ∉ hR.toFinset := fun h1 ↦ ((Set.Finite.mem_toFinset hR).mp h1).1 rfl
  have hs : ∀ α ∉ insert 1 hR.toFinset, weightSpace ψ α = ⊥ := fun α hα ↦ by
    rw [Finset.mem_insert, not_or, Set.Finite.mem_toFinset, hroots] at hα
    by_contra hne
    exact hα.2 ⟨hα.1, hne⟩
  rw [topologicalKrullDim_eq_finrank eG, finrank_eq_sum_of_isInternal hint _ hs, Finset.sum_insert h1, hdim, ← hr]

end Torus

end SGA.SGA3.ExposeXIX
