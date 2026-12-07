/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeXI.HomScheme
import SGA.SGA3.ExposeXI.SubgroupQuotient

/-!
# SGA 3, Exposé XI, 4.1: charts over a noetherian affine base

Let `G = Spec C` be a smooth affine group over `Spec R`, with `R` noetherian.

* `diagonalizableMap_comp_specIso`: the groups `D(M)` and `Spec R[M]` are isomorphic, compatibly with the maps `D(q)`.
* `exists_aut_of_imageSections_eq`: over a field, two monomorphisms from `D(M)` with the same image differ by an automorphism of `M`.
* `exists_isGoodChart_of_field`: every subgroup `D(M) ⊆ G` over a field comes from an open chart of the functor of subgroups.
* `exists_representing_of_goodHoms`: how charts of this kind represent the functor of the subgroups of multiplicative type of `G`.
-/

set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory IsLocalRing
open MonObj SGA.SGA3.ExposeVIII SGA.SGA3.ExposeIX SGA.SGA3.ExposeX GroupScheme GroupPoints
open SGA.SGA1.ExposeXI (fpqc)

namespace SGA.SGA3.ExposeXI

section Naturality

variable {R : Type u} [CommRing R] {M N : Type u} [CommGroup M] [CommGroup N]

lemma specMonoidAlgebraPoints_comp_specIso {T : Over (Spec (.of R))} (x : T ⟶ diagonalizableGroup (Spec (.of R)) M) :
    specMonoidAlgebraPoints T (x ≫ (diagonalizableGroupSpecIso (M := M) R).hom.hom.hom) = diagonalizableGroupPoints T x := by
  have h := yonedaGrpFullyFaithful.map_preimage (X := Grp.mk (diagonalizableGroup (Spec (.of R)) M)) (Y := Grp.mk (specMonoidAlgebra R M))
    (yonedaGrpObjDiagonalizableGroupIso ≪≫ (yonedaGrpObjSpecMonoidAlgebraIso R).symm).hom
  have h1 : x ≫ (diagonalizableGroupSpecIso (M := M) R).hom.hom.hom = (specMonoidAlgebraPoints T).symm (diagonalizableGroupPoints T x) :=
    congr(($(h).app (op T)).hom x)
  rw [h1]
  exact MulEquiv.apply_symm_apply _ _

/-- The isomorphisms `D(M) ≅ Spec R[M]` are compatible with the homomorphisms `D(q)`. -/
lemma diagonalizableMap_comp_specIso (q : M →* N) : diagonalizableMap (Spec (.of R)) q ≫ (diagonalizableGroupSpecIso (M := M) R).hom.hom.hom =
    (diagonalizableGroupSpecIso (M := N) R).hom.hom.hom ≫ (diagMap R q).hom.hom := by
  have h1 : (diagMap R q).hom.hom = specMonoidAlgebraMap q R := by
    refine Over.OverMorphism.ext ?_
    change Spec.map (CommRingCat.ofHom (mapChar R q).toRingHom) = Spec.map (CommRingCat.ofHom (MonoidAlgebra.mapDomainRingHom R q))
    rfl
  rw [h1]
  refine yoneda.map_injective (NatTrans.ext (funext fun X ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_))
  let x' : X.unop ⟶ diagonalizableGroup (Spec (.of R)) N := x
  change x' ≫ diagonalizableMap (Spec (.of R)) q ≫ (diagonalizableGroupSpecIso (M := M) R).hom.hom.hom =
    x' ≫ (diagonalizableGroupSpecIso (M := N) R).hom.hom.hom ≫ specMonoidAlgebraMap q R
  refine (specMonoidAlgebraPoints X.unop).injective ?_
  have h2 := specMonoidAlgebraPoints_comp_specIso (R := R) (M := M) (x' ≫ diagonalizableMap (Spec (.of R)) q)
  have h3 := specMonoidAlgebraPoints_comp_map q R (x' ≫ (diagonalizableGroupSpecIso (M := N) R).hom.hom.hom)
  rw [Category.assoc] at h2 h3
  rw [h2, diagonalizableGroupPoints_diagonalizableMap]
  refine Eq.trans ?_ h3.symm
  rw [specMonoidAlgebraPoints_comp_specIso]

lemma isSplitBy_specGrp : IsSplitBy (specGrp R (MonoidAlgebra R M)) M := ⟨(diagonalizableGroupSpecIso R).symm⟩

lemma diagMap_id : diagMap R (MonoidHom.id M) = 𝟙 (specGrp R (MonoidAlgebra R M)) := by
  refine Grp.hom_ext _ _ (Over.OverMorphism.ext ?_)
  change Spec.map (CommRingCat.ofHom (mapChar R (MonoidHom.id M)).toRingHom) = 𝟙 (Spec (.of (MonoidAlgebra R M)))
  have h1 : mapChar (R := R) R (MonoidHom.id M) = AlgHom.id R _ := algHom_ext_single fun m r ↦ by
    rw [mapChar_single]
    rfl
  rw [h1]
  exact Spec.map_id _

/-- The homomorphism `D(q)` determines `q`, over a nonempty scheme. -/
lemma eq_of_constSections_diagMap {T : Over (Spec (.of R))} [Nonempty T.left] {q q' : M →* N}
    (h : constSections (diagMap R q) T = constSections (diagMap R q') T) : q = q' := by
  refine eq_of_constSections_diagonalizable (S := Spec (.of R)) (T := T) (HomSections.ext_app fun Z f x ↦ ?_)
  let eM := diagonalizableGroupSpecIso (M := M) R
  have h1 : eM.hom.hom.hom ≫ eM.inv.hom.hom = 𝟙 _ := congr(($(eM.hom_inv_id)).hom.hom)
  have key (p : M →* N) : diagonalizableMap (Spec (.of R)) p =
      (diagonalizableGroupSpecIso (M := N) R).hom.hom.hom ≫ (diagMap R p).hom.hom ≫ eM.inv.hom.hom := by
    rw [← Category.assoc, ← diagonalizableMap_comp_specIso, Category.assoc, h1, Category.comp_id]
  have h2 := congrArg (fun κ : HomSections (specGrp R (MonoidAlgebra R N)) (specGrp R (MonoidAlgebra R M)) T ↦
    κ.app f (x ≫ (diagonalizableGroupSpecIso (M := N) R).hom.hom.hom) ≫ eM.inv.hom.hom) h
  change x ≫ diagonalizableMap (Spec (.of R)) q = x ≫ diagonalizableMap (Spec (.of R)) q'
  rw [key, key]
  refine Eq.trans ?_ (h2.trans ?_)
  · exact ((Category.assoc _ _ _).trans (Category.assoc _ _ _)).symm
  · exact (Category.assoc _ _ _).trans (Category.assoc _ _ _)

/-- Over a field, two monomorphisms from `D(M)` with the same image differ by an automorphism of `M`. -/
theorem exists_aut_of_imageSections_eq [Group.FG M] {G : Grp (Over (Spec (.of R)))} {k : Type u} [Field k] (q : Spec (.of k) ⟶ Spec (.of R))
    (φ φ' : HomSections (specGrp R (MonoidAlgebra R M)) G (Over.mk q)) (hφ : IsMonoSections φ) (hφ' : IsMonoSections φ')
    (h : imageSections φ = imageSections φ') : ∃ v : M ≃* M, φ = precompSections (diagMap R (v : M →* M)) φ' := by
  let eM := (diagonalizableGroupSpecIso (M := M) R).symm
  have hi1 : eM.hom.hom.hom ≫ eM.inv.hom.hom = 𝟙 _ := congr(($(eM.hom_inv_id)).hom.hom)
  have hi2 : eM.inv.hom.hom ≫ eM.hom.hom.hom = 𝟙 _ := congr(($(eM.inv_hom_id)).hom.hom)
  -- a homomorphism over the field is of the form `D(v)`
  have hdiag (θ : HomSections (specGrp R (MonoidAlgebra R M)) (specGrp R (MonoidAlgebra R M)) (Over.mk q)) :
      ∃ v : M →* M, θ = constSections (diagMap R v) (Over.mk q) := by
    obtain ⟨v, hv⟩ := exists_eq_diagonalizable_of_field q (transSections eM eM θ)
    refine ⟨v, HomSections.ext_app fun Z f x ↦ ?_⟩
    have h1 := congrArg (fun κ : HomSections (Grp.mk (diagonalizableGroup (Spec (.of R)) M)) (Grp.mk (diagonalizableGroup (Spec (.of R)) M)) (Over.mk q) ↦
      κ.app f (x ≫ eM.hom.hom.hom) ≫ eM.inv.hom.hom) hv
    have h2 : (θ.app f ((x ≫ eM.hom.hom.hom) ≫ eM.inv.hom.hom) ≫ eM.hom.hom.hom) ≫ eM.inv.hom.hom =
        ((x ≫ eM.hom.hom.hom) ≫ diagonalizableMap (Spec (.of R)) v) ≫ eM.inv.hom.hom := h1
    rw [Category.assoc x, hi1, Category.comp_id, Category.assoc, hi1, Category.comp_id] at h2
    rw [h2, Category.assoc]
    have h3 := diagonalizableMap_comp_specIso (R := R) v
    refine (congrArg ((x ≫ eM.hom.hom.hom) ≫ ·) h3).trans ?_
    rw [← Category.assoc, Category.assoc x]
    refine (congrArg (fun m ↦ (x ≫ m) ≫ (diagMap R v).hom.hom) hi1).trans ?_
    rw [Category.comp_id]
    rfl
  obtain ⟨θ, hθ⟩ := exists_factor_sections hφ' φ fun Z f y ↦ by
    rw [← h]
    exact ⟨y, rfl⟩
  obtain ⟨θ', hθ'⟩ := exists_factor_sections hφ φ' fun Z f y ↦ by
    rw [h]
    exact ⟨y, rfl⟩
  obtain ⟨v, rfl⟩ := hdiag θ
  obtain ⟨v', rfl⟩ := hdiag θ'
  have hne : Nonempty (Over.mk q).left := ⟨closedPoint k⟩
  have hcomp (a b : M →* M) : compSections (constSections (diagMap R a) (Over.mk q)) (constSections (diagMap R b) (Over.mk q)) =
      constSections (diagMap R (b.comp a)) (Over.mk q) := HomSections.ext_app fun Z f x ↦ by
    rw [← diagMap_comp]
    exact Category.assoc x (diagMap R b).hom.hom (diagMap R a).hom.hom
  have hone : constSections (diagMap R (MonoidHom.id M)) (Over.mk q) = constSections (𝟙 _) (Over.mk q) := by rw [diagMap_id]
  have hmul {ψ ψ' : HomSections (specGrp R (MonoidAlgebra R M)) G (Over.mk q)} {a b : M →* M} (hψ : IsMonoSections ψ)
      (h1 : compSections ψ (constSections (diagMap R a) (Over.mk q)) = ψ') (h2 : compSections ψ' (constSections (diagMap R b) (Over.mk q)) = ψ) :
      b.comp a = MonoidHom.id M := by
    refine eq_of_constSections_diagMap (R := R) (T := Over.mk q) ?_
    rw [← hcomp, hone]
    refine compSections_injective hψ (HomSections.ext_app fun Z f x ↦ ?_)
    have e1 := congrArg (fun χ : HomSections (specGrp R (MonoidAlgebra R M)) G (Over.mk q) ↦ χ.app f (x ≫ (diagMap R b).hom.hom)) h1
    have e2 := congrArg (fun χ : HomSections (specGrp R (MonoidAlgebra R M)) G (Over.mk q) ↦ χ.app f x) h2
    refine e1.trans (e2.trans ?_)
    change ψ.app f x = ψ.app f (x ≫ 𝟙 _)
    rw [Category.comp_id]
  have hv1 : v'.comp v = MonoidHom.id M := hmul hφ' hθ hθ'
  have hv2 : v.comp v' = MonoidHom.id M := hmul hφ hθ' hθ
  exact ⟨MonoidHom.toMulEquiv v v' hv1 hv2, hθ.symm⟩

end Naturality

section Chart

variable {R : Type u} [CommRing R] {C : Type u} [CommRing C] [HopfAlgebra R C] {M N : Type u} [CommGroup M] [CommGroup N]

/-- A homomorphism `v` from `D(M)` over `U` whose image comes from an open chart of the functor of subgroups of multiplicative type, locally of finite
presentation over the base. -/
def IsGoodChart {S : Scheme.{u}} {H G : Grp (Over S)} {U : Over S} (v : HomSections H G U) : Prop :=
  ∃ (Q : Over S) (k : (multSubgroupFunctor G).obj (op Q)) (p : U ⟶ Q), IsOpenChart (F := multSubgroupFunctor G) k ∧
    LocallyOfFinitePresentation Q.hom ∧ k.1.res p = imageSections v

lemma surjective_mapChar {q : M →* N} (hq : Function.Surjective q) : Function.Surjective (mapChar (R := R) R q) := fun x ↦ by
  induction x using MonoidAlgebra.induction_linear with
  | zero => exact ⟨0, map_zero _⟩
  | add x y hx hy =>
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hy
    exact ⟨a + b, map_add _ _ _⟩
  | single n r =>
    obtain ⟨m, rfl⟩ := hq n
    exact ⟨MonoidAlgebra.single m r, mapChar_single q m r⟩

/-- The automorphism of `D(N)` defined by an automorphism of `N`. -/
noncomputable def diagAut (R : Type u) [CommRing R] {N : Type u} [CommGroup N] (g : N ≃* N) :
    specGrp R (MonoidAlgebra R N) ≅ specGrp R (MonoidAlgebra R N) where
  hom := diagMap R (g⁻¹ : N ≃* N).toMonoidHom
  inv := diagMap R g.toMonoidHom
  hom_inv_id := by
    rw [diagMap_comp, ← diagMap_id]
    congr 1
    ext n
    exact g.symm_apply_apply n
  inv_hom_id := by
    rw [diagMap_comp, ← diagMap_id]
    congr 1
    ext n
    exact g.apply_symm_apply n

/-- A homomorphism which is injective on points over a field-valued point is injective on points near this point. -/
lemma exists_opens_isMonoSections {S : Scheme.{u}} {H G : Grp (Over S)} {T : Over S} (hH : IsMultiplicativeType H) [LocallyOfFiniteType H.X.hom]
    [IsSeparated G.X.hom] (φ : HomSections H G T) {k : Type u} [Field k] (q : Spec (.of k) ⟶ S) (c : Over.mk q ⟶ T) (t : T.left)
    (ht : c.left (closedPoint k) = t) (h : IsMonoSections (φ.res c)) : ∃ W : T.left.Opens, t ∈ W ∧ IsMonoSections (φ.res (openIncl W)) := by
  have i1 : LocallyOfFiniteType ((GroupScheme.baseChange T.hom).obj H).X.hom := inferInstanceAs (LocallyOfFiniteType (pullback.snd H.X.hom T.hom))
  have i2 : IsSeparated ((GroupScheme.baseChange T.hom).obj G).X.hom := inferInstanceAs (IsSeparated (pullback.snd G.X.hom T.hom))
  -- injectivity over a scheme over `T`
  have key (P : Over T.left) : MonoOver (homOfSectionsOver φ) P ↔ IsMonoSections (φ.res (mapHom P)) := by
    constructor
    · intro hP Z f x y hxy
      have h1 : φ.app (f ≫ mapHom P) (x * y⁻¹) = 1 := by
        rw [φ.app_mul]
        have h2 : φ.app (f ≫ mapHom P) y⁻¹ = (φ.app (f ≫ mapHom P) y)⁻¹ := map_inv (φ.1 (op Z) (f ≫ mapHom P).op) y
        rw [h2]
        exact mul_inv_eq_one.mpr hxy
      have h2 := hP (Over.homMk f.left rfl : overLeft (f ≫ mapHom P) ⟶ P) (leftPoints H (f ≫ mapHom P) (x * y⁻¹))
        ((leftPoints_app φ _ _).trans ((congrArg (leftPoints G (f ≫ mapHom P)) h1).trans (map_one (leftPoints G (f ≫ mapHom P)))))
      exact mul_inv_eq_one.mp ((leftPoints H (f ≫ mapHom P)).injective (h2.trans (map_one _).symm))
    · intro hP Z z x hx
      have h1 : GroupScheme.pointsMulEquiv T.hom G.X Z 1 = φ.app (mapHom Z) (GroupScheme.pointsMulEquiv T.hom H.X Z x) :=
        (congrArg (GroupScheme.pointsMulEquiv T.hom G.X Z) hx).symm.trans (comp_homOfSectionsOver φ x)
      have hz : (mapHom Z : (Over.map T.hom).obj Z ⟶ T) = (Over.map T.hom).map z ≫ mapHom P := Over.OverMorphism.ext (Over.w z).symm
      have h2 : φ.app (mapHom Z) (GroupScheme.pointsMulEquiv T.hom H.X Z x) = φ.app (mapHom Z) 1 := by
        refine h1.symm.trans ((map_one (GroupScheme.pointsMulEquiv T.hom G.X Z)).trans ?_)
        exact (map_one (φ.1 (op _) (mapHom Z).op)).symm
      rw [hz] at h2
      refine (GroupScheme.pointsMulEquiv T.hom H.X Z).injective ?_
      exact (hP ((Over.map T.hom).map z) h2).trans (map_one (GroupScheme.pointsMulEquiv T.hom H.X Z)).symm
  obtain ⟨b, hb⟩ := exists_comp_fromSpecResidueField c.left ht
  let P : Over T.left := Over.mk c.left
  let c' : P ⟶ fibreOver t := Over.homMk b hb
  obtain ⟨h1, h2, h3⟩ := flat_surjective_of_field t b
  have : Flat c'.left := h1
  have : Surjective c'.left := h2
  have : QuasiCompact c'.left := h3
  let i : (Over.map T.hom).obj P ⟶ Over.mk q := Over.homMk (𝟙 _) ((Category.id_comp _).trans (Over.w c).symm)
  have hi : i ≫ c = mapHom P := Over.OverMorphism.ext (Category.id_comp _)
  have hP : MonoOver (homOfSectionsOver φ) P := (key P).mpr (by
    rw [← hi, res_comp]
    exact h.res i)
  obtain ⟨W, hW, hWm⟩ := exists_opens_monoOver (u := homOfSectionsOver φ) (hH.baseChange T.hom) t (monoOver_of_fpqc c' hP)
  exact ⟨W, hW, (key (Over.mk W.ι)).mp hWm⟩

variable [IsNoetherianRing R] [Algebra.FiniteType R C] [Smooth (specGrp R C).X.hom] [Group.FG M]

omit [Smooth (specGrp R C).X.hom] in
/-- The scheme of homomorphisms from `D(N)` is of finite presentation, if `N` is finite. -/
lemma locallyOfFinitePresentation_homAlg [Finite N] :
    LocallyOfFinitePresentation (specOver R (HomAlg R C N)).hom := by
  have : IsLocallyNoetherian (Spec (.of R)) := inferInstance
  refine LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr ?_
  change LocallyOfFiniteType (Spec.map _)
  rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
  exact (RingHom.finiteType_algebraMap (A := R) (B := HomAlg R C N)).mpr inferInstance

/-- Every subgroup `D(M) ⊆ G` over a field comes from an open chart of the functor of subgroups: the monomorphism `ξ : D(M) ⟶ G` over the field `k` is
the value at a point of a homomorphism `v` over an open subscheme `U` of the scheme of homomorphisms from some `D(M / M ^ n)`, and the image of `v`
comes from an open chart. -/
theorem exists_isGoodChart_of_field {k : Type u} [Field k] [Algebra R k] (ξ : DiagHom M C (specOver R k)) (hξ : IsMonoSections ξ) :
    ∃ (n : ℕ) (U : Over (Spec (.of R))) (i : U ⟶ torsionScheme R C M n) (v : DiagHom M C U) (p : specOver R k ⟶ U), IsOpenImmersion i.left ∧
      IsGoodChart v ∧ v.res p = ξ := by
  obtain ⟨n, hn, hfin, f, π, v, hv, hv', hcen⟩ := exists_localChart ξ
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  let N := PowQuot M (n + 1)
  have hsep : IsSeparated (specGrp R C).X.hom := inferInstanceAs (IsSeparated (Spec.map _))
  have haff : IsAffineHom (specGrp R C).X.hom := inferInstanceAs (IsAffineHom (Spec.map _))
  have hmM := isMultiplicativeType_specGrp R M
  have hmN := isMultiplicativeType_specGrp R N
  have hFN : Group.FG N := inferInstance
  have hfM : LocallyOfFiniteType (specGrp R (MonoidAlgebra R M)).X.hom := locallyOfFiniteType_of_isSplitBy (isSplitBy_specGrp (M := M))
  have hfN : LocallyOfFiniteType (specGrp R (MonoidAlgebra R N)).X.hom := locallyOfFiniteType_of_isSplitBy (isSplitBy_specGrp (M := N))
  let Y : Over (Spec (.of R)) := specOver R (Localization.Away f)
  let Z : Over (Spec (.of R)) := specOver R (HomAlg R C N)
  let i₀ : Y ⟶ Z := specHom (IsScalarTower.toAlgHom R (HomAlg R C N) (Localization.Away f))
  have hi₀ : IsOpenImmersion i₀.left := IsOpenImmersion.of_isLocalization f
  let c : specOver R k ⟶ Y := specHom π
  let t : Y.left := c.left (closedPoint k)
  let w : specGrp R (MonoidAlgebra R N) ⟶ specGrp R (MonoidAlgebra R M) := diagMap R (powProj M (n + 1))
  -- a neighbourhood with the condition on centralizers, over which `v` is a monomorphism
  have ht : CentralizersAgreeAt w v t := centralizersAgreeAt_of_field hmM hmN v (specOver R k).hom c t rfl (by
    intro X a g hg
    have h1 := hcen a g
    rw [← hv] at h1
    exact h1 hg)
  obtain ⟨W₁, ht₁, hW₁⟩ := ht.exists_opens
  obtain ⟨W₂, ht₂, hW₂⟩ := exists_opens_isMonoSections hmM v (specOver R k).hom c t rfl (by
    change IsMonoSections (v.res (specHom π))
    rw [hv]
    exact hξ)
  obtain ⟨_, ⟨(W : Y.left.Opens), hW, rfl⟩, htW, hWle⟩ := Y.left.isBasis_affineOpens.exists_subset_of_mem_open
    (show t ∈ W₁ ⊓ W₂ from ⟨ht₁, ht₂⟩) (W₁ ⊓ W₂).isOpen
  let U : Over (Spec (.of R)) := Over.mk (W.ι ≫ Y.hom)
  have hWa : IsAffine W.toScheme := hW
  have hUc : CompactSpace U.left := inferInstanceAs (CompactSpace W.toScheme)
  let i : U ⟶ Z := openIncl W ≫ i₀
  have hi : IsOpenImmersion i.left := inferInstanceAs (IsOpenImmersion (W.ι ≫ i₀.left))
  have hWW₂ : W ≤ W₂ := fun x hx ↦ (hWle hx).2
  let r : U ⟶ Over.mk (W₂.ι ≫ Y.hom) := Over.homMk (Y.left.homOfLE hWW₂) (by
    change Y.left.homOfLE hWW₂ ≫ W₂.ι ≫ Y.hom = W.ι ≫ Y.hom
    rw [Scheme.homOfLE_ι_assoc])
  have hr : r ≫ openIncl W₂ = openIncl W := Over.OverMorphism.ext (Scheme.homOfLE_ι _ hWW₂)
  have hvU : IsMonoSections (v.res (openIncl W)) := by
    rw [← hr, res_comp]
    exact hW₂.res r
  have hcenU (x : U.left) : CentralizersAgreeAt w (v.res (openIncl W)) x := (hW₁ (W.ι x) (hWle x.2).1).res (openIncl W) rfl
  have hvi : precompSections w (v.res (openIncl W)) = (univHom R C N).res i := by
    rw [res_comp, ← hv']
    rfl
  -- the group of automorphisms of `N`
  have hfinΔ : Finite (N ≃* N) := Finite.of_injective (fun g : N ≃* N ↦ (g : N → N)) DFunLike.coe_injective
  have hmono : Mono w.hom.hom := (Over.forget _).mono_of_mono_map (by
    change Mono (Spec.map (CommRingCat.ofHom (mapChar R (powProj M (n + 1))).toRingHom))
    have hs : Function.Surjective (mapChar (R := R) R (powProj M (n + 1))) := surjective_mapChar (QuotientGroup.mk'_surjective _)
    have : IsClosedImmersion (Spec.map (CommRingCat.ofHom (mapChar (R := R) R (powProj M (n + 1))).toRingHom)) :=
      IsClosedImmersion.spec_of_surjective _ hs
    infer_instance)
  have hchart : IsGoodChart (v.res (openIncl W)) := by
    have hZa : IsAffine Z.left := inferInstanceAs (IsAffine (Spec _))
    have hZf : LocallyOfFinitePresentation Z.hom := locallyOfFinitePresentation_homAlg
    refine exists_subgroup_chart (isSplitBy_specGrp (M := M)) w (fun g : N ≃* N ↦ diagAut R g) ?_ (fun g h ↦ ?_) (fun T x g hg ↦ ?_)
      (fun K _ q φ φ' hφ hφ' he ↦ ?_) hvU hmN (univHom R C N) existsUnique_univHom i hvi hcenU
    · exact diagMap_id
    · change diagMap R ((g * h)⁻¹).toMonoidHom = diagMap R (h⁻¹).toMonoidHom ≫ diagMap R (g⁻¹).toMonoidHom
      rw [diagMap_comp]
      rfl
    · have hne : Nonempty T.left := ⟨x⟩
      have h1 : (g⁻¹ : N ≃* N).toMonoidHom = MonoidHom.id N := eq_of_constSections_diagMap (R := R) (T := T) (by
        rw [diagMap_id]
        exact hg)
      have h2 : g⁻¹ = 1 := MulEquiv.ext fun n ↦ DFunLike.congr_fun h1 n
      exact inv_eq_one.mp h2
    · obtain ⟨u, rfl⟩ := exists_aut_of_imageSections_eq q φ φ' hφ hφ' he
      -- the automorphism of `N` defined by the automorphism of `M`
      let u' : N ≃* N := QuotientGroup.congr _ _ u (by
        ext m
        constructor
        · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
          exact ⟨u x, by simp⟩
        · rintro ⟨x, rfl⟩
          exact ⟨(u.symm x) ^ (n + 1), ⟨u.symm x, rfl⟩, by simp⟩)
      refine ⟨u'⁻¹, ?_⟩
      change precompSections (diagMap R (powProj M (n + 1))) (precompSections (diagMap R (u : M →* M)) φ') =
        precompSections (diagMap R ((u'⁻¹)⁻¹).toMonoidHom) (precompSections (diagMap R (powProj M (n + 1))) φ')
      rw [precompSections_comp, precompSections_comp, diagMap_comp, diagMap_comp, inv_inv]
      rfl
  obtain ⟨c₁, hc₁⟩ := exists_lift_openIncl c W fun x ↦ by
    rw [Subsingleton.elim (α := PrimeSpectrum k) x (closedPoint k)]
    exact htW
  refine ⟨n, U, i, v.res (openIncl W), c₁, hi, hchart, ?_⟩
  rw [← res_comp, hc₁]
  exact hv

end Chart

section Code

/-- Codes for the finitely generated commutative groups: a subgroup of some `ℤ ^ r`. -/
abbrev GroupCode : Type u := ULift.{u} (Σ r : ℕ, Subgroup (Multiplicative (Fin r → ℤ)))

/-- The finitely generated commutative group with a given code. -/
def codeGroup (c : GroupCode.{u}) : Type u := ULift.{u} (Multiplicative (Fin c.down.1 → ℤ) ⧸ c.down.2)

noncomputable instance (c : GroupCode.{u}) : CommGroup (codeGroup c) :=
  inferInstanceAs (CommGroup (ULift.{u} (Multiplicative (Fin c.down.1 → ℤ) ⧸ c.down.2)))

instance (c : GroupCode.{u}) : Group.FG (codeGroup c) := by
  have h1 : Group.FG (Multiplicative (Fin c.down.1 → ℤ)) := inferInstance
  have h2 : Group.FG (Multiplicative (Fin c.down.1 → ℤ) ⧸ c.down.2) := inferInstance
  let e : codeGroup c ≃* (Multiplicative (Fin c.down.1 → ℤ) ⧸ c.down.2) := MulEquiv.ulift
  exact Group.fg_of_surjective (f := e.symm.toMonoidHom) e.symm.surjective

/-- Every finitely generated commutative group has a code. -/
lemma exists_groupCode (M : Type u) [CommGroup M] [Group.FG M] : ∃ c : GroupCode.{u}, Nonempty (codeGroup c ≃* M) := by
  have h1 : Module.Finite ℤ (Additive M) := Module.Finite.iff_addGroup_fg.mpr (GroupFG.iff_add_fg.mp inferInstance)
  obtain ⟨r, f, hf⟩ := Module.Finite.exists_fin' ℤ (Additive M)
  let g : Multiplicative (Fin r → ℤ) →* M := AddMonoidHom.toMultiplicativeLeft f.toAddMonoidHom
  have hg : Function.Surjective g := hf
  let e : codeGroup ⟨r, g.ker⟩ ≃* (Multiplicative (Fin r → ℤ) ⧸ g.ker) := MulEquiv.ulift
  exact ⟨⟨r, g.ker⟩, ⟨e.trans (QuotientGroup.quotientKerEquivOfSurjective g hg)⟩⟩

end Code

section Family

variable {S : Scheme.{u}} {G : Grp (Over S)}

/-- The homomorphisms `H ⟶ G` over `U` whose image comes from an open chart. -/
def GoodHoms (H G : Grp (Over S)) (U : Over S) : Type (u + 1) := {v : HomSections H G U // IsGoodChart v}

instance small_goodHoms {H G : Grp (Over S)} {U : Over S} : Small.{u} (GoodHoms H G U) :=
  have : Small.{u} (HomSections H G U) := small_homSections
  small_of_injective (β := HomSections H G U) (f := Subtype.val) Subtype.val_injective

/-- The index set of the charts which are open subschemes of the schemes `Z c n`. -/
abbrev GoodIndex {J : Type u} (H : J → Grp (Over S)) (G : Grp (Over S)) (Z : J → ℕ → Over S) : Type u :=
  Σ (c : J) (n : ℕ) (W : (Z c n).left.Opens), Shrink.{u} (GoodHoms (H c) G (Over.mk (W.ι ≫ (Z c n).hom)))

/-- Let `G` be an affine group of finite type. Suppose that every subgroup of multiplicative type comes, over a point, from a homomorphism `v` over an
open subscheme of one of the schemes `Z c n`, whose image comes from an open chart. Then the functor of subgroups of multiplicative type is represented
by a scheme, locally of finite presentation. -/
theorem exists_representing_of_goodHoms [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] {J : Type u} (H : J → Grp (Over S)) (Z : J → ℕ → Over S)
    (hcov : ∀ ⦃T : Over S⦄ (K : SubgroupSections G T), IsMultSubgroup K → ∀ t : T.left, ∃ (c : J) (n : ℕ) (U : Over S) (i : U ⟶ Z c n)
      (v : HomSections (H c) G U) (T' : Over S) (f : T' ⟶ T) (b : T' ⟶ U) (t' : T'.left), IsOpenImmersion i.left ∧ IsGoodChart v ∧ f.left t' = t ∧
        K.res f = imageSections (v.res b)) :
    ∃ (Y : Over S) (y : (multSubgroupFunctor G).obj (op Y)), LocallyOfFinitePresentation Y.hom ∧
      ∀ T : Over S, Function.Bijective fun f : T ⟶ Y ↦ (multSubgroupFunctor G).map f.op y := by
  let X (j : GoodIndex H G Z) : Over S := Over.mk (j.2.2.1.ι ≫ (Z j.1 j.2.1).hom)
  let v (j : GoodIndex H G Z) : HomSections (H j.1) G (X j) := ((equivShrink (GoodHoms (H j.1) G (X j))).symm j.2.2.2).1
  have hv (j : GoodIndex H G Z) : IsGoodChart (v j) := ((equivShrink (GoodHoms (H j.1) G (X j))).symm j.2.2.2).2
  choose Q k p hk hQ hp using hv
  obtain ⟨Y, y, hy, hopen, hcovY⟩ := exists_representing_of_charts (F := multSubgroupFunctor G) isSheaf_multSubgroupFunctor Q k hk fun T K t ↦ by
    obtain ⟨c, n, U, i, v₀, T', f, b, t', hi, hv₀, rfl, hK⟩ := hcov K.1 K.2 t
    let W : (Z c n).left.Opens := i.left.opensRange
    let e : Over.mk (W.ι ≫ (Z c n).hom) ≅ U := Over.isoMk i.left.isoOpensRange.symm (by
      change i.left.isoOpensRange.inv ≫ U.hom = W.ι ≫ (Z c n).hom
      rw [← Over.w i, ← Category.assoc, Scheme.Hom.isoOpensRange_inv_comp])
    have hgood : IsGoodChart (v₀.res e.hom) := by
      obtain ⟨Q, k, p, h1, h2, h3⟩ := hv₀
      exact ⟨Q, k, e.hom ≫ p, h1, h2, by rw [SubgroupSections.res_comp, h3, res_imageSections]⟩
    let g : GoodHoms (H c) G (Over.mk (W.ι ≫ (Z c n).hom)) := ⟨v₀.res e.hom, hgood⟩
    let j : GoodIndex H G Z := ⟨c, n, W, equivShrink _ g⟩
    have hj : v j = v₀.res e.hom := congrArg Subtype.val ((equivShrink _).symm_apply_apply g)
    obtain ⟨g', hg'⟩ := (hk j).exists_residue K f ((b ≫ e.inv) ≫ p j) (Subtype.ext (by
      change (k j).1.res ((b ≫ e.inv) ≫ p j) = K.1.res f
      rw [SubgroupSections.res_comp, hp, res_imageSections, hK, hj, ← res_comp, Category.assoc, Iso.inv_hom_id, Category.comp_id])) t'
    exact ⟨j, g', hg'⟩
  refine ⟨Y, y, ?_, hy⟩
  -- `Y` is locally of finite presentation, since the charts are
  choose j g x hx hg using hcovY
  have hgo (z : Y.left) : IsOpenImmersion (g z).left := by
    obtain ⟨g', hg', h'⟩ := hopen (j z)
    have : g z = g' := (hy _).1 ((hg z).trans h'.symm)
    rw [this]
    exact hg'
  refine (IsZariskiLocalAtSource.iff_of_iSup_eq_top (P := @LocallyOfFinitePresentation) (fun z : Y.left ↦ (g z).left.opensRange)
    (top_unique fun z _ ↦ TopologicalSpace.Opens.mem_iSup.mpr ⟨z, x z, hx z⟩)).mpr fun z ↦ ?_
  have h1 : (g z).left.opensRange.ι ≫ Y.hom = (g z).left.isoOpensRange.inv ≫ (Q (j z)).hom := by
    rw [← Over.w (g z), ← Category.assoc, Scheme.Hom.isoOpensRange_inv_comp]
  rw [h1]
  have := hQ (j z)
  infer_instance

end Family

end SGA.SGA3.ExposeXI
