/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeIX.LocalCover
import SGA.SGA3.ExposeX.DisjointUnion

/-!
# SGA 3, Exposé IX, 2.7: images and cokernels

Let `u : G ⟶ H` be a homomorphism of groups of multiplicative type over `S`, with `H` of finite type.

* 2.7: `exists_image_cokernel`: there are groups of multiplicative type `I` and `H'`, of finite type, with `G ⟶ I ⟶ H ⟶ H'`, where
  `G ⟶ I` and `H ⟶ H'` are faithfully flat and affine, and `I` is the kernel of `H ⟶ H'`.
* `isFpqcCoequalizer_of_isKernel`: a faithfully flat and quasi-compact homomorphism is the quotient by its kernel, for the family of
  faithfully flat and quasi-compact morphisms (2.0).
-/

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open MonObj SGA.SGA3.ExposeVIII GroupScheme SGA.SGA3.ExposeX

namespace SGA.SGA3.ExposeIX

variable {S : Scheme.{u}} {G H K : Grp (Over S)}

section General

/-- A faithfully flat and quasi-compact homomorphism is the quotient by its kernel. -/
theorem isFpqcCoequalizer_of_isKernel {i : K ⟶ G} {p : G ⟶ H} (h : IsKernel i p) [Flat p.hom.hom.left] [Surjective p.hom.hom.left]
    [QuasiCompact p.hom.hom.left] : IsFpqcCoequalizer (G.X ◁ i.hom.hom ≫ μ[G.X]) (fst G.X K.X) p.hom.hom :=
  ⟨inferInstance, inferInstance, inferInstance, GrpObj.isPullback_kernel_pair h⟩

/-- The factorization of a homomorphism through a kernel. -/
theorem _root_.AlgebraicGeometry.GroupScheme.IsKernel.exists_hom_fac {i : K ⟶ H} {q : H ⟶ G} (h : IsKernel i q) {A : Grp (Over S)}
    (z : A ⟶ H) (hz : z.hom.hom ≫ q.hom.hom = 1) : ∃ w : A ⟶ K, w ≫ i = z := by
  have := h.mono_hom
  obtain ⟨w, hw⟩ := h.exists_fac z.hom.hom hz
  have hmon : IsMonHom w := by
    constructor
    · rw [← cancel_mono i.hom.hom, Category.assoc, hw, IsMonHom.one_hom, IsMonHom.one_hom]
    · rw [← cancel_mono i.hom.hom, Category.assoc, Category.assoc, hw, IsMonHom.mul_hom, IsMonHom.mul_hom, ← Category.assoc,
        MonoidalCategory.tensorHom_comp_tensorHom, hw]
  exact ⟨Grp.ofHom (A := A.X) (B := K.X) w, Grp.hom_ext _ _ hw⟩

/-- Two morphisms are equal if they are equal on the schemes which map to a covering. -/
lemma hom_ext_of_cover {P : Over S} (hP : HasLocalSections P) {T Y : Over S} {f g : T ⟶ Y}
    (h : ∀ ⦃Z : Over S⦄ (k : Z ⟶ T) (_ : Z ⟶ P), k ≫ f = k ≫ g) : f = g :=
  (SGA.SGA3.ExposeX.isSheaf_yoneda Y _ (GrothendieckTopology.pullback_stable _ (toUnit T) hP.generate_mem)).isSeparatedFor.ext
    fun Z k hk ↦ by
      obtain ⟨W, a, _, ⟨rfl⟩, -⟩ := hk
      exact h k a

/-- Two morphisms are equal if they are equal after base change to a covering. -/
lemma hom_ext_of_hasLocalSections {P : Over S} (hP : HasLocalSections P) {T Y : Over S} {f g : T ⟶ Y}
    (h : (Over.pullback P.hom).map f = (Over.pullback P.hom).map g) : f = g :=
  hom_ext_of_cover hP fun Z k a ↦ (bijective_lpt a).1 (by rw [← lpt_map, ← lpt_map, h])

/-- Two morphisms over a disjoint union are equal if they are equal over the parts. -/
lemma over_hom_ext_sigma {J : Type u} (W : J → Scheme.{u}) {X Y : Over (∐ W)} {f g : X ⟶ Y}
    (h : ∀ i, (Over.pullback (Sigma.ι W i)).map f = (Over.pullback (Sigma.ι W i)).map g) : f = g :=
  hom_ext_of_fpqc_local fun x ↦ by
    obtain ⟨i, y, rfl⟩ : ∃ (i : J) (y : W i), Sigma.ι W i y = x := (sigmaOpenCover W).exists_eq x
    refine ⟨(Sigma.ι W i).opensRange, W i, (Sigma.ι W i).isoOpensRange.hom, ⟨y, rfl⟩, inferInstance, inferInstance, inferInstance, ?_⟩
    rw [Scheme.Hom.isoOpensRange_hom_ι]
    exact h i

/-- The points of the base changes and the base change of a homomorphism. -/
lemma leftPoints_comp_map {T Z : Over S} (u : H ⟶ G) (f : Z ⟶ T) (x : Z ⟶ H.X) :
    leftPoints H f x ≫ ((GroupScheme.baseChange T.hom).map u).hom.hom = leftPoints G f (x ≫ u.hom.hom) := by
  refine (GroupScheme.pointsMulEquiv T.hom G.X (overLeft f)).injective ?_
  refine (GroupScheme.pointsMulEquiv_comp_map T.hom u _).trans ?_
  refine (congrArg (· ≫ u.hom.hom) (MulEquiv.apply_symm_apply (GroupScheme.pointsMulEquiv T.hom H.X (overLeft f)) _)).trans ?_
  refine Eq.trans ?_ (MulEquiv.apply_symm_apply (GroupScheme.pointsMulEquiv T.hom G.X (overLeft f)) _).symm
  exact Category.assoc _ _ _

/-- The base change of the trivial morphism. -/
lemma pullback_map_one {T : Scheme.{u}} (f : T ⟶ S) (X : Over S) (A : Grp (Over S)) :
    (Over.pullback f).map (1 : X ⟶ A.X) = (1 : (Over.pullback f).obj X ⟶ ((GroupScheme.baseChange f).obj A).X) :=
  Functor.map_one (F := Over.pullback f) (X := X) (M := A.X)

end General

section FG

/-- Subgroups of finitely generated commutative groups are finitely generated. -/
lemma fg_subgroup {N : Type*} [CommGroup N] [hN : Group.FG N] (A : Subgroup N) : Group.FG A := by
  have h1 : Module.Finite ℤ (Additive N) := Module.Finite.iff_addGroup_fg.mpr (GroupFG.iff_add_fg.mp hN)
  let f : Additive A →ₗ[ℤ] Additive N := (MonoidHom.toAdditive A.subtype).toIntLinearMap
  have h2 : Module.Finite ℤ (Additive A) := Module.Finite.of_injective f fun x y h ↦ Subtype.ext h
  exact GroupFG.iff_add_fg.mpr (Module.Finite.iff_addGroup_fg.mp h2)

end FG

section Piece

variable {M N : Type u} [CommGroup M] [CommGroup N] {v : N →* M} {u : G ⟶ H}
  (α : G ≅ Grp.mk (diagonalizableGroup S M)) (β : H ≅ Grp.mk (diagonalizableGroup S N))
  (hu : u = α.hom ≫ Grp.ofHom (diagonalizableMap S v) ≫ β.inv)

variable (v) in
/-- The cokernel of a homomorphism isomorphic to `D(v)`. -/
noncomputable def pieceQ : H ⟶ Grp.mk (diagonalizableGroup S v.ker) := β.hom ≫ Grp.ofHom (diagonalizableMap S v.ker.subtype)

lemma pieceQ_prop (p : MorphismProperty Scheme.{u}) [p.RespectsIso] (h : p (diagonalizableMap S v.ker.subtype).left) :
    p (pieceQ v β).hom.hom.left := by
  let d : Grp.mk (diagonalizableGroup S N) ⟶ Grp.mk (diagonalizableGroup S v.ker) := Grp.ofHom (diagonalizableMap S v.ker.subtype)
  have e : pieceQ v β = β.hom ≫ d ≫ (Iso.refl _).inv := congrArg (β.hom ≫ ·) (Category.comp_id d).symm
  exact (hom_left_iff_of_iso p β (Iso.refl _) e).mpr h

lemma diagonalizableMap_comp {M₁ M₂ M₃ : Type u} [CommGroup M₁] [CommGroup M₂] [CommGroup M₃] (a : M₂ →* M₁) (b : M₃ →* M₂) :
    Grp.ofHom (diagonalizableMap S a) ≫ Grp.ofHom (diagonalizableMap S b) = Grp.ofHom (diagonalizableMap S (a.comp b)) := by
  refine Grp.hom_ext _ _ ?_
  change diagonalizableMap S a ≫ diagonalizableMap S b = diagonalizableMap S (a.comp b)
  refine (Category.id_comp _).symm.trans (Eq.trans ?_ (Category.id_comp _))
  refine (diagonalizableGroupPoints _).injective ?_
  rw [← Category.assoc, diagonalizableGroupPoints_diagonalizableMap, diagonalizableGroupPoints_diagonalizableMap,
    diagonalizableGroupPoints_diagonalizableMap, MonoidHom.comp_assoc]

lemma diagonalizableMap_one : diagonalizableMap S (1 : N →* M) = 1 := by
  refine (Category.id_comp _).symm.trans ((diagonalizableGroupPoints _).injective ?_)
  rw [diagonalizableGroupPoints_diagonalizableMap, map_one, MonoidHom.comp_one]

include hu in
lemma comp_pieceQ : u.hom.hom ≫ (pieceQ v β).hom.hom = 1 := by
  have h1 : u ≫ pieceQ v β = α.hom ≫ Grp.ofHom (diagonalizableMap S (1 : v.ker →* M)) := by
    rw [hu, pieceQ, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc, diagonalizableMap_comp]
    congr 3
    exact MonoidHom.ext fun x ↦ x.2
  have h2 : u.hom.hom ≫ (pieceQ v β).hom.hom = α.hom.hom.hom ≫ diagonalizableMap S (1 : v.ker →* M) := congr(($h1).hom.hom)
  rw [h2, diagonalizableMap_one]
  exact MonObj.comp_one _

include hu in
/-- The homomorphism to the kernel of the cokernel is isomorphic to `D` of an injective homomorphism. -/
lemma pieceW_prop (p : MorphismProperty Scheme.{u}) [p.RespectsIso]
    (hp : ∀ {M₁ M₂ : Type u} [CommGroup M₁] [CommGroup M₂] (a : M₂ →* M₁), Function.Injective a → p (diagonalizableMap S a).left)
    {i : K ⟶ H} (h : IsKernel i (pieceQ v β)) (w : G ⟶ K) (hw : w ≫ i = u) : p w.hom.hom.left := by
  have hle : v.ker.subtype.range ≤ v.ker := by
    rintro _ ⟨x, rfl⟩
    exact x.2
  let vb : N ⧸ v.ker.subtype.range →* M := QuotientGroup.lift _ v hle
  have hvb : Function.Injective vb := by
    refine (injective_iff_map_eq_one _).mpr fun x hx ↦ ?_
    obtain ⟨n, rfl⟩ := QuotientGroup.mk_surjective x
    exact (QuotientGroup.eq_one_iff n).mpr ⟨⟨n, hx⟩, rfl⟩
  have hk := isKernel_diagonalizableMap (S := S) v.ker.subtype
  have h1 : IsKernel (i ≫ β.hom) (Grp.ofHom (diagonalizableMap S v.ker.subtype)) :=
    h.of_iso β (Iso.refl _) (congrArg (β.hom ≫ ·) (Category.comp_id (Grp.ofHom (A := diagonalizableGroup S N)
      (B := diagonalizableGroup S v.ker) (diagonalizableMap S v.ker.subtype))).symm)
  obtain ⟨j, hj⟩ := h1.exists_iso hk
  have := hk.mono
  refine (hom_left_iff_of_iso p α j (u' := Grp.ofHom (diagonalizableMap S vb)) ?_).mpr (hp vb hvb)
  rw [← Category.assoc, Iso.eq_comp_inv, ← cancel_mono (Grp.ofHom (diagonalizableMap S (QuotientGroup.mk' v.ker.subtype.range))),
    Category.assoc, hj, ← Category.assoc, hw, hu, Category.assoc, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id,
    diagonalizableMap_comp]
  rfl

end Piece

section Cokernel

/-- A group scheme over a disjoint union is of multiplicative type if it is so over the parts. -/
lemma isMultiplicativeType_sigma {J : Type u} (W : J → Scheme.{u}) (A : Grp (Over (∐ W)))
    (h : ∀ i, IsMultiplicativeType ((GroupScheme.baseChange (Sigma.ι W i)).obj A)) : IsMultiplicativeType A :=
  isMultiplicativeType_of_fpqc_local fun y ↦ by
    obtain ⟨x, z, rfl⟩ : ∃ (x : J) (z : W x), Sigma.ι W x z = y := (sigmaOpenCover W).exists_eq y
    refine ⟨(Sigma.ι W x).opensRange, W x, (Sigma.ι W x).isoOpensRange.hom, ⟨z, rfl⟩, inferInstance, inferInstance,
      inferInstance, ?_⟩
    rw [Scheme.Hom.isoOpensRange_hom_ι]
    exact h x

variable [LocallyOfFiniteType H.X.hom] (hG : IsMultiplicativeType G) (hH : IsMultiplicativeType H) (u : G ⟶ H)

set_option backward.isDefEq.respectTransparency.types false in
include hG hH in
/-- The cokernel, over a covering. -/
theorem exists_cokernel_over_cover : ∃ (Q : Over S) (A : Grp (Over Q.left)) (q' : (GroupScheme.baseChange Q.hom).obj H ⟶ A),
    HasLocalSections Q ∧ IsMultiplicativeType A ∧ LocallyOfFiniteType A.X.hom ∧ Flat q'.hom.hom.left ∧ Surjective q'.hom.hom.left ∧
      IsAffineHom q'.hom.hom.left ∧ ((GroupScheme.baseChange Q.hom).map u).hom.hom ≫ q'.hom.hom = 1 ∧
      ∀ (K : Grp (Over Q.left)) (i : K ⟶ (GroupScheme.baseChange Q.hom).obj H) (w : (GroupScheme.baseChange Q.hom).obj G ⟶ K),
        IsKernel i q' → w ≫ i = (GroupScheme.baseChange Q.hom).map u →
          Flat w.hom.hom.left ∧ Surjective w.hom.hom.left ∧ IsAffineHom w.hom.hom.left := by
  obtain ⟨J, W, k, M, N, hM, hN, v, hQ, hform⟩ := exists_form_cover hG hH u
  let Q : Over S := Over.mk (Sigma.desc k)
  have hform' (i : J) : HasForm ((GroupScheme.baseChange (Sigma.ι W i)).map ((GroupScheme.baseChange Q.hom).map u)) (v i) :=
    (hform i).2.baseChange_of_eq (Sigma.ι_desc _ _)
  choose α β hαβ using hform'
  obtain ⟨A, hA⟩ := exists_grp_sigma W fun i ↦ Grp.mk (diagonalizableGroup (W i) (v i).ker)
  let a (i : J) : (GroupScheme.baseChange (Sigma.ι W i)).obj A ≅ Grp.mk (diagonalizableGroup (W i) (v i).ker) := (hA i).some
  obtain ⟨q', hq'⟩ := exists_hom_sigma W (A := (GroupScheme.baseChange Q.hom).obj H) (B := A) fun i ↦
    pieceQ (v i) (β i) ≫ (a i).inv
  have hprop (p : MorphismProperty Scheme.{u}) [p.RespectsIso] [IsZariskiLocalAtTarget p]
      [p.DescendsAlong (@Surjective ⊓ @Flat ⊓ @QuasiCompact)] (h : ∀ i, p (diagonalizableMap (W i) (v i).ker.subtype).left) :
      p q'.hom.hom.left := by
    refine of_sigma W q'.hom.hom fun i ↦ ?_
    exact (hom_left_iff_of_iso p (Iso.refl _) (a i) (u := (GroupScheme.baseChange (Sigma.ι W i)).map q') (u' := pieceQ (v i) (β i))
      (by rw [hq', Iso.refl_hom, Category.id_comp])).mpr (pieceQ_prop (β i) p (h i))
  refine ⟨Q, A, q', hQ, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact isMultiplicativeType_sigma W A fun i ↦ isMultiplicativeType_of_isDiagonalizable ⟨_, inferInstance, hA i⟩
  · refine (isMultiplicativeType_sigma W A fun i ↦ isMultiplicativeType_of_isDiagonalizable
      ⟨_, inferInstance, hA i⟩).locallyOfFiniteType_iff.mpr fun y L _ hL ↦ ?_
    obtain ⟨i, z, rfl⟩ : ∃ (i : J) (z : W i), Sigma.ι W i z = y := (sigmaOpenCover W).exists_eq y
    have h1 : IsSplitBy ((GroupScheme.baseChange (Sigma.ι W i)).obj A) (v i).ker := hA i
    obtain ⟨e⟩ := (h1.hasType z).unique hL
    have := (hform i).1
    have := fg_subgroup (v i).ker
    exact Group.fg_of_surjective (f := e.toMonoidHom) e.surjective
  · exact hprop @Flat fun i ↦ flat_diagonalizableMap _ (Subgroup.subtype_injective _)
  · exact hprop @Surjective fun i ↦ surjective_diagonalizableMap _ (Subgroup.subtype_injective _)
  · exact hprop @IsAffineHom fun i ↦ inferInstance
  · refine over_hom_ext_sigma W fun i ↦ ?_
    have e1 : (Over.pullback (Sigma.ι W i)).map q'.hom.hom = (pieceQ (v i) (β i)).hom.hom ≫ (a i).inv.hom.hom :=
      congr(($(hq' i)).hom.hom)
    have e2 : (Over.pullback (Sigma.ι W i)).map ((GroupScheme.baseChange Q.hom).map u).hom.hom ≫ (pieceQ (v i) (β i)).hom.hom = 1 :=
      comp_pieceQ (α i) (β i) (hαβ i)
    refine ((Over.pullback (Sigma.ι W i)).map_comp _ _).trans ((congrArg (_ ≫ ·) e1).trans ?_)
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (a i).inv.hom.hom) e2).trans ?_)
    exact (MonObj.one_comp (a i).inv.hom.hom).trans (pullback_map_one (Sigma.ι W i) _ A).symm
  · intro K i w hi hw
    have hi' (j : J) : IsKernel ((GroupScheme.baseChange (Sigma.ι W j)).map i) (pieceQ (v j) (β j)) := by
      have h1 := (hi.baseChange (Sigma.ι W j)).of_iso (Iso.refl _) (a j) (u₁ := pieceQ (v j) (β j)) (by
        rw [Iso.refl_hom, Category.id_comp, hq'])
      rwa [Iso.refl_hom, Category.comp_id] at h1
    have hw' (j : J) : (GroupScheme.baseChange (Sigma.ι W j)).map w ≫ (GroupScheme.baseChange (Sigma.ι W j)).map i =
        (GroupScheme.baseChange (Sigma.ι W j)).map ((GroupScheme.baseChange Q.hom).map u) := by rw [← Functor.map_comp, hw]
    refine ⟨of_sigma W w.hom.hom fun j ↦ ?_, of_sigma W w.hom.hom fun j ↦ ?_, of_sigma W w.hom.hom fun j ↦ ?_⟩
    · exact pieceW_prop (α j) (β j) (hαβ j) @Flat (fun a ha ↦ flat_diagonalizableMap _ ha) (hi' j) _ (hw' j)
    · exact pieceW_prop (α j) (β j) (hαβ j) @Surjective (fun a ha ↦ surjective_diagonalizableMap _ ha) (hi' j) _ (hw' j)
    · exact pieceW_prop (α j) (β j) (hαβ j) @IsAffineHom (fun a ha ↦ inferInstance) (hi' j) _ (hw' j)

set_option backward.isDefEq.respectTransparency.types false in
include hG hH in
/-- IX.2.7: let `u : G ⟶ H` be a homomorphism of groups of multiplicative type, with `H` of finite type. There are groups of
multiplicative type `I` and `C`, of finite type, and homomorphisms `p : G ⟶ I`, `i : I ⟶ H`, `q : H ⟶ C`, such that `u = i ∘ p`, the
homomorphisms `p` and `q` are faithfully flat and affine, and `i` is the kernel of `q` (so it is a closed immersion). By
`isFpqcCoequalizer_of_isKernel`, `I` is the quotient of `G` by the kernel of `u` (which is the kernel of `p`, `isKernel_comp_iff`), and
`C` is the quotient of `H` by `I`, for the family of faithfully flat and quasi-compact morphisms. -/
theorem exists_image_cokernel : ∃ (I C : Grp (Over S)) (p : G ⟶ I) (i : I ⟶ H) (q : H ⟶ C), p ≫ i = u ∧ IsKernel i q ∧
    IsMultiplicativeType I ∧ IsMultiplicativeType C ∧ LocallyOfFiniteType I.X.hom ∧ LocallyOfFiniteType C.X.hom ∧
      Flat p.hom.hom.left ∧ Surjective p.hom.hom.left ∧ IsAffineHom p.hom.hom.left ∧
        Flat q.hom.hom.left ∧ Surjective q.hom.hom.left ∧ IsAffineHom q.hom.hom.left := by
  obtain ⟨Q, A, q', hQ, hA, hAft, hq1, hq2, hq3, huq, hker⟩ := exists_cokernel_over_cover hG hH u
  have i0 : IsAffineHom A.X.hom := hA.isAffineHom
  have i1 : Flat (homX q').left := hq1
  have i2 : Surjective (homX q').left := hq2
  have i4 : IsAffineHom (homX q').left := hq3
  have i3 : QuasiCompact (homX q').left := inferInstance
  -- the condition "in the kernel of `q'`" does not depend on the map to `Q`
  have hq ⦃Z : Over S⦄ (a b : Z ⟶ Q) (x : Z ⟶ H.X) (hx : qHom q' a x = 1) : qHom q' b x = 1 := by
    obtain ⟨K, j, hj⟩ := exists_isKernel q'
    obtain ⟨w, hw⟩ := hj.exists_hom_fac ((GroupScheme.baseChange Q.hom).map u) huq
    obtain ⟨w1, w2, w3⟩ := hker K j w hj hw
    have w1' : Flat (homX w).left := w1
    have w2' : Surjective (homX w).left := w2
    have w4' : IsAffineHom (homX w).left := w3
    have w3' : QuasiCompact (homX w).left := inferInstance
    have := hj.mono_hom
    obtain ⟨y, hy⟩ := hj.exists_fac (leftPoints H a x) hx
    obtain ⟨Z', k, g, k1, k2, k3, hk⟩ := exists_qPt_eq (homX w) a y
    have hk := hk (a' := k ≫ a) rfl
    have hkx : k ≫ x = g ≫ u.hom.hom := by
      refine (leftPoints H (k ≫ a)).injective ?_
      rw [leftPoints_comp, ← leftPoints_comp_map]
      have h1 : overLeftMap a k ≫ leftPoints H a x = (pullO k rfl y) ≫ j.hom.hom := by
        rw [← hy]
        exact (Category.assoc _ _ _).symm
      rw [h1, hk, ← hw]
      refine (congrArg (· ≫ j.hom.hom) (qHom_eq_qPt w (k ≫ a) g).symm).trans ?_
      exact Category.assoc (leftPoints G (k ≫ a) g) w.hom.hom j.hom.hom
    have h2 : pull k rfl (qHom q' b x) = 1 := by
      have h3 : pull k rfl (qHom q' b x) = qHom q' (k ≫ b) (k ≫ x) := by
        rw [qHom_apply, qHom_apply, leftPoints_comp]
        exact (Category.assoc (overLeftMap b k) (leftPoints H b x) q'.hom.hom).symm
      rw [h3, hkx, qHom_apply, ← leftPoints_comp_map]
      refine (Category.assoc _ _ _).trans ((congrArg (leftPoints G (k ≫ b) g ≫ ·) huq).trans ?_)
      exact MonObj.comp_one _
    exact oPts_ext_of_fpqc (Y' := A.X) k rfl (h2.trans (map_one (pull k rfl)).symm)
  obtain ⟨C, e, q, hC, hqe⟩ := exists_grp_quotient q' hQ hq
  have hq₀ : (GroupScheme.baseChange Q.hom).map q = q' ≫ e.inv := by rw [Iso.eq_comp_inv, hqe]
  have hqp (p : MorphismProperty Scheme.{u}) [p.RespectsIso] (hp : p q'.hom.hom.left) :
      p ((Over.pullback Q.hom).map q.hom.hom).left :=
    (hom_left_iff_of_iso p (Iso.refl _) e (u := (GroupScheme.baseChange Q.hom).map q) (u' := q')
      (by rw [hq₀, Iso.refl_hom, Category.id_comp])).mpr hp
  have hCm : IsMultiplicativeType C := isMultiplicativeType_of_hasLocalSections hQ (hA.of_iso e)
  have hsurj : Surjective Q.hom := ⟨fun s ↦ by
    obtain ⟨U, B, f, σ, hs, h1, h2, h3, hσ⟩ := hQ s
    obtain ⟨b, hb⟩ := f.surjective ⟨s, hs⟩
    refine ⟨σ b, ?_⟩
    rw [← Scheme.Hom.comp_apply, hσ, Scheme.Hom.comp_apply, hb]
    rfl⟩
  have hCft : LocallyOfFiniteType C.X.hom := by
    refine hCm.locallyOfFiniteType_iff.mpr fun s M _ hM ↦ ?_
    obtain ⟨t, rfl⟩ := Q.hom.surjective s
    have h1 : LocallyOfFiniteType ((GroupScheme.baseChange Q.hom).obj C).X.hom :=
      (hom_iff_of_iso (@LocallyOfFiniteType : MorphismProperty Scheme.{u}) e).mpr hAft
    exact (hCm.baseChange Q.hom).locallyOfFiniteType_iff.mp h1 t M ((hasType_baseChange_iff Q.hom t).mpr hM)
  have huq₀ : u.hom.hom ≫ q.hom.hom = 1 := by
    refine hom_ext_of_hasLocalSections hQ ?_
    have h1 : (Over.pullback Q.hom).map q.hom.hom = q'.hom.hom ≫ e.inv.hom.hom := congr(($hq₀).hom.hom)
    refine ((Over.pullback Q.hom).map_comp _ _).trans ((congrArg (_ ≫ ·) h1).trans ?_)
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ e.inv.hom.hom) huq).trans ?_)
    exact (MonObj.one_comp e.inv.hom.hom).trans (pullback_map_one Q.hom _ C).symm
  -- the image
  obtain ⟨I, i, hi⟩ := exists_isKernel q
  obtain ⟨p, hp⟩ := hi.exists_hom_fac u huq₀
  have hi' : IsKernel ((GroupScheme.baseChange Q.hom).map i) q' := by
    have h1 := (hi.baseChange Q.hom).of_iso (Iso.refl _) e (u₁ := q') (by rw [Iso.refl_hom, Category.id_comp, hq₀])
    rwa [Iso.refl_hom, Category.comp_id] at h1
  obtain ⟨p1, p2, p3⟩ := hker _ _ ((GroupScheme.baseChange Q.hom).map p) hi' (by rw [← Functor.map_comp, hp])
  have := hCm.isAffineHom
  have hIi := isClosedImmersion_of_isKernel hi
  have hIft : LocallyOfFiniteType I.X.hom := by
    rw [← Over.w i.hom.hom]
    infer_instance
  exact ⟨I, C, p, i, q, hp, hi, hH.of_isKernel hCm hi, hCm, hIft, hCft, of_hasLocalSections hQ p.hom.hom p1,
    of_hasLocalSections hQ p.hom.hom p2, of_hasLocalSections hQ p.hom.hom p3, of_hasLocalSections hQ q.hom.hom (hqp @Flat hq1),
    of_hasLocalSections hQ q.hom.hom (hqp @Surjective hq2), of_hasLocalSections hQ q.hom.hom (hqp @IsAffineHom hq3)⟩

omit [LocallyOfFiniteType H.X.hom] in
/-- The kernel does not change if one composes with a monomorphism. -/
lemma isKernel_comp_iff {I : Grp (Over S)} {p : G ⟶ I} {i : I ⟶ H} [Mono i.hom.hom] {k : K ⟶ G} :
    IsKernel k (p ≫ i) ↔ IsKernel k p := by
  have e (T : Over S) (x : T ⟶ G.X) : x ≫ (p ≫ i).hom.hom = 1 ↔ x ≫ p.hom.hom = 1 := by
    change x ≫ p.hom.hom ≫ i.hom.hom = 1 ↔ _
    rw [← Category.assoc, ← MonObj.one_comp i.hom.hom, cancel_mono]
  constructor
  · intro h
    have := h.mono_hom
    refine IsKernel.of_points ?_ fun T x hx ↦ h.exists_fac x ((e T x).mpr hx)
    rw [← e]
    have := h.comp_eq_one (𝟙 _)
    rwa [Category.id_comp] at this
  · intro h
    have := h.mono_hom
    refine IsKernel.of_points ?_ fun T x hx ↦ h.exists_fac x ((e T x).mp hx)
    rw [e]
    have := h.comp_eq_one (𝟙 _)
    rwa [Category.id_comp] at this

end Cokernel

end SGA.SGA3.ExposeIX
