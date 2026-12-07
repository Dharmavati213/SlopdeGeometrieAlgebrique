/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.GroupScheme.AlgebraPoints
import SGA.Foundations.GroupScheme.IntegralLiftingHopf
import SGA.SGA3.ExposeIX.Integral
import StacksFrontier.AlgebraicGeometry.Smooth.SmoothFormallySmoothTag

/-!
# SGA 3, Exposé IX, 3.2–3.6: infinitesimal lifting of homomorphisms

Let `S = Spec R`, let `S₀ = Spec (R / J)` with `J` nilpotent, let `H` be a group of multiplicative type over `S` and `G` any
group scheme over `S`.

* 3.2: if `J ^ 2 = 0`, two homomorphisms `H ⟶ G` which are equal over `S₀` are conjugate by a point `g ∈ G(S)` which is trivial
  over `S₀`.
* 3.3: if `G` is smooth, two homomorphisms which are conjugate over `S₀` are conjugate by a lifting of the given point.
* 3.4, 3.5: uniqueness, if one of the homomorphisms is central.
* 3.6: if `G` is smooth, every homomorphism `H_{S₀} ⟶ G_{S₀}` lifts to a homomorphism `H ⟶ G`.

SGA deduces this from the vanishing of the cohomology (3.1) and from the theory of infinitesimal extensions (Exposé III). We
average directly with the invariant integral of `H` (`SGA.Foundations.GroupScheme.IntegralLifting`). So Exposé III is not needed.
-/

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open MonObj SGA.SGA3.ExposeVIII GroupScheme GroupPoints
open scoped TensorProduct

namespace SGA.SGA3.ExposeIX

variable {R : Type u} [CommRing R]

section Smooth

/-- The points of a smooth group scheme lift along surjections of rings with a kernel of square zero. -/
lemma isSmoothPoints_of_smooth (G : Over (Spec (.of R))) [GrpObj G] [Smooth G.hom] : IsSmoothPoints (algPoints G) := by
  intro C D _ _ _ _ φ hφ hker x
  have h := Stacks.Smooth.formallySmoothScheme_of_smooth G.hom
    (inferInstanceAs (IsAffine (Spec (.of D)))) (inferInstanceAs (IsAffine (Spec (.of C))))
    (Spec.map (CommRingCat.ofHom φ.toRingHom))
    (Stacks.Smooth.isFirstOrderThickening_specMap (CommRingCat.ofHom φ.toRingHom) hφ hker) (ptLeft x)
    (Spec.map (CommRingCat.ofHom (algebraMap R C))) (by
      rw [ptLeft_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
      congr 2
      exact φ.comp_algebraMap.symm)
  obtain ⟨y, hy, hy'⟩ := h
  exact ⟨mkPt y hy, ptHom_ext (by rw [ptLeft_pt, ptLeft_mkPt, hy'])⟩

end Smooth

section Affine

/-- A group scheme which is affine over `Spec R` is the spectrum of a Hopf algebra. -/
lemma exists_specGrp_iso (H : Grp (Over (Spec (.of R)))) [IsAffineHom H.X.hom] :
    ∃ (A : Type u) (_ : CommRing A) (_ : HopfAlgebra R A), Nonempty (H ≅ specGrp R A) := by
  have : IsAffine H.X.left := isAffine_of_isAffineHom H.X.hom
  have h : (hopfSpec (.of R)).essImage H := essImage_hopfSpec.mpr this
  obtain ⟨A, ⟨e⟩⟩ := h
  exact ⟨A.unop, inferInstance, inferInstance, ⟨e.symm⟩⟩

end Affine

section Reduction

variable {R' : Type u} [CommRing R'] [Algebra R R'] {A : Type u} [CommRing A] [HopfAlgebra R A]

/-- The morphism of spectra defined by a ring homomorphism `R → R'`. -/
noncomputable abbrev specBase (R R' : Type u) [CommRing R] [CommRing R'] [Algebra R R'] :
    Spec (.of R') ⟶ Spec (.of R) := Spec.map (CommRingCat.ofHom (algebraMap R R'))

variable {B : Type u} [CommRing B] [Algebra R' B] [Algebra R B] [IsScalarTower R R' B]

/-- The points of the base change of `G` to `R'` with values in an `R'`-algebra `B` are the points of `G` with values in
`B`. -/
noncomputable def groupBasePoints (G : Grp (Over (Spec (.of R)))) (B : Type u) [CommRing B] [Algebra R' B] [Algebra R B]
    [IsScalarTower R R' B] : Pt (algPoints G.X) B ≃*
      ((Spec (.of B)).asOver (Spec (.of R')) ⟶ ((GroupScheme.baseChange (specBase R R')).obj G).X) :=
  (precompMulEquiv (specTowerIso (R := R) (R' := R') B) G.X).trans
    (GroupScheme.pointsMulEquiv (specBase R R') G.X ((Spec (.of B)).asOver (Spec (.of R')))).symm

/-- The projection of a base change to `G`. -/
lemma groupBasePoints_left_fst (G : Grp (Over (Spec (.of R)))) (x : Pt (algPoints G.X) B) :
    (groupBasePoints (R' := R') G B x).left ≫ pullback.fst G.X.hom (specBase R R') = ptLeft x := by
  have h := GroupScheme.pointsMulEquiv_apply_left (specBase R R') G.X _ (groupBasePoints (R' := R') G B x)
  refine h.symm.trans ?_
  have h2 : GroupScheme.pointsMulEquiv (specBase R R') G.X ((Spec (.of B)).asOver (Spec (.of R')))
      (groupBasePoints (R' := R') G B x) = (specTowerIso (R := R) (R' := R') B).hom ≫ ptHom x :=
    MulEquiv.apply_symm_apply _ _
  rw [h2]
  exact Category.id_comp _

/-- The identification of points is functorial in the group. -/
lemma groupBasePoints_comp_map {G H : Grp (Over (Spec (.of R)))} (u : H ⟶ G) (x : Pt (algPoints H.X) B) :
    groupBasePoints (R' := R') H B x ≫ ((GroupScheme.baseChange (specBase R R')).map u).hom.hom =
      groupBasePoints (R' := R') G B (ptHom x ≫ u.hom.hom) := by
  refine (GroupScheme.pointsMulEquiv (specBase R R') G.X ((Spec (.of B)).asOver (Spec (.of R')))).injective ?_
  refine (GroupScheme.pointsMulEquiv_comp_map (specBase R R') u _).trans ?_
  refine Eq.trans ?_ (MulEquiv.apply_symm_apply _ _).symm
  refine (congrArg (· ≫ u.hom.hom) (MulEquiv.apply_symm_apply _ _)).trans ?_
  exact Category.assoc _ _ _

/-- The identification of points is functorial in the algebra. -/
lemma groupBasePoints_pt {G : Grp (Over (Spec (.of R)))} {B' : Type u} [CommRing B'] [Algebra R' B'] [Algebra R B']
    [IsScalarTower R R' B'] (φ : B →ₐ[R'] B') (x : Pt (algPoints G.X) B) :
    groupBasePoints (R' := R') G B' (pt (algPoints G.X) (φ.restrictScalars R) x) =
      specAlgHom φ ≫ groupBasePoints (R' := R') G B x := by
  refine (GroupScheme.pointsMulEquiv (specBase R R') G.X ((Spec (.of B')).asOver (Spec (.of R')))).injective ?_
  refine (MulEquiv.apply_symm_apply _ _).trans ?_
  refine Eq.trans ?_ (GroupScheme.pointsMulEquiv_comp _ _ _ _).symm
  refine Eq.trans ?_ (congrArg (_ ≫ ·) (MulEquiv.apply_symm_apply _ _)).symm
  ext1
  change 𝟙 _ ≫ Spec.map (CommRingCat.ofHom (φ.restrictScalars R).toRingHom) ≫ ptLeft x =
    Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ 𝟙 _ ≫ ptLeft x
  rw [Category.id_comp, Category.id_comp]
  rfl

/-- A homomorphism `u₀ : H_{R'} ⟶ G_{R'}` acts on the points with values in the `R'`-algebras. -/
noncomputable def pointsMap {G H : Grp (Over (Spec (.of R)))} (u₀ : (GroupScheme.baseChange (specBase R R')).obj H ⟶
    (GroupScheme.baseChange (specBase R R')).obj G) (B : Type u) [CommRing B] [Algebra R' B] [Algebra R B]
    [IsScalarTower R R' B] : Pt (algPoints H.X) B →* Pt (algPoints G.X) B :=
  (groupBasePoints (R' := R') G B).symm.toMonoidHom.comp
    { toFun x := groupBasePoints (R' := R') H B x ≫ u₀.hom.hom
      map_one' := by
        rw [map_one]
        exact MonObj.one_comp _
      map_mul' x y := by
        rw [map_mul]
        exact MonObj.mul_comp _ _ _ }

section PointsMap

variable {G H : Grp (Over (Spec (.of R)))} (u₀ : (GroupScheme.baseChange (specBase R R')).obj H ⟶
    (GroupScheme.baseChange (specBase R R')).obj G)

lemma groupBasePoints_pointsMap (x : Pt (algPoints H.X) B) :
    groupBasePoints (R' := R') G B (pointsMap u₀ B x) = groupBasePoints (R' := R') H B x ≫ u₀.hom.hom :=
  MulEquiv.apply_symm_apply _ _

lemma pointsMap_pt {B' : Type u} [CommRing B'] [Algebra R' B'] [Algebra R B'] [IsScalarTower R R' B']
    (φ : B →ₐ[R'] B') (x : Pt (algPoints H.X) B) :
    pointsMap u₀ B' (pt (algPoints H.X) (φ.restrictScalars R) x) =
      pt (algPoints G.X) (φ.restrictScalars R) (pointsMap u₀ B x) := by
  refine (groupBasePoints (R' := R') G B').injective ?_
  rw [groupBasePoints_pointsMap, groupBasePoints_pt, groupBasePoints_pt, groupBasePoints_pointsMap]
  exact Category.assoc _ _ _

lemma pointsMap_map (u : H ⟶ G) (x : Pt (algPoints H.X) B) :
    pointsMap ((GroupScheme.baseChange (specBase R R')).map u) B x = ptHom x ≫ u.hom.hom := by
  refine (groupBasePoints (R' := R') G B).injective ?_
  rw [groupBasePoints_pointsMap]
  exact groupBasePoints_comp_map u x

/-- Homomorphisms from an affine group are determined by their action on points with values in algebras. -/
lemma hom_ext_of_pointsMap [IsAffineHom H.X.hom] {u₀ v₀ : (GroupScheme.baseChange (specBase R R')).obj H ⟶
    (GroupScheme.baseChange (specBase R R')).obj G}
    (h : ∀ (B : Type u) [CommRing B] [Algebra R' B] [Algebra R B] [IsScalarTower R R' B] (x : Pt (algPoints H.X) B),
      pointsMap u₀ B x = pointsMap v₀ B x) : u₀ = v₀ := by
  let W := ((GroupScheme.baseChange (specBase R R')).obj H).X
  have haff : IsAffineHom W.hom := inferInstanceAs (IsAffineHom (pullback.snd H.X.hom (specBase R R')))
  have : IsAffine W.left := isAffine_of_isAffineHom W.hom
  let B : Type u := Γ(W.left, ⊤)
  let : Algebra R' B := (Scheme.Hom.toRingHom (A := .of R') W.hom).toAlgebra
  let : Algebra R B := ((algebraMap R' B).comp (algebraMap R R')).toAlgebra
  have : IsScalarTower R R' B := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let w : (Spec (.of B)).asOver (Spec (.of R')) ⟶ W := Over.homMk W.left.isoSpec.inv
    ((Iso.inv_comp_eq _).mpr (Scheme.Hom.toSpecΓ_comp_toRingHom (A := .of R') W.hom).symm)
  have : IsIso ((Over.forget _).map w) := inferInstanceAs (IsIso W.left.isoSpec.inv)
  have : IsIso w := isIso_of_reflects_iso w (Over.forget _)
  refine Grp.hom_ext _ _ ?_
  rw [← cancel_epi w]
  have hw : groupBasePoints (R' := R') H B ((groupBasePoints (R' := R') H B).symm w) = w := MulEquiv.apply_symm_apply _ _
  have h1 := congrArg (groupBasePoints (R' := R') G B) (h B ((groupBasePoints (R' := R') H B).symm w))
  rw [groupBasePoints_pointsMap, groupBasePoints_pointsMap, hw] at h1
  exact h1

end PointsMap

end Reduction

section Points

variable {A : Type u} [CommRing A] [HopfAlgebra R A] {G : Grp (Over (Spec (.of R)))} (J : Ideal R)

/-- The map `D / ⊥ D → D`. -/
def unBot (D : Type u) [CommRing D] [Algebra R D] : (D ⧸ extIdeal (⊥ : Ideal R) D) →ₐ[R] D :=
  Ideal.Quotient.liftₐ _ (AlgHom.id R D) fun x hx ↦ by
    rw [extIdeal, Ideal.map_bot, Ideal.mem_bot] at hx
    exact hx

lemma unBot_comp_red (D : Type u) [CommRing D] [Algebra R D] :
    (unBot (R := R) D).comp (red (⊥ : Ideal R) D) = AlgHom.id R D := rfl

lemma red_comp_unBot (D : Type u) [CommRing D] [Algebra R D] :
    (red (⊥ : Ideal R) D).comp (unBot (R := R) D) = AlgHom.id R _ := by
  refine AlgHom.ext fun x ↦ ?_
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  rfl

/-- The point of `G` with values in `A` defined by a homomorphism `Spec A ⟶ G`. -/
abbrev homPt (u : specGrp R A ⟶ G) : Pt (algPoints G.X) A := u.hom.hom

lemma isHomPoint_homPt (u : specGrp R A ⟶ G) (𝔟 : Ideal R) :
    IsHomPoint (algPoints G.X) 𝔟 (pt (algPoints G.X) (red 𝔟 A) (homPt u)) := by
  let w : (Spec (.of A)).asOver (Spec (.of R)) ⟶ G.X := u.hom.hom
  have hw : IsMonHom w := u.hom.isMonHom_hom
  have h : pt (algPoints G.X) (Bialgebra.comulAlgHom R A) (homPt u) =
      pt (algPoints G.X) Algebra.TensorProduct.includeLeft (homPt u) *
        pt (algPoints G.X) Algebra.TensorProduct.includeRight (homPt u) :=
    pt_comul_of_isMonHom (R := R) (A := A) (G := G.X) w
  rw [IsHomPoint, pt_pt, pt_pt, pt_pt, redMap_comp_red, redMap_comp_red, redMap_comp_red, ← pt_pt, ← pt_pt, ← pt_pt,
    ← map_mul]
  exact congrArg (pt (algPoints G.X) (red 𝔟 (A ⊗[R] A))) h

/-- A homomorphism modulo the zero ideal is a homomorphism. -/
lemma exists_hom_of_isHomPoint (u : Pt (algPoints G.X) (A ⧸ extIdeal (⊥ : Ideal R) A))
    (hu : IsHomPoint (algPoints G.X) ⊥ u) : ∃ v : specGrp R A ⟶ G, homPt v = pt (algPoints G.X) (unBot A) u := by
  have e (φ : A →ₐ[R] A ⊗[R] A) : φ.comp (unBot (R := R) A) = (unBot (A ⊗[R] A)).comp (redMap ⊥ φ) := by
    refine AlgHom.ext fun x ↦ ?_
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    rfl
  have h := isMonHom_of_pt_comul (R := R) (A := A) (G := G.X) (pt (algPoints G.X) (unBot A) u) (by
    rw [pt_pt, pt_pt, pt_pt, e, e, e, ← pt_pt, ← pt_pt, ← pt_pt, ← map_mul]
    exact congrArg (pt (algPoints G.X) (unBot (A ⊗[R] A))) hu)
  let w : (Spec (.of A)).asOver (Spec (.of R)) ⟶ G.X := pt (algPoints G.X) (unBot A) u
  have : IsMonHom w := h
  exact ⟨Grp.ofHom (A := (Spec (.of A)).asOver (Spec (.of R))) (B := G.X) w, rfl⟩

/-- A homomorphism of rings modulo `J` is linear over `R / J`. -/
noncomputable def redMapBase {C D : Type u} [CommRing C] [Algebra R C] [CommRing D] [Algebra R D] (φ : C →ₐ[R] D) :
    (C ⧸ extIdeal J C) →ₐ[R ⧸ J] D ⧸ extIdeal J D :=
  { (redMap J φ).toRingHom with
    commutes' r := by
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective r
      exact (redMap J φ).commutes r }

lemma redMapBase_restrictScalars {C D : Type u} [CommRing C] [Algebra R C] [CommRing D] [Algebra R D] (φ : C →ₐ[R] D) :
    (redMapBase J φ).restrictScalars R = redMap J φ := AlgHom.ext fun _ ↦ rfl

/-- A homomorphism to an algebra over `R / J` factors through the reduction modulo `J`. -/
noncomputable def liftBase {D B : Type u} [CommRing D] [Algebra R D] [CommRing B] [Algebra (R ⧸ J) B] [Algebra R B]
    [IsScalarTower R (R ⧸ J) B] (x : D →ₐ[R] B) : (D ⧸ extIdeal J D) →ₐ[R ⧸ J] B :=
  { (Ideal.Quotient.liftₐ (extIdeal J D) x fun d hd ↦ by
      have : extIdeal J D ≤ RingHom.ker x := by
        refine Ideal.map_le_iff_le_comap.mpr fun a ha ↦ ?_
        change x (algebraMap R D a) = 0
        rw [AlgHom.commutes, IsScalarTower.algebraMap_apply R (R ⧸ J) B]
        have : algebraMap R (R ⧸ J) a = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr ha
        rw [this, map_zero]
      exact this hd).toRingHom with
    commutes' r := by
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective r
      change x (algebraMap R D r) = _
      rw [AlgHom.commutes, IsScalarTower.algebraMap_apply R (R ⧸ J) B]
      rfl }

lemma liftBase_comp_red {D B : Type u} [CommRing D] [Algebra R D] [CommRing B] [Algebra (R ⧸ J) B] [Algebra R B]
    [IsScalarTower R (R ⧸ J) B] (x : D →ₐ[R] B) : ((liftBase J x).restrictScalars R).comp (red J D) = x :=
  AlgHom.ext fun _ ↦ rfl

/-- The point of `Spec A` with values in `B` defined by a homomorphism of algebras. -/
noncomputable def specPt {B : Type u} [CommRing B] [Algebra R B] (x : A →ₐ[R] B) : Pt (algPoints (specGrp R A).X) B :=
  Spec.mapMulEquiv (R := R) (S := A) (T := B) (WithConv.toConv x)

lemma ptLeft_specPt {B : Type u} [CommRing B] [Algebra R B] (x : A →ₐ[R] B) :
    ptLeft (specPt x) = Spec.map (CommRingCat.ofHom x.toRingHom) := rfl

lemma pt_specPt {B B' : Type u} [CommRing B] [Algebra R B] [CommRing B'] [Algebra R B'] (φ : B →ₐ[R] B')
    (x : A →ₐ[R] B) : pt (algPoints (specGrp R A).X) φ (specPt x) = specPt (φ.comp x) := by
  refine ptHom_ext ?_
  rw [ptLeft_pt, ptLeft_specPt, ptLeft_specPt]
  exact (Spec.map_comp _ _).symm

lemma exists_specPt_eq {B : Type u} [CommRing B] [Algebra R B] (y : Pt (algPoints (specGrp R A).X) B) :
    ∃ x : A →ₐ[R] B, specPt x = y :=
  ⟨((Spec.mapMulEquiv (R := R) (S := A) (T := B)).symm y).ofConv,
    MulEquiv.apply_symm_apply (Spec.mapMulEquiv (R := R) (S := A) (T := B)) y⟩

lemma specPt_comp {B : Type u} [CommRing B] [Algebra R B] (x : A →ₐ[R] B) (u : specGrp R A ⟶ G) :
    ptHom (specPt x) ≫ u.hom.hom = pt (algPoints G.X) x (homPt u) := rfl

lemma specPt_comul : specPt (Bialgebra.comulAlgHom R A) =
    specPt (Algebra.TensorProduct.includeLeft : A →ₐ[R] A ⊗[R] A) * specPt Algebra.TensorProduct.includeRight :=
  homOfPoint_aux (R := R) (A := A)

/-- The point modulo `J` defined by a homomorphism `u₀ : H_{S₀} ⟶ G_{S₀}` is a homomorphism modulo `J`. -/
lemma isHomPoint_pointsMap (u₀ : (GroupScheme.baseChange (specBase R (R ⧸ J))).obj (specGrp R A) ⟶
    (GroupScheme.baseChange (specBase R (R ⧸ J))).obj G) :
    IsHomPoint (algPoints G.X) J (pointsMap u₀ (A ⧸ extIdeal J A) (specPt (red J A))) := by
  have e (φ : A →ₐ[R] A ⊗[R] A) :
      pt (algPoints G.X) (redMap J φ) (pointsMap u₀ (A ⧸ extIdeal J A) (specPt (red J A))) =
        pointsMap u₀ ((A ⊗[R] A) ⧸ extIdeal J (A ⊗[R] A))
          (pt (algPoints (specGrp R A).X) (red J (A ⊗[R] A)) (specPt φ)) := by
    rw [← redMapBase_restrictScalars, ← pointsMap_pt, pt_specPt, pt_specPt]
    rfl
  rw [IsHomPoint, e, e, e, ← map_mul, ← map_mul, specPt_comul]

/-- Two homomorphisms which are equal over `S₀` are equal modulo `J`. -/
lemma pt_red_eq_of_baseChange_eq {u v : specGrp R A ⟶ G}
    (h : (GroupScheme.baseChange (specBase R (R ⧸ J))).map u = (GroupScheme.baseChange (specBase R (R ⧸ J))).map v) :
    pt (algPoints G.X) (red J A) (homPt u) = pt (algPoints G.X) (red J A) (homPt v) := by
  rw [← specPt_comp, ← specPt_comp, ← pointsMap_map (R' := R ⧸ J) (B := A ⧸ extIdeal J A) u,
    ← pointsMap_map (R' := R ⧸ J) (B := A ⧸ extIdeal J A) v, h]

/-- A homomorphism `u` whose point modulo `J` is the one of `u₀ : H_{S₀} ⟶ G_{S₀}` lifts `u₀`. -/
lemma baseChange_map_eq_of_pt (u₀ : (GroupScheme.baseChange (specBase R (R ⧸ J))).obj (specGrp R A) ⟶
    (GroupScheme.baseChange (specBase R (R ⧸ J))).obj G) (u : specGrp R A ⟶ G)
    (h : pt (algPoints G.X) (red J A) (homPt u) = pointsMap u₀ (A ⧸ extIdeal J A) (specPt (red J A))) :
    (GroupScheme.baseChange (specBase R (R ⧸ J))).map u = u₀ := by
  have : IsAffineHom (specGrp R A).X.hom :=
    inferInstanceAs (IsAffineHom (Spec.map (CommRingCat.ofHom (algebraMap R A))))
  refine hom_ext_of_pointsMap fun B _ _ _ _ y ↦ ?_
  obtain ⟨x, rfl⟩ := exists_specPt_eq y
  rw [pointsMap_map, specPt_comp, ← liftBase_comp_red J x, ← pt_pt, h, ← pointsMap_pt, pt_specPt]

end Points

section Theorems

variable {H G : Grp (Over (Spec (.of R)))} {J : Ideal R}

/-- The conjugate `h ↦ g u(h) g⁻¹` of a homomorphism `u : H ⟶ G` by a point `g ∈ G(S)`, as a morphism of schemes. -/
noncomputable def conjHom {S : Scheme.{u}} {H G : Grp (Over S)} (g : 𝟙_ (Over S) ⟶ G.X) (u : H ⟶ G) : H.X ⟶ G.X :=
  (toUnit H.X ≫ g) * u.hom.hom * (toUnit H.X ≫ g)⁻¹

/-- The closed subscheme `S₀`, as a scheme over `S`. -/
noncomputable abbrev closedOver (J : Ideal R) : Over (Spec (.of R)) := Over.mk (specBase R (R ⧸ J))

/-- The restriction to `S₀` of a point `g ∈ G(S)`. -/
noncomputable def restrictPt (J : Ideal R) (g : 𝟙_ (Over (Spec (.of R))) ⟶ G.X) : closedOver J ⟶ G.X :=
  toUnit (closedOver J) ≫ g

/-- The section of `G` defined by a point modulo the zero ideal. -/
noncomputable def sectionOfPt (g : Pt (algPoints G.X) (R ⧸ extIdeal (⊥ : Ideal R) R)) : 𝟙_ (Over (Spec (.of R))) ⟶ G.X :=
  Over.homMk (ptLeft (pt (algPoints G.X) (unBot R) g)) (by
    rw [ptLeft_comp]
    exact Spec.map_id _)

lemma sectionOfPt_left (g : Pt (algPoints G.X) (R ⧸ extIdeal (⊥ : Ideal R) R)) :
    (sectionOfPt g).left = ptLeft (pt (algPoints G.X) (unBot R) g) := rfl

/-- The restriction of a section to an affine scheme over `S`. -/
lemma toUnit_comp_sectionOfPt (g : Pt (algPoints G.X) (R ⧸ extIdeal (⊥ : Ideal R) R)) (B : Type u) [CommRing B]
    [Algebra R B] : (toUnit ((Spec (.of B)).asOver (Spec (.of R))) ≫ sectionOfPt g :
      (Spec (.of B)).asOver (Spec (.of R)) ⟶ G.X) = pt (algPoints G.X) ((Algebra.ofId R B).comp (unBot R)) g := by
  rw [← pt_pt]
  refine ptHom_ext ?_
  rw [ptLeft_pt]
  rfl

/-- The map `R / J R → R / J`. -/
def extSelf (J : Ideal R) : (R ⧸ extIdeal J R) →ₐ[R] R ⧸ J :=
  Ideal.Quotient.factorₐ R (Ideal.map_id J).le

lemma restrictPt_sectionOfPt (g : Pt (algPoints G.X) (R ⧸ extIdeal (⊥ : Ideal R) R))
    (hg : pt (algPoints G.X) (trans R (bot_le (a := J))) g = 1) : restrictPt J (sectionOfPt g) = 1 := by
  refine (toUnit_comp_sectionOfPt g (R ⧸ J)).trans ?_
  have e : (Algebra.ofId R (R ⧸ J)).comp (unBot R) = (extSelf J).comp (trans R (bot_le (a := J))) := by
    refine AlgHom.ext fun x ↦ ?_
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    rfl
  rw [e, ← pt_pt, hg, map_one]
  rfl

lemma eq_conjHom_of_pt {A : Type u} [CommRing A] [HopfAlgebra R A] (e : H ≅ specGrp R A) (u v : H ⟶ G)
    (g : Pt (algPoints G.X) (R ⧸ extIdeal (⊥ : Ideal R) R))
    (h : pt (algPoints G.X) (red ⊥ A) (homPt (e.inv ≫ v)) = pt (algPoints G.X) (redMap ⊥ (Algebra.ofId R A)) g *
      pt (algPoints G.X) (red ⊥ A) (homPt (e.inv ≫ u)) * (pt (algPoints G.X) (redMap ⊥ (Algebra.ofId R A)) g)⁻¹) :
    v.hom.hom = conjHom (sectionOfPt g) u := by
  have h' := congrArg (pt (algPoints G.X) (unBot A)) h
  have e₁ : (unBot (R := R) A).comp (redMap ⊥ (Algebra.ofId R A)) = (Algebra.ofId R A).comp (unBot R) := by
    refine AlgHom.ext fun x ↦ ?_
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    rfl
  rw [map_mul, map_mul, map_inv, pt_pt, pt_pt, pt_pt, unBot_comp_red, e₁, pt_id, pt_id,
    ← toUnit_comp_sectionOfPt] at h'
  have h'' : e.inv.hom.hom ≫ v.hom.hom = (toUnit (specGrp R A).X ≫ sectionOfPt g) * (e.inv.hom.hom ≫ u.hom.hom) *
      (toUnit (specGrp R A).X ≫ sectionOfPt g)⁻¹ := h'
  have hee : e.hom.hom.hom ≫ e.inv.hom.hom = 𝟙 _ := congr(($(e.hom_inv_id)).hom.hom)
  have h3 := congrArg (e.hom.hom.hom ≫ ·) h''
  rw [MonObj.comp_mul, MonObj.comp_mul, GrpObj.comp_inv, ← Category.assoc e.hom.hom.hom, ← Category.assoc e.hom.hom.hom,
    ← Category.assoc e.hom.hom.hom, hee, Category.id_comp, Category.id_comp, comp_toUnit] at h3
  exact h3

/-- IX.3.2: let `H` be a group of multiplicative type over `S = Spec R`, let `G` be any group scheme over `S`, and let `J` be
an ideal of `R` with `J ^ 2 = 0`. If two homomorphisms `u, v : H ⟶ G` are equal over `S₀ = Spec (R / J)`, there is a point
`g ∈ G(S)`, trivial over `S₀`, such that `v = int(g) ∘ u`. -/
theorem exists_conj (hH : IsMultiplicativeType H) (hJ : J ^ 2 = ⊥) (u v : H ⟶ G)
    (huv : (GroupScheme.baseChange (specBase R (R ⧸ J))).map u = (GroupScheme.baseChange (specBase R (R ⧸ J))).map v) :
    ∃ g : 𝟙_ (Over (Spec (.of R))) ⟶ G.X, restrictPt J g = 1 ∧ v.hom.hom = conjHom g u := by
  have := hH.isAffineHom
  obtain ⟨A, _, _, ⟨e⟩⟩ := exists_specGrp_iso H
  obtain ⟨I, hI⟩ := exists_isInvariantIntegral (hH.of_iso e.symm)
  have hred : pt (algPoints G.X) (red J A) (homPt (e.inv ≫ u)) = pt (algPoints G.X) (red J A) (homPt (e.inv ≫ v)) :=
    pt_red_eq_of_baseChange_eq J (by rw [Functor.map_comp, Functor.map_comp, huv])
  obtain ⟨g, hg, hgv⟩ := exists_conj_step hI (isGluing_algPoints G.X) (bot_le (a := J)) (by rw [← pow_two, hJ])
    (isHomPoint_homPt (e.inv ≫ u) ⊥) (isHomPoint_homPt (e.inv ≫ v) ⊥) (by rw [pt_pt, pt_pt]; exact hred)
  refine ⟨sectionOfPt g, restrictPt_sectionOfPt g hg, ?_⟩
  exact eq_conjHom_of_pt e u v g hgv

/-- The points of `H` with values in `S₀`-schemes; `H_{S₀}` as a scheme over `S`. -/
noncomputable abbrev closedPart (J : Ideal R) (H : Grp (Over (Spec (.of R)))) : Over (Spec (.of R)) :=
  (Over.map (specBase R (R ⧸ J))).obj ((GroupScheme.baseChange (specBase R (R ⧸ J))).obj H).X

/-- The inclusion of `H_{S₀}` in `H`. -/
noncomputable def closedPartι (J : Ideal R) (H : Grp (Over (Spec (.of R)))) : closedPart J H ⟶ H.X :=
  Over.homMk (pullback.fst H.X.hom (specBase R (R ⧸ J))) pullback.condition

/-- The structure morphism `H_{S₀} ⟶ S₀`. -/
noncomputable def closedPartHom (J : Ideal R) (H : Grp (Over (Spec (.of R)))) : closedPart J H ⟶ closedOver J :=
  Over.homMk (pullback.snd H.X.hom (specBase R (R ⧸ J))) rfl

/-- The map `R / J → R / J R`. -/
def selfExt (J : Ideal R) : (R ⧸ J) →ₐ[R] R ⧸ extIdeal J R :=
  Ideal.Quotient.factorₐ R (Ideal.map_id J).ge

/-- IX.3.3: let `H` be a group of multiplicative type over `S = Spec R`, let `G` be a smooth group scheme over `S`, and let
`J` be a nilpotent ideal of `R`. If two homomorphisms `u, v : H ⟶ G` satisfy `v₀ = int(g₀) ∘ u₀` over `S₀ = Spec (R / J)`, for a
point `g₀ ∈ G(S₀)`, then `g₀` lifts to a point `g ∈ G(S)` with `v = int(g) ∘ u`. (The equality over `S₀` is written as an equality
of morphisms `H_{S₀} ⟶ G` over `S`.) -/
theorem exists_conj_of_smooth (hH : IsMultiplicativeType H) [Smooth G.X.hom] (hJ : IsNilpotent J) (u v : H ⟶ G)
    (g₀ : closedOver J ⟶ G.X) (huv : closedPartι J H ≫ v.hom.hom = (closedPartHom J H ≫ g₀) *
      (closedPartι J H ≫ u.hom.hom) * (closedPartHom J H ≫ g₀)⁻¹) :
    ∃ g : 𝟙_ (Over (Spec (.of R))) ⟶ G.X, restrictPt J g = g₀ ∧ v.hom.hom = conjHom g u := by
  have := hH.isAffineHom
  obtain ⟨n, hn⟩ := hJ
  obtain ⟨A, _, _, ⟨e⟩⟩ := exists_specGrp_iso H
  obtain ⟨I, hI⟩ := exists_isInvariantIntegral (hH.of_iso e.symm)
  -- the scheme `Spec (A / J A)` as a closed subscheme of `H_{S₀}`
  let T : Over (Spec (.of R)) := (Spec (.of (A ⧸ extIdeal J A))).asOver (Spec (.of R))
  let y : T ⟶ H.X := ptHom (G := (specGrp R A).X) (specPt (red J A)) ≫ e.inv.hom.hom
  let z : T ⟶ closedOver J := Over.homMk (Spec.map (CommRingCat.ofHom (algebraMap (R ⧸ J) (A ⧸ extIdeal J A)))) (by
    change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp]
    rfl)
  let k : T ⟶ closedPart J H := Over.homMk (pullback.lift y.left z.left (by
    have h1 : y.left ≫ H.X.hom = T.hom := Over.w y
    have h2 : z.left ≫ specBase R (R ⧸ J) = T.hom := Over.w z
    rw [h1, h2])) (by
      change pullback.lift _ _ _ ≫ pullback.snd _ _ ≫ specBase R (R ⧸ J) = _
      rw [pullback.lift_snd_assoc]
      exact Over.w z)
  have hk₁ : k ≫ closedPartι J H = y := Over.OverMorphism.ext (pullback.lift_fst _ _ _)
  have hk₂ : k ≫ closedPartHom J H = z := Over.OverMorphism.ext (pullback.lift_snd _ _ _)
  let g₁ : Pt (algPoints G.X) (R ⧸ extIdeal J R) := pt (algPoints G.X) (selfExt J) g₀
  have hz : z ≫ g₀ = pt (algPoints G.X) (redMap J (Algebra.ofId R A)) g₁ := by
    have h3 : (redMap J (Algebra.ofId R A)).comp (selfExt J) =
        (Algebra.ofId (R ⧸ J) (A ⧸ extIdeal J A)).restrictScalars R := by
      refine AlgHom.ext fun x ↦ ?_
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
      rfl
    have h4 : pt (algPoints G.X) ((redMap J (Algebra.ofId R A)).comp (selfExt J)) g₀ =
        pt (algPoints G.X) (redMap J (Algebra.ofId R A)) g₁ := (pt_pt _ _ _ _).symm
    rw [h3] at h4
    exact h4
  have hred : pt (algPoints G.X) (trans A (bot_le (a := J))) (pt (algPoints G.X) (red ⊥ A) (homPt (e.inv ≫ v))) =
      pt (algPoints G.X) (redMap J (Algebra.ofId R A)) g₁ *
        pt (algPoints G.X) (trans A (bot_le (a := J))) (pt (algPoints G.X) (red ⊥ A) (homPt (e.inv ≫ u))) *
        (pt (algPoints G.X) (redMap J (Algebra.ofId R A)) g₁)⁻¹ := by
    have h4 := congrArg (k ≫ ·) huv
    rw [MonObj.comp_mul, MonObj.comp_mul, GrpObj.comp_inv, ← Category.assoc k, ← Category.assoc k, ← Category.assoc k,
      hk₁, hk₂, hz] at h4
    rw [pt_pt, pt_pt, trans_comp_red]
    have e' (w : H ⟶ G) : y ≫ w.hom.hom = pt (algPoints G.X) (red J A) (homPt (e.inv ≫ w)) := Category.assoc _ _ _
    rw [e', e'] at h4
    exact h4
  obtain ⟨g, hg, hgv⟩ := exists_conj_of_pow_le hI (isGluing_algPoints G.X) (isSmoothPoints_of_smooth G.X)
    (isHomPoint_homPt (e.inv ≫ u) ⊥) (isHomPoint_homPt (e.inv ≫ v) ⊥) g₁ hred n ⊥
    (by rw [pow_succ, hn]; simp) bot_le
  refine ⟨sectionOfPt g, ?_, eq_conjHom_of_pt e u v g ?_⟩
  · refine (toUnit_comp_sectionOfPt g (R ⧸ J)).trans ?_
    have e' : (Algebra.ofId R (R ⧸ J)).comp (unBot R) = (extSelf J).comp (trans R (bot_le (a := J))) := by
      refine AlgHom.ext fun x ↦ ?_
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
      rfl
    have e'' : (extSelf J).comp (selfExt J) = AlgHom.id R (R ⧸ J) := by
      refine AlgHom.ext fun x ↦ ?_
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
      rfl
    rw [e', ← pt_pt, hg]
    have h5 : pt (algPoints G.X) ((extSelf J).comp (selfExt J)) g₀ = pt (algPoints G.X) (extSelf J) g₁ :=
      (pt_pt _ _ _ _).symm
    rw [e''] at h5
    exact h5.symm.trans (pt_id _ _)
  · rw [trans_self, pt_id, pt_id] at hgv
    exact hgv

/-- A homomorphism `u : H ⟶ G` is central if its values commute with all points of `G`. -/
def IsCentralHom {S : Scheme.{u}} {H G : Grp (Over S)} (u : H ⟶ G) : Prop :=
  ∀ ⦃T : Over S⦄ (h : T ⟶ H.X) (g : T ⟶ G.X), Commute g (h ≫ u.hom.hom)

/-- Every homomorphism to a commutative group is central. -/
lemma isCentralHom_of_isCommMonObj {S : Scheme.{u}} {H G : Grp (Over S)} [IsCommMonObj G.X] (u : H ⟶ G) :
    IsCentralHom u := fun _ _ _ ↦ mul_comm _ _

/-- IX.3.4: let `H` be a group of multiplicative type over `S = Spec R`, let `G` be any group scheme over `S`, and let `J` be a
nilpotent ideal of `R`. If `u, v : H ⟶ G` are equal over `S₀` and `u` is central, then `u = v`. -/
theorem eq_of_isCentralHom (hH : IsMultiplicativeType H) (hJ : IsNilpotent J) {u v : H ⟶ G} (hu : IsCentralHom u)
    (huv : (GroupScheme.baseChange (specBase R (R ⧸ J))).map u = (GroupScheme.baseChange (specBase R (R ⧸ J))).map v) :
    u = v := by
  have := hH.isAffineHom
  obtain ⟨n, hn⟩ := hJ
  obtain ⟨A, _, _, ⟨e⟩⟩ := exists_specGrp_iso H
  obtain ⟨I, hI⟩ := exists_isInvariantIntegral (hH.of_iso e.symm)
  have hred : pt (algPoints G.X) (red J A) (homPt (e.inv ≫ u)) = pt (algPoints G.X) (red J A) (homPt (e.inv ≫ v)) :=
    pt_red_eq_of_baseChange_eq J (by rw [Functor.map_comp, Functor.map_comp, huv])
  have h := eq_of_central_of_pow_le hI (isGluing_algPoints G.X) (isHomPoint_homPt (e.inv ≫ u) ⊥)
    (isHomPoint_homPt (e.inv ≫ v) ⊥) (fun B _ _ φ g ↦ by
      rw [pt_pt]
      exact hu (ptHom (G := (specGrp R A).X) (specPt (φ.comp (red ⊥ A))) ≫ e.inv.hom.hom) g)
    (by rw [pt_pt, pt_pt]; exact hred) n ⊥ (by rw [pow_succ, hn]; simp) bot_le
  have h' := congrArg (pt (algPoints G.X) (unBot A)) h
  rw [trans_self, pt_id, pt_id, pt_pt, pt_pt, unBot_comp_red, pt_id, pt_id] at h'
  rw [← cancel_epi e.inv]
  exact Grp.hom_ext _ _ h'

/-- IX.3.5: let `H` be a group of multiplicative type over `S = Spec R`, let `G` be any group scheme over `S`, and let `J` be a
nilpotent ideal of `R`. A homomorphism `u : H ⟶ G` which is trivial over `S₀` is trivial. -/
theorem eq_one_of_baseChange_eq_one (hH : IsMultiplicativeType H) (hJ : IsNilpotent J) {u : H ⟶ G}
    (hu : ((GroupScheme.baseChange (specBase R (R ⧸ J))).map u).hom.hom = 1) : u.hom.hom = 1 := by
  let o : H ⟶ G := Grp.ofHom (A := H.X) (B := G.X) (toUnit H.X ≫ η[G.X])
  have ho : o.hom.hom = 1 := rfl
  have hc : IsCentralHom o := fun T h g ↦ by
    rw [ho, MonObj.comp_one]
    exact Commute.one_right g
  have key := eq_of_isCentralHom hH hJ hc (v := u) (Grp.hom_ext _ _ (by
    rw [hu]
    change (Over.pullback (specBase R (R ⧸ J))).map (1 : H.X ⟶ G.X) = 1
    exact Functor.map_one (F := Over.pullback (specBase R (R ⧸ J)))))
  rw [← key, ho]

/-- IX.3.6: let `H` be a group of multiplicative type over `S = Spec R`, let `G` be a smooth group scheme over `S`, and let `J`
be a nilpotent ideal of `R`. Every homomorphism `u₀ : H_{S₀} ⟶ G_{S₀}` over `S₀ = Spec (R / J)` lifts to a homomorphism
`u : H ⟶ G`. (Two liftings are conjugate, by `exists_conj_of_smooth`.) -/
theorem exists_hom_of_smooth (hH : IsMultiplicativeType H) [Smooth G.X.hom] (hJ : IsNilpotent J)
    (u₀ : (GroupScheme.baseChange (specBase R (R ⧸ J))).obj H ⟶ (GroupScheme.baseChange (specBase R (R ⧸ J))).obj G) :
    ∃ u : H ⟶ G, (GroupScheme.baseChange (specBase R (R ⧸ J))).map u = u₀ := by
  have := hH.isAffineHom
  obtain ⟨n, hn⟩ := hJ
  obtain ⟨A, _, _, ⟨e⟩⟩ := exists_specGrp_iso H
  obtain ⟨I, hI⟩ := exists_isInvariantIntegral (hH.of_iso e.symm)
  let v₀ := (GroupScheme.baseChange (specBase R (R ⧸ J))).map e.inv ≫ u₀
  obtain ⟨u, hu, hu'⟩ := exists_hom_of_pow_le hI (isGluing_algPoints G.X) (isSmoothPoints_of_smooth G.X)
    (isHomPoint_pointsMap J v₀) n ⊥ (by rw [pow_succ, hn]; simp) bot_le
  obtain ⟨v, hv⟩ := exists_hom_of_isHomPoint u hu
  have key := baseChange_map_eq_of_pt J v₀ v (by
    rw [hv, ← hu', pt_pt]
    congr 2
    refine AlgHom.ext fun x ↦ ?_
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    rfl)
  refine ⟨e.hom ≫ v, ?_⟩
  rw [Functor.map_comp, key, ← Category.assoc, ← Functor.map_comp, e.hom_inv_id, CategoryTheory.Functor.map_id,
    Category.id_comp]

end Theorems

end SGA.SGA3.ExposeIX
