/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.GroupScheme.Diagonalizable
import SGA.Foundations.GroupScheme.IntegralLifting
import SGA.Foundations.GroupScheme.InvariantIntegralCohomology
import SGA.Foundations.GroupScheme.PushoutLocal

/-!
# The points of a group scheme with values in algebras

Let `G` be a group scheme over `Spec R`.

* `GroupScheme.algPoints G`: the functor `C ↦ G(C)` from commutative `R`-algebras to groups.
* `GroupScheme.isGluing_algPoints`: it sends fibre products of rings `C₁ ×_{C₀} C₂`, with `C₁ → C₀` surjective, to fibre
  products (Stacks 0ET0).
* `GroupScheme.homOfPoint`: if `A` is a Hopf algebra, a homomorphism `Spec A ⟶ G` is the same as a point `u ∈ G(A)` with
  `Δ(u) = i₁(u) i₂(u)` in `G(A ⊗ A)`.
-/

universe u

open CategoryTheory Limits Opposite MonoidalCategory CartesianMonoidalCategory MonObj
open scoped TensorProduct

namespace AlgebraicGeometry.GroupScheme

variable {R : Type u} [CommRing R] (G : Over (Spec (.of R))) [GrpObj G]

/-- The functor `C ↦ G(C)` from commutative `R`-algebras to groups. -/
noncomputable def algPoints : CommAlgCat.{u} R ⥤ GrpCat.{u} :=
  opOp _ ⋙ (algSpec (.of R)).op ⋙ yonedaGrpObj G

variable {C D : Type u} [CommRing C] [Algebra R C] [CommRing D] [Algebra R D]

lemma algPoints_obj : ((algPoints G).obj (CommAlgCat.of R C) : Type u) =
    ((Spec (.of C)).asOver (Spec (.of R)) ⟶ G) := rfl

variable {G}

/-- A point of `G` with values in `C`, as a morphism of schemes. -/
abbrev ptHom (x : GroupPoints.Pt (algPoints G) C) : (Spec (.of C)).asOver (Spec (.of R)) ⟶ G := x

/-- A point of `G` with values in `C`, as a morphism of schemes. -/
noncomputable def ptLeft (x : GroupPoints.Pt (algPoints G) C) : Spec (.of C) ⟶ G.left := (ptHom x).left

lemma ptLeft_pt (φ : C →ₐ[R] D) (x : GroupPoints.Pt (algPoints G) C) :
    ptLeft (GroupPoints.pt (algPoints G) φ x) = Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ ptLeft x := rfl

lemma ptHom_mul (x y : GroupPoints.Pt (algPoints G) C) : ptHom (x * y) = ptHom x * ptHom y := rfl

lemma ptHom_ext {x y : GroupPoints.Pt (algPoints G) C} (h : ptLeft x = ptLeft y) : x = y :=
  Over.OverMorphism.ext h

/-- The point defined by a morphism of schemes over `Spec R`. -/
noncomputable def mkPt (l : Spec (.of C) ⟶ G.left) (h : l ≫ G.hom = Spec.map (CommRingCat.ofHom (algebraMap R C))) :
    GroupPoints.Pt (algPoints G) C :=
  (Over.homMk l h : (Spec (.of C)).asOver (Spec (.of R)) ⟶ G)

lemma ptLeft_mkPt (l : Spec (.of C) ⟶ G.left) (h : l ≫ G.hom = Spec.map (CommRingCat.ofHom (algebraMap R C))) :
    ptLeft (mkPt l h) = l := rfl

lemma ptLeft_comp (x : GroupPoints.Pt (algPoints G) C) :
    ptLeft x ≫ G.hom = Spec.map (CommRingCat.ofHom (algebraMap R C)) := Over.w (ptHom x)

variable (G) in
/-- The functor of points of a group scheme sends fibre products of rings, with one of the two maps surjective, to fibre
products. -/
theorem isGluing_algPoints : GroupPoints.IsGluing (algPoints G) := by
  intro C₀ C₁ C₂ _ _ _ _ _ _ f₁ f₂ hf₁
  let j₁ := CommRingCat.ofHom (GroupPoints.fibreFst f₁ f₂).toRingHom
  let j₂ := CommRingCat.ofHom (GroupPoints.fibreSnd f₁ f₂).toRingHom
  have hw : j₂ ≫ CommRingCat.ofHom f₂.toRingHom = j₁ ≫ CommRingCat.ofHom f₁.toRingHom := by
    ext z
    exact z.2.symm
  have hP : IsPullback j₂ j₁ (CommRingCat.ofHom f₂.toRingHom) (CommRingCat.ofHom f₁.toRingHom) := by
    refine IsPullback.of_map (forget CommRingCat) hw ?_
    rw [Types.isPullback_iff]
    refine ⟨?_, ?_, ?_⟩
    · rw [← Functor.map_comp, ← Functor.map_comp, hw]
    · intro a b hab
      exact Subtype.ext (Prod.ext hab.2 hab.1)
    · intro b a hab
      exact ⟨⟨(a, b), hab.symm⟩, rfl, rfl⟩
  have key : IsPushout (Spec.map (CommRingCat.ofHom f₁.toRingHom)) (Spec.map (CommRingCat.ofHom f₂.toRingHom))
      (Spec.map j₁) (Spec.map j₂) := Stacks.Pushout.isPushout_spec_map_of_isPullback_of_surjective _ _ _ _ hP hf₁
  have e₁ : CommRingCat.ofHom (algebraMap R (GroupPoints.fibre f₁ f₂)) ≫ j₁ = CommRingCat.ofHom (algebraMap R C₁) := rfl
  have e₂ : CommRingCat.ofHom (algebraMap R (GroupPoints.fibre f₁ f₂)) ≫ j₂ = CommRingCat.ofHom (algebraMap R C₂) := rfl
  refine ⟨fun x y h₁ h₂ ↦ ptHom_ext (key.hom_ext ?_ ?_), fun x₁ x₂ h ↦ ?_⟩
  · exact (ptLeft_pt _ x).symm.trans ((congrArg ptLeft h₁).trans (ptLeft_pt _ y))
  · exact (ptLeft_pt _ x).symm.trans ((congrArg ptLeft h₂).trans (ptLeft_pt _ y))
  · have h' : Spec.map (CommRingCat.ofHom f₁.toRingHom) ≫ ptLeft x₁ =
        Spec.map (CommRingCat.ofHom f₂.toRingHom) ≫ ptLeft x₂ :=
      (ptLeft_pt f₁ x₁).symm.trans ((congrArg ptLeft h).trans (ptLeft_pt f₂ x₂))
    obtain ⟨l, hl₁, hl₂⟩ : ∃ l : Spec (CommRingCat.of (GroupPoints.fibre f₁ f₂)) ⟶ G.left,
        Spec.map j₁ ≫ l = ptLeft x₁ ∧ Spec.map j₂ ≫ l = ptLeft x₂ :=
      ⟨key.desc _ _ h', key.inl_desc _ _ _, key.inr_desc _ _ _⟩
    have hl : l ≫ G.hom = Spec.map (CommRingCat.ofHom (algebraMap R (GroupPoints.fibre f₁ f₂))) := by
      refine key.hom_ext ?_ ?_
      · rw [reassoc_of% hl₁, ptLeft_comp, ← Spec.map_comp, e₁]
      · rw [reassoc_of% hl₂, ptLeft_comp, ← Spec.map_comp, e₂]
    refine ⟨mkPt l hl, ptHom_ext ?_, ptHom_ext ?_⟩
    · rw [ptLeft_pt, ptLeft_mkPt]
      exact hl₁
    · rw [ptLeft_pt, ptLeft_mkPt]
      exact hl₂

section Homomorphisms

variable {A : Type u} [CommRing A] [HopfAlgebra R A]

open Algebra.TensorProduct

/-- The projection of `Spec A × Spec A` on the first factor, as a point of `Spec A` with values in `A ⊗ A`. -/
lemma homOfPoint_aux : (Spec.mapMulEquiv (R := R) (S := A) (T := A ⊗[R] A))
    (WithConv.toConv (Bialgebra.comulAlgHom R A)) = (Spec.mapMulEquiv (WithConv.toConv includeLeft)) *
      (Spec.mapMulEquiv (WithConv.toConv includeRight)) := by
  rw [← map_mul]
  exact congrArg _ (congrArg WithConv.toConv (IsInvariantIntegral.ptL_mul_ptR (R := R) (A := A))).symm

/-- A homomorphism `Spec A ⟶ G` defines a point `u ∈ G(A)` with `Δ(u) = i₁(u) i₂(u)`. -/
lemma pt_comul_of_isMonHom (u : (Spec (.of A)).asOver (Spec (.of R)) ⟶ G) [IsMonHom u] :
    GroupPoints.pt (algPoints G) (Bialgebra.comulAlgHom R A) u =
      GroupPoints.pt (algPoints G) includeLeft u * GroupPoints.pt (algPoints G) includeRight u := by
  have h := congrArg (· ≫ u) (homOfPoint_aux (R := R) (A := A))
  refine Eq.trans ?_ (h.trans (MonObj.mul_comp _ _ u))
  rfl

/-- The isomorphism from the spectrum of `A ⊗ A` to the product of two copies of `Spec A`. -/
noncomputable def specTensorHom : (Spec (.of (A ⊗[R] A))).asOver (Spec (.of R)) ⟶
    (Spec (.of A)).asOver (Spec (.of R)) ⊗ (Spec (.of A)).asOver (Spec (.of R)) :=
  lift (Spec.mapMulEquiv (WithConv.toConv includeLeft)) (Spec.mapMulEquiv (WithConv.toConv includeRight))

instance : IsIso (specTensorHom (R := R) (A := A)) := by
  have h : (specTensorHom (R := R) (A := A)).left = (pullbackSpecIso R A A).inv := by
    refine pullback.hom_ext ?_ ?_
    · refine Eq.trans ?_ (pullbackSpecIso_inv_fst R A A).symm
      exact congr($(lift_fst (Spec.mapMulEquiv (R := R) (WithConv.toConv (includeLeft : A →ₐ[R] A ⊗[R] A)))
        (Spec.mapMulEquiv (R := R) (WithConv.toConv (includeRight : A →ₐ[R] A ⊗[R] A)))).left)
    · refine Eq.trans ?_ (pullbackSpecIso_inv_snd R A A).symm
      exact congr($(lift_snd (Spec.mapMulEquiv (R := R) (WithConv.toConv (includeLeft : A →ₐ[R] A ⊗[R] A)))
        (Spec.mapMulEquiv (R := R) (WithConv.toConv (includeRight : A →ₐ[R] A ⊗[R] A)))).left)
  have : IsIso ((Over.forget _).map (specTensorHom (R := R) (A := A))) := by
    change IsIso (specTensorHom (R := R) (A := A)).left
    rw [h]
    exact (pullbackSpecIso R A A).isIso_inv
  exact isIso_of_reflects_iso _ (Over.forget _)

/-- A point `u ∈ G(A)` with `Δ(u) = i₁(u) i₂(u)` is a homomorphism `Spec A ⟶ G`. -/
lemma isMonHom_of_pt_comul (u : (Spec (.of A)).asOver (Spec (.of R)) ⟶ G)
    (h : GroupPoints.pt (algPoints G) (Bialgebra.comulAlgHom R A) u =
      GroupPoints.pt (algPoints G) includeLeft u * GroupPoints.pt (algPoints G) includeRight u) : IsMonHom u := by
  let x₁ : (Spec (.of (A ⊗[R] A))).asOver (Spec (.of R)) ⟶ (Spec (.of A)).asOver (Spec (.of R)) :=
    Spec.mapMulEquiv (R := R) (WithConv.toConv (includeLeft : A →ₐ[R] A ⊗[R] A))
  let x₂ : (Spec (.of (A ⊗[R] A))).asOver (Spec (.of R)) ⟶ (Spec (.of A)).asOver (Spec (.of R)) :=
    Spec.mapMulEquiv (R := R) (WithConv.toConv (includeRight : A →ₐ[R] A ⊗[R] A))
  have h' : (x₁ * x₂) ≫ u = (x₁ ≫ u) * (x₂ ≫ u) :=
    (congrArg (· ≫ u) (homOfPoint_aux (R := R) (A := A))).symm.trans h
  have hmul : μ ≫ u = (u ⊗ₘ u) ≫ μ := by
    rw [← cancel_epi (specTensorHom (R := R) (A := A))]
    have e₁ : specTensorHom (R := R) (A := A) ≫ μ ≫ u = (x₁ * x₂) ≫ u := (Category.assoc _ _ _).symm
    have e₂ : specTensorHom (R := R) (A := A) ≫ (u ⊗ₘ u) ≫ μ = (x₁ ≫ u) * (x₂ ≫ u) := by
      refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ μ) ?_)
      exact lift_map _ _ _ _
    rw [e₁, e₂, h']
  refine ⟨?_, hmul⟩
  let y : 𝟙_ (Over (Spec (.of R))) ⟶ G := η ≫ u
  have hy : y * y = y := by
    have e : (1 : 𝟙_ (Over (Spec (.of R))) ⟶ (Spec (.of A)).asOver (Spec (.of R))) = η := by
      rw [Hom.one_def, toUnit_unique (toUnit _) (𝟙 _), Category.id_comp]
    have e' : y = (1 * 1 : 𝟙_ (Over (Spec (.of R))) ⟶ (Spec (.of A)).asOver (Spec (.of R))) ≫ u := by
      rw [_root_.mul_one, e]
    have e'' : (1 * 1 : 𝟙_ (Over (Spec (.of R))) ⟶ (Spec (.of A)).asOver (Spec (.of R))) ≫ u = y * y := by
      rw [Hom.mul_def, Category.assoc, hmul, lift_map_assoc, e]
      rfl
    exact (e'.trans e'').symm
  have : y = 1 := mul_eq_left.mp hy
  refine this.trans ?_
  rw [Hom.one_def, toUnit_unique (toUnit _) (𝟙 _), Category.id_comp]

end Homomorphisms

end AlgebraicGeometry.GroupScheme
