/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.GroupScheme.LieAffine
import SGA.Foundations.GroupScheme.LieConstructions
import SGA.Foundations.GroupScheme.LieScheme

/-!
# The Lie algebra of an affine group scheme

Let `A` be a commutative Hopf algebra over `R` and `G = Spec A` its group scheme over `Spec R`.

* `LieAffineScheme.pointsIso`: the points of `G` on a scheme `T` over `Spec R` are the
  homomorphisms of algebras `A → Γ(T, 𝒪_T)`, with the convolution product.
* `LieAffineScheme.lieEquiv`: so `Lie(G)(T)` is the module of derivations at the unit with values in
  `Γ(T, 𝒪_T)`, and the bracket is the commutator of the convolution product
  (`LieAffineScheme.lieEquiv_bracket`).
* `LieAffineScheme.lieEquivInvariant`: for `T = Spec R`, `x ↦ -d_x` is a bijection to the right
  invariant derivations of `A` that respects sums, multiples and brackets (SGA 3 II 4.11).

## References

* SGA 3, Exposé II, 4.11.
-/

universe u

open CategoryTheory Limits Opposite MonoidalCategory CartesianMonoidalCategory WithConv

namespace AlgebraicGeometry

open SquareZero

namespace LieAffineScheme

variable (R A : Type u) [CommRing R] [CommRing A] [HopfAlgebra R A]

/-- Functions on schemes over `Spec R` form algebras over `R`. -/
noncomputable instance : OverRing R (structureRing (Spec (.of R))) where
  algebra U := U.unop.hom.toRingHom.toAlgebra
  map_algebraMap {U V} f r := by
    change f.unop.left.appTop.hom (U.unop.hom.toRingHom r) = V.unop.hom.toRingHom r
    have := congr(Scheme.Hom.toRingHom $(Over.w f.unop) r)
    rw [Scheme.Hom.toRingHom_comp] at this
    exact this

lemma algebraMap_eq (T : Over (Spec (.of R))) (r : R) :
    algebraMap R ((structureRing (Spec (.of R))).obj (op T)) r = T.hom.toRingHom r := rfl

/-- The affine group scheme of a Hopf algebra. -/
noncomputable abbrev group : Over (Spec (.of R)) := (Spec (.of A)).asOver (Spec (.of R))

variable {R A}
variable {T T' : Over (Spec (.of R))}

/-- The homomorphism of algebras `A → Γ(T, 𝒪_T)` defined by a point of `Spec A`. -/
noncomputable def toAlgHom (φ : T ⟶ group R A) :
    A →ₐ[R] (structureRing (Spec (.of R))).obj (op T) where
  __ := (Scheme.Hom.toRingHom (A := .of A) φ.left)
  commutes' r := by
    have := congr(Scheme.Hom.toRingHom (A := .of R) $(Over.w φ) r)
    refine Eq.trans ?_ this
    exact congr($(Scheme.Hom.toRingHom_comp_specMap (A := .of A) φ.left
      (CommRingCat.ofHom (algebraMap R A))) r).symm

lemma toAlgHom_apply (φ : T ⟶ group R A) (a : A) :
    toAlgHom φ a = Scheme.Hom.toRingHom (A := .of A) φ.left a := rfl

/-- Points of `Spec A` are homomorphisms of algebras. -/
lemma toAlgHom_bijective : Function.Bijective (toAlgHom (R := R) (A := A) (T := T)) := by
  refine ⟨fun φ ψ h ↦ ?_, fun f ↦ ?_⟩
  · ext1
    exact Scheme.Hom.toRingHom_injective (A := .of A) (RingHom.ext fun a ↦ congr($h a))
  · let f' : A →+* Γ(T.left, ⊤) := f.toRingHom
    let g : T.left ⟶ Spec (.of A) := T.left.toSpecΓ ≫ Spec.map (CommRingCat.ofHom f')
    have hg : g.toRingHom = f' := Scheme.Hom.toRingHom_toSpecΓ_comp _
    refine ⟨Over.homMk g (Scheme.Hom.toRingHom_injective (A := .of R) ?_), AlgHom.ext fun a ↦ ?_⟩
    · refine (Scheme.Hom.toRingHom_comp_specMap (A := .of A) g
        (CommRingCat.ofHom (algebraMap R A))).trans ?_
      rw [hg]
      ext r
      exact f.commutes r
    · exact congr($hg a)

/-- The product of points corresponds to the convolution product. -/
lemma toAlgHom_mul (φ ψ : (yonedaGrpObj (group R A)).obj (op T)) :
    toConv (toAlgHom (T := T) (R := R) (A := A) (φ * ψ)) =
      toConv (toAlgHom (T := T) (R := R) (A := A) φ) * toConv (toAlgHom ψ) := by
  let φ' : T ⟶ group R A := φ
  let ψ' : T ⟶ group R A := ψ
  let l : T.left ⟶ pullback (Spec.map (CommRingCat.ofHom (algebraMap R A)))
    (Spec.map (CommRingCat.ofHom (algebraMap R A))) := (lift φ' ψ').left
  have h₁ : (l ≫ (pullbackSpecIso R A A).hom) ≫ Spec.map (CommRingCat.ofHom
      Algebra.TensorProduct.includeLeftRingHom) = φ'.left := by
    rw [Category.assoc, pullbackSpecIso_hom_fst]
    exact congr($(lift_fst φ' ψ').left)
  have h₂ : (l ≫ (pullbackSpecIso R A A).hom) ≫ Spec.map (CommRingCat.ofHom
      (RingHomClass.toRingHom Algebra.TensorProduct.includeRight)) = ψ'.left := by
    rw [Category.assoc, pullbackSpecIso_hom_snd]
    exact congr($(lift_snd φ' ψ').left)
  have h : (show T ⟶ group R A from φ * ψ).left = (l ≫ (pullbackSpecIso R A A).hom) ≫
      Spec.map (CommRingCat.ofHom (Bialgebra.comulAlgHom R A).toRingHom) :=
    (Category.assoc _ _ _).symm
  refine WithConv.ofConv_injective (AlgHom.ext fun a ↦ ?_)
  let r := Coalgebra.Repr.arbitrary R a
  have key : Scheme.Hom.toRingHom (A := .of A) (show T ⟶ group R A from φ * ψ).left a =
      ∑ i ∈ r.index, Scheme.Hom.toRingHom (A := .of A) φ'.left (r.left i) *
        Scheme.Hom.toRingHom (A := .of A) ψ'.left (r.right i) := by
    rw [h, ← h₁, ← h₂, Scheme.Hom.toRingHom_comp_specMap, Scheme.Hom.toRingHom_comp_specMap,
      Scheme.Hom.toRingHom_comp_specMap]
    simp only [CommRingCat.hom_ofHom, RingHom.comp_apply, ← map_mul, ← map_sum]
    congr 1
    refine r.eq.symm.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
    simp
  refine key.trans ?_
  have hr := r.convMul_apply (toConv (toAlgHom φ').toLinearMap) (toConv (toAlgHom ψ').toLinearMap)
  have hm := congr(($(AlgHom.toLinearMap_convMul (toConv (toAlgHom φ'))
    (toConv (toAlgHom ψ')))).ofConv a)
  exact (hm.trans hr).symm

/-- The point of the group functor of `A` defined by a point of `Spec A`. -/
noncomputable def toPoint (φ : T ⟶ group R A) :
    (affinePoints R A (structureRing (Spec (.of R)))).obj (op T) :=
  AffineLie.ofRingMap (toAlgHom φ)

lemma ringMap_toPoint (φ : T ⟶ group R A) : AffineLie.ringMap (toPoint φ) = toAlgHom φ := rfl

lemma toPoint_bijective : Function.Bijective (toPoint (R := R) (A := A) (T := T)) := by
  refine ⟨fun φ ψ h ↦ toAlgHom_bijective.1 (congrArg AffineLie.ringMap h), fun f ↦ ?_⟩
  obtain ⟨φ, hφ⟩ := toAlgHom_bijective.2 (AffineLie.ringMap f)
  exact ⟨φ, AffineLie.ringMap_injective hφ⟩

/-- The points of `Spec A` on `T` are the homomorphisms of algebras `A → Γ(T, 𝒪_T)`, as groups. -/
noncomputable def pointsEquiv (T : Over (Spec (.of R))) : (yonedaGrpObj (group R A)).obj (op T) ≃*
    (affinePoints R A (structureRing (Spec (.of R)))).obj (op T) where
  __ := Equiv.ofBijective (toPoint (R := R) (A := A) (T := T)) toPoint_bijective
  map_mul' φ ψ := toAlgHom_mul φ ψ

lemma toPoint_comp (f : T' ⟶ T) (φ : T ⟶ group R A) :
    toPoint (f ≫ φ) =
      gres (affinePoints R A (structureRing (Spec (.of R)))) f (toPoint φ) := by
  refine AffineLie.ringMap_injective (AlgHom.ext fun a ↦ ?_)
  exact congr($(Scheme.Hom.toRingHom_comp (A := .of A) f.left φ.left) a)

/-- The points of `Spec A` as a group functor. -/
noncomputable def pointsIso :
    yonedaGrpObj (group R A) ≅ affinePoints R A (structureRing (Spec (.of R))) :=
  NatIso.ofComponents (fun U ↦ (pointsEquiv U.unop).toGrpIso) (fun f ↦
    GrpCat.hom_ext (MonoidHom.ext fun φ ↦ toPoint_comp f.unop φ))

/-- The group functor of a Hopf algebra is represented by `Spec A`. -/
noncomputable def representableBy :
    (affinePoints R A (structureRing (Spec (.of R))) ⋙ forget GrpCat).RepresentableBy
      (group R A) where
  homEquiv {T} := (pointsEquiv T).toEquiv
  homEquiv_comp f φ := toPoint_comp f φ

instance : VeryGoodGroup (structureRing (Spec (.of R)))
    (affinePoints R A (structureRing (Spec (.of R)))) :=
  veryGoodGroup_of_representableBy representableBy

/-- `Lie(G)(T)` for `G = Spec A`, as derivations at the unit with values in `Γ(T, 𝒪_T)`. -/
noncomputable def lieEquiv :
    Lie (structureRing (Spec (.of R))) (yonedaGrpObj (group R A)) T
      ((structureRing (Spec (.of R))).obj (op T)) ≃ₗ[(structureRing (Spec (.of R))).obj (op T)]
    pointDerivations R A ((structureRing (Spec (.of R))).obj (op T)) :=
  (Lie.mapEquiv pointsIso).trans AffineLie.lieEquiv

lemma lieEquiv_apply (x : Lie (structureRing (Spec (.of R))) (yonedaGrpObj (group R A)) T
      ((structureRing (Spec (.of R))).obj (op T))) :
    lieEquiv x = AffineLie.pointDerivation (Lie.mapHom pointsIso.hom x) := rfl

/-- The bracket of `Lie(Spec A)` is the commutator of the convolution product. -/
theorem lieEquiv_bracket (x y : Lie (structureRing (Spec (.of R))) (yonedaGrpObj (group R A)) T
      ((structureRing (Spec (.of R))).obj (op T))) :
    (lieEquiv ⁅x, y⁆).1 = (toConv (lieEquiv x).1 * toConv (lieEquiv y).1 -
      toConv (lieEquiv y).1 * toConv (lieEquiv x).1).ofConv := by
  rw [lieEquiv_apply, lieEquiv_apply, lieEquiv_apply, Lie.mapHom_bracket,
    AffineLie.pointDerivation_bracket]

/-- The base `Spec R`, as a scheme over itself. -/
noncomputable abbrev base (R : Type u) [CommRing R] : Over (Spec (.of R)) :=
  Over.mk (𝟙 (Spec (.of R)))

/-- The functions on `Spec R` are `R`. -/
noncomputable def baseRingEquiv (R : Type u) [CommRing R] :
    R ≃ₐ[R] (structureRing (Spec (.of R))).obj (op (base R)) :=
  .ofBijective (Algebra.ofId _ _) (by
    have h (r : R) : algebraMap R ((structureRing (Spec (.of R))).obj (op (base R))) r =
        (Scheme.ΓSpecIso (.of R)).inv r := by
      rw [algebraMap_eq]
      change ((Scheme.ΓSpecIso (.of R)).inv ≫ Scheme.Hom.appTop (𝟙 (Spec (.of R)))) r = _
      rw [Scheme.Hom.id_appTop, Category.comp_id]
    change Function.Bijective (algebraMap R ((structureRing (Spec (.of R))).obj (op (base R))))
    rw [funext h]
    exact ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of R)).inv)

/-- For `G = Spec A` over `Spec R`, the map `x ↦ -d_x` is a bijection from `Lie(G)(Spec R)` to the
right invariant derivations of `A` (SGA 3 II 4.11). -/
noncomputable def lieEquivInvariant :
    Lie (structureRing (Spec (.of R))) (yonedaGrpObj (group R A)) (base R)
      ((structureRing (Spec (.of R))).obj (op (base R))) ≃+ rightInvariantDerivations R A :=
  ((lieEquiv.toAddEquiv.trans (AffineLie.pointDerivationsBase _ (baseRingEquiv R))).trans
    pointDerivationEquiv.toAddEquiv).trans (AddEquiv.neg _)

lemma lieEquivInvariant_apply (x : Lie (structureRing (Spec (.of R))) (yonedaGrpObj (group R A))
      (base R) ((structureRing (Spec (.of R))).obj (op (base R)))) :
    lieEquivInvariant x =
      AffineLie.lieEquivInvariant (baseRingEquiv R) (Lie.mapHom pointsIso.hom x) := rfl

/-- `x ↦ -d_x` is linear over `R`. -/
lemma lieEquivInvariant_smul (r : R) (x : Lie (structureRing (Spec (.of R)))
      (yonedaGrpObj (group R A)) (base R) ((structureRing (Spec (.of R))).obj (op (base R)))) :
    lieEquivInvariant (baseRingEquiv R r • x) = r • lieEquivInvariant x := by
  rw [lieEquivInvariant_apply, lieEquivInvariant_apply,
    ← AffineLie.lieEquivInvariant_smul (baseRingEquiv R) r]
  congr 1

/-- `x ↦ -d_x` respects brackets (SGA 3 II 4.11, 4.11.1). -/
theorem lieEquivInvariant_bracket (x y : Lie (structureRing (Spec (.of R)))
      (yonedaGrpObj (group R A)) (base R) ((structureRing (Spec (.of R))).obj (op (base R)))) :
    lieEquivInvariant ⁅x, y⁆ = ⁅lieEquivInvariant x, lieEquivInvariant y⁆ := by
  rw [lieEquivInvariant_apply, lieEquivInvariant_apply, lieEquivInvariant_apply,
    Lie.mapHom_bracket, AffineLie.lieEquivInvariant_bracket]

end LieAffineScheme

end AlgebraicGeometry
