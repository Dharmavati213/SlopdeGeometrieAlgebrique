/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import SGA.Foundations.LinearGroup.TorusConjugacy
import SGA.SGA3.ExposeXII.CartanSubgroups
import SGA.SGA3.ExposeXII.LinearPoints
import StacksFrontier.AlgebraicGeometry.Spaces.ReducedClosedSubspace

/-!
# SGA 3, Exposé XII, 1.0: Borel's theorem on maximal tori

* `maximalToriConjugateStatement`: two maximal tori of a smooth affine group over an algebraically closed field are conjugate. SGA 3 quotes this from the
  Chevalley seminar. The proof here is in `Foundations/LinearGroup`; it is done on points, for closed groups of matrices.
* `hom_ext_of_fieldPoints`: two morphisms from a reduced scheme to a separated scheme over an algebraically closed field are equal if they agree on the
  points with values in the field (everything is locally of finite type).

So all theorems of Exposé XII with the hypothesis `MaximalToriConjugateStatement` hold without it.
-/

set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory IsLocalRing
open MonObj SGA.SGA3.ExposeVIII SGA.SGA3.ExposeIX SGA.SGA3.ExposeX SGA.SGA3.ExposeXI GroupScheme

namespace SGA.SGA3.ExposeXII

variable {Ω : Type u} [Field Ω]

/-- Two morphisms from a reduced scheme to a separated scheme, locally of finite type over an algebraically closed field, are equal if they agree on the
points with values in the field. -/
lemma hom_ext_of_fieldPoints [IsAlgClosed Ω] {W X : Over (Spec (.of Ω))} [IsSeparated X.hom] [LocallyOfFiniteType X.hom] [IsReduced W.left]
    [LocallyOfFiniteType W.hom] {u v : W ⟶ X} (h : ∀ p : Over.mk (𝟙 (Spec (.of Ω))) ⟶ W, p ≫ u = p ≫ v) : u = v := by
  have hu : LocallyOfFiniteType (u.left ≫ X.hom) := by
    rw [Over.w u]
    infer_instance
  refine Over.OverMorphism.ext (ext_of_apply_eq X.hom Set.univ isOpen_univ.isLocallyClosed dense_univ (fun x _ hx ↦ ?_)
    ((Over.w u).trans (Over.w v).symm))
  let p : Over.mk (𝟙 (Spec (.of Ω))) ⟶ W := Over.homMk (pointOfClosedPoint W.hom x hx) (pointOfClosedPoint_comp W.hom x hx)
  have h1 : p.left ≫ u.left = p.left ≫ v.left := congrArg CommaMorphism.left (h p)
  have h2 := congrArg (fun q : Spec (.of Ω) ⟶ X.left ↦ q (closedPoint Ω)) h1
  have h3 : p.left (closedPoint Ω) = x := pointOfClosedPoint_apply W.hom x hx _
  rw [← h3]
  exact h2

/-- The point `Spec Ω` in two spellings. -/
noncomputable def fieldOverIso : ExposeXI.specOver Ω Ω ≅ Over.mk (𝟙 (Spec (.of Ω))) := Over.isoMk (Iso.refl _) (by
  change 𝟙 _ ≫ 𝟙 _ = Spec.map (CommRingCat.ofHom (algebraMap Ω Ω))
  rw [Category.id_comp, Algebra.algebraMap_self]
  exact (Spec.map_id _).symm)

/-- Maps to the point `Spec Ω` are unique. -/
lemma fieldPoint_hom_ext {Z : Over (Spec (.of Ω))} (f g : Z ⟶ Over.mk (𝟙 (Spec (.of Ω)))) : f = g := Over.OverMorphism.ext (by
  have h1 := Over.w f
  have h2 := Over.w g
  change f.left ≫ 𝟙 _ = _ at h1
  change g.left ≫ 𝟙 _ = _ at h2
  rw [Category.comp_id] at h1 h2
  rw [h1, h2])

section Points

variable {G : Grp (Over (Spec (.of Ω)))} {C : Type u} [CommRing C] [HopfAlgebra Ω C] (eG : G ≅ specGrp Ω C)

/-- The points of `G` with values in the field, as points of `Spec C`. -/
noncomputable def fieldPointsHom : FieldPoints Ω C →* (Over.mk (𝟙 (Spec (.of Ω))) ⟶ G.X) :=
  MonoidHom.mk' (fun p ↦ fieldOverIso.inv ≫ p ≫ eG.inv.hom.hom) fun p q ↦ by
    rw [MonObj.mul_comp, MonObj.comp_mul]

lemma fieldPointsHom_apply (p : FieldPoints Ω C) : fieldPointsHom eG p = fieldOverIso.inv ≫ p ≫ eG.inv.hom.hom := rfl

/-- Every map of algebras `Ω[ℤ ^ r] → Ω` is the evaluation at a point of the torus. -/
lemma exists_torusEval_eq {r : ℕ} (x : MonoidAlgebra Ω (TorusChar.{u} r) →ₐ[Ω] Ω) : ∃ t : Fin r → Ωˣ, torusEval t = x := by
  classical
  let χ : TorusChar.{u} r →* Ωˣ := ((x : MonoidAlgebra Ω (TorusChar.{u} r) →* Ω).comp (MonoidAlgebra.of Ω (TorusChar.{u} r))).toHomUnits
  have hχ (m : TorusChar.{u} r) : (χ m : Ω) = x (MonoidAlgebra.single m 1) := rfl
  let ε (c : Fin r) : TorusChar.{u} r := Multiplicative.ofAdd (Pi.single ⟨c⟩ 1)
  refine ⟨fun c ↦ χ (ε c), ?_⟩
  have h1 : torusChar (fun c ↦ χ (ε c)) = χ := MonoidHom.ext fun m ↦ by
    have h2 : m = ∏ c, ε c ^ m.toAdd ⟨c⟩ := by
      refine Multiplicative.toAdd.injective (funext fun i ↦ ?_)
      rw [toAdd_prod, Finset.sum_apply, Finset.sum_eq_single i.down]
      · simp [ε]
      · intro c _ hc
        have h3 : i ≠ ⟨c⟩ := fun h ↦ hc (by rw [h])
        simp [ε, Pi.single_eq_of_ne h3]
      · exact fun h ↦ (h (Finset.mem_univ _)).elim
    conv_rhs => rw [h2, map_prod]
    change ∏ c : Fin r, χ (ε c) ^ m.toAdd ⟨c⟩ = _
    exact Finset.prod_congr rfl fun c _ ↦ (map_zpow χ _ _).symm
  refine algHom_ext_single fun m c ↦ ?_
  have h2 : MonoidAlgebra.single m c = c • MonoidAlgebra.single m (1 : Ω) := by rw [MonoidAlgebra.smul_single, smul_eq_mul, _root_.mul_one]
  rw [torusEval_single, h1, hχ, h2, map_smul, smul_eq_mul]

variable {r : ℕ} {H : Grp (Over (Spec (.of Ω)))} (i : specGrp Ω (MonoidAlgebra Ω (TorusChar.{u} r)) ≅ H)

/-- A homomorphism from a torus `H` to `G`, as a homomorphism from the spectrum of `Ω[ℤ ^ r]` to `Spec C`. -/
noncomputable def toDiagHom (φ : HomSections H G (Over.mk (𝟙 (Spec (.of Ω))))) : DiagHom (TorusChar.{u} r) C (ExposeXI.specOver Ω Ω) :=
  precompSections i.hom (postcompSections eG.hom (φ.res fieldOverIso.hom))

lemma toDiagHom_app (φ : HomSections H G (Over.mk (𝟙 (Spec (.of Ω))))) {Z : Over (Spec (.of Ω))} (f : Z ⟶ ExposeXI.specOver Ω Ω)
    (x : Z ⟶ (specGrp Ω (MonoidAlgebra Ω (TorusChar.{u} r))).X) :
    HomSections.app (toDiagHom eG i φ) f x = φ.app (f ≫ fieldOverIso.hom) (x ≫ i.hom.hom.hom) ≫ eG.hom.hom.hom := by
  rw [toDiagHom, precompSections_app, postcompSections_app, HomSections.res_app]

/-- The values of a homomorphism from a torus at the points with values in the field. -/
lemma exists_app_eq (φ : HomSections H G (Over.mk (𝟙 (Spec (.of Ω))))) (y : Over.mk (𝟙 (Spec (.of Ω))) ⟶ H.X) :
    ∃ t : Fin r → Ωˣ, φ.app (𝟙 _) y = fieldPointsHom eG (algPoint ((torusEval t).comp (coefHom (toDiagHom eG i φ)))) := by
  let y' : FieldPoints Ω (MonoidAlgebra Ω (TorusChar.{u} r)) := fieldOverIso.hom ≫ y ≫ i.inv.hom.hom
  obtain ⟨x, hx⟩ : ∃ x : MonoidAlgebra Ω (TorusChar.{u} r) →ₐ[Ω] Ω, specPt x = y' := exists_algPoint_eq y'
  obtain ⟨t, rfl⟩ := exists_torusEval_eq x
  refine ⟨t, ?_⟩
  have h1 := app_specHom_specPt (toDiagHom eG i φ) (torusEval t)
  have h2 : (torusEval t).comp (univAlg Ω (TorusChar.{u} r) Ω) = torusEval t := algHom_ext_single fun m c ↦
    congrArg (torusEval t) (mapCoef_single (R := Ω) (Algebra.ofId Ω Ω) m c)
  rw [h2, hx] at h1
  have hi : i.inv.hom.hom ≫ i.hom.hom.hom = 𝟙 _ := congr(($(i.inv_hom_id)).hom.hom)
  have hy' : y' ≫ i.hom.hom.hom = fieldOverIso.hom ≫ y := by
    rw [Category.assoc, Category.assoc, hi, Category.comp_id]
  have h4 := toDiagHom_app eG i φ (specHom ((torusEval t).comp (constAlg Ω (TorusChar.{u} r) Ω))) y'
  rw [hy', fieldPoint_hom_ext (_ ≫ fieldOverIso.hom) fieldOverIso.hom] at h4
  have h5 : φ.app fieldOverIso.hom (fieldOverIso.hom ≫ y) ≫ eG.hom.hom.hom = algPoint ((torusEval t).comp (coefHom (toDiagHom eG i φ))) :=
    h4.symm.trans h1
  have he : eG.hom.hom.hom ≫ eG.inv.hom.hom = 𝟙 _ := congr(($(eG.hom_inv_id)).hom.hom)
  have h6 : φ.app (𝟙 _) y = fieldOverIso.inv ≫ φ.app fieldOverIso.hom (fieldOverIso.hom ≫ y) := by
    rw [← φ.app_comp, Iso.inv_hom_id, Iso.inv_hom_id_assoc]
  rw [fieldPointsHom_apply, ← h5, Category.assoc, he, Category.comp_id, h6]

end Points

/-- Two homomorphisms from smooth groups to a separated group, over an algebraically closed field, which commute on the points with values in the field,
commute. -/
lemma commute_of_fieldPoints [IsAlgClosed Ω] {G H H' : Grp (Over (Spec (.of Ω)))} [IsSeparated G.X.hom] [LocallyOfFiniteType G.X.hom] [Smooth H.X.hom]
    [Smooth H'.X.hom] (φ : HomSections H G (Over.mk (𝟙 (Spec (.of Ω))))) (φ' : HomSections H' G (Over.mk (𝟙 (Spec (.of Ω)))))
    (h : ∀ y y', φ.app (𝟙 _) y * φ'.app (𝟙 _) y' = φ'.app (𝟙 _) y' * φ.app (𝟙 _) y) ⦃Z : Over (Spec (.of Ω))⦄
    (f : Z ⟶ Over.mk (𝟙 (Spec (.of Ω)))) (z : Z ⟶ H.X) (z' : Z ⟶ H'.X) : φ.app f z * φ'.app f z' = φ'.app f z' * φ.app f z := by
  let W : Over (Spec (.of Ω)) := H.X ⊗ H'.X
  have i1 : Smooth W.hom := inferInstanceAs (Smooth (pullback.fst H.X.hom H'.X.hom ≫ H.X.hom))
  have i2 : IsReduced W.left := isReduced_of_smooth W.hom
  let w : W ⟶ Over.mk (𝟙 (Spec (.of Ω))) := Over.homMk W.hom (Category.comp_id _)
  let a : W ⟶ H.X := fst H.X H'.X
  let a' : W ⟶ H'.X := snd H.X H'.X
  have key (Z : Over (Spec (.of Ω))) (p : Z ⟶ W) (f : Z ⟶ Over.mk (𝟙 (Spec (.of Ω)))) :
      p ≫ (φ.app w a * φ'.app w a') = φ.app f (p ≫ a) * φ'.app f (p ≫ a') := by
    rw [MonObj.comp_mul, ← φ.app_comp, ← φ'.app_comp, fieldPoint_hom_ext (p ≫ w) f]
  have key' (Z : Over (Spec (.of Ω))) (p : Z ⟶ W) (f : Z ⟶ Over.mk (𝟙 (Spec (.of Ω)))) :
      p ≫ (φ'.app w a' * φ.app w a) = φ'.app f (p ≫ a') * φ.app f (p ≫ a) := by
    rw [MonObj.comp_mul, ← φ.app_comp, ← φ'.app_comp, fieldPoint_hom_ext (p ≫ w) f]
  have huniv : φ.app w a * φ'.app w a' = φ'.app w a' * φ.app w a := hom_ext_of_fieldPoints fun p ↦ by
    rw [key _ p (𝟙 _), key' _ p (𝟙 _)]
    exact h _ _
  have h1 := key Z (lift z z') f
  have h2 := key' Z (lift z z') f
  have e1 : lift z z' ≫ a = z := lift_fst _ _
  have e2 : lift z z' ≫ a' = z' := lift_snd _ _
  rw [e1, e2] at h1 h2
  rw [← h1, ← h2, huniv]

/-- A subtorus over an algebraically closed field is the image of a homomorphism from `D(ℤ ^ r)`. -/
lemma exists_torusSections [IsAlgClosed Ω] {S : Scheme.{u}} {G : Grp (Over S)} {q : Spec (.of Ω) ⟶ S} {L : SubgroupSections G (Over.mk q)}
    (hL : IsTorusSubgroup L) : ∃ (r : ℕ) (φ : HomSections (Grp.mk (diagonalizableGroup S (TorusChar.{u} r))) G (Over.mk q)), L = imageSections φ := by
  obtain ⟨r, hr⟩ := hL.2 (closedPoint Ω)
  obtain ⟨M, _, _, φ, hφ, e⟩ := exists_imageSections_of_isAlgClosed hL.1
  have h1 : HasTypeAt L (closedPoint Ω) M := hasTypeAt_of_imageSections (𝟙 _) hφ ((SubgroupSections.res_id _).trans e) _
  obtain ⟨ε⟩ := h1.unique hr
  let i := diagonalizableGroupIsoOfMulEquiv S ε
  refine ⟨r, precompSections i.inv φ, e.trans (SubgroupSections.ext_mem fun Z f x ↦ ?_)⟩
  rw [mem_imageSections, mem_imageSections]
  have hi : i.hom.hom.hom ≫ i.inv.hom.hom = 𝟙 _ := congr(($(i.hom_inv_id)).hom.hom)
  constructor
  · rintro ⟨y, rfl⟩
    refine ⟨y ≫ i.hom.hom.hom, ?_⟩
    rw [precompSections_app, Category.assoc, hi, Category.comp_id]
  · rintro ⟨y, rfl⟩
    exact ⟨y ≫ i.inv.hom.hom, rfl⟩

/-- A torus over a field is smooth. -/
lemma smooth_torusChar (S : Scheme.{u}) (r : ℕ) : Smooth (diagonalizableGroup S (TorusChar.{u} r)).hom := smooth_diagonalizableGroup _ _ fun x ↦ by
  have hsub : Subsingleton (CommGroup.torsion (TorusChar.{u} r)) := ⟨fun m m' ↦ by
    have h1 (m : CommGroup.torsion (TorusChar.{u} r)) : (m : TorusChar.{u} r) = 1 := by
      obtain ⟨n, hn, hm⟩ := isOfFinOrder_iff_pow_eq_one.mp m.2
      refine Multiplicative.toAdd.injective (funext fun i ↦ ?_)
      have h2 : n • (m : TorusChar.{u} r).toAdd i = 0 := congrFun (congrArg Multiplicative.toAdd hm) i
      exact (smul_eq_zero.mp h2).resolve_left hn.ne'
    exact Subtype.ext ((h1 m).trans (h1 m').symm)⟩
  rw [Nat.card_of_subsingleton (1 : CommGroup.torsion (TorusChar.{u} r)), Nat.cast_one]
  exact one_ne_zero

/-- A relation between elements of a group can be checked after an injective homomorphism. -/
lemma mul_comm_of_commute_map {A B D : Type*} [Group A] [Group B] [Group D] {ρ : A →* B} (hρ : Function.Injective ρ) (κ : A →* D) {p x x' : A}
    (h : Commute (ρ p * ρ x * (ρ p)⁻¹) (ρ x')) : κ p * κ x * (κ p)⁻¹ * κ x' = κ x' * (κ p * κ x * (κ p)⁻¹) := by
  rw [← map_inv, ← map_mul, ← map_mul] at h
  have h1 : p * x * p⁻¹ * x' = x' * (p * x * p⁻¹) := hρ (by
    rw [map_mul ρ (p * x * p⁻¹), map_mul ρ x']
    exact h.eq)
  rw [← map_inv, ← map_mul, ← map_mul, ← map_mul, h1, map_mul]

/-- For two homomorphisms from tori to an affine group of finite type over an algebraically closed field, there is a point `g` of the group such that the
conjugate of the first homomorphism by `g` commutes with the second. -/
theorem exists_conjSections_commute [IsAlgClosed Ω] {G H H' : Grp (Over (Spec (.of Ω)))} [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    [Smooth H.X.hom] [Smooth H'.X.hom] {r r' : ℕ} (i : specGrp Ω (MonoidAlgebra Ω (TorusChar.{u} r)) ≅ H)
    (i' : specGrp Ω (MonoidAlgebra Ω (TorusChar.{u} r')) ≅ H') (φ : HomSections H G (Over.mk (𝟙 (Spec (.of Ω)))))
    (φ' : HomSections H' G (Over.mk (𝟙 (Spec (.of Ω))))) : ∃ g : Over.mk (𝟙 (Spec (.of Ω))) ⟶ G.X, ∀ ⦃Z : Over (Spec (.of Ω))⦄
      (f : Z ⟶ Over.mk (𝟙 (Spec (.of Ω)))) (z : Z ⟶ H.X) (z' : Z ⟶ H'.X),
      (conjSections g φ).app f z * φ'.app f z' = φ'.app f z' * (conjSections g φ).app f z := by
  obtain ⟨C, _, _, ⟨eG⟩⟩ := exists_specGrp_iso (R := CommRingCat.of Ω) G
  have hft : Algebra.FiniteType Ω C := by
    have hiso : IsIso eG.inv.hom.hom.left := by
      have : IsIso eG.inv.hom.hom := inferInstanceAs (IsIso ((Grp.forget _).mapIso eG).inv)
      exact inferInstanceAs (IsIso ((Over.forget _).map eG.inv.hom.hom))
    have h1 : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap Ω C))) := by
      have h2 : eG.inv.hom.hom.left ≫ G.X.hom = (specGrp Ω C).X.hom := Over.w _
      have : LocallyOfFiniteType (specGrp Ω C).X.hom := by
        rw [← h2]
        infer_instance
      exact this
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)] at h1
    exact (RingHom.finiteType_algebraMap (A := Ω) (B := C)).mp h1
  -- the points of `G` as a closed group of matrices
  obtain ⟨N, a, ha, hc, hgen⟩ := Bialgebra.exists_comul_matrix (k := Ω) (C := C)
  obtain ⟨ρ, hρ, hρinj, hρcl⟩ := exists_matrixHom ha hc hgen
  obtain ⟨τ, hτ, hτρ⟩ := exists_torusHom ha ρ hρ _ (isGroupAlgHom_coefHom (toDiagHom eG i φ))
  obtain ⟨τ', hτ', hτρ'⟩ := exists_torusHom ha ρ hρ _ (isGroupAlgHom_coefHom (toDiagHom eG i' φ'))
  obtain ⟨_, ⟨p, rfl⟩, hcomm⟩ := Subgroup.exists_conj_commute hρcl hτ hτ' (fun t ↦ ⟨_, (hτρ t).symm⟩) fun t ↦ ⟨_, (hτρ' t).symm⟩
  refine ⟨fieldPointsHom eG p, commute_of_fieldPoints _ _ fun y y' ↦ ?_⟩
  obtain ⟨t, ht⟩ := exists_app_eq eG i φ y
  obtain ⟨t', ht'⟩ := exists_app_eq eG i' φ' y'
  have h1 := hcomm t t'
  rw [hτρ, hτρ'] at h1
  rw [conjSections_app, Category.id_comp, ht, ht']
  exact mul_comm_of_commute_map hρinj (fieldPointsHom eG) h1

/-- **Borel's theorem** (XII 1.0): two maximal tori of a smooth affine group over an algebraically closed field are conjugate by a point of the group with
values in this field. SGA 3 quotes it from the Chevalley seminar (exposé 6, theorem 4 c)). -/
theorem maximalToriConjugateStatement : MaximalToriConjugateStatement.{u} := by
  intro Ω _ _ G _ _ L L' hL hL'
  obtain ⟨r, φ, rfl⟩ := exists_torusSections hL.1
  obtain ⟨r', φ', rfl⟩ := exists_torusSections hL'.1
  have i1 : Smooth (Grp.mk (diagonalizableGroup (Spec (.of Ω)) (TorusChar.{u} r))).X.hom := smooth_torusChar _ r
  have i2 : Smooth (Grp.mk (diagonalizableGroup (Spec (.of Ω)) (TorusChar.{u} r'))).X.hom := smooth_torusChar _ r'
  obtain ⟨g, hg⟩ := exists_conjSections_commute (diagonalizableGroupSpecIso Ω).symm (diagonalizableGroupSpecIso Ω).symm φ φ'
  have hle : conjSubgroup g (imageSections φ) ≤ imageSections φ' := by
    refine le_of_commute (isMaximalTorus_of_maximal hL') (hL.1.conj g) fun Z f x y hx hy ↦ ?_
    rw [conjSubgroup_imageSections] at hx
    obtain ⟨z, rfl⟩ := hx
    obtain ⟨z', rfl⟩ := hy
    exact hg f z z'
  refine ⟨g, le_antisymm hle ?_⟩
  have h1 : imageSections φ ≤ conjSubgroup g⁻¹ (imageSections φ') := by
    rw [← conjSubgroup_le_iff g, ← conjSubgroup_mul, mul_inv_cancel, conjSubgroup_one]
    exact hle
  have h2 := hL.2 (hL'.1.conj g⁻¹) h1
  rw [← conjSubgroup_le_iff g, ← conjSubgroup_mul, mul_inv_cancel, conjSubgroup_one] at h2
  exact h2

end SGA.SGA3.ExposeXII
