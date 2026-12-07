/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Etale.AbelianSheaves
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Duality.ForgetSupportsBound
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.HenselianPairRestriction
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ExamplesSheaves.ConstantSheafSections
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ProperBaseChange.ConstantSheafInverseImage
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.GaloisCohomology.EtaleGaloisCohomologyComparison
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.GroupCohomology.Profinite

/-!
# SGA 4, Exposé IX, 3.6 (i): `H¹` of a constant sheaf without torsion

Let `A` be an abelian group without torsion.

* On any scheme, `H¹(X, A)` has no torsion (`eq_zero_of_nsmul_sheafH_one_eq_zero`). The proof: locally constant functions
  with values in `A/n` lift to `A`, so `H⁰(X, A) → H⁰(X, A/n)` is surjective.
* For a field `K`, `H¹(Spec K, A) = 0` (`subsingleton_sheafH_one_constantSheaf_of_field`), since Galois cohomology is torsion.
* For a point `i : x → X`, `H¹(X, i_* A) = 0` (`subsingleton_sheafH_one_pushforward_constantSheaf`): it injects into
  `H¹(x, A)`.
-/

universe u

open CategoryTheory Limits CategoryTheory.Abelian AlgebraicGeometry Opposite

namespace SGA.SGA4.ExposeIX

variable (X : Scheme.{u}) (A : Type (u + 1)) [AddCommGroup A]

/-- The sheaf of locally constant functions with values in `A` on the étale site of `X`. It is the constant sheaf. -/
noncomputable def locallyConstantSheaf : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1} :=
  ⟨smallEtaleLocallyConstantMapsAb.{u, u + 1} X A, smallEtaleLocallyConstantMapsAb_isSheaf.{u, 0} X A⟩

/-- The constant sheaf is the sheaf of locally constant functions. -/
noncomputable def constantSheafIsoLocallyConstant :
    (constantSheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}).obj (AddCommGrpCat.of A) ≅
      locallyConstantSheaf X A :=
  (fullyFaithfulSheafToPresheaf _ _).preimageIso (smallEtaleConstantSheafIsoLocallyConstantMapsAb.{u, 0} X A)

variable {A} {B : Type (u + 1)} [AddCommGroup B]

/-- A homomorphism `A → B` gives a map between the sheaves of locally constant functions. -/
noncomputable def locallyConstantSheafMap (φ : A →+ B) : locallyConstantSheaf X A ⟶ locallyConstantSheaf X B :=
  ⟨{ app := fun _ => AddCommGrpCat.ofHom
      { toFun := fun f => LocallyConstant.map φ f
        map_zero' := LocallyConstant.ext fun _ => map_zero φ
        map_add' := fun f g => LocallyConstant.ext fun x => map_add φ (f x) (g x) }
     naturality := fun _ _ _ => rfl }⟩

/-- If `A → B` is surjective, every locally constant function with values in `B` lifts to `A`. -/
theorem surjective_locallyConstantSheafMap {φ : A →+ B} (hφ : Function.Surjective φ) (T : X.Etaleᵒᵖ) :
    Function.Surjective ((locallyConstantSheafMap X φ).hom.app T) := by
  intro f
  let f' : LocallyConstant T.unop.left B := f
  exact ⟨LocallyConstant.map (Function.surjInv hφ) f',
    LocallyConstant.ext fun x => Function.surjInv_eq hφ (f' x)⟩

/-- The identification of the constant sheaf with the sheaf of locally constant functions is natural in the group. -/
theorem constantSheafIsoLocallyConstant_naturality (φ : A →+ B) :
    (constantSheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}).map (AddCommGrpCat.ofHom φ) ≫
        (constantSheafIsoLocallyConstant X B).hom =
      (constantSheafIsoLocallyConstant X A).hom ≫ locallyConstantSheafMap X φ := by
  have hA : (constantSheafIsoLocallyConstant X A).hom.hom =
    (smallEtaleConstantSheafIsoLocallyConstantMapsAb.{u, 0} X A).hom := rfl
  have hB : (constantSheafIsoLocallyConstant X B).hom.hom =
    (smallEtaleConstantSheafIsoLocallyConstantMapsAb.{u, 0} X B).hom := rfl
  refine (fullyFaithfulSheafToPresheaf _ _).map_injective ?_
  refine sheafify_hom_ext X.smallEtaleTopology _ _ (smallEtaleLocallyConstantMapsAb_isSheaf.{u, 0} X B) ?_
  refine NatTrans.ext (funext fun T => ?_)
  ext a
  have h1 := smallEtaleConstantSheafIsoLocallyConstantMapsAb_unit.{u, 0} X A T a
  have h2 := smallEtaleConstantSheafIsoLocallyConstantMapsAb_unit.{u, 0} X B T (φ a)
  -- the map of constant sheaves respects the units
  have h3 : toSheafify X.smallEtaleTopology ((Functor.const X.Etaleᵒᵖ).obj (AddCommGrpCat.of A)) ≫
      ((constantSheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}).map (AddCommGrpCat.ofHom φ)).hom =
      (Functor.const X.Etaleᵒᵖ).map (AddCommGrpCat.ofHom φ) ≫
        toSheafify X.smallEtaleTopology ((Functor.const X.Etaleᵒᵖ).obj (AddCommGrpCat.of B)) :=
    (toSheafify_naturality X.smallEtaleTopology _).symm
  have h4 := congrArg (fun α => α.app T a) h3
  refine Eq.trans (congrArg ((constantSheafIsoLocallyConstant X B).hom.hom.app T) h4) ?_
  refine h2.trans ?_
  exact (congrArg ((locallyConstantSheafMap X φ).hom.app T) h1).symm

/-- If `A → B` is surjective, the sections of the constant sheaf `A` map onto those of the constant sheaf `B`. -/
theorem surjective_constantSheaf_map {φ : A →+ B} (hφ : Function.Surjective φ) (T : X.Etaleᵒᵖ) :
    Function.Surjective (((constantSheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}).map
      (AddCommGrpCat.ofHom φ)).hom.app T) := by
  intro s
  obtain ⟨t, ht⟩ := surjective_locallyConstantSheafMap X hφ T ((constantSheafIsoLocallyConstant X B).hom.hom.app T s)
  refine ⟨(constantSheafIsoLocallyConstant X A).inv.hom.app T t, ?_⟩
  have h1 := constantSheafIsoLocallyConstant_naturality X φ
  have h2 : (constantSheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}).map (AddCommGrpCat.ofHom φ) =
      (constantSheafIsoLocallyConstant X A).hom ≫ locallyConstantSheafMap X φ ≫
        (constantSheafIsoLocallyConstant X B).inv := by
    rw [← Category.assoc, ← h1, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have h3 : ∀ (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}) (e : F ≅ locallyConstantSheaf X A)
      (x : (locallyConstantSheaf X A).obj.obj T), e.hom.hom.app T (e.inv.hom.app T x) = x := fun F e x =>
    congrArg (fun α : locallyConstantSheaf X A ⟶ locallyConstantSheaf X A => α.hom.app T x) e.inv_hom_id
  have h4 : ∀ (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}) (e : F ≅ locallyConstantSheaf X B)
      (x : F.obj.obj T), e.inv.hom.app T (e.hom.hom.app T x) = x := fun F e x =>
    congrArg (fun α : F ⟶ F => α.hom.app T x) e.hom_inv_id
  rw [h2]
  refine Eq.trans ?_ (h4 _ (constantSheafIsoLocallyConstant X B) s)
  refine congrArg ((constantSheafIsoLocallyConstant X B).inv.hom.app T) ?_
  exact (congrArg ((locallyConstantSheafMap X φ).hom.app T) (h3 _ _ t)).trans ht

/-- A map from a constant sheaf `ℤ` to the constant sheaf `B` lifts along a surjection `A → B`. -/
theorem exists_lift_constantSheaf {φ : A →+ B} (hφ : Function.Surjective φ)
    (g : (constantSheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}).obj (AddCommGrpCat.of (ULift.{u + 1} ℤ)) ⟶
      (constantSheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}).obj (AddCommGrpCat.of B)) :
    ∃ g' : (constantSheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}).obj (AddCommGrpCat.of (ULift.{u + 1} ℤ)) ⟶
      (constantSheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}).obj (AddCommGrpCat.of A),
      g' ≫ (constantSheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}).map (AddCommGrpCat.ofHom φ) = g := by
  let adj := constantSheafAdj X.smallEtaleTopology AddCommGrpCat.{u + 1}
    (Stacks.EtaleCohomology.etaleSiteTerminalIsTerminal X)
  obtain ⟨t, ht⟩ := surjective_constantSheaf_map X hφ (op (Stacks.EtaleCohomology.etaleSiteTerminal X))
    ((adj.homEquiv _ _ g) (ULift.up 1))
  let h : AddCommGrpCat.of (ULift.{u + 1} ℤ) ⟶ ((constantSheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}).obj
      (AddCommGrpCat.of A)).obj.obj (op (Stacks.EtaleCohomology.etaleSiteTerminal X)) :=
    AddCommGrpCat.ofHom ((zmultiplesHom _ t).comp AddEquiv.ulift.toAddMonoidHom)
  refine ⟨(adj.homEquiv _ _).symm h, ?_⟩
  apply (adj.homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_right, Equiv.apply_symm_apply]
  ext ⟨n⟩
  have h1 : h (ULift.up n) = n • t := rfl
  have h2 : (ULift.up n : ULift.{u + 1} ℤ) = n • ULift.up 1 := by
    ext
    simp
  show ((constantSheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}).map (AddCommGrpCat.ofHom φ)).hom.app _
    (h (ULift.up n)) = (adj.homEquiv _ _ g) (ULift.up n)
  rw [h1, map_zsmul, ht, h2, map_zsmul]

/-- If `A` has no torsion, then `H¹(X, A)` has no torsion, for the constant sheaf `A` on any scheme `X`. -/
theorem eq_zero_of_nsmul_sheafH_one_eq_zero (n : ℕ) (hn : Function.Injective fun a : A => n • a)
    (x : Sheaf.H.{u + 1} ((constantSheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}).obj (AddCommGrpCat.of A)) 1)
    (hx : n • x = 0) : x = 0 := by
  let μ : A →+ A := nsmulAddMonoidHom n
  let B := A ⧸ μ.range
  let π : A →+ B := QuotientAddGroup.mk' μ.range
  let Sm : ShortComplex AddCommGrpCat.{u + 1} := ShortComplex.mk (AddCommGrpCat.ofHom μ) (AddCommGrpCat.ofHom π) (by
    ext a
    exact (QuotientAddGroup.eq_zero_iff _).2 ⟨a, rfl⟩)
  have hSm : Sm.ShortExact :=
    { exact := by
        rw [ShortComplex.ab_exact_iff]
        intro a ha
        exact (QuotientAddGroup.eq_zero_iff _).1 ha
      mono_f := (AddCommGrpCat.mono_iff_injective _).2 hn
      epi_g := (AddCommGrpCat.epi_iff_surjective _).2 (QuotientAddGroup.mk'_surjective _) }
  let K := constantSheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}
  have hK : PreservesFiniteLimits K := comp_preservesFiniteLimits (Functor.const _) (presheafToSheaf _ _)
  have hK' : PreservesFiniteColimits K :=
    have := (constantSheafΓAdj X.smallEtaleTopology AddCommGrpCat.{u + 1}).isLeftAdjoint
    inferInstance
  have hS := hSm.map_of_exact K
  have hμ : K.map (AddCommGrpCat.ofHom μ) = n • 𝟙 _ := by
    have h : AddCommGrpCat.ofHom μ = n • 𝟙 (AddCommGrpCat.of A) := by
      ext a
      simp [μ]
    rw [h, Functor.map_nsmul, CategoryTheory.Functor.map_id]
  have hx' : x.comp (Ext.mk₀ (Sm.map K).f) (add_zero 1) = 0 := by
    refine Eq.trans ?_ hx
    show x.comp (Ext.mk₀ (K.map (AddCommGrpCat.ofHom μ))) (add_zero 1) = n • x
    rw [hμ]
    have h1 : (Ext.mk₀ (n • 𝟙 (K.obj (AddCommGrpCat.of A)))) = n • Ext.mk₀ (𝟙 _) :=
      map_nsmul (Ext.addEquiv₀.symm) n (𝟙 _)
    rw [h1]
    refine (map_nsmul (Ext.bilinearComp _ _ _ _ _ _ (add_zero 1) x) n _).trans ?_
    exact congrArg (n • ·) (Ext.comp_mk₀_id x)
  obtain ⟨y, hy⟩ := Ext.covariant_sequence_exact₁ _ hS x hx' (zero_add 1)
  obtain ⟨g, rfl⟩ := (Ext.mk₀_bijective _ _).2 y
  obtain ⟨g', hg'⟩ := exists_lift_constantSheaf X (QuotientAddGroup.mk'_surjective μ.range) g
  have hg2 : g = g' ≫ (Sm.map K).g := hg'.symm
  rw [← hy, hg2, ← Ext.mk₀_comp_mk₀, Ext.comp_assoc_of_second_deg_zero, hS.comp_extClass, Ext.comp_zero]

/-- A group isomorphic to a torsion group is a torsion group. -/
theorem exists_nsmul_eq_zero_of_addEquiv {M M' : Type*} [AddCommGroup M] [AddCommGroup M']
    (h : Module.IsTorsion ℤ M') (φ : M ≃+ M') (x : M) : ∃ n : ℕ, 0 < n ∧ n • x = 0 := by
  obtain ⟨n, hn⟩ := h (x := φ x)
  have hn0 : (n : ℤ) ≠ 0 := nonZeroDivisors.ne_zero n.2
  refine ⟨(n : ℤ).natAbs, Int.natAbs_pos.2 hn0, ?_⟩
  have h1 : (n : ℤ) • x = 0 := by
    apply φ.injective
    rw [map_zsmul, map_zero]
    exact hn
  rcases Int.natAbs_eq (n : ℤ) with h | h
  · rw [← natCast_zsmul, ← h, h1]
  · rw [← natCast_zsmul, ← neg_neg (((n : ℤ).natAbs : ℤ)), ← h, neg_zsmul, h1, neg_zero]

/-- For a field `K`, every element of `H^q(Spec K, F)` with `q > 0` has finite order. -/
theorem exists_nsmul_sheafH_eq_zero_of_field (K : Type u) [Field K]
    (F : Sheaf (Spec (.of K)).smallEtaleTopology AddCommGrpCat.{u + 1}) (q : ℕ) (hq : 0 < q)
    (x : Sheaf.H.{u + 1} F q) : ∃ n : ℕ, 0 < n ∧ n • x = 0 := by
  let B := BigEtaleSite.containing (Spec (.of K))
  have hK : B.Contains (Spec (.of K)) := BigEtaleSite.contains_containing _
  let sbar := GeometricPoint.ofAlgebraicClosure K
  have hG : Stacks.Chapter05.Tag_0BR1.IsProfiniteTop (GeometricPoint.absoluteGaloisGroup sbar) :=
    ⟨inferInstance, inferInstance, inferInstance⟩
  exact exists_nsmul_eq_zero_of_addEquiv (continuousGroupCohomology_isTorsion
    (GeometricPoint.absoluteGaloisGroup sbar) hG q hq _)
      (smallEtaleSheafCohomologyAddEquivContinuousGroupCohomology B K hK sbar F q) x

/-- IX.3.6 (i), for the point itself: if `A` has no torsion, then `H¹(Spec K, A) = 0` for a field `K` and the
constant sheaf `A`. SGA: `A = ℤ`. -/
theorem subsingleton_sheafH_one_constantSheaf_of_field (K : Type u) [Field K]
    (hA : ∀ n : ℕ, 0 < n → Function.Injective fun a : A => n • a) :
    Subsingleton (Sheaf.H.{u + 1} ((constantSheaf (Spec (.of K)).smallEtaleTopology
      AddCommGrpCat.{u + 1}).obj (AddCommGrpCat.of A)) 1) := by
  refine subsingleton_of_forall_eq 0 fun x => ?_
  obtain ⟨n, hn, h⟩ := exists_nsmul_sheafH_eq_zero_of_field K _ 1 one_pos x
  exact eq_zero_of_nsmul_sheafH_one_eq_zero _ n (hA n hn) x h

/-- For `f : Y → X` and a sheaf `G` on `Y`, the group `H¹(X, f_* G)` injects into `H¹(Y, G)`. -/
theorem subsingleton_sheafH_one_pushforward {X Y : Scheme.{u}} (f : Y ⟶ X)
    (G : Sheaf Y.smallEtaleTopology AddCommGrpCat.{u + 1}) (h : Subsingleton (Sheaf.H.{u + 1} G 1)) :
    Subsingleton (Sheaf.H.{u + 1} ((Scheme.etalePushforwardAb f).obj G) 1) := by
  have hL : (Scheme.etalePullbackAb f).Additive := inferInstance
  have hR : (Scheme.etalePushforwardAb f).Additive := inferInstance
  have hinj := Stacks.ExtAdjunction.injective_extMap_one (Scheme.etaleAdjunctionAb f)
    ((constantSheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}).obj (AddCommGrpCat.of (ULift.{u + 1} ℤ))) G
  have h2 : Subsingleton (Ext ((Scheme.etalePullbackAb f).obj ((constantSheaf X.smallEtaleTopology
    AddCommGrpCat.{u + 1}).obj (AddCommGrpCat.of (ULift.{u + 1} ℤ)))) G 1) := by
    let e := (Stacks.EtaleCohomology.etaleAbelianInverseImageConstantIso.{u, 0} f).app
      (AddCommGrpCat.of (ULift.{u + 1} ℤ))
    refine subsingleton_of_forall_eq 0 fun x => ?_
    have h3 : (Ext.mk₀ e.inv).comp x (zero_add 1) = 0 := Subsingleton.elim (α := Sheaf.H.{u + 1} G 1) _ _
    have h4 : (Ext.mk₀ e.hom).comp ((Ext.mk₀ e.inv).comp x (zero_add 1)) (zero_add 1) = x := by
      rw [← Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀, Iso.hom_inv_id, Ext.mk₀_id_comp]
    rw [← h4, h3, Ext.comp_zero]
  exact hinj.subsingleton

/-- IX.3.6 (i): let `x` be a point of a scheme `X`, and `i : Spec κ(x) → X` the inclusion. If `A` has no torsion, then
`H¹(X, i_* A) = 0` for the constant sheaf `A` on `Spec κ(x)`. SGA: `A = ℤ`. -/
theorem subsingleton_sheafH_one_pushforward_constantSheaf (x : X)
    (hA : ∀ n : ℕ, 0 < n → Function.Injective fun a : A => n • a) :
    Subsingleton (Sheaf.H.{u + 1} ((Scheme.etalePushforwardAb (X.fromSpecResidueField x)).obj
      ((constantSheaf (Spec (X.residueField x)).smallEtaleTopology AddCommGrpCat.{u + 1}).obj
        (AddCommGrpCat.of A))) 1) :=
  subsingleton_sheafH_one_pushforward _ _
    (subsingleton_sheafH_one_constantSheaf_of_field (X.residueField x) hA)

end SGA.SGA4.ExposeIX
