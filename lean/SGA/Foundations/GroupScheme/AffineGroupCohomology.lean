/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import SGA.Foundations.CommAlg.ComoduleAbelian
import SGA.Foundations.CommAlg.ComoduleGraded
import SGA.Foundations.GroupScheme.AffineGroupModule
import SGA.Foundations.GroupScheme.GroupFunctorCohomologySections

/-!
# Cohomology of affine groups with values in a comodule

Let `R` be a commutative ring, `A` a commutative Hopf algebra over `R` and `M` an `A`-comodule. The
cohomology of the affine group `Spec A` with values in `M` is the cohomology of its group functor
with values in the module functor `W M`, on the category of affine schemes over `Spec R`.

* `ComodCat.toGModule`: the functor from comodules to modules over the group functor.
* `ComodCat.cohomology n`: the functor `Hⁿ(Spec A, -)` on comodules.
* `AffOver.powerPoint`: the algebra `A ⊗ ⋯ ⊗ A` represents the group functor `Gⁿ`.
* `ComodCat.isZero_cohomology_cofree`: `Hⁿ(Spec A, N ⊗ A) = 0` for `n > 0`.
* `ComodCat.cohomologyIsoRightDerived`: if `A` is flat over `R`, the functors `Hⁿ(Spec A, -)` are
  the right derived functors of `H⁰` on comodules (SGA 3 I 5.3.1).
* `ComodCat.isZero_cohomology_of_splitting`: the criterion of SGA 3 I 5.3.2.
* `ComodCat.isZero_cohomology_monoidAlgebra`: the cohomology of a diagonalizable group vanishes in
  positive degrees (SGA 3 I 5.3.3).

## References

* SGA 3, Exposé I, 5.3.
-/

universe u

open CategoryTheory Limits Opposite TensorProduct

namespace AffOver

variable (R : Type u) [CommRing R] (A : Type u) [CommRing A] [HopfAlgebra R A]

/-- `Spec R` is a final object of the category of affine schemes over `Spec R`. -/
def isTerminalSpec : IsTerminal (op (CommAlgCat.of R R) : AffOver R) :=
  IsTerminal.ofUniqueHom (fun U ↦ (CommAlgCat.ofHom (Algebra.ofId R U.unop)).op) fun _ _ ↦
    Quiver.Hom.unop_inj (CommAlgCat.hom_ext (Subsingleton.elim _ _))

variable {R A} in
/-- The homomorphism `B ⊗ A → B'` defined by homomorphisms from `B` and `A`. -/
noncomputable def tensorLift {B B' : Type u} [CommRing B] [Algebra R B] [CommRing B'] [Algebra R B']
    (f : B →ₐ[R] B') (y : A →ₐ[R] B') : B ⊗[R] A →ₐ[R] B' :=
  Algebra.TensorProduct.lift f y fun b a ↦ Commute.all (f b) (y a)

variable {R A} in
lemma tensorLift_tmul {B B' : Type u} [CommRing B] [Algebra R B] [CommRing B'] [Algebra R B']
    (f : B →ₐ[R] B') (y : A →ₐ[R] B') (b : B) (a : A) : tensorLift f y (b ⊗ₜ a) = f b * y a :=
  Algebra.TensorProduct.lift_tmul _ _ _ _ _

/-- The algebra `B ⊗ A` represents the group functor of `Spec A` over `Spec B`. -/
noncomputable def universalPoint (U : (AffOver R)ᵒᵖ) :
    UniversalPoint (groupSets (groupFunctor R A)) U where
  obj := spec R (alg U ⊗[R] A)
  hom := (CommAlgCat.ofHom (Algebra.TensorProduct.includeLeft : alg U →ₐ[R] alg U ⊗[R] A)).op.op
  point := WithConv.toConv (Algebra.TensorProduct.includeRight : A →ₐ[R] alg U ⊗[R] A)
  lift f y := (CommAlgCat.ofHom (tensorLift (algHom f) (pointHom y))).op.op
  hom_lift f y := by
    refine Quiver.Hom.unop_inj (Quiver.Hom.unop_inj (CommAlgCat.hom_ext (AlgHom.ext fun b ↦ ?_)))
    refine (tensorLift_tmul (algHom f) (pointHom y) b 1).trans ?_
    rw [map_one, _root_.mul_one]
  map_lift f y := by
    refine congrArg WithConv.toConv (AlgHom.ext fun a ↦ ?_)
    refine (tensorLift_tmul (algHom f) (pointHom y) 1 a).trans ?_
    rw [map_one, _root_.one_mul]
  uniq f y k h₁ h₂ := by
    refine Quiver.Hom.unop_inj (Quiver.Hom.unop_inj (CommAlgCat.hom_ext (AlgHom.ext fun t ↦ ?_)))
    change algHom k t = tensorLift (algHom f) (pointHom y) t
    have e₁ (b : alg U) : algHom k (b ⊗ₜ 1) = algHom f b := by
      rw [← h₁]
      rfl
    have e₂ (a : A) : algHom k (1 ⊗ₜ a) = pointHom y a := by
      rw [← h₂]
      rfl
    induction t using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero]
    | add x y hx hy => rw [map_add, map_add, hx, hy]
    | tmul b a =>
      rw [tensorLift_tmul, ← e₁, ← e₂, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul,
        _root_.mul_one, _root_.one_mul]

/-- The algebra `A ⊗ ⋯ ⊗ A` (`n` factors) represents the group functor `Gⁿ`. -/
noncomputable def powerPoint (n : ℕ) :
    UniversalPoint (groupPower (groupFunctor R A) n) (op (op (CommAlgCat.of R R))) :=
  UniversalPoint.power (universalPoint R A) _ n

instance flat_powerPoint [Module.Flat R A] : ∀ n, Module.Flat R (alg (powerPoint R A n).obj)
  | 0 => inferInstanceAs (Module.Flat R R)
  | n + 1 => by
    have := flat_powerPoint n
    exact inferInstanceAs (Module.Flat R (alg (powerPoint R A n).obj ⊗[R] A))

end AffOver

namespace ComodCat

open AffOver

variable (R : Type u) [CommRing R] (A : Type u) [CommRing A] [HopfAlgebra R A]

/-- The functor from comodules over `A` to modules over the group functor of `Spec A`. -/
noncomputable def toGModule : ComodCat R A ⥤ GModule.{u} (ringFunctor R) (groupFunctor R A) where
  obj M := M.comodule.toGModule
  map {M N} f := ⟨wMap f.f.hom, (comodule_hom_iff M.comodule N.comodule f.f.hom).mp (coact_hom f)⟩
  map_id M := by
    refine GModule.hom_ext (PresheafOfModules.hom_ext fun U ↦ ModuleCat.hom_ext ?_)
    exact LinearMap.baseChange_id (R := R) (A := alg U) (M := M.A)
  map_comp f g := by
    refine GModule.hom_ext (PresheafOfModules.hom_ext fun U ↦ ModuleCat.hom_ext ?_)
    exact LinearMap.baseChange_comp (A := alg U) (f := f.f.hom) (g := g.f.hom)

instance : (toGModule R A).Additive where
  map_add {_ _ f g} := by
    refine GModule.hom_ext (PresheafOfModules.hom_ext fun U ↦ ModuleCat.hom_ext ?_)
    exact LinearMap.baseChange_add (A := alg U) f.f.hom g.f.hom

instance : (toGModule R A).Faithful where
  map_injective {M N f g} h := by
    refine Comonad.Coalgebra.Hom.ext (ModuleCat.hom_ext ?_)
    exact wHomEquiv.injective congr(($h).hom)

instance : (toGModule R A).Full where
  map_surjective {M N} φ := by
    obtain ⟨f, hf⟩ := (comoduleHomEquiv M.comodule N.comodule).surjective φ
    exact ⟨homMk f.1 f.2, hf⟩

/-- The cohomology groups `Hⁿ(Spec A, M)` of the affine group `Spec A` with values in a comodule
`M` (SGA 3 I 5.3). -/
noncomputable def cohomology (n : ℕ) : ComodCat R A ⥤ AddCommGrpCat.{u + 1} :=
  toGModule R A ⋙ GModule.cohomology _ _ n

instance (n : ℕ) : (cohomology R A n).Additive :=
  inferInstanceAs (toGModule R A ⋙ GModule.cohomology _ _ n).Additive

variable {R A}

section Cofree

variable (N : Type u) [AddCommGroup N] [Module R N]

variable (A) in
/-- The rearrangement `B ⊗ (N ⊗ A) ≃ (B ⊗ A) ⊗ N`. -/
noncomputable def rearrange (B : Type u) [CommRing B] [Algebra R B] :
    B ⊗[R] (N ⊗[R] A) ≃ₗ[R] (B ⊗[R] A) ⊗[R] N :=
  (LinearEquiv.lTensor B (TensorProduct.comm R N A)).trans (TensorProduct.assoc R B A N).symm

variable {N}

@[simp]
lemma rearrange_tmul {B : Type u} [CommRing B] [Algebra R B] (b : B) (n : N) (a : A) :
    rearrange A N B (b ⊗ₜ[R] (n ⊗ₜ[R] a)) = (b ⊗ₜ a) ⊗ₜ n := by
  simp [rearrange]

/-- Induction on the elements of `B ⊗ (N ⊗ A)`. -/
lemma tensor_induction {B : Type u} [CommRing B] [Algebra R B] {p : B ⊗[R] (N ⊗[R] A) → Prop}
    (x : B ⊗[R] (N ⊗[R] A)) (h₀ : p 0) (h₁ : ∀ b n a, p (b ⊗ₜ (n ⊗ₜ a)))
    (h₂ : ∀ x y, p x → p y → p (x + y)) : p x := by
  induction x using TensorProduct.induction_on with
  | zero => exact h₀
  | add x y hx hy => exact h₂ x y hx hy
  | tmul b y =>
    induction y using TensorProduct.induction_on with
    | zero => rw [tmul_zero]; exact h₀
    | add y z hy hz => rw [tmul_add]; exact h₂ _ _ hy hz
    | tmul n a => exact h₁ b n a

lemma baseMap_rearrange_baseMap {B B' B'' : Type u} [CommRing B] [Algebra R B] [CommRing B']
    [Algebra R B'] [CommRing B''] [Algebra R B''] (f : B →ₐ[R] B') (f' : B' →ₐ[R] B'')
    (h : A →ₐ[R] B'') (x : B ⊗[R] (N ⊗[R] A)) :
    baseMap N (tensorLift f' h) (rearrange A N B' (baseMap (N ⊗[R] A) f x)) =
      baseMap N (tensorLift (f'.comp f) h) (rearrange A N B x) := by
  induction x using tensor_induction with
  | h₀ => simp only [map_zero]
  | h₂ x y hx hy => simp only [map_add, hx, hy]
  | h₁ b n a =>
    rw [baseMap_tmul, rearrange_tmul, rearrange_tmul, baseMap_tmul, baseMap_tmul, tensorLift_tmul,
      tensorLift_tmul]
    rfl

lemma baseMap_rearrange_pointAct {B B' : Type u} [CommRing B] [Algebra R B] [CommRing B']
    [Algebra R B'] (f : B →ₐ[R] B') (g : WithConv (A →ₐ[R] B)) (h : WithConv (A →ₐ[R] B'))
    (x : B ⊗[R] (N ⊗[R] A)) :
    baseMap N (tensorLift f h.ofConv)
        (rearrange A N B (pointAct (Comodule.cofree (R := R) (A := A) N).coact g.ofConv x)) =
      baseMap N (tensorLift f (h * WithConv.toConv (f.comp g.ofConv)).ofConv)
        (rearrange A N B x) := by
  induction x using tensor_induction with
  | h₀ => simp only [map_zero]
  | h₂ x y hx hy => simp only [map_add, hx, hy]
  | h₁ b n a =>
    rw [pointAct_tmul, orbit_apply, rearrange_tmul, baseMap_tmul, tensorLift_tmul]
    have hc : (h * WithConv.toConv (f.comp g.ofConv)).ofConv a =
        tensorLift h.ofConv (f.comp g.ofConv) (Coalgebra.comul (R := R) a) :=
      AlgHom.convMul_apply h (WithConv.toConv (f.comp g.ofConv)) a
    rw [hc]
    simp only [Comodule.cofree, LinearMap.comp_apply, LinearMap.lTensor_tmul, LinearEquiv.coe_coe]
    generalize Coalgebra.comul (R := R) a = z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [tmul_add, map_add, smul_add, add_tmul, mul_add, hx, hy]
    | tmul x y =>
      rw [TensorProduct.assoc_symm_tmul, LinearMap.lTensor_tmul, TensorProduct.comm_tmul,
        smul_tmul', rearrange_tmul, baseMap_tmul, tensorLift_tmul, tensorLift_tmul, smul_eq_mul, map_mul]
      congr 1
      change f b * f (g.ofConv y) * h.ofConv x = f b * (h.ofConv x * f (g.ofConv y))
      ring

variable (A N) in
/-- The module functor of a cofree comodule `N ⊗ A` is the coinduced module of `W N`
(SGA 3 I 5.3.1, formula (*)). -/
noncomputable def isCoindCofree :
    GModule.IsCoind (Comodule.cofree (R := R) (A := A) N).toGModule (W R N) where
  equiv U := (rearrange A N (alg U)).toAddEquiv.trans
    ((universalPoint R A U).sectionsEquiv (W R N)).symm
  equiv_restrict i x := internalMapsSubgroup.ext fun _ f h ↦
    baseMap_rearrange_baseMap (algHom i) (algHom f) (pointHom h) x
  equiv_smul g x := internalMapsSubgroup.ext fun _ f h ↦
    baseMap_rearrange_pointAct (algHom f) g h x

end Cofree

/-- The cohomology of an affine group with values in a cofree comodule is zero in positive degrees
(SGA 3 I 5.3.1). -/
lemma exactAt_cofree (N : ModuleCat.{u} R) (n : ℕ) :
    ((toGModule R A ⋙ GModule.globalCochainsFunctor _ _).obj ((cofree R A).obj N)).ExactAt
      (n + 1) :=
  GModule.globalCochains_exactAt_of_coind (isTerminalSpec R) (isCoindCofree A N) n

/-- The cohomology of an affine group with values in a cofree comodule is zero in positive degrees
(SGA 3 I 5.3.1). -/
lemma isZero_cohomology_cofree (N : ModuleCat.{u} R) (n : ℕ) :
    IsZero ((cohomology R A (n + 1)).obj ((cofree R A).obj N)) :=
  (exactAt_cofree N n).isZero_homology

/-- A comodule which is a direct factor of a cofree comodule has no cohomology in positive
degrees. -/
lemma isZero_cohomology_of_retract (M : ComodCat R A) (N : ModuleCat.{u} R)
    (r : (cofree R A).obj N ⟶ M) (i : M ⟶ (cofree R A).obj N) (h : i ≫ r = 𝟙 M) (n : ℕ) :
    IsZero ((cohomology R A (n + 1)).obj M) := by
  rw [IsZero.iff_id_eq_zero, ← CategoryTheory.Functor.map_id, ← h, Functor.map_comp,
    (isZero_cohomology_cofree N n).eq_zero_of_tgt ((cohomology R A (n + 1)).map i), zero_comp]

section Diagonalizable

/-- The retraction of the coaction of a comodule over a group algebra, as a morphism of
comodules. -/
noncomputable def retractionHom {Γ : Type u} [CommGroup Γ] (M : ComodCat R (MonoidAlgebra R Γ)) :
    (cofree R (MonoidAlgebra R Γ)).obj M.A ⟶ M where
  f := ModuleCat.ofHom M.comodule.retraction
  h := by
    ext : 1
    exact LinearMap.ext fun t ↦ (M.comodule.coact_retraction t).symm

lemma unit_retractionHom {Γ : Type u} [CommGroup Γ] (M : ComodCat R (MonoidAlgebra R Γ)) :
    unit M ≫ retractionHom M = 𝟙 M := by
  refine Comonad.Coalgebra.Hom.ext ?_
  change (unit M).f ≫ ModuleCat.ofHom M.comodule.retraction = 𝟙 _
  rw [unit_f]
  ext : 1
  exact LinearMap.ext fun x ↦ M.comodule.retraction_coact x

/-- The cohomology of a diagonalizable group over an affine base, with values in any comodule, is
zero in positive degrees (SGA 3 I 5.3.3). -/
theorem isZero_cohomology_monoidAlgebra {Γ : Type u} [CommGroup Γ]
    (M : ComodCat R (MonoidAlgebra R Γ)) (n : ℕ) :
    IsZero ((cohomology R (MonoidAlgebra R Γ) (n + 1)).obj M) :=
  isZero_cohomology_of_retract M M.A (retractionHom M) (unit M) (unit_retractionHom M) n

end Diagonalizable

section Flat

variable [Module.Flat R A]

/-- If `A` is flat over `R`, the complex of cochains is an exact functor on comodules. -/
lemma shortExact_cochains (S : ShortComplex (ComodCat R A)) (hS : S.ShortExact) :
    (S.map (toGModule R A ⋙ GModule.globalCochainsFunctor _ _)).ShortExact := by
  refine GModule.shortExact_globalCochains_of_sections (isTerminalSpec R)
    (S.map (toGModule R A)) (powerPoint R A) fun n ↦ ?_
  have h := hS.map_of_exact (forget R A)
  let B := alg (powerPoint R A n).obj
  have := flat_powerPoint R A n
  refine { exact := (ShortComplex.ab_exact_iff _).mpr fun x hx ↦ ?_
           mono_f := (AddCommGrpCat.mono_iff_injective _).mpr ?_
           epi_g := (AddCommGrpCat.epi_iff_surjective _).mpr ?_ }
  · exact ((lTensor_exact B
      ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp h.exact)
        h.moduleCat_surjective_g) x).mp hx
  · exact Module.Flat.lTensor_preserves_injective_linearMap (M := B) S.f.f.hom
      h.moduleCat_injective_f
  · exact LinearMap.lTensor_surjective B h.moduleCat_surjective_g

/-- If `A` is flat over `R`, the cohomology functors of the affine group `Spec A` are the right
derived functors of `H⁰` on the category of comodules (SGA 3 I 5.3.1). -/
noncomputable def cohomologyIsoRightDerived (n : ℕ) :
    cohomology R A n ≅ (cohomology R A 0).rightDerived n :=
  cochainFunctorIsoRightDerived (toGModule R A ⋙ GModule.globalCochainsFunctor _ _)
    shortExact_cochains
    (fun M ↦ ⟨(cofree R A).obj M.A, unit M, inferInstance, exactAt_cofree M.A⟩) n

/-- Suppose that every short exact sequence of comodules which splits as a sequence of modules
splits as a sequence of comodules. Then the cohomology is zero in positive degrees
(SGA 3 I 5.3.2). -/
theorem isZero_cohomology_of_splitting
    (h : ∀ S : ShortComplex (ComodCat R A), S.ShortExact →
      Nonempty (S.map (forget R A)).Splitting → Nonempty S.Splitting)
    (M : ComodCat R A) (n : ℕ) : IsZero ((cohomology R A (n + 1)).obj M) := by
  let S : ShortComplex (ComodCat R A) :=
    ShortComplex.mk (unit M) (cokernel.π (unit M)) (cokernel.condition _)
  have hS : S.ShortExact :=
    { exact := ShortComplex.exact_of_g_is_cokernel S (cokernelIsCokernel (unit M))
      mono_f := inferInstanceAs (Mono (unit M))
      epi_g := inferInstanceAs (Epi (cokernel.π (unit M))) }
  have hS' := hS.map_of_exact (forget R A)
  let r : (S.map (forget R A)).X₂ ⟶ (S.map (forget R A)).X₁ :=
    (comoduleComonad R A).ε.app M.A
  have hr : (S.map (forget R A)).f ≫ r = 𝟙 _ := by
    change (unit M).f ≫ (comoduleComonad R A).ε.app M.A = 𝟙 _
    rw [unit_f]
    exact M.counit
  obtain ⟨s⟩ := h S hS ⟨ShortComplex.Splitting.ofExactOfRetraction _ hS'.exact r hr hS'.epi_g⟩
  exact isZero_cohomology_of_retract M M.A s.r (unit M) s.f_r n

end Flat

end ComodCat
