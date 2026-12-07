/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Cohomology.HomTwist
import SGA.Foundations.Cohomology.LeftExactHomologyEdgeNaturality
import SGA.SGA2.ExposeXII.GradedSectionsCoherent

/-!
# SGA 2, Exposé XII, 5.2 and 5.3: the graded modules `⨁ Rⁱh_*(F(m))`

Let `f : X → S` be proper, `S` affine and noetherian, `L` an ample invertible module on `X`, `g : U → X` an open immersion,
`h = f ∘ g`, and `F` a quasi-coherent module on `U`.

* `gradedImage`: the module `Rⁱh_*(F(m))`. A map `s : L^d → L^m` gives a map `gradedImageMap s : Rⁱh_*(F(d)) → Rⁱh_*(F(m))`.
* `IsFiniteGradedDirectImage`: the graded module `⨁ Rⁱh_*(F(m))` (`m ≥ m₀`) is of finite type over `⨁ f_*(L^k)` (`k ≥ 0`).
* `forall_isCoherent_iff_isFiniteGradedDirectImage` (5.2): this is true for `i ≤ n` if and only if `Rⁱg_*F` is coherent for
  `i ≤ n`.
* `isFiniteGradedDirectImage_of_isCoherent` (5.3 a)): the case `U = X`.
* `exists_isZero_and_isFiniteGradedDirectImage_of_relativeDepth` (1.5, the last part): all integers `m`, under a condition on the
  depth.

The map `Rⁱh_*(F(m)) → f_*((Rⁱg_*F)(m))` is compatible with multiplication by sections of `L^k`, and it is an isomorphism for `m`
large. This replaces SGA's argument with graded modules modulo those of finite type.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace AlgebraicGeometry.CohomologyAux

namespace SGA.SGA2.ExposeXII

open Stacks.Divisors (twistPow)
open Stacks.Algebraization (tensorPowScheme)

attribute [local instance] HasDerivedCategory.standard

section Twist

variable {X : Scheme.{u}} (L : X.Modules) [Stacks.Ample.IsInvertibleModule X L]

/-- The maps `Q(d) → Q(m)` given by `s : L^d → L^m`, for all modules `Q`. -/
def twistPowTrans {d m : ℤ} (s : tensorPowScheme X L d ⟶ tensorPowScheme X L m) : twistPowFunctor L d ⟶ twistPowFunctor L m :=
  (Stacks.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.sheaf).flip.map s

theorem twistPowTrans_id (m : ℤ) : twistPowTrans L (𝟙 (tensorPowScheme X L m)) = 𝟙 _ :=
  (Stacks.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.sheaf).flip.map_id _

end Twist

section Graded

variable {U X S : Scheme.{u}} (g : U ⟶ X) (f : X ⟶ S) (L : X.Modules) [Stacks.Ample.IsInvertibleModule X L]
  (F : U.Modules)

/-- The functor `N ↦ f_*((g_*N)(m)) = h_*(N(m))`. -/
abbrev twistImageFunctor (m : ℤ) : U.Modules ⥤ S.Modules :=
  Scheme.Modules.pushforward g ⋙ twistPowFunctor L m ⋙ Scheme.Modules.pushforward f

/-- The module `Rⁱh_*(F(m))` on `S`. -/
def gradedImage (i : ℕ) (m : ℤ) : S.Modules := ((twistImageFunctor g f L m).rightDerived i).obj F

/-- The map `Rⁱh_*(F(d)) → Rⁱh_*(F(m))` given by `s : L^d → L^m`. -/
def gradedImageMap (i : ℕ) {d m : ℤ} (s : tensorPowScheme X L d ⟶ tensorPowScheme X L m) :
    gradedImage g f L F i d ⟶ gradedImage g f L F i m :=
  (NatTrans.rightDerived (Functor.whiskerLeft (Scheme.Modules.pushforward g)
    (Functor.whiskerRight (twistPowTrans L s) (Scheme.Modules.pushforward f))) i).app F

/-- The module is `Rⁱh_*` of the module `F(m)`. -/
def gradedImageIso (i : ℕ) (m : ℤ) : gradedImage g f L F i m ≅
    ((Scheme.Modules.pushforward (g ≫ f)).rightDerived i).obj (twistPow (pullbackInvertible g L) F m) :=
  have : (twistPowFunctor (pullbackInvertible g L) m).PreservesHomology := Functor.preservesHomologyOfExact _
  ((ExposeI.rightDerivedFunctorIso (Functor.isoWhiskerRight (pushforwardTwistIso g L m).symm (Scheme.Modules.pushforward f) ≪≫
      Functor.isoWhiskerLeft (twistPowFunctor (pullbackInvertible g L) m) (Scheme.Modules.pushforwardComp g f)) i).app F) ≪≫
    (ExposeI.rightDerivedPrecomposeIso (twistPowFunctor (pullbackInvertible g L) m) (Scheme.Modules.pushforward (g ≫ f)) i).app F

/-- The edge map `Rⁱh_*(F(m)) → f_*((Rⁱg_*F)(m))`. -/
def gradedImageEdge (i : ℕ) (m : ℤ) : gradedImage g f L F i m ⟶
    (Scheme.Modules.pushforward f).obj (twistPow L (((Scheme.Modules.pushforward g).rightDerived i).obj F) m) :=
  ((Scheme.Modules.pushforward g).rightDerivedEdge (twistPowFunctor L m ⋙ Scheme.Modules.pushforward f) i).app F

/-- The edge maps are compatible with the maps given by `s : L^d → L^m`. -/
theorem gradedImageMap_edge (i : ℕ) {d m : ℤ} (s : tensorPowScheme X L d ⟶ tensorPowScheme X L m) :
    gradedImageMap g f L F i s ≫ gradedImageEdge g f L F i m =
      gradedImageEdge g f L F i d ≫ (Scheme.Modules.pushforward f).map
        ((twistPowTrans L s).app (((Scheme.Modules.pushforward g).rightDerived i).obj F)) :=
  (Scheme.Modules.pushforward g).rightDerivedEdge_natTrans
    (Functor.whiskerRight (twistPowTrans L s) (Scheme.Modules.pushforward f)) F i

/-- The edge map is an isomorphism if `(R^qg_*F)(m)` has no higher direct images, for `q < i`. -/
theorem isIso_gradedImageEdge [Flat g] (m : ℤ) (i : ℕ)
    (h : ∀ q < i, isRightAcyclic (Scheme.Modules.pushforward f)
      (twistPow L (((Scheme.Modules.pushforward g).rightDerived q).obj F) m)) : IsIso (gradedImageEdge g f L F i m) := by
  have : (twistPowFunctor L m).PreservesHomology := Functor.preservesHomologyOfExact _
  have hinj := Stacks.KunnethLowDegree.preservesInjectiveObjects_pushforward g
  refine Functor.isIso_rightDerivedEdge_app _ _
    (isAcyclicClassFor_rightDerived (twistPowFunctor L m ⋙ Scheme.Modules.pushforward f)) (fun I hI p hp ↦ ?_) _ i
    fun q hq p hp ↦ ?_
  · obtain ⟨p, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
    have : Injective ((Scheme.Modules.pushforward g).obj I) := hinj.injective_obj hI
    exact Functor.isZero_rightDerived_obj_injective_succ _ p _
  · exact (h q hq p hp).of_iso
      ((ExposeI.rightDerivedPrecomposeIso (twistPowFunctor L m) (Scheme.Modules.pushforward f) p).app _)

/-- The identity of `L^m` gives the identity. -/
theorem gradedImageMap_id (i : ℕ) (m : ℤ) : gradedImageMap g f L F i (𝟙 (tensorPowScheme X L m)) = 𝟙 _ := by
  have h : Functor.whiskerLeft (Scheme.Modules.pushforward g)
      (Functor.whiskerRight (twistPowTrans L (𝟙 (tensorPowScheme X L m))) (Scheme.Modules.pushforward f)) = 𝟙 _ := by
    rw [twistPowTrans_id, Functor.whiskerRight_id', Functor.whiskerLeft_id']
  rw [gradedImageMap, h, NatTrans.rightDerived_id]
  rfl

/-- XII.5.2 (ii) in degree `i`: the graded module `⨁ Rⁱh_*(F(m))` (`m ≥ m₀`) is of finite type over `⨁ f_*(L^k)` (`k ≥ 0`). There
are finitely many sections `x_j` of modules `Rⁱh_*(F(d_j))`, with `d_j ≥ m₀`, such that every section of `Rⁱh_*(F(m))`, for
`m ≥ m₀`, is a linear combination of sections `s x_j`, where `s : L^{d_j} → L^m`, with `d_j ≤ m`, is a section of `L^{m - d_j}`.
(This is the right notion if `S` is affine.) -/
def IsFiniteGradedDirectImage (i : ℕ) (m₀ : ℤ) : Prop :=
  ∃ (ι : Type) (_ : Finite ι) (d : ι → ℤ) (x : ∀ j, Γ(gradedImage g f L F i (d j), ⊤)), (∀ j, m₀ ≤ d j) ∧
    ∀ m : ℤ, m₀ ≤ m → ∀ y : Γ(gradedImage g f L F i m, ⊤), y ∈ Submodule.span Γ(S, ⊤)
      {z | ∃ (j : ι) (s : tensorPowScheme X L (d j) ⟶ tensorPowScheme X L m), d j ≤ m ∧
        z = (gradedImageMap g f L F i s).app ⊤ (x j)}

end Graded

section Generation

attribute [local instance] Stacks.SheafOfModules.monoidalCategoryPresheafOfModules
  Stacks.SheafOfModules.symmetricCategoryPresheafOfModules
  Stacks.SheafInternalHom.isMonoidal_localIso
  Stacks.SheafInternalHom.isLocalization_sheafify Stacks.SheafInternalHom.monoidalCategory
  Stacks.SheafInternalHom.sheafifyMonoidal Stacks.SheafInternalHom.braidedCategory
  Stacks.SheafInternalHom.schemeMonoidalCategory
  Stacks.SectionRingGeometric.schemeBraidedCategory
  Stacks.SectionRingGeometric.schemePreadditive
  Stacks.SectionRingGeometric.schemeTensorRightAdditive

open Stacks.AlgebraicGeometry.ProperAmpleCohomology in
/-- If `L` is ample and `Q` coherent, `Q(d)` is generated by finitely many sections, for `d` large. -/
theorem exists_epi_biproduct_unitModule {X : Scheme.{u}} [IsLocallyNoetherian X] (L : X.Modules)
    [Stacks.Ample.IsInvertibleModule X L] (hL : Stacks.Ample.IsAmple X L) (Q : X.Modules) (hQ : SheafOfModules.IsCoherent Q) :
    ∃ n₀ : ℤ, ∀ d : ℤ, n₀ ≤ d → ∃ (r : ℕ) (a : Fin r → (unitModule X ⟶ twistPow L Q d)), Epi (biproduct.desc a) := by
  obtain ⟨hqc, hft⟩ := Stacks.AlgebraicGeometry.CoherentTFAE.isQuasicoherent_isFiniteType_of_isCoherent Q
  obtain ⟨n₀, hn₀⟩ := Stacks.AmpleLocalGeneration.isEventuallyGloballyGenerated_of_isAmple L hL Q hqc hft
  refine ⟨n₀, fun d hd ↦ ?_⟩
  obtain ⟨σ, hσ⟩ := hn₀ d hd
  let τ := generatingSectionsOfIso σ (tensorObjIsoTensorModules X Q (Stacks.Ample.tensorPowModule X L d) ≪≫
    Stacks.RelativeVeryAmple.tensorModulesMapIso X (Iso.refl Q) (tensorPowSchemeIso L d).symm)
  have hτ : Finite τ.I := hσ
  obtain ⟨r, ⟨e⟩⟩ := Finite.exists_equiv_fin τ.I
  let i : unitModule X ≅ MonoidalCategory.tensorUnit X.Modules := Stacks.AmpleGlobalGeneration.unitModuleIsoUnit X
  let p : (⨁ fun _ : Fin r ↦ MonoidalCategory.tensorUnit X.Modules) ⟶ twistPow L Q d := generatingSectionsBiproductHom τ e
  have hp : Epi p := epi_generatingSectionsBiproductHom τ e
  refine ⟨r, fun j ↦ i.hom ≫ biproduct.ι (fun _ : Fin r ↦ MonoidalCategory.tensorUnit X.Modules) j ≫ p, ?_⟩
  have h : biproduct.desc (fun j : Fin r ↦ i.hom ≫ biproduct.ι (fun _ ↦ MonoidalCategory.tensorUnit X.Modules) j ≫ p) =
      (biproduct.mapIso fun _ ↦ i).hom ≫ p := by
    refine biproduct.hom_ext' _ _ fun j ↦ ?_
    rw [biproduct.ι_desc, biproduct.mapIso_hom, biproduct.ι_map_assoc]
  rw [h]
  infer_instance

end Generation

section Sections

open MonoidalCategory

attribute [local instance] AlgebraicGeometry.schemeModulesMonoidal

/-- Two ways to multiply `a : 𝟙 → Q ⊗ A` and `σ : 𝟙 → B`. -/
theorem comp_whiskerRight_associator_comp {C : Type*} [Category* C] [MonoidalCategory C] {Q A B D : C} (a : 𝟙_ C ⟶ Q ⊗ A)
    (σ : 𝟙_ C ⟶ 𝟙_ C ⊗ B) (μ : A ⊗ B ⟶ D) :
    σ ≫ a ▷ B ≫ (α_ Q A B).hom ≫ Q ◁ μ = a ≫ Q ◁ ((ρ_ A).inv ≫ A ◁ (σ ≫ (λ_ B).hom) ≫ μ) := by
  have h1 : (λ_ (𝟙_ C)).inv ≫ 𝟙_ C ◁ (σ ≫ (λ_ B).hom) = σ := by
    rw [← leftUnitor_inv_naturality, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have h2 : a ≫ Q ◁ (ρ_ A).inv = (λ_ (𝟙_ C)).inv ≫ a ▷ 𝟙_ C ≫ (α_ Q A (𝟙_ C)).hom := by
    rw [unitors_inv_equal, ← rightUnitor_inv_naturality_assoc, rightUnitor_tensor_inv]
    simp
  rw [whiskerLeft_comp, whiskerLeft_comp, reassoc_of% h2, ← associator_naturality_right_assoc,
    ← whisker_exchange_assoc, reassoc_of% h1]

/-- The same for a sum of maps `a_j : 𝟙 → Q ⊗ A`. -/
theorem comp_desc_whiskerRight_comp {C : Type*} [Category* C] [Preadditive C] [MonoidalCategory C] [HasFiniteBiproducts C]
    {r : ℕ} {Q A B D : C} [(tensorRight B).Additive] (a : Fin r → (𝟙_ C ⟶ Q ⊗ A))
    (v : 𝟙_ C ⟶ (⨁ fun _ : Fin r ↦ 𝟙_ C) ⊗ B) (μ : A ⊗ B ⟶ D) :
    v ≫ biproduct.desc a ▷ B ≫ (α_ Q A B).hom ≫ Q ◁ μ =
      ∑ j, a j ≫ Q ◁ ((ρ_ A).inv ≫ A ◁ ((v ≫ biproduct.π (fun _ : Fin r ↦ 𝟙_ C) j ▷ B) ≫ (λ_ B).hom) ≫ μ) := by
  have h : biproduct.desc a ▷ B = ∑ j, biproduct.π (fun _ : Fin r ↦ 𝟙_ C) j ▷ B ≫ a j ▷ B := by
    have h1 : (tensorRight B).map (biproduct.desc a) =
        ∑ j, (tensorRight B).map (biproduct.π (fun _ : Fin r ↦ 𝟙_ C) j ≫ a j) := by
      rw [← Functor.map_sum, biproduct.desc_eq]
    change biproduct.desc a ▷ B = _ at h1
    rw [h1]
    exact Finset.sum_congr rfl fun j _ ↦ (tensorRight B).map_comp _ _
  rw [h, Preadditive.sum_comp, Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← comp_whiskerRight_associator_comp]
  simp only [Category.assoc]

/-- Maps from the unit module are the same as sections. -/
def unitSections {X : Scheme.{u}} (N : X.Modules) : (𝟙_ X.Modules ⟶ N) ≃+ Γ(N, ⊤) := unitHomAddEquiv N

variable {X : Scheme.{u}} {R : Type u} [CommRing R] [IsNoetherianRing R] (f : X ⟶ Spec (.of R)) [IsProper f]
  (L : X.Modules) [Stacks.Ample.IsInvertibleModule X L] (hL : Stacks.Ample.IsAmple X L)

omit [IsNoetherianRing R] in
/-- If `H¹(X, K(k)) = 0`, where `K` is the kernel of the surjective map `A → B`, every section of `B(k)` comes from one of
`A(k)`. -/
theorem exists_app_twistPowFunctor_eq {A B : X.Modules} (ψ : A ⟶ B) [Epi ψ] (k : ℤ)
    (hz : IsZero (Hgroup X.ringCatSheaf ⊤ 1 (twistPow L (kernel ψ) k))) (u : Γ(twistPow L B k, ⊤)) :
    ∃ v : Γ(twistPow L A k, ⊤), ((twistPowFunctor L k).map ψ).app ⊤ v = u := by
  have hS : (ShortComplex.mk (kernel.ι ψ) ψ (kernel.condition ψ)).ShortExact :=
    { exact := ShortComplex.exact_kernel ψ
      mono_f := inferInstanceAs (Mono (kernel.ι ψ))
      epi_g := inferInstanceAs (Epi ψ) }
  exact Stacks.Cohomology.surjective_sections_of_isZero_firstCohomology X ⊤ (shortExact_map_twistPowFunctor L k hS)
    ((Stacks.Cohomology.CechAcyclic.isZero_rightDerived_evaluation_iff_isZero_Hgroup X.ringCatSheaf ⊤ 1 _).mpr hz) u

include f hL in
/-- Serre's theorem: `H¹(X, K(k)) = 0` for `k` large. -/
theorem exists_isZero_Hgroup_one_twistPow (K : X.Modules) (hK : SheafOfModules.IsCoherent K) :
    ∃ k₀ : ℤ, ∀ k : ℤ, k₀ ≤ k → IsZero (Hgroup X.ringCatSheaf ⊤ 1 (twistPow L K k)) := by
  obtain ⟨d₀, hd₀⟩ := Stacks.AlgebraicGeometry.ProperAmpleCohomology.exists_isZero_Hgroup_tensorPowTwist f K L hL
  refine ⟨d₀, fun k hk ↦ ?_⟩
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, k = d := ⟨k.toNat, by omega⟩
  exact (hd₀ d 1 (by omega) one_pos).of_iso ((Hfunctor X.ringCatSheaf ⊤ 1).mapIso
    (Stacks.RelativeVeryAmple.tensorModulesMapIso X (Iso.refl K) (tensorPowSchemeIso L (d : ℤ))))

include f hL in
/-- Let `Q` be coherent. There are an integer `d`, as large as one likes, and finitely many sections `q_j` of `Q(d)`, such that for
`m` large every section of `Q(m)` is a sum of sections `s_j q_j`, with `s_j : L^d → L^m`. -/
theorem exists_generating_sections (Q : X.Modules) (hQ : SheafOfModules.IsCoherent Q) (b : ℤ) :
    ∃ (d : ℤ) (_ : b ≤ d) (r : ℕ) (q : Fin r → Γ(twistPow L Q d, ⊤)) (m₂ : ℤ), ∀ m : ℤ, m₂ ≤ m → d ≤ m ∧
      ∀ y : Γ(twistPow L Q m, ⊤), ∃ s : Fin r → (tensorPowScheme X L d ⟶ tensorPowScheme X L m),
        y = ∑ j, ((twistPowTrans L (s j)).app Q).app ⊤ (q j) := by
  classical
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  obtain ⟨n₀, hn₀⟩ := exists_epi_biproduct_unitModule L hL Q hQ
  let d : ℤ := max b n₀
  obtain ⟨r, a, hepi⟩ : ∃ (r : ℕ) (a : Fin r → (𝟙_ X.Modules ⟶ Q ⊗ tensorPowScheme X L d)), Epi (biproduct.desc a) :=
    hn₀ d (le_max_right _ _)
  let A : X.Modules := ⨁ fun _ : Fin r ↦ 𝟙_ X.Modules
  let ψ : A ⟶ Q ⊗ tensorPowScheme X L d := biproduct.desc a
  have hAcoh : SheafOfModules.IsCoherent A :=
    Stacks.AlgebraicGeometry.RelativeSerreVanishing.isCoherent_bicone
      (biproduct.isBilimit (fun _ : Fin r ↦ 𝟙_ X.Modules))
      fun _ ↦ Stacks.AlgebraicGeometry.CoherenceCriteria.structureSheaf_isCoherent X
  have hBcoh : SheafOfModules.IsCoherent (Q ⊗ tensorPowScheme X L d : X.Modules) := Stacks.Divisors.isCoherent_twistPow L Q d
  have hK : SheafOfModules.IsCoherent (kernel ψ) := _root_.SheafOfModules.kernel_isCoherent ψ
  obtain ⟨k₀, hk₀⟩ := exists_isZero_Hgroup_one_twistPow f L hL (kernel ψ) hK
  refine ⟨d, le_max_left _ _, r, fun j ↦ unitSections _ (a j), max d (d + k₀), fun m hm ↦ ⟨le_trans (le_max_left _ _) hm, fun y ↦ ?_⟩⟩
  obtain ⟨k, rfl⟩ : ∃ k, m = d + k := ⟨m - d, by omega⟩
  let B := tensorPowScheme X L k
  let μ : tensorPowScheme X L d ⊗ B ⟶ tensorPowScheme X L (d + k) := (twistPowTensorPowIso L d k).hom
  let e : (Q ⊗ tensorPowScheme X L d) ⊗ B ≅ Q ⊗ tensorPowScheme X L (d + k) :=
    (α_ _ _ _) ≪≫ whiskerLeftIso Q (twistPowTensorPowIso L d k)
  obtain ⟨v, hv⟩ := exists_app_twistPowFunctor_eq L ψ k (hk₀ k (by have := le_trans (le_max_right _ _) hm; omega)) (e.inv.app ⊤ y)
  -- the components of `v`
  let v' : 𝟙_ X.Modules ⟶ A ⊗ B := (unitSections (A ⊗ B)).symm v
  have hadd : (tensorRight B).Additive := additive_twistPowFunctor L k
  let s : Fin r → (tensorPowScheme X L d ⟶ tensorPowScheme X L (d + k)) := fun j ↦
    (ρ_ _).inv ≫ tensorPowScheme X L d ◁ ((v' ≫ biproduct.π (fun _ : Fin r ↦ 𝟙_ X.Modules) j ▷ B) ≫ (λ_ B).hom) ≫ μ
  have hsum : v' ≫ ψ ▷ B ≫ e.hom = ∑ j, a j ≫ Q ◁ s j := comp_desc_whiskerRight_comp a v' μ
  refine ⟨s, ?_⟩
  have h1 : unitSections (Q ⊗ tensorPowScheme X L (d + k)) (v' ≫ ψ ▷ B ≫ e.hom) = y := by
    have h2 : unitSections (A ⊗ B) v' = v := (unitSections (A ⊗ B)).apply_symm_apply v
    have h3 : unitSections (Q ⊗ tensorPowScheme X L (d + k)) (v' ≫ ψ ▷ B ≫ e.hom) =
        e.hom.app ⊤ (((twistPowFunctor L k).map ψ).app ⊤ (unitSections (A ⊗ B) v')) := rfl
    rw [h3, h2]
    refine (congrArg (e.hom.app ⊤) hv).trans ?_
    have h4 : e.hom.app ⊤ (e.inv.app ⊤ y) = (e.inv ≫ e.hom).app ⊤ y := rfl
    rw [h4, e.inv_hom_id]
    rfl
  rw [← h1, hsum, map_sum]
  rfl

include f hL in
/-- Let `Q` be quasi-coherent, and `q_j` finitely many sections of modules `Q(d_j)`. If for `m` large every section of `Q(m)` is a
linear combination of sections `s q_j`, with `s : L^{d_j} → L^m`, then `Q` is coherent. -/
theorem isCoherent_of_generating_sections (Q : X.Modules) [Q.IsQuasicoherent] {ι : Type} [Finite ι] (d : ι → ℤ)
    (q : ∀ j, Γ((Scheme.Modules.pushforward f).obj (twistPow L Q (d j)), ⊤)) (m₁ : ℤ)
    (h : ∀ m : ℤ, m₁ ≤ m → ∀ y : Γ((Scheme.Modules.pushforward f).obj (twistPow L Q m), ⊤),
      y ∈ Submodule.span Γ(Spec (.of R), ⊤) {z | ∃ (j : ι) (s : tensorPowScheme X L (d j) ⟶ tensorPowScheme X L m),
        z = ((Scheme.Modules.pushforward f).map ((twistPowTrans L s).app Q)).app ⊤ (q j)}) :
    SheafOfModules.IsCoherent Q := by
  classical
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have := Fintype.ofFinite ι
  let P : ObjectProperty X.Modules := SheafOfModules.isQuasicoherent X.ringCatSheaf
  have hP : P.IsWeakSerreClass := Stacks.AlgebraicGeometry.QuasicoherentWeakSerre.isQuasicoherent_isWeakSerreClass X
  -- the maps `L^{-d_j} → Q`
  let E : ∀ j, X.Modules ≌ X.Modules := fun j ↦ (twistPowFunctor L (d j)).asEquivalence
  let q' : ∀ j, 𝟙_ X.Modules ⟶ (E j).functor.obj Q := fun j ↦ (unitSections (twistPow L Q (d j))).symm (q j)
  let M : ι → X.Modules := fun j ↦ (E j).inverse.obj (𝟙_ X.Modules)
  let a : ∀ j, M j ⟶ Q := fun j ↦ (E j).inverse.map (q' j) ≫ (E j).unitIso.inv.app Q
  have ha : ∀ j, (E j).functor.map (a j) = (E j).counitIso.hom.app (𝟙_ X.Modules) ≫ q' j := by
    intro j
    rw [Functor.map_comp]
    have h1 : (E j).functor.map ((E j).unitIso.inv.app Q) = (E j).counitIso.hom.app ((E j).functor.obj Q) := by
      rw [← cancel_epi ((E j).functor.map ((E j).unitIso.hom.app Q)), ← Functor.map_comp, Iso.hom_inv_id_app,
        CategoryTheory.Functor.map_id]
      exact ((E j).functor_unitIso_comp Q).symm
    rw [h1]
    exact (E j).counitIso.hom.naturality (q' j)
  have hM : ∀ j, SheafOfModules.IsCoherent (M j) := by
    intro j
    have hunit : SheafOfModules.IsCoherent (𝟙_ X.Modules) :=
      Stacks.AlgebraicGeometry.CoherenceCriteria.structureSheaf_isCoherent X
    let c : twistPow L (M j) (d j) ≅ 𝟙_ X.Modules := (E j).counitIso.app (𝟙_ X.Modules)
    have h1 : SheafOfModules.IsCoherent (twistPow L (M j) (d j)) :=
      Stacks.AlgebraicGeometry.CoherentDevissage.isCoherent_of_iso (R := X.ringCatSheaf) c
    have h2 := Stacks.Divisors.isCoherent_twistPow L (twistPow L (M j) (d j)) (-(d j))
    exact Stacks.AlgebraicGeometry.CoherentDevissage.isCoherent_of_iso (R := X.ringCatSheaf)
      (twistPowUntwistIso L (M j) (d j))
  let T : X.Modules := ⨁ M
  let ψ : T ⟶ Q := biproduct.desc a
  have hsum : SheafOfModules.IsCoherent T :=
    Stacks.AlgebraicGeometry.RelativeSerreVanishing.isCoherent_bicone (biproduct.isBilimit M) hM
  have hsumq : T.IsQuasicoherent := _root_.isQuasicoherent_of_isCoherent T
  -- the cokernel `C` of these maps, and the image `K`
  let C : X.Modules := cokernel ψ
  let π : Q ⟶ C := cokernel.π ψ
  let K : X.Modules := kernel π
  have hC : C.IsQuasicoherent := P.prop_cokernel ψ hsumq ‹_›
  have hKq : K.IsQuasicoherent := P.prop_kernel π ‹_› hC
  have hK : SheafOfModules.IsCoherent K := by
    have hex : (ShortComplex.mk ψ π (cokernel.condition ψ)).Exact := ShortComplex.exact_cokernel ψ
    let p : T ⟶ K := kernel.lift π ψ (cokernel.condition ψ)
    have : Epi p := hex.epi_kernelLift
    exact Stacks.AlgebraicGeometry.CoherentOfFiniteType.isCoherent_of_epi_of_isQuasicoherent hsum p
  obtain ⟨k₀, hk₀⟩ := exists_isZero_Hgroup_one_twistPow f L hL K hK
  -- the sections `q_j` are zero in `C`
  have hq : ∀ j, ((twistPowFunctor L (d j)).map π).app ⊤ (q j) = 0 := by
    intro j
    have h1 : q' j ≫ (E j).functor.map π = 0 := by
      rw [← cancel_epi ((E j).counitIso.hom.app (𝟙_ X.Modules)), comp_zero, ← Category.assoc, ← ha j, ← Functor.map_comp]
      have h2 : a j ≫ π = 0 := by
        have h3 : a j = biproduct.ι M j ≫ ψ := (biproduct.ι_desc _ _).symm
        rw [h3, Category.assoc, cokernel.condition, comp_zero]
      rw [h2, Functor.map_zero]
    have h2 : unitSections (twistPow L Q (d j)) (q' j) = q j := (unitSections (twistPow L Q (d j))).apply_symm_apply (q j)
    have h3 : unitSections (twistPow L C (d j)) (q' j ≫ (E j).functor.map π) =
        ((twistPowFunctor L (d j)).map π).app ⊤ (unitSections (twistPow L Q (d j)) (q' j)) := rfl
    refine (congrArg (((twistPowFunctor L (d j)).map π).app ⊤) h2.symm).trans (h3.symm.trans ?_)
    exact (congrArg (unitSections (twistPow L C (d j))) h1).trans (map_zero _)
  -- so `C(m)` has no sections, for `m` large
  have hzero : ∀ m : ℤ, max m₁ k₀ ≤ m → ∀ y : Γ((Scheme.Modules.pushforward f).obj (twistPow L Q m), ⊤),
      ((Scheme.Modules.pushforward f).map ((twistPowFunctor L m).map π)).app ⊤ y = 0 := by
    intro m hm y
    have hy := h m (le_trans (le_max_left _ _) hm) y
    induction hy using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨j, s, rfl⟩ := hz
      have h1 : (twistPowTrans L s).app Q ≫ (twistPowFunctor L m).map π =
          (twistPowFunctor L (d j)).map π ≫ (twistPowTrans L s).app C := ((twistPowTrans L s).naturality π).symm
      have h2 : ((twistPowTrans L s).app Q ≫ (twistPowFunctor L m).map π).app ⊤ (q j) = 0 := by
        rw [h1]
        have h3 : ((twistPowFunctor L (d j)).map π ≫ (twistPowTrans L s).app C).app ⊤ (q j) =
          ((twistPowTrans L s).app C).app ⊤ (((twistPowFunctor L (d j)).map π).app ⊤ (q j)) := rfl
        rw [h3, hq j, map_zero]
      exact h2
    | zero => exact map_zero _
    | add y z _ _ hy hz =>
      refine (map_add (((Scheme.Modules.pushforward f).map ((twistPowFunctor L m).map π)).app ⊤).hom y z).trans ?_
      exact (congrArg₂ (· + ·) hy hz).trans (add_zero _)
    | smul c y _ hy =>
      refine (Scheme.Modules.Hom.app_smul _ c y).trans ?_
      exact (congrArg (c • ·) hy).trans (smul_zero _)
  have hC0 : IsZero C := by
    refine isZero_of_forall_hom_twistPow_eq_zero L hL _ (max m₁ k₀).toNat fun m hm φ ↦ ?_
    have hm' : max m₁ k₀ ≤ (m : ℤ) := by omega
    have hsec : ∀ u : Γ(twistPow L C (m : ℤ), ⊤), u = 0 := by
      intro u
      obtain ⟨v, hv⟩ := exists_app_twistPowFunctor_eq L π (m : ℤ) (hk₀ _ (le_trans (le_max_right _ _) hm')) u
      rw [← hv]
      exact hzero m hm' v
    let e : 𝟙_ X.Modules ≅ tensorPowScheme X L 0 :=
      (Stacks.Ample.tensorPowModuleZeroIso X L).symm ≪≫ (tensorPowSchemeIso L 0).symm
    rw [← cancel_epi e.hom, comp_zero]
    exact (unitSections _).injective ((hsec _).trans (map_zero _).symm)
  have : Epi ψ := Preadditive.epi_of_isZero_cokernel ψ hC0
  exact Stacks.AlgebraicGeometry.CoherentOfFiniteType.isCoherent_of_epi_of_isQuasicoherent hsum ψ

end Sections

section Main

variable {U X : Scheme.{u}} {R : Type u} [CommRing R] [IsNoetherianRing R] (g : U ⟶ X) [IsOpenImmersion g]
  (f : X ⟶ Spec (.of R)) [IsProper f] (L : X.Modules) [Stacks.Ample.IsInvertibleModule X L] (hL : Stacks.Ample.IsAmple X L)
  (F : U.Modules) [F.IsQuasicoherent]

include hL in
omit [F.IsQuasicoherent] in
/-- If `R^qg_*F` is coherent for `q < i`, the map `Rⁱh_*(F(m)) → f_*((Rⁱg_*F)(m))` is an isomorphism for `m` large. -/
theorem exists_isIso_gradedImageEdge (i : ℕ)
    (h : ∀ q < i, SheafOfModules.IsCoherent (((Scheme.Modules.pushforward g).rightDerived q).obj F)) :
    ∃ m₁ : ℤ, ∀ m : ℤ, m₁ ≤ m → IsIso (gradedImageEdge g f L F i m) := by
  have hL' : Stacks.RelativeAmple.IsRelativelyAmple f L :=
    (Stacks.RelativeAmpleAffineBase.isRelativelyAmple_iff_isAmple f L).mpr hL
  have : IsNoetherian (Spec (.of R)) := inferInstance
  have key : ∀ q : ℕ, ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → q < i → isRightAcyclic (Scheme.Modules.pushforward f)
      (twistPow L (((Scheme.Modules.pushforward g).rightDerived q).obj F) (m : ℤ)) := by
    intro q
    by_cases hq : q < i
    · obtain ⟨m₀, hm₀⟩ := exists_isRightAcyclic_twistPow f L hL' _ (h q hq)
      exact ⟨m₀, fun m hm _ ↦ hm₀ m hm⟩
    · exact ⟨0, fun _ _ h ↦ absurd h hq⟩
  choose m₀ hm₀ using key
  refine ⟨((Finset.range i).sup m₀ : ℕ), fun m hm ↦ ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = k := ⟨m.toNat, by omega⟩
  refine isIso_gradedImageEdge g f L F k i fun q hq ↦ hm₀ q k ?_ hq
  exact (Finset.le_sup (f := m₀) (Finset.mem_range.2 hq)).trans (by omega)

omit [F.IsQuasicoherent] in
/-- If `R^qg_*F` is coherent for `q ≤ i`, then `Rⁱh_*(F(m))` is coherent. -/
theorem isCoherent_gradedImage (i : ℕ) (m : ℤ)
    (h : ∀ q ≤ i, SheafOfModules.IsCoherent (((Scheme.Modules.pushforward g).rightDerived q).obj F)) :
    SheafOfModules.IsCoherent (gradedImage g f L F i m) := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have h1 : ∀ q ≤ i, SheafOfModules.IsCoherent
      (((Scheme.Modules.pushforward g).rightDerived q).obj (twistPow (pullbackInvertible g L) F m)) := by
    intro q hq
    have := h q hq
    have := Stacks.Divisors.isCoherent_twistPow L (((Scheme.Modules.pushforward g).rightDerived q).obj F) m
    let e : ((Scheme.Modules.pushforward g).rightDerived q).obj (twistPow (pullbackInvertible g L) F m) ≅
        twistPow L (((Scheme.Modules.pushforward g).rightDerived q).obj F) m :=
      (rightDerivedPushforwardTwistIso g L m q).app F
    exact Stacks.AlgebraicGeometry.CoherentDevissage.isCoherent_of_iso (R := X.ringCatSheaf) e
  have h2 := isCoherent_rightDerived_comp_of_isProper f g (twistPow (pullbackInvertible g L) F m) i h1 i le_rfl
  exact Stacks.AlgebraicGeometry.CoherentDevissage.isCoherent_of_iso (R := (Spec (.of R)).ringCatSheaf)
    (gradedImageIso g f L F i m)

include hL in
/-- **XII.5.2** over an affine base: let `S = Spec R` with `R` noetherian, `f : X → S` proper, `L` an ample invertible module on
`X`, `g : U → X` an open immersion, `h = f ∘ g`, `F` a quasi-coherent module on `U`, and `n`, `m₀` integers. The following are
equivalent:
(i) `Rⁱg_*F` is coherent for `i ≤ n`;
(ii) the graded module `⨁ Rⁱh_*(F(m))` (`m ≥ m₀`) is of finite type for `i ≤ n`.

SGA takes any locally noetherian `S`, and modules over a graded algebra `𝒮` with `X ⊆ Proj(𝒮)`. Here `f` is proper (as in the
proof), and the modules are over `⨁ f_*(L^k)`, `k ≥ 0`. -/
theorem forall_isCoherent_iff_isFiniteGradedDirectImage (n : ℕ) (m₀ : ℤ) :
    (∀ i ≤ n, SheafOfModules.IsCoherent (((Scheme.Modules.pushforward g).rightDerived i).obj F)) ↔
      ∀ i ≤ n, IsFiniteGradedDirectImage g f L F i m₀ := by
  classical
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  constructor
  · intro h i hi
    obtain ⟨m₁, hm₁⟩ := exists_isIso_gradedImageEdge g f L hL F i fun q hq ↦ h q (by omega)
    obtain ⟨d, hd, r, q, m₂, hq⟩ := exists_generating_sections f L hL _ (h i hi) (max m₀ m₁)
    have hdiso := hm₁ d (le_trans (le_max_right _ _) hd)
    let x : Fin r → Γ(gradedImage g f L F i d, ⊤) := fun j ↦ (inv (gradedImageEdge g f L F i d)).app ⊤ (q j)
    have hxq : ∀ j, (gradedImageEdge g f L F i d).app ⊤ (x j) = q j := by
      intro j
      have h1 : (gradedImageEdge g f L F i d).app ⊤ (x j) =
        (inv (gradedImageEdge g f L F i d) ≫ gradedImageEdge g f L F i d).app ⊤ (q j) := rfl
      rw [h1, IsIso.inv_hom_id]
      rfl
    -- the finitely many degrees between `m₀` and `m₂`
    have hfin : ∀ m : ℤ, ∃ (N : ℕ) (t : Fin N → Γ(gradedImage g f L F i m, ⊤)),
        Submodule.span Γ(Spec (.of R), ⊤) (Set.range t) = ⊤ := by
      intro m
      have hc := isCoherent_gradedImage g f L F i m fun q hq ↦ h q (by omega)
      obtain ⟨_, _⟩ := Stacks.AlgebraicGeometry.CoherentTFAE.isQuasicoherent_isFiniteType_of_isCoherent
        (gradedImage g f L F i m)
      have := finite_sections_of_isFiniteType (gradedImage g f L F i m) (isAffineOpen_top (Spec (.of R)))
      exact Module.Finite.exists_fin
    choose N t ht using hfin
    refine ⟨Fin r ⊕ (Σ m : Finset.Ico m₀ m₂, Fin (N m.1)), inferInstance,
      fun j ↦ match j with
        | .inl _ => d
        | .inr p => p.1.1,
      fun j ↦ match j with
        | .inl j => x j
        | .inr p => t p.1.1 p.2, ?_, fun m hm y ↦ ?_⟩
    · rintro (j | p)
      · exact le_trans (le_max_left _ _) hd
      · exact (Finset.mem_Ico.1 p.1.2).1
    · rcases lt_or_ge m m₂ with hlt | hge
      · have hy : y ∈ Submodule.span Γ(Spec (.of R), ⊤) (Set.range (t m)) := by rw [ht m]; trivial
        refine Submodule.span_mono ?_ hy
        rintro _ ⟨k, rfl⟩
        refine ⟨.inr ⟨⟨m, Finset.mem_Ico.2 ⟨hm, hlt⟩⟩, k⟩, 𝟙 _, le_rfl, ?_⟩
        rw [gradedImageMap_id]
        rfl
      · obtain ⟨hdm, hsum⟩ := hq m hge
        have := hm₁ m (le_trans (le_trans (le_max_right _ _) hd) hdm)
        obtain ⟨s, hs⟩ := hsum ((gradedImageEdge g f L F i m).app ⊤ y)
        have hinj : Function.Injective ((gradedImageEdge g f L F i m).app ⊤) := by
          refine Function.LeftInverse.injective (g := (inv (gradedImageEdge g f L F i m)).app ⊤) fun z ↦ ?_
          have h1 : (inv (gradedImageEdge g f L F i m)).app ⊤ ((gradedImageEdge g f L F i m).app ⊤ z) =
            (gradedImageEdge g f L F i m ≫ inv (gradedImageEdge g f L F i m)).app ⊤ z := rfl
          rw [h1, IsIso.hom_inv_id]
          rfl
        have hy : y = ∑ j, (gradedImageMap g f L F i (s j)).app ⊤ (x j) := by
          refine hinj ?_
          rw [map_sum]
          refine hs.trans (Finset.sum_congr rfl fun j _ ↦ ?_)
          have h1 : (gradedImageEdge g f L F i m).app ⊤ ((gradedImageMap g f L F i (s j)).app ⊤ (x j)) =
            (gradedImageMap g f L F i (s j) ≫ gradedImageEdge g f L F i m).app ⊤ (x j) := rfl
          rw [h1, gradedImageMap_edge, ← hxq j]
          rfl
        rw [hy]
        exact Submodule.sum_mem _ fun j _ ↦ Submodule.subset_span ⟨.inl j, s j, hdm, rfl⟩
  · intro h i
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      intro hi
      have hqc : (((Scheme.Modules.pushforward g).rightDerived i).obj F).IsQuasicoherent := by
        have : (((Scheme.Modules.pushforward g).rightDerivedPlus (i : ℤ)).obj F).IsQuasicoherent :=
          Stacks.AlgebraicGeometry.Tag01XJQcohInduction.higherDirectImage_isQuasicoherent g F _
        exact Scheme.Modules.isQuasicoherent_of_iso
          ((Stacks.DerivedIndexing.rightDerivedIso (Scheme.Modules.pushforward g) i).app F).symm
      obtain ⟨m₁, hm₁⟩ := exists_isIso_gradedImageEdge g f L hL F i fun q hq ↦ ih q hq (by omega)
      obtain ⟨ι, _, d, x, hd, hx⟩ := h i hi
      refine isCoherent_of_generating_sections f L hL _ d (fun j ↦ (gradedImageEdge g f L F i (d j)).app ⊤ (x j))
        (max m₀ m₁) fun m hm y ↦ ?_
      have := hm₁ m (le_trans (le_max_right _ _) hm)
      have hy : (gradedImageEdge g f L F i m).app ⊤ ((inv (gradedImageEdge g f L F i m)).app ⊤ y) = y := by
        have h1 : (gradedImageEdge g f L F i m).app ⊤ ((inv (gradedImageEdge g f L F i m)).app ⊤ y) =
          (inv (gradedImageEdge g f L F i m) ≫ gradedImageEdge g f L F i m).app ⊤ y := rfl
        rw [h1, IsIso.inv_hom_id]
        rfl
      rw [← hy]
      have hmem := hx m (le_trans (le_max_left _ _) hm) ((inv (gradedImageEdge g f L F i m)).app ⊤ y)
      generalize (inv (gradedImageEdge g f L F i m)).app ⊤ y = y' at hmem
      induction hmem using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨j, s, -, rfl⟩ := hz
        refine Submodule.subset_span ⟨j, s, ?_⟩
        have h1 : (gradedImageEdge g f L F i m).app ⊤ ((gradedImageMap g f L F i s).app ⊤ (x j)) =
          (gradedImageMap g f L F i s ≫ gradedImageEdge g f L F i m).app ⊤ (x j) := rfl
        rw [h1, gradedImageMap_edge]
        rfl
      | zero => rw [map_zero]; exact zero_mem _
      | add y z _ _ hy hz => rw [map_add]; exact add_mem hy hz
      | smul c y _ hy =>
        have h1 : (gradedImageEdge g f L F i m).app ⊤ (c • y) = c • (gradedImageEdge g f L F i m).app ⊤ y :=
          Scheme.Modules.Hom.app_smul _ c y
        rw [h1]
        exact Submodule.smul_mem _ c hy

end Main

section Proper

variable {X : Scheme.{u}} {R : Type u} [CommRing R] [IsNoetherianRing R] (f : X ⟶ Spec (.of R)) [IsProper f] (L : X.Modules)
  [Stacks.Ample.IsInvertibleModule X L] (hL : Stacks.Ample.IsAmple X L) (G : X.Modules)

include hL in
/-- **XII.5.3** a): let `f : X → S` be proper, `S = Spec R` with `R` noetherian, `L` an ample invertible module on `X`, and `G`
coherent on `X`. Then the graded module `⨁ Rⁱf_*(G(m))` (`m ≥ m₀`) is of finite type, for all `i` and `m₀`.

SGA takes any locally noetherian `S`, and modules over a graded algebra `𝒮` with `X ⊆ Proj(𝒮)`; here they are over
`⨁ f_*(L^k)`, `k ≥ 0`. -/
theorem isFiniteGradedDirectImage_of_isCoherent (hG : SheafOfModules.IsCoherent G) (i : ℕ) (m₀ : ℤ) :
    IsFiniteGradedDirectImage (𝟙 X) f L G i m₀ := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have hq : G.IsQuasicoherent := _root_.isQuasicoherent_of_isCoherent G
  refine (forall_isCoherent_iff_isFiniteGradedDirectImage (𝟙 X) f L hL G i m₀).1 (fun j _ ↦ ?_) i le_rfl
  have := AlgebraicGeometry.ProperCoherenceWitness.higherDirectImageIsCoherent X X (𝟙 X) inferInstance inferInstance G hG j
  exact Stacks.AlgebraicGeometry.CoherentDevissage.isCoherent_of_iso (R := X.ringCatSheaf)
    ((Stacks.DerivedIndexing.rightDerivedIso (Scheme.Modules.pushforward (𝟙 X)) j).app G)

include hL in
/-- **XII.1.5**, the last part: let `f : X → S` be proper, `S = Spec R` with `R` noetherian, `L` ample on `X`, `F` coherent on
`X` and flat over `S`. If, on every fibre, `F_s` has depth `> n` at the closed points, and if `i ≤ n`, then there is `m₀` such that
`Rⁱf_*(F(m)) = 0` for `m ≤ m₀`, and `⨁ Rⁱf_*(F(m))` (`m ≥ m₀`) is of finite type. So the graded module of all
`Rⁱf_*(F(m))`, `m` an integer, is of finite type.

Compared with SGA: the base is affine; the condition is on the depth, in all degrees `≤ n`, and on all fibres. -/
theorem exists_isZero_and_isFiniteGradedDirectImage_of_relativeDepth (hG : SheafOfModules.IsCoherent G)
    (hflat : IsFlatOver f.toLRSHom.toShHom G) (n : ℕ) (hdepth : HasRelativeDepthGT f G n) (i : ℕ) (hi : i ≤ n) :
    ∃ m₀ : ℤ, (∀ m ≤ m₀, IsZero (((Scheme.Modules.pushforward f).rightDerived i).obj (twistPow L G m))) ∧
      IsFiniteGradedDirectImage (𝟙 X) f L G i m₀ := by
  have hL' : Stacks.RelativeAmple.IsRelativelyAmple f L :=
    (Stacks.RelativeAmpleAffineBase.isRelativelyAmple_iff_isAmple f L).mpr hL
  have : IsNoetherian (Spec (.of R)) := inferInstance
  obtain ⟨m₀, hm₀⟩ := exists_isZero_rightDerived_pushforward_twistPow_of_relativeDepth f L hL' G hflat n hdepth
  exact ⟨m₀, fun m hm ↦ hm₀ m hm i hi, isFiniteGradedDirectImage_of_isCoherent f L hL G hG i m₀⟩

end Proper

end SGA.SGA2.ExposeXII
