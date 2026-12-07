/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import StacksFrontier.CategoryTheory.Sites.Cohomology.Acyclicity.TotallyAcyclicCriterion
import StacksFrontier.CategoryTheory.Sites.QuasiCompact.FiniteCoproducts
import SGA.SGA4.ExposeV.FlasqueSheaves

/-!
# SGA 4 V 4.5: flasque sheaves and Čech cohomology

`(C, J)` is a small site, and `E` is the topos of sheaves of sets on it. Coefficients are abelian
sheaves.

A sheaf `F` is flasque if and only if the Čech groups of all epimorphisms vanish in degrees `≥ 1`
(`isTotallyAcyclic_iff_cechComplexExactPos`). Stacks 07A1 (`isTotallyAcyclic_iff`) has one more
condition; it is not needed.

A family `(X_i → X)` and the one arrow `∐ X_i → X` have the same Čech complex, because sums in a
topos are disjoint and commute with base change. So the statement with one arrow is the statement
with families.
-/

universe w w₂

open CategoryTheory Limits Opposite Abelian Stacks.Cohomology

namespace SGA.SGA4.ExposeV

variable {C : Type w} [SmallCategory C] (J : GrothendieckTopology C)

/-- The complex `⋯ → ℤ[K' ×_K K'] → ℤ[K']` of an arrow `g : K' → K`. -/
noncomputable abbrev cechChain {K' K : Cᵒᵖ ⥤ Type w} (g : K' ⟶ K) :
    ChainComplex (Sheaf J AddCommGrpCat.{w}) ℕ :=
  (SimplicialObject.freeAbelianSheafComplexFunctor J).obj (Arrow.mk g).cechNerve

/-- The exact sequence `0 → Z_{i+1} → ℤ[K'_i] → Z_i → 0` in the complex of an epimorphism. -/
theorem shortExact_cechChain {K' K : Cᵒᵖ ⥤ Type w} (g : K' ⟶ K)
    (hg : Presheaf.IsLocallySurjective J g) (i : ℕ) :
    (ShortComplex.mk ((cechChain J g).fromOpcycles (i + 1) i) ((cechChain J g).pOpcycles i)
      (ColimitsOfCohomology.fromOpcycles_comp_pOpcycles _ i)).ShortExact :=
  ColimitsOfCohomology.shortExact_opcycles_of_exactAt _ i
    (exactAt_cechNerveFreeChainComplex J g hg i)

/-- What the vanishing of Čech groups says: every map `Z_{n+1} → F` extends to `ℤ[K'_n]`. -/
theorem cechComplexExactPos_iff (F : Sheaf J AddCommGrpCat.{w}) : CechComplexExactPos J F ↔
    ∀ {K' K : Sheaf J (Type w)} (g : K' ⟶ K), Epi g → ∀ (n : ℕ)
      (a : (cechChain J g.hom).opcycles (n + 1) ⟶ F),
        ∃ b, (cechChain J g.hom).fromOpcycles (n + 1) n ≫ b = a :=
  ⟨fun h _ _ g hg n ↦ (ChainComplex.exactAt_homComplexFunctor_obj_succ_iff _ F n).1 (h g hg n),
    fun h _ _ g hg n ↦ (ChainComplex.exactAt_homComplexFunctor_obj_succ_iff _ F n).2 (h g hg n)⟩

/-- Let `0 → Z → X → K → 0` be exact, and suppose that `X → K` goes through `K' → K`. Let `x` be a
class in `Ext¹(K, F)` that dies on `K'`. If all maps `Z → F` extend to `X`, then `x = 0`. -/
theorem ext_eq_zero_of_extension {A : Type*} [Category* A] [Abelian A] [HasExt.{w₂} A]
    {T : ShortComplex A} (hT : T.ShortExact) {K K' F : A} (e : T.X₃ ≅ K) {m : K' ⟶ K}
    {u : T.X₂ ⟶ K'} (hu : T.g ≫ e.hom = u ≫ m) (x : Ext.{w₂} K F 1)
    (hx : (Ext.mk₀ m).comp x (zero_add 1) = 0) (h : ∀ a : T.X₁ ⟶ F, ∃ b, T.f ≫ b = a) : x = 0 := by
  have hy : (Ext.mk₀ e.hom).comp x (zero_add 1) = 0 := by
    obtain ⟨a, ha⟩ := Ext.contravariant_sequence_exact₃ hT F
      ((Ext.mk₀ e.hom).comp x (zero_add 1)) (by
        rw [← Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀, hu, ← Ext.mk₀_comp_mk₀,
          Ext.comp_assoc_of_second_deg_zero, hx, Ext.comp_zero]) (add_zero 1)
    obtain ⟨a, rfl⟩ := (Ext.mk₀_bijective _ _).2 a
    obtain ⟨b, hb⟩ := h a
    rw [← ha, ← hb, ← Ext.mk₀_comp_mk₀]
    exact hT.extClass_comp_assoc (Ext.mk₀ b)
  have h₁ : x = (Ext.mk₀ e.inv).comp ((Ext.mk₀ e.hom).comp x (zero_add 1)) (zero_add 1) := by
    rw [← Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀, e.inv_hom_id, Ext.mk₀_id_comp]
  rw [h₁, hy, Ext.comp_zero]

variable {J} {S : ShortComplex (Sheaf J AddCommGrpCat.{w})} (hS : S.ShortExact)

include hS in
/-- Let `0 → F → I → Q → 0` be exact. Every section of `Q` over `K` comes from `I` after an
epimorphism `K' → K`. -/
theorem exists_epi_lift {K : Sheaf J (Type w)} (s : (freeSheaf J).obj K ⟶ S.X₃) :
    ∃ (K' : Sheaf J (Type w)) (g : K' ⟶ K) (t : (freeSheaf J).obj K' ⟶ S.X₂),
      Epi g ∧ t ≫ S.g = (freeSheaf J).map g ≫ s := by
  let U := sheafCompose J (forget AddCommGrpCat.{w})
  let adj := freeSheafAdj J
  have hepi : Epi (U.map S.g) := by
    have := hS.epi_g
    have h := (Sheaf.isLocallySurjective_iff_epi' AddCommGrpCat.{w} S.g).2 this
    exact (Sheaf.isLocallySurjective_iff_epi (U.map S.g)).1 ⟨fun s ↦ h.imageSieve_mem s⟩
  have hpb : IsPullback (pullback.fst (U.map S.g) (adj.homEquiv _ _ s))
      (pullback.snd (U.map S.g) (adj.homEquiv _ _ s)) (U.map S.g) (adj.homEquiv _ _ s) :=
    IsPullback.of_hasPullback _ _
  have hsnd : Epi (pullback.snd (U.map S.g) (adj.homEquiv _ _ s)) :=
    _root_.Sheaf.epi_pullback_snd _ _ hepi
  refine ⟨_, pullback.snd (U.map S.g) (adj.homEquiv _ _ s),
    (adj.homEquiv _ _).symm (pullback.fst (U.map S.g) (adj.homEquiv _ _ s)), hsnd, ?_⟩
  apply (adj.homEquiv _ _).injective
  rw [adj.homEquiv_naturality_right, Equiv.apply_symm_apply, adj.homEquiv_naturality_left]
  exact hpb.w

variable [HasExt.{w₂} (Sheaf J AddCommGrpCat.{w})] {F : Sheaf J AddCommGrpCat.{w}}

/-- If the Čech groups of `F` vanish, then `H¹(K, F) = 0` for all `K`. A class dies on some `K'`, so
it is a Čech class. -/
theorem subsingleton_extOne_of_cechComplexExactPos (hF : CechComplexExactPos J F)
    (K : Sheaf J (Type w)) : Subsingleton (Ext.{w₂} ((freeSheaf J).obj K) F 1) := by
  let I := (EnoughInjectives.presentation F).some
  let S : ShortComplex (Sheaf J AddCommGrpCat.{w}) :=
    ShortComplex.mk I.f (cokernel.π I.f) (cokernel.condition _)
  have hS : S.ShortExact :=
    { exact := ShortComplex.exact_cokernel I.f
      mono_f := I.mono
      epi_g := inferInstanceAs (Epi (cokernel.π I.f)) }
  have hI : Injective S.X₂ := I.injective
  refine subsingleton_of_forall_eq 0 fun x ↦ ?_
  obtain ⟨s, rfl⟩ := Ext.covariant_sequence_exact₁ _ hS x
    ((Ext.subsingleton_of_injective _ S.X₂ 0).elim _ _) rfl
  obtain ⟨s, rfl⟩ := (Ext.mk₀_bijective _ _).2 s
  obtain ⟨K', g, t, hg, ht⟩ := exists_epi_lift hS s
  have hgl := isLocallySurjective_hom_of_epi J g hg
  have hT := shortExact_cechChain J g.hom hgl 0
  let e := cechOpcyclesZeroIso J g.hom hgl
  -- the map `ℤ[K'_0] → Z_0 = ℤ[K]` goes through `ℤ[K']`
  obtain ⟨u, hu⟩ : ∃ u : (cechChain J g.hom).X 0 ⟶ (freeSheaf J).obj K',
      (cechChain J g.hom).pOpcycles 0 ≫ e.hom = u ≫ (freeSheaf J).map g := by
    refine ⟨(Presheaf.freeAbelianSheaf J).map (WidePullback.π (fun _ : Fin 1 ↦ g.hom) 0), ?_⟩
    refine (HomologicalComplex.p_descOpcycles _ _ _ (by simp)
      (SimplicialObject.Augmented.d_comp_freeAbelianSheafAugZero J
        (Arrow.mk g.hom).augmentedCechNerve 1)).trans ?_
    refine Eq.trans ?_ ((Presheaf.freeAbelianSheaf J).map_comp _ _)
    exact congrArg (Presheaf.freeAbelianSheaf J).map
      (WidePullback.π_arrow (fun _ : Fin 1 ↦ g.hom) 0).symm
  -- the class dies on `K'`
  have hdie : (Ext.mk₀ ((freeSheaf J).map g)).comp
      ((Ext.mk₀ s).comp hS.extClass (zero_add 1)) (zero_add 1) = 0 := by
    rw [← Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀, ← ht, ← Ext.mk₀_comp_mk₀,
      Ext.comp_assoc_of_second_deg_zero, hS.comp_extClass, Ext.comp_zero]
  exact ext_eq_zero_of_extension hT e hu _ hdie ((cechComplexExactPos_iff J F).1 hF g hg 0)

omit [HasExt.{w₂} (Sheaf J AddCommGrpCat.{w})] in
/-- If the Čech groups of `F` vanish, then every map `Z_{n+1} → Q` lifts to `I`, and so the Čech
groups of `Q` vanish. Here `0 → F → I → Q → 0` is exact and `I` is injective. -/
theorem cechComplexExactPos_quotient (hS : S.ShortExact) [Injective S.X₂]
    (hF : CechComplexExactPos J S.X₁) : CechComplexExactPos J S.X₃ := by
  have : HasExt.{w} (Sheaf J AddCommGrpCat.{w}) := inferInstance
  rw [cechComplexExactPos_iff]
  intro K' K g hg n a
  have hgl := isLocallySurjective_hom_of_epi J g hg
  have hT := shortExact_cechChain J g.hom hgl
  have h₂ := (cechComplexExactPos_iff J S.X₁).1 hF g hg (n + 1)
  -- `Ext¹(Z_{n+1}, F) = 0`
  have h₁ : Subsingleton (Ext.{w} ((cechChain J g.hom).opcycles (n + 1)) S.X₁ 1) := by
    refine subsingleton_of_forall_eq 0 fun x ↦ ?_
    have hX : Subsingleton (Ext.{w} ((cechChain J g.hom).X (n + 1)) S.X₁ 1) := by
      let Q := (Arrow.mk g.hom).cechNerve.obj (op (SimplexCategory.mk (n + 1)))
      exact subsingleton_ext_freeAbelianSheaf_of_sheafify J S.X₁ Q 1
        (subsingleton_extOne_of_cechComplexExactPos hF ((presheafToSheaf J (Type w)).obj Q))
    obtain ⟨b, rfl⟩ := Ext.contravariant_sequence_exact₃ (hT (n + 1)) S.X₁ x (hX.elim _ _)
      (add_zero 1)
    obtain ⟨b, rfl⟩ := (Ext.mk₀_bijective _ _).2 b
    obtain ⟨c, hc⟩ := h₂ b
    rw [← hc, ← Ext.mk₀_comp_mk₀]
    exact (hT (n + 1)).extClass_comp_assoc (Ext.mk₀ c)
  obtain ⟨l, hl⟩ := Ext.covariant_sequence_exact₃ _ hS (Ext.mk₀.{w} a) (zero_add 1) (h₁.elim _ _)
  obtain ⟨l, rfl⟩ := (Ext.mk₀_bijective _ _).2 l
  rw [Ext.mk₀_comp_mk₀] at hl
  have hl' : l ≫ S.g = a := (Ext.mk₀_bijective _ _).1 hl
  have := (hT n).mono_f
  exact ⟨Injective.factorThru l ((cechChain J g.hom).fromOpcycles (n + 1) n) ≫ S.g, by
    rw [← Category.assoc, Injective.comp_factorThru, hl']⟩

/-- The substantial half of V.4.5: if all Čech groups of `F` vanish, then `F` is flasque. -/
theorem isTotallyAcyclic_of_cechComplexExactPos (hF : CechComplexExactPos J F) :
    IsTotallyAcyclic.{w₂} J F := by
  intro K q hq
  let I := (EnoughInjectives.presentation F).some
  let S : ShortComplex (Sheaf J AddCommGrpCat.{w}) :=
    ShortComplex.mk I.f (cokernel.π I.f) (cokernel.condition _)
  have hS : S.ShortExact :=
    { exact := ShortComplex.exact_cokernel I.f
      mono_f := I.mono
      epi_g := inferInstanceAs (Epi (cokernel.π I.f)) }
  have hI : Injective S.X₂ := I.injective
  induction q, hq using Nat.le_induction generalizing F with
  | base => exact subsingleton_extOne_of_cechComplexExactPos hF K
  | succ q hq ih =>
      refine subsingleton_of_forall_eq 0 fun x ↦ ?_
      obtain ⟨y, rfl⟩ := Ext.covariant_sequence_exact₁ _ hS x
        ((Ext.subsingleton_of_injective _ S.X₂ q).elim _ _) rfl
      have hsub : Subsingleton (Ext.{w₂} ((Presheaf.freeAbelianSheaf J).obj K.obj) S.X₃ q) :=
        ih (F := S.X₃) (cechComplexExactPos_quotient hS hF)
          { exact := ShortComplex.exact_cokernel (EnoughInjectives.presentation S.X₃).some.f
            mono_f := (EnoughInjectives.presentation S.X₃).some.mono
            epi_g := inferInstanceAs
              (Epi (cokernel.π (EnoughInjectives.presentation S.X₃).some.f)) }
          (EnoughInjectives.presentation S.X₃).some.injective
      rw [hsub.elim y 0, Ext.zero_comp]

variable (J) (F) in
/-- V.4.5: an abelian sheaf `F` on a small site is flasque if and only if for every epimorphism
`K' → K` of sheaves of sets the Čech groups `H^q((K' → K), F)`, `q ≥ 1`, are zero. SGA has
epimorphic
families; a family `(X_i → X)` has the same Čech complex as the arrow `∐ X_i → X`. Sheaves of
abelian groups; for sheaves of modules see 4.4. -/
theorem isTotallyAcyclic_iff_cechComplexExactPos :
    IsTotallyAcyclic.{w₂} J F ↔ CechComplexExactPos J F :=
  ⟨cechComplexExactPos_of_isTotallyAcyclic J F, isTotallyAcyclic_of_cechComplexExactPos⟩

end SGA.SGA4.ExposeV
