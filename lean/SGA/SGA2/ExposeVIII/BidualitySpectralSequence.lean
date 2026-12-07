/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA2.ExposeI.InjectiveResolutionIntCohomology
import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
import Mathlib.CategoryTheory.Abelian.Ext
import StacksFrontier.Algebra.Homology.RightDerivedDeltaEpi

/-!
# SGA 2, VIII.1.2: homology of the complexes `T(Hom(P, C))`

Let `A` be a noetherian ring and `T` a left exact functor on `A`-modules such that
`R¹T(Hom(N, C)) = 0` for every module `N` of finite type and every injective module `C`. Then the functor
`N ↦ T(Hom(N, C))` is exact on modules of finite type, if `C` is injective. So it commutes with the
homology of complexes of modules of finite type, in a way that is natural in `C`.

This is the first step of the proof of VIII.1.2.
-/

noncomputable section

universe v w u

open CategoryTheory Limits Opposite HomologicalComplex

namespace SGA.SGA2.ExposeVIII

variable {A : Type u} [CommRing A] {D : Type w} [Category.{v} D] [Abelian D]

/-! ### The functors `N ↦ Hom(N, C)` and `N ↦ T(Hom(N, C))` -/

/-- `Hom(-, C)` turns an exact sequence `X₁ → X₂ → X₃ → 0` into an exact sequence
`Hom(X₂, C) ← Hom(X₃, C) ← 0`, exact in the middle. -/
theorem exact_op_map_linearYoneda (S : ShortComplex (ModuleCat.{u} A)) (hS : S.Exact) [Epi S.g]
    (C : ModuleCat.{u} A) :
    (S.op.map ((linearYoneda A (ModuleCat.{u} A)).obj C)).Exact := by
  rw [ShortComplex.moduleCat_exact_iff]
  intro (x : S.X₂ ⟶ C) (hx : S.f ≫ x = 0)
  exact ⟨hS.gIsCokernel.desc (CokernelCofork.ofπ x hx),
    hS.gIsCokernel.fac (CokernelCofork.ofπ x hx) WalkingParallelPair.one⟩

instance mono_op_map_linearYoneda_f (S : ShortComplex (ModuleCat.{u} A)) [Epi S.g]
    (C : ModuleCat.{u} A) :
    Mono (S.op.map ((linearYoneda A (ModuleCat.{u} A)).obj C)).f := by
  rw [ModuleCat.mono_iff_injective]
  intro (x : S.X₃ ⟶ C) (y : S.X₃ ⟶ C) (hxy : S.g ≫ x = S.g ≫ y)
  exact (cancel_epi S.g).mp hxy

/-- `Hom(-, C)` is exact if `C` is injective. -/
theorem shortExact_op_map_linearYoneda (S : ShortComplex (ModuleCat.{u} A)) (hS : S.ShortExact)
    (C : ModuleCat.{u} A) [Injective C] :
    (S.op.map ((linearYoneda A (ModuleCat.{u} A)).obj C)).ShortExact := by
  have hm : Mono S.f := hS.mono_f
  have he : Epi S.g := hS.epi_g
  have hepi : Epi (S.op.map ((linearYoneda A (ModuleCat.{u} A)).obj C)).g := by
    rw [ModuleCat.epi_iff_surjective]
    intro (x : S.X₁ ⟶ C)
    exact ‹Injective C›.factors x S.f
  exact { exact := exact_op_map_linearYoneda S hS.exact C }

variable (T : ModuleCat.{u} A ⥤ D) [T.Additive] [PreservesFiniteLimits T]

/-- The condition of VIII.1.2 on the functor `T`: `R¹T(Hom(N, C)) = 0` for every module `N` of finite type
and every injective module `C`. -/
def IsAcyclicOnHom : Prop :=
  ∀ (N C : ModuleCat.{u} A) [Module.Finite A N] [Injective C],
    IsZero ((T.rightDerived 1).obj (ModuleCat.of A (N ⟶ C)))

variable {T}

/-- `N ↦ T(Hom(N, C))` turns an exact sequence `X₁ → X₂ → X₃ → 0` into an exact sequence. -/
theorem exact_op_map_linearYoneda_comp (S : ShortComplex (ModuleCat.{u} A)) (hS : S.Exact) [Epi S.g]
    (C : ModuleCat.{u} A) :
    (S.op.map ((linearYoneda A (ModuleCat.{u} A)).obj C ⋙ T)).Exact :=
  (exact_op_map_linearYoneda S hS C).map_of_mono_of_preservesKernel T inferInstance inferInstance

instance mono_op_map_linearYoneda_comp_f (S : ShortComplex (ModuleCat.{u} A)) [Epi S.g]
    (C : ModuleCat.{u} A) :
    Mono (S.op.map ((linearYoneda A (ModuleCat.{u} A)).obj C ⋙ T)).f :=
  inferInstanceAs (Mono (T.map (S.op.map ((linearYoneda A (ModuleCat.{u} A)).obj C)).f))

/-- `N ↦ T(Hom(N, C))` is exact on modules of finite type, if `C` is injective. -/
theorem epi_op_map_linearYoneda_comp_g (hT : IsAcyclicOnHom T) (S : ShortComplex (ModuleCat.{u} A))
    (hS : S.ShortExact) [Module.Finite A S.X₃] (C : ModuleCat.{u} A) [Injective C] :
    Epi (S.op.map ((linearYoneda A (ModuleCat.{u} A)).obj C ⋙ T)).g :=
  Stacks.Cohomology.RightDerivedDelta.epi_map_g_of_isZero_rightDerived_one
    (shortExact_op_map_linearYoneda S hS C) T (hT S.X₃ C)

variable [IsNoetherianRing A]

/-- The left homology data of `T(Hom(X₃, C)) → T(Hom(X₂, C)) → T(Hom(X₁, C))` given by
`T(Hom(H, C))`, where `H` is the homology of `X₁ → X₂ → X₃`. -/
def homLeftHomologyData (hT : IsAcyclicOnHom T) (S : ShortComplex (ModuleCat.{u} A))
    [Module.Finite A S.X₂] [Module.Finite A S.X₃] (C : ModuleCat.{u} A) [Injective C] :
    (S.op.map ((linearYoneda A (ModuleCat.{u} A)).obj C ⋙ T)).LeftHomologyData := by
  let Φ := (linearYoneda A (ModuleCat.{u} A)).obj C ⋙ T
  let S₁ : ShortComplex (ModuleCat.{u} A) := ShortComplex.mk S.f S.pOpcycles S.f_pOpcycles
  have : Epi S₁.g := inferInstanceAs (Epi S.pOpcycles)
  have hS₁ : S₁.Exact := S₁.exact_of_g_is_cokernel S.opcyclesIsCokernel
  have hk : IsLimit (KernelFork.ofι (Φ.map S.pOpcycles.op)
      (show Φ.map S.pOpcycles.op ≫ Φ.map S.f.op = 0 from (S₁.op.map Φ).zero)) :=
    (exact_op_map_linearYoneda_comp S₁ hS₁ C).fIsKernel
  have hf' : hk.lift (KernelFork.ofι (Φ.map S.g.op)
      (show Φ.map S.g.op ≫ Φ.map S.f.op = 0 from (S.op.map Φ).zero)) =
        Φ.map S.fromOpcycles.op := by
    refine Fork.IsLimit.hom_ext hk ?_
    refine (hk.fac _ WalkingParallelPair.zero).trans ?_
    change Φ.map S.g.op = Φ.map S.fromOpcycles.op ≫ Φ.map S.pOpcycles.op
    rw [← Φ.map_comp, ← op_comp, S.p_fromOpcycles]
  -- the homology is the kernel of `Q → X₃`; let `B` be the image
  let S₂ : ShortComplex (ModuleCat.{u} A) :=
    ShortComplex.mk S.homologyι (cokernel.π S.homologyι) (cokernel.condition _)
  have hS₂ : S₂.ShortExact :=
    { exact := S₂.exact_of_g_is_cokernel (cokernelIsCokernel _) }
  let b : cokernel S.homologyι ⟶ S.X₃ := cokernel.desc _ S.fromOpcycles S.homologyι_comp_fromOpcycles
  have hb : cokernel.π S.homologyι ≫ b = S.fromOpcycles := cokernel.π_desc _ _ _
  have hmono : Mono b := by
    have hex : (ShortComplex.mk S.homologyι S.fromOpcycles S.homologyι_comp_fromOpcycles).Exact :=
      ShortComplex.exact_of_f_is_kernel _ S.homologyIsKernel
    exact hex.mono_cokernelDesc
  let S₃ : ShortComplex (ModuleCat.{u} A) := ShortComplex.mk b (cokernel.π b) (cokernel.condition _)
  have hS₃ : S₃.ShortExact :=
    { exact := S₃.exact_of_g_is_cokernel (cokernelIsCokernel _) }
  have hfin₂ : Module.Finite A S₂.X₃ :=
    Module.Finite.of_injective b.hom ((ModuleCat.mono_iff_injective b).mp hmono)
  have hfin₃ : Module.Finite A S₃.X₃ :=
    Module.Finite.of_surjective (cokernel.π b).hom
      ((ModuleCat.epi_iff_surjective (cokernel.π b)).mp inferInstance)
  have hepi₂ : Epi (Φ.map S.homologyι.op) := epi_op_map_linearYoneda_comp_g hT S₂ hS₂ C
  have hepi₃ : Epi (Φ.map b.op) := epi_op_map_linearYoneda_comp_g hT S₃ hS₃ C
  have hex₂ : (S₂.op.map Φ).Exact := by
    have : Epi S₂.g := hS₂.epi_g
    exact exact_op_map_linearYoneda_comp S₂ hS₂.exact C
  have hw : Φ.map S.fromOpcycles.op ≫ Φ.map S.homologyι.op = 0 := by
    rw [← Φ.map_comp, ← op_comp, S.homologyι_comp_fromOpcycles, op_zero, Functor.map_zero]
  have hex : (ShortComplex.mk (Φ.map S.fromOpcycles.op) (Φ.map S.homologyι.op) hw).Exact := by
    let φ : ShortComplex.mk (Φ.map S.fromOpcycles.op) (Φ.map S.homologyι.op) hw ⟶ S₂.op.map Φ :=
      { τ₁ := Φ.map b.op
        τ₂ := 𝟙 _
        τ₃ := 𝟙 _
        comm₁₂ := by
          change Φ.map b.op ≫ Φ.map (cokernel.π S.homologyι).op = Φ.map S.fromOpcycles.op ≫ 𝟙 _
          rw [← Φ.map_comp, ← op_comp, hb, Category.comp_id]
        comm₂₃ := by
          change 𝟙 _ ≫ Φ.map S.homologyι.op = Φ.map S.homologyι.op ≫ 𝟙 _
          rw [Category.id_comp, Category.comp_id] }
    have : Epi φ.τ₁ := hepi₃
    have : IsIso φ.τ₂ := inferInstanceAs (IsIso (𝟙 _))
    have : Mono φ.τ₃ := inferInstanceAs (Mono (𝟙 _))
    exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).mpr hex₂
  have hc := hex.gIsCokernel
  exact
    { K := Φ.obj (op S.opcycles)
      H := Φ.obj (op S.homology)
      i := Φ.map S.pOpcycles.op
      π := Φ.map S.homologyι.op
      wi := (S₁.op.map Φ).zero
      hi := hk
      wπ := (congrArg (· ≫ Φ.map S.homologyι.op) hf').trans hw
      hπ := CokernelCofork.IsColimit.ofπ _ _
        (fun k hk' => hc.desc (CokernelCofork.ofπ k ((congrArg (· ≫ k) hf'.symm).trans hk')))
        (fun k hk' => hc.fac (CokernelCofork.ofπ k ((congrArg (· ≫ k) hf'.symm).trans hk'))
          WalkingParallelPair.one)
        (fun k hk' m hm => (cancel_epi (Φ.map S.homologyι.op)).mp (hm.trans
          (hc.fac (CokernelCofork.ofπ k ((congrArg (· ≫ k) hf'.symm).trans hk'))
            WalkingParallelPair.one).symm)) }

/-- The complex `T(Hom(X₃, C)) → T(Hom(X₂, C)) → T(Hom(X₁, C))`, as a functor in `C`. -/
abbrev homShortComplexMap (S : ShortComplex (ModuleCat.{u} A)) {C C' : ModuleCat.{u} A} (c : C ⟶ C') :
    S.op.map ((linearYoneda A (ModuleCat.{u} A)).obj C ⋙ T) ⟶
      S.op.map ((linearYoneda A (ModuleCat.{u} A)).obj C' ⋙ T) :=
  S.op.mapNatTrans (Functor.whiskerRight ((linearYoneda A (ModuleCat.{u} A)).map c) T)

/-- The homology of `T(Hom(X₃, C)) → T(Hom(X₂, C)) → T(Hom(X₁, C))` is `T(Hom(H, C))`. -/
def homHomologyIso (hT : IsAcyclicOnHom T) (S : ShortComplex (ModuleCat.{u} A))
    [Module.Finite A S.X₂] [Module.Finite A S.X₃] (C : ModuleCat.{u} A) [Injective C] :
    (S.op.map ((linearYoneda A (ModuleCat.{u} A)).obj C ⋙ T)).homology ≅
      T.obj (((linearCoyoneda A (ModuleCat.{u} A)).obj (op S.homology)).obj C) :=
  (homLeftHomologyData hT S C).homologyIso

/-- The isomorphism `homHomologyIso` is natural in `C`. -/
theorem homHomologyIso_naturality (hT : IsAcyclicOnHom T) (S : ShortComplex (ModuleCat.{u} A))
    [Module.Finite A S.X₂] [Module.Finite A S.X₃] {C C' : ModuleCat.{u} A} [Injective C]
    [Injective C'] (c : C ⟶ C') :
    ShortComplex.homologyMap (homShortComplexMap (T := T) S c) ≫ (homHomologyIso hT S C').hom =
      (homHomologyIso hT S C).hom ≫
        T.map (((linearCoyoneda A (ModuleCat.{u} A)).obj (op S.homology)).map c) := by
  let τ := Functor.whiskerRight ((linearYoneda A (ModuleCat.{u} A)).map c) T
  let γ : ShortComplex.LeftHomologyMapData (homShortComplexMap (T := T) S c)
      (homLeftHomologyData hT S C) (homLeftHomologyData hT S C') :=
    { φK := τ.app (op S.opcycles)
      φH := τ.app (op S.homology)
      commi := (τ.naturality S.pOpcycles.op).symm
      commf' := by
        have h₁ : τ.app (op S.opcycles) ≫ (homLeftHomologyData hT S C').i =
          (homLeftHomologyData hT S C).i ≫ τ.app (op S.X₂) := (τ.naturality S.pOpcycles.op).symm
        have h₂ := (homLeftHomologyData hT S C).f'_i
        have h₃ := (homLeftHomologyData hT S C').f'_i
        have h₄ : (S.op.map ((linearYoneda A (ModuleCat.{u} A)).obj C ⋙ T)).f ≫ τ.app (op S.X₂) =
          τ.app (op S.X₃) ≫ (S.op.map ((linearYoneda A (ModuleCat.{u} A)).obj C' ⋙ T)).f :=
          τ.naturality S.g.op
        refine (cancel_mono (homLeftHomologyData hT S C').i).mp ?_
        refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₁).trans ?_)
        refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₂).trans ?_)
        exact h₄.trans ((congrArg (_ ≫ ·) h₃.symm).trans (Category.assoc _ _ _).symm)
      commπ := (τ.naturality S.homologyι.op) }
  exact γ.homologyMap_comm

end SGA.SGA2.ExposeVIII
