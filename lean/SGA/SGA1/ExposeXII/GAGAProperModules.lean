/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Cohomology.ExistenceLocallyFree
import SGA.Foundations.Cohomology.ProperFiniteness

/-!
# Multiplying a coherent sheaf by a function with poles

Let `X` be a noetherian scheme, `N` a coherent `𝒪_X`-module, `V ⊆ X` an affine open and
`f ∈ Γ(X, V)`, a function which may have poles outside `V`. Then `f` acts on `N|_V` but not on `N`.
There is however a coherent `M` with two maps `s, t : M → N` such that `s` is an isomorphism over
`V` and `t = f s` there: the module `mulMod N V f` of the pairs `(a, b)` of sections of `N` with
`b = f a` over `V`, with `mulS : (a, b) ↦ a` and `mulT : (a, b) ↦ b` (`isCoherent_mulMod`,
`mulS_app_bijective`, `mulT_app`). So `t - λ s` is an isomorphism over the open where `f - λ` is invertible.

Also: the kernel and cokernel of a map of coherent modules which is bijective on sections over an
affine open `U` are supported outside `U` (with the lemmas of `SGA.Foundations.Cohomology.Devissage`),
and supports of quotients and intersections of supports (`vanishesOff_of_epi`, `vanishesOff_inter`).
-/

universe u

open CategoryTheory Limits TopologicalSpace Opposite

namespace AlgebraicGeometry.CohomologyAux

variable {X : Scheme.{u}}

/-- A module vanishing off `T` and off `T'` vanishes off `T ∩ T'`, for `T` and `T'` closed. -/
lemma vanishesOff_inter {M : X.Modules} {T T' : Set X} (hT : IsClosed T) (hT' : IsClosed T')
    (h : VanishesOff M T) (h' : VanishesOff M T') : VanishesOff M (T ∩ T') := by
  intro V hV s
  let O₁ : X.Opens := V ⊓ ⟨Tᶜ, hT.isOpen_compl⟩
  let O₂ : X.Opens := V ⊓ ⟨T'ᶜ, hT'.isOpen_compl⟩
  let O : Bool → X.Opens := fun b ↦ cond b O₁ O₂
  have hO : ∀ b, O b ≤ V := fun b ↦ by cases b <;> exact inf_le_left
  refine TopCat.Sheaf.eq_of_locally_eq' M.toAbSheaf O V (fun b ↦ homOfLE (hO b)) (fun x hx ↦ ?_)
    s 0 fun b ↦ ?_
  · by_cases hxT : x ∈ T
    · have hxT' : x ∉ T' := fun h₁ ↦ Set.disjoint_left.mp hV hx ⟨hxT, h₁⟩
      exact Opens.mem_iSup.mpr ⟨false, (⟨hx, hxT'⟩ : x ∈ O₂)⟩
    · exact Opens.mem_iSup.mpr ⟨true, (⟨hx, hxT⟩ : x ∈ O₁)⟩
  · rw [map_zero]
    cases b with
    | false => exact h' O₂ (Set.disjoint_left.mpr fun x (hx : x ∈ O₂) hx' ↦ hx.2 hx') _
    | true => exact h O₁ (Set.disjoint_left.mpr fun x (hx : x ∈ O₁) hx' ↦ hx.2 hx') _

/-- A quotient of a quasi-coherent module vanishing off `T` vanishes off `T`. -/
lemma vanishesOff_of_epi {M N : X.Modules} [M.IsQuasicoherent] [N.IsQuasicoherent] (p : M ⟶ N)
    [Epi p] {T : Set X} (h : VanishesOff M T) : VanishesOff N T := by
  intro V hV s
  have hS := shortExact_kernelSequence p
  have : (ShortComplex.kernelSequence p).X₁.IsQuasicoherent := isQuasicoherent_kernel p
  refine eq_zero_of_forall_affine_le N V (fun W hWV hW t ↦ ?_) s
  have hsurj := TopCat.Sheaf.surjective_app_of_subsingleton_H'_one
    (Scheme.Modules.shortExact_abShortComplex hS) W
    ((ShortComplex.kernelSequence p).X₁.H'_subsingleton_of_isAffineOpen hW 0)
  obtain ⟨y, rfl⟩ := hsurj t
  have hy : (show Γ(M, W) from y) = 0 := h W (hV.mono_left hWV) y
  change p.app W (show Γ(M, W) from y) = 0
  rw [hy, map_zero]

section Mul

variable (N : X.Modules) (V : X.Opens) (f : Γ(X, V))

/-- `f` as a global function on the open subscheme `V`. -/
noncomputable def mulSec : Γ(V.toScheme, ⊤) :=
  V.toScheme.presheaf.map (homOfLE (V.ι_preimage_self.ge)).op (V.ι.app V f)

lemma mulSec_res {W : X.Opens} (hW : W ≤ V) :
    V.toScheme.presheaf.map (homOfLE (le_top : V.ι ⁻¹ᵁ W ≤ ⊤)).op (mulSec V f) =
      V.ι.app W (X.presheaf.map (homOfLE hW).op f) := by
  have h := ConcreteCategory.congr_hom (V.ι.naturality (homOfLE hW).op) f
  refine Eq.trans ?_ h.symm
  rw [mulSec, ← ConcreteCategory.comp_apply, ← Functor.map_comp]
  rfl

/-- The map `N → j_* j^* N`, `n ↦ f n|_V`, `j : V → X` the inclusion. -/
noncomputable def mulPush :
    N ⟶ (Scheme.Modules.pushforward V.ι).obj ((Scheme.Modules.pullback V.ι).obj N) :=
  unitPushPull V.ι N ≫ (Scheme.Modules.pushforward V.ι).map
    (((Scheme.Modules.pullback V.ι).obj N).smulEnd (mulSec V f))

lemma mulPush_app {W : X.Opens} (hW : W ≤ V) (n : Γ(N, W)) :
    (mulPush N V f).app W n =
      (unitPushPull V.ι N).app W (X.presheaf.map (homOfLE hW).op f • n) := by
  rw [Scheme.Modules.Hom.app_smul]
  let y : Γ((Scheme.Modules.pullback V.ι).obj N, V.ι ⁻¹ᵁ W) := (unitPushPull V.ι N).app W n
  exact (Scheme.Modules.smulHom_app_apply ((Scheme.Modules.pullback V.ι).obj N) (mulSec V f)
    y).trans (congrArg (fun r : Γ(V.toScheme, V.ι ⁻¹ᵁ W) ↦ r • y) (mulSec_res V f hW))

/-- The map `N ⊕ N → j_* j^* N`, `(a, b) ↦ f a - b`. -/
noncomputable def mulRel : (⨁ fun _ : Bool ↦ N) ⟶
    (Scheme.Modules.pushforward V.ι).obj ((Scheme.Modules.pullback V.ι).obj N) :=
  biproduct.desc fun b ↦ cond b (mulPush N V f) (-unitPushPull V.ι N)

/-- The module of the pairs `(a, b)` of sections of `N` with `b = f a` over `V`. -/
noncomputable abbrev mulMod : X.Modules := kernel (Abelian.factorThruImage (mulRel N V f))

/-- `(a, b) ↦ a`. -/
noncomputable def mulS : mulMod N V f ⟶ N :=
  kernel.ι (Abelian.factorThruImage (mulRel N V f)) ≫ biproduct.π (fun _ : Bool ↦ N) true

/-- `(a, b) ↦ b`. -/
noncomputable def mulT : mulMod N V f ⟶ N :=
  kernel.ι (Abelian.factorThruImage (mulRel N V f)) ≫ biproduct.π (fun _ : Bool ↦ N) false

lemma mulRel_eq : mulRel N V f = biproduct.π (fun _ : Bool ↦ N) true ≫ mulPush N V f -
    biproduct.π (fun _ : Bool ↦ N) false ≫ unitPushPull V.ι N := by
  rw [mulRel, biproduct.desc_eq, Fintype.sum_bool]
  simp [sub_eq_add_neg]

lemma mulS_comp : mulS N V f ≫ mulPush N V f = mulT N V f ≫ unitPushPull V.ι N := by
  have h : kernel.ι (Abelian.factorThruImage (mulRel N V f)) ≫ mulRel N V f = 0 :=
    calc kernel.ι (Abelian.factorThruImage (mulRel N V f)) ≫ mulRel N V f =
        kernel.ι (Abelian.factorThruImage (mulRel N V f)) ≫
          (Abelian.factorThruImage (mulRel N V f) ≫ Abelian.image.ι (mulRel N V f)) := by
            rw [Abelian.image.fac]
      _ = 0 := by rw [kernel.condition_assoc, zero_comp]
  have h' : kernel.ι (Abelian.factorThruImage (mulRel N V f)) ≫
      (biproduct.π (fun _ : Bool ↦ N) true ≫ mulPush N V f -
        biproduct.π (fun _ : Bool ↦ N) false ≫ unitPushPull V.ι N) = 0 := by
    rw [← mulRel_eq]
    exact h
  rw [Preadditive.comp_sub, ← Category.assoc, ← Category.assoc, sub_eq_zero] at h'
  exact h'

lemma mulMod_ι_eq : kernel.ι (Abelian.factorThruImage (mulRel N V f)) =
    mulS N V f ≫ biproduct.ι (fun _ : Bool ↦ N) true +
      mulT N V f ≫ biproduct.ι (fun _ : Bool ↦ N) false := by
  have h := biproduct.total (f := fun _ : Bool ↦ N)
  rw [Fintype.sum_bool] at h
  calc kernel.ι (Abelian.factorThruImage (mulRel N V f)) =
      kernel.ι (Abelian.factorThruImage (mulRel N V f)) ≫ 𝟙 _ := (Category.comp_id _).symm
    _ = _ := by
      rw [← h, Preadditive.comp_add, mulS, mulT, Category.assoc, Category.assoc]

/-- Over `W ⊆ V`, the second component of a pair is `f` times the first. -/
lemma mulT_app {W : X.Opens} (hW : W ≤ V) (x : Γ(mulMod N V f, W)) :
    (mulT N V f).app W x = X.presheaf.map (homOfLE hW).op f • (mulS N V f).app W x := by
  have hη : Function.Injective ((unitPushPull V.ι N).app W) :=
    (Scheme.Modules.pullbackApp_bijective_of_isOpenImmersion V.ι N W (by
      rw [Scheme.Opens.opensRange_ι]
      exact hW)).1
  apply hη
  rw [← mulPush_app N V f hW]
  exact (congrArg (fun k : mulMod N V f ⟶ _ ↦ k.app W x) (mulS_comp N V f)).symm

/-- Over `W ⊆ V`, a pair is determined by its first component, which is arbitrary. -/
lemma mulS_app_bijective {W : X.Opens} (hW : W ≤ V) : Function.Bijective ((mulS N V f).app W) := by
  have hη : Function.Bijective ((unitPushPull V.ι N).app W) :=
    Scheme.Modules.pullbackApp_bijective_of_isOpenImmersion V.ι N W (by
      rw [Scheme.Opens.opensRange_ι]
      exact hW)
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    have ht : (mulT N V f).app W x = 0 := by rw [mulT_app N V f hW, hx, smul_zero]
    apply app_injective_of_mono (kernel.ι (Abelian.factorThruImage (mulRel N V f))) W
    refine Eq.trans ?_ (map_zero _).symm
    rw [mulMod_ι_eq]
    change (biproduct.ι (fun _ : Bool ↦ N) true).app W ((mulS N V f).app W x) +
      (biproduct.ι (fun _ : Bool ↦ N) false).app W ((mulT N V f).app W x) = 0
    rw [hx, ht, map_zero, map_zero, add_zero]
  · intro a
    let b : Γ(N, W) := X.presheaf.map (homOfLE hW).op f • a
    let y : Γ(⨁ fun _ : Bool ↦ N, W) := (biproduct.ι (fun _ : Bool ↦ N) true).app W a +
      (biproduct.ι (fun _ : Bool ↦ N) false).app W b
    have hπ : ∀ (i j : Bool) (c : Γ(N, W)), (biproduct.π (fun _ : Bool ↦ N) j).app W
        ((biproduct.ι (fun _ : Bool ↦ N) i).app W c) = if i = j then c else 0 := by
      intro i j c
      have h := congrArg (fun k : N ⟶ N ↦ k.app W c) (biproduct.ι_π (fun _ : Bool ↦ N) i j)
      refine Eq.trans h ?_
      cases i <;> cases j <;> rfl
    have hy : (mulRel N V f).app W y = 0 := by
      rw [mulRel_eq]
      change (mulPush N V f).app W ((biproduct.π (fun _ : Bool ↦ N) true).app W y) -
        (unitPushPull V.ι N).app W ((biproduct.π (fun _ : Bool ↦ N) false).app W y) = 0
      have h₁ : (biproduct.π (fun _ : Bool ↦ N) true).app W y = a := by
        rw [map_add, hπ, hπ]
        simp
      have h₂ : (biproduct.π (fun _ : Bool ↦ N) false).app W y = b := by
        rw [map_add, hπ, hπ]
        simp
      rw [h₁, h₂, mulPush_app N V f hW, sub_self]
    have hy' : (Abelian.factorThruImage (mulRel N V f)).app W y = 0 := by
      apply app_injective_of_mono (Abelian.image.ι (mulRel N V f)) W
      refine Eq.trans ?_ (map_zero _).symm
      refine Eq.trans ?_ hy
      exact congrArg (fun k : (⨁ fun _ : Bool ↦ N) ⟶ _ ↦ k.app W y)
        (Abelian.image.fac (mulRel N V f))
    obtain ⟨x, hx⟩ := exists_app_eq_of_shortExact
      (shortExact_kernelSequence (Abelian.factorThruImage (mulRel N V f))) W y hy'
    refine ⟨x, ?_⟩
    have hx' : (kernel.ι (Abelian.factorThruImage (mulRel N V f))).app W x = y := hx
    change (biproduct.π (fun _ : Bool ↦ N) true).app W
      ((kernel.ι (Abelian.factorThruImage (mulRel N V f))).app W x) = a
    rw [hx', map_add, hπ, hπ]
    simp

variable [IsNoetherian X] [N.IsCoherent]

/-- The module of pairs is coherent. -/
lemma isCoherent_mulMod : (mulMod N V f).IsCoherent := by
  have : N.IsQuasicoherent := Scheme.Modules.IsCoherent.isQuasicoherent
  have : ((Scheme.Modules.pushforward V.ι).obj
      ((Scheme.Modules.pullback V.ι).obj N)).IsQuasicoherent := isQuasicoherent_pushforward_ι V _
  have h₂ : (⨁ fun _ : Bool ↦ N).IsCoherent := isCoherent_biproduct _
  have : (⨁ fun _ : Bool ↦ N).IsQuasicoherent := Scheme.Modules.IsCoherent.isQuasicoherent
  have : (Abelian.image (mulRel N V f)).IsQuasicoherent := isQuasicoherent_image _
  have hS := shortExact_kernelSequence (Abelian.factorThruImage (mulRel N V f))
  have : (ShortComplex.kernelSequence (Abelian.factorThruImage (mulRel N V f))).X₂.IsCoherent := h₂
  have : (ShortComplex.kernelSequence (Abelian.factorThruImage (mulRel N V f))).X₁.IsQuasicoherent :=
    isQuasicoherent_kernel _
  exact isCoherent_X₁_of_shortExact hS

omit [IsNoetherian X] [N.IsCoherent] in
/-- The module of pairs vanishes off `T` if `N` does. -/
lemma vanishesOff_mulMod {T : Set X} (h : VanishesOff N T) : VanishesOff (mulMod N V f) T := by
  intro W hW x
  apply app_injective_of_mono (kernel.ι (Abelian.factorThruImage (mulRel N V f))) W
  refine Eq.trans ?_ (map_zero _).symm
  rw [mulMod_ι_eq]
  change (biproduct.ι (fun _ : Bool ↦ N) true).app W ((mulS N V f).app W x) +
    (biproduct.ι (fun _ : Bool ↦ N) false).app W ((mulT N V f).app W x) = 0
  rw [h W hW ((mulS N V f).app W x), h W hW ((mulT N V f).app W x), map_zero, map_zero, add_zero]

end Mul

end AlgebraicGeometry.CohomologyAux
