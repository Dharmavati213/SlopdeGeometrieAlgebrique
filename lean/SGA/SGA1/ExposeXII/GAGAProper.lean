/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXII.GAGAProperPairProperties
import SGA.Foundations.Analytic.ClosedEmbeddingComparison

/-!
# SGA 1, Exposé XII, 4.3 for proper schemes

For `X` proper over `ℂ` and `F` a coherent `𝒪_X`-module, `H^q(X, F) → H^q(X^an, F^an)` is bijective
for every `q` (`cohomologyComparisonStatement : CohomologyComparisonStatement`). It follows that
`F ↦ F^an` is fully faithful on coherent modules (`bijective_analytification_map_of_isProper`), the
first half of XII.4.4.

SGA's proof uses Chow's lemma and the comparison for projective morphisms `X' → X` (XII.4.2). The
proof here is different and uses neither. It needs that both sides are finite-dimensional
(EGA III 3.2.1, and `finite_H'_analytification` for `X^an`), and it goes by induction on the support:

* Let `F` be coherent with irreducible support `T`, and suppose the theorem known for coherent
  sheaves with smaller support. If `T` is not a point, choose an affine open `V` and `f ∈ Γ(X, V)`
  which is not constant on `T`. There are a coherent `M` and maps `s, t : M → F` such that `s` is an
  isomorphism over `V` and `t = f s` there (`SGA.SGA1.ExposeXII.GAGAProperModules`). For every
  `λ ∈ ℂ`, `t - λ s` is an isomorphism over a non-empty open set of `T`, so its kernel and cokernel
  have smaller support. The eigenvalue argument of `SGA.Foundations.Analytic.CohomologyPencil` applies
  (`gagaPair_bij_of_isIrreducible`).
* If `T` is a point, `F` is built from sheaves on a closed subscheme of `X` isomorphic to a
  projective one, where the theorem is known (`gagaPair_bij_of_subsingleton`).
* If `T` is reducible, use extensions (`CohomologyAux.prop_of_vanishesOff_union`).
-/

noncomputable section

open CategoryTheory Limits TopologicalSpace Opposite AlgebraicGeometry CohomologyAux

namespace SGA.SGA1.ExposeXII

namespace AnalyticGluing

open LocallyRingedSpace LocallyRingedSpace.Modules

variable {X : Scheme.{0}} [X.Over (Spec (.of ℂ))] [IsProper (X ↘ Spec (.of ℂ))]

/-- A proper `ℂ`-scheme is noetherian. -/
lemma isNoetherian_of_isProper : IsNoetherian X :=
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of ℂ))
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace (X ↘ Spec (.of ℂ))
  {}

/-- The comparison is bijective at a module without sections. -/
lemma gagaPair_bij_of_forall_eq_zero (N : X.Modules) (h : ∀ (V : X.Opens) (s : Γ(N, V)), s = 0) :
    (gagaPair X).Bij N := by
  have hid : ∀ g g' : N ⟶ N, g = g' := fun g g' ↦ Scheme.Modules.hom_ext _ _ fun V ↦ by
    ext s
    exact (h V _).trans (h V _).symm
  have hA : ∀ q (x : ((gagaPair X).A q).obj N), x = 0 := fun q x ↦ by
    have e := gagaPair_A_map_smulEnd N 0 q x
    rw [zero_smul, hid (smulEnd (X := X.toLocallyRingedSpace) N (constHom X 0)) (𝟙 N),
      CategoryTheory.Functor.map_id] at e
    exact e
  have hB : ∀ q (x : ((gagaPair X).B q).obj N), x = 0 := fun q x ↦ by
    have e := gagaPair_B_map_smulEnd N 0 q x
    rw [zero_smul, hid (smulEnd (X := X.toLocallyRingedSpace) N (constHom X 0)) (𝟙 N),
      CategoryTheory.Functor.map_id] at e
    exact e
  intro q
  exact ⟨fun y ↦ ⟨0, by rw [hB q y, map_zero]⟩, fun x _ ↦ hA q x⟩

section Irreducible

variable (T : Set X)
  (IH : ∀ T' : Set X, IsClosed T' → T' ⊆ T → T' ≠ T → ∀ N : X.Modules, N.IsCoherent →
    VanishesOff N T' → (gagaPair X).Bij N)

include IH in
/-- A map of coherent modules supported in `T` is good if it is bijective over an affine open `U`
which meets `T`, given the theorem for supports smaller than `T`. -/
lemma gagaPair_good (hT : IsClosed T) {G Q : X.Modules} [G.IsCoherent] [Q.IsCoherent] (φ : G ⟶ Q)
    (hG : VanishesOff G T) (hQ : VanishesOff Q T) {U : X.Opens} (hU : IsAffineOpen U) {ξ : X}
    (hξT : ξ ∈ T) (hξU : ξ ∈ U) (hφ : Function.Bijective (φ.app U)) : (gagaPair X).Good φ := by
  have : IsNoetherian X := isNoetherian_of_isProper
  have : G.IsQuasicoherent := Scheme.Modules.IsCoherent.isQuasicoherent
  have : Q.IsQuasicoherent := Scheme.Modules.IsCoherent.isQuasicoherent
  have : (Abelian.image φ).IsQuasicoherent := isQuasicoherent_image φ
  have hkq : (kernel (Abelian.factorThruImage φ)).IsQuasicoherent := isQuasicoherent_kernel _
  have hcl : IsClosed (T ∩ (U : Set X)ᶜ) := hT.inter U.2.isClosed_compl
  have hne : T ∩ (U : Set X)ᶜ ≠ T := fun e ↦ by
    have : ξ ∈ T ∩ (U : Set X)ᶜ := by rw [e]; exact hξT
    exact this.2 hξU
  refine ⟨IH _ hcl Set.inter_subset_left hne _ ?_ ?_, IH _ hcl Set.inter_subset_left hne _ ?_ ?_⟩
  · have hS := shortExact_kernelSequence (Abelian.factorThruImage φ)
    have : (ShortComplex.kernelSequence (Abelian.factorThruImage φ)).X₂.IsCoherent :=
      ‹G.IsCoherent›
    have : (ShortComplex.kernelSequence (Abelian.factorThruImage φ)).X₁.IsQuasicoherent := hkq
    exact isCoherent_X₁_of_shortExact hS
  · exact vanishesOff_inter hT U.2.isClosed_compl
      (VanishesOff.of_app_injective (kernel.ι (Abelian.factorThruImage φ))
        (fun V ↦ app_injective_of_mono _ V) hG)
      (vanishesOff_kernel_factorThruImage φ hU hφ.1)
  · have hS := shortExact_kernelSequence (cokernel.π φ)
    have : (ShortComplex.kernelSequence (cokernel.π φ)).X₂.IsCoherent := ‹Q.IsCoherent›
    have : (ShortComplex.kernelSequence (cokernel.π φ)).X₁.IsQuasicoherent := isQuasicoherent_image φ
    exact isCoherent_X₃_of_shortExact hS
  · have : (cokernel φ).IsQuasicoherent := isQuasicoherent_cokernel φ
    exact vanishesOff_inter hT U.2.isClosed_compl (vanishesOff_of_epi (cokernel.π φ) hQ)
      (vanishesOff_cokernel φ hU hφ.2)

/-- The map `t - c s : M → N`, for the pair `s, t : M → N` attached to a function `f`. -/
def pencilMap (N : X.Modules) (V : X.Opens) (f : Γ(X, V)) (c : ℂ) : mulMod N V f ⟶ N :=
  mulT N V f - mulS N V f ≫ smulEnd (X := X.toLocallyRingedSpace) N (constHom X c)

/-- The function `f - c`. -/
abbrev subConst (V : X.Opens) (f : Γ(X, V)) (c : ℂ) : Γ(X, V) :=
  f - X.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op (constHom X c)

omit [IsProper (X ↘ Spec (.of ℂ))] in
/-- If `f` vanishes at `x ∈ V` and `c ≠ 0`, then `f - c` does not vanish at `x`. -/
lemma mem_basicOpen_subConst (V : X.Opens) (f : Γ(X, V)) {c : ℂ} (hc : c ≠ 0) {x : X} (hxV : x ∈ V)
    (hxf : x ∉ X.basicOpen f) : x ∈ X.basicOpen (subConst V f c) := by
  by_contra h
  rw [Scheme.mem_basicOpen _ _ _ hxV] at hxf h
  let g := X.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op (constHom X c)
  have hg : IsUnit (X.presheaf.germ V x hxV g) :=
    (((IsUnit.mk0 c hc).map (constHom X)).map
      (X.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op).hom).map (X.presheaf.germ V x hxV).hom
  have e : X.presheaf.germ V x hxV g = X.presheaf.germ V x hxV f -
      X.presheaf.germ V x hxV (subConst V f c) := by
    rw [← map_sub]
    congr 1
    exact (sub_sub_cancel f g).symm
  rw [e] at hg
  have h₁ : X.presheaf.germ V x hxV f ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk x) :=
    (IsLocalRing.mem_maximalIdeal _).mpr hxf
  have h₂ : X.presheaf.germ V x hxV (subConst V f c) ∈
      IsLocalRing.maximalIdeal (X.presheaf.stalk x) := (IsLocalRing.mem_maximalIdeal _).mpr h
  exact (IsLocalRing.mem_maximalIdeal _).mp (Ideal.sub_mem _ h₁ h₂) hg

omit [IsProper (X ↘ Spec (.of ℂ))] in
lemma pencilMap_add (N : X.Modules) (V : X.Opens) (f : Γ(X, V)) (c : ℂ) :
    pencilMap N V f c + mulS N V f ≫ smulEnd (X := X.toLocallyRingedSpace) N (constHom X c) =
      mulT N V f := sub_add_cancel _ _

variable [LocallyOfFiniteType (X ↘ Spec (.of ℂ))] [IsSeparated (X ↘ Spec (.of ℂ))] in
omit [IsProper (X ↘ Spec (.of ℂ))] in
/-- On `H^q(X, -)`, the map `t - c s` acts as `t - c s`. -/
lemma gagaPair_A_map_pencilMap (N : X.Modules) (V : X.Opens) (f : Γ(X, V)) (c : ℂ) (q : ℕ) :
    (((gagaPair X).A q).map (pencilMap N V f c)).hom =
      (((gagaPair X).A q).map (mulT N V f)).hom -
        c • (((gagaPair X).A q).map (mulS N V f)).hom := by
  refine LinearMap.ext fun x ↦ ?_
  rw [LinearMap.sub_apply, LinearMap.smul_apply, eq_sub_iff_add_eq]
  have h₁ := DFunLike.congr_fun (H'.map_add (X := X.toLocallyRingedSpace) (pencilMap N V f c)
    (mulS N V f ≫ smulEnd (X := X.toLocallyRingedSpace) N (constHom X c)) q ⊤) x
  have h₂ := H'.map_comp_apply (X := X.toLocallyRingedSpace) (mulS N V f)
    (smulEnd (X := X.toLocallyRingedSpace) N (constHom X c)) (n := q) (U := ⊤) x
  have h₃ := gagaPair_A_map_smulEnd N c q (((gagaPair X).A q).map (mulS N V f) x)
  have h₄ : H'.map (X := X.toLocallyRingedSpace) (mulT N V f) q ⊤ x =
      H'.map (X := X.toLocallyRingedSpace) (pencilMap N V f c + mulS N V f ≫
        smulEnd (X := X.toLocallyRingedSpace) N (constHom X c)) q ⊤ x :=
    congrArg (fun k ↦ H'.map (X := X.toLocallyRingedSpace) k q ⊤ x) (pencilMap_add N V f c).symm
  refine Eq.trans ?_ (h₄.trans h₁).symm
  exact congrArg (fun z ↦ H'.map (X := X.toLocallyRingedSpace) (pencilMap N V f c) q ⊤ x + z)
    (h₃.symm.trans h₂.symm)

variable [LocallyOfFiniteType (X ↘ Spec (.of ℂ))] [IsSeparated (X ↘ Spec (.of ℂ))] in
omit [IsProper (X ↘ Spec (.of ℂ))] in
/-- On `H^q(X^an, -)`, the map `t - c s` acts as `t - c s`. -/
lemma gagaPair_B_map_pencilMap (N : X.Modules) (V : X.Opens) (f : Γ(X, V)) (c : ℂ) (q : ℕ) :
    (((gagaPair X).B q).map (pencilMap N V f c)).hom =
      (((gagaPair X).B q).map (mulT N V f)).hom -
        c • (((gagaPair X).B q).map (mulS N V f)).hom := by
  refine LinearMap.ext fun x ↦ ?_
  rw [LinearMap.sub_apply, LinearMap.smul_apply, eq_sub_iff_add_eq]
  let Φ := analytification X
  have h₀ : Φ.map (pencilMap N V f c) + Φ.map (mulS N V f) ≫
      Φ.map (smulEnd (X := X.toLocallyRingedSpace) N (constHom X c)) = Φ.map (mulT N V f) := by
    have e₁ : Φ.map (mulS N V f ≫ smulEnd (X := X.toLocallyRingedSpace) N (constHom X c)) =
        Φ.map (mulS N V f) ≫ Φ.map (smulEnd (X := X.toLocallyRingedSpace) N (constHom X c)) :=
      Φ.map_comp _ _
    rw [← e₁]
    exact (Φ.map_add).symm.trans (congrArg Φ.map (pencilMap_add N V f c))
  have h₁ := DFunLike.congr_fun (H'.map_add (Φ.map (pencilMap N V f c))
    (Φ.map (mulS N V f) ≫ Φ.map (smulEnd (X := X.toLocallyRingedSpace) N (constHom X c))) q ⊤) x
  have h₂ := H'.map_comp_apply (Φ.map (mulS N V f))
    (Φ.map (smulEnd (X := X.toLocallyRingedSpace) N (constHom X c))) (n := q) (U := ⊤) x
  have h₃ := gagaPair_B_map_smulEnd N c q (((gagaPair X).B q).map (mulS N V f) x)
  rw [h₀] at h₁
  refine Eq.trans ?_ h₁.symm
  exact congrArg (fun z ↦ H'.map (Φ.map (pencilMap N V f c)) q ⊤ x + z) (h₃.symm.trans h₂.symm)

omit [IsProper (X ↘ Spec (.of ℂ))] in
/-- Over the open where `f - c` is invertible, `t - c s` is bijective. -/
lemma pencilMap_app_bijective (N : X.Modules) (V : X.Opens) (f : Γ(X, V)) (c : ℂ) :
    Function.Bijective ((pencilMap N V f c).app (X.basicOpen (subConst V f c))) := by
  set W := X.basicOpen (subConst V f c) with hWdef
  have hW : W ≤ V := X.basicOpen_le _
  let u : Γ(X, W) := X.presheaf.map (homOfLE hW).op (subConst V f c)
  have hu : IsUnit u := X.toRingedSpace.isUnit_res_basicOpen (subConst V f c)
  have e : ∀ x : Γ(mulMod N V f, W),
      (pencilMap N V f c).app W x = u • (mulS N V f).app W x := by
    intro x
    have h₁ : (pencilMap N V f c).app W x = (mulT N V f).app W x -
        X.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op (constHom X c) • (mulS N V f).app W x := rfl
    have h₂ : u = X.presheaf.map (homOfLE hW).op f -
        X.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op (constHom X c) := by
      change X.presheaf.map (homOfLE hW).op (f - _) = _
      rw [map_sub, ← ConcreteCategory.comp_apply, ← Functor.map_comp]
      rfl
    rw [h₁, mulT_app N V f hW, h₂, sub_smul]
  have hs := mulS_app_bijective N V f hW
  have hm : Function.Bijective fun n : Γ(N, W) ↦ u • n := hu.smul_bijective
  have : ⇑((pencilMap N V f c).app W) = (fun n : Γ(N, W) ↦ u • n) ∘ ⇑((mulS N V f).app W) :=
    funext e
  rw [this]
  exact hm.comp hs

include IH in
/-- **The step of the induction**: `T` irreducible, not a point. -/
theorem gagaPair_bij_of_isIrreducible (hT : IsClosed T) (hirr : IsIrreducible T)
    {x : X} (hxT : x ∈ T) (hx : x ≠ hirr.genericPoint) (N : X.Modules) [N.IsCoherent]
    (hN : VanishesOff N T) : (gagaPair X).Bij N := by
  have : IsNoetherian X := isNoetherian_of_isProper
  set ξ := hirr.genericPoint with hξdef
  have hcl : closure {ξ} = T := hirr.closure_genericPoint hT
  have hξT : ξ ∈ T := hcl ▸ subset_closure rfl
  have hspec : ξ ⤳ x := specializes_iff_mem_closure.mpr (hcl ▸ hxT)
  obtain ⟨V, hV, hxV, -⟩ := (TopologicalSpace.Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens)
    (show x ∈ (⊤ : X.Opens) from trivial)
  have hξV : ξ ∈ V := hspec.mem_open V.2 hxV
  have hξx : ξ ∉ closure {x} := fun h ↦
    hx ((specializes_iff_mem_closure.mpr h).antisymm hspec).eq
  obtain ⟨f, hf, hξf⟩ := IsAffineOpen.exists_basicOpen_le hV
    (V := ⟨(closure {x})ᶜ, isClosed_closure.isOpen_compl⟩) ⟨ξ, hξx⟩ hξV
  have hxf : x ∉ X.basicOpen f := fun h ↦ hf h (subset_closure rfl)
  -- `f - c` does not vanish at `ξ`
  have hξc : ∀ c : ℂ, ξ ∈ X.basicOpen (subConst V f c) := by
    intro c
    by_cases hc : c = 0
    · have : subConst V f c = f := by
        rw [subConst, hc, map_zero, map_zero, sub_zero]
      rw [this]
      exact hξf
    · exact hspec.mem_open (X.basicOpen _).2 (mem_basicOpen_subConst V f hc hxV hxf)
  let K : X.Modules → Prop := fun M ↦ M.IsCoherent ∧ VanishesOff M T
  refine (gagaPair X).bij_of_pencil K (fun M hM q ↦ have := hM.1; finite_gagaPair_A M q)
    (fun M hM q ↦ have := hM.1; finite_gagaPair_B M q) (fun M hM ↦ ?_) N ⟨inferInstance, hN⟩
    (gagaPair_inj_zero N)
  have := hM.1
  have hM' : (mulMod M V f).IsCoherent := isCoherent_mulMod M V f
  have hMT : VanishesOff (mulMod M V f) T := vanishesOff_mulMod M V f hM.2
  refine ⟨mulMod M V f, mulS M V f, mulT M V f, pencilMap M V f, ⟨hM', hMT⟩, ?_, fun c ↦ ?_,
    fun c q ↦ ?_, fun c q ↦ ?_⟩
  · exact gagaPair_good T IH hT _ hMT hM.2 hV hξT hξV (mulS_app_bijective M V f le_rfl)
  · exact gagaPair_good T IH hT _ hMT hM.2 (hV.basicOpen _) hξT (hξc c)
      (pencilMap_app_bijective M V f c)
  · exact gagaPair_A_map_pencilMap M V f c q
  · exact gagaPair_B_map_pencilMap M V f c q

end Irreducible

section Point

/-- A closed immersion of proper `ℂ`-schemes: if the comparison is bijective at `G`, it is bijective
at `ι_* G`. -/
lemma gagaPair_bij_pushforward {Z : Scheme.{0}} [Z.Over (Spec (.of ℂ))]
    [IsProper (Z ↘ Spec (.of ℂ))] (ι : Z ⟶ X) [ι.IsOver (Spec (.of ℂ))] [IsClosedImmersion ι]
    (G : Z.Modules) (h : (gagaPair Z).Bij G) :
    (gagaPair X).Bij ((Scheme.Modules.pushforward ι).obj G) := by
  rw [gagaPair_bij_iff] at h ⊢
  intro q
  have := isIso_baseChangeMap_analyticMap ι G
  exact bijective_pullbackCohomologyMap_pushforward_of_square (analyticMap_toScheme ι)
    ι.isClosedEmbedding (isClosedEmbedding_analyticMap_base ι) G q (h q)

/-- A proper integral `ℂ`-scheme with one point is H-projective (Chow's lemma: an H-projective
scheme is isomorphic to it over a non-empty open). -/
lemma isHProjective_of_subsingleton {Z : Scheme.{0}} (g : Z ⟶ Spec (.of ℂ)) [IsProper g]
    [IsIntegral Z] [Subsingleton Z] : IsHProjective g := by
  obtain ⟨X', π, U, -, -, hπg, ⟨z, hz⟩, hiso, -⟩ := exists_isHProjective_of_isProper g
  have hU : U = ⊤ := eq_top_iff.mpr fun y _ ↦ by
    rw [Subsingleton.elim y z]
    exact hz
  subst hU
  have hι₀ : IsIso (⊤ : Z.Opens).ι := by
    rw [← Scheme.topIso_hom]
    infer_instance
  have hι : IsIso (π ⁻¹ᵁ (⊤ : Z.Opens)).ι := by
    change IsIso (⊤ : X'.Opens).ι
    rw [← Scheme.topIso_hom]
    infer_instance
  have hπ : IsIso π := by
    have e := morphismRestrict_ι π (⊤ : Z.Opens)
    have : IsIso ((π ⁻¹ᵁ (⊤ : Z.Opens)).ι ≫ π) := by
      rw [← e]
      infer_instance
    exact IsIso.of_isIso_comp_left (π ⁻¹ᵁ (⊤ : Z.Opens)).ι π
  obtain ⟨σ, hσ, i, hi, hig⟩ := hπg
  refine ⟨σ, hσ, inv π ≫ i, inferInstance, ?_⟩
  rw [Category.assoc, hig, IsIso.inv_hom_id_assoc]

/-- The comparison is bijective at coherent modules supported at one point. -/
theorem gagaPair_bij_of_subsingleton (T : Set X) (hT : IsClosed T) (hirr : IsIrreducible T)
    (hsub : T.Subsingleton) (N : X.Modules) [N.IsCoherent] (hN : VanishesOff N T) :
    (gagaPair X).Bij N := by
  have : IsNoetherian X := isNoetherian_of_isProper
  obtain ⟨Z, ι, hι, hZ, hrange⟩ := exists_integral_closedImmersion T hT hirr
  have hZs : Subsingleton Z := ⟨fun x y ↦ ι.isClosedEmbedding.injective
    (hsub (hrange ▸ ⟨x, rfl⟩) (hrange ▸ ⟨y, rfl⟩))⟩
  let : Z.Over (Spec (.of ℂ)) := .ofHom (ι ≫ X ↘ Spec (.of ℂ))
  have : ι.IsOver (Spec (.of ℂ)) := ⟨rfl⟩
  have hp : IsProper (Z ↘ Spec (.of ℂ)) := inferInstanceAs (IsProper (ι ≫ X ↘ Spec (.of ℂ)))
  have hproj : IsHProjective (Z ↘ Spec (.of ℂ)) := isHProjective_of_subsingleton _
  refine prop_of_vanishesOff_range (gagaPair X).Bij
    (fun M _ h ↦ gagaPair_bij_of_forall_eq_zero M h)
    (fun S hS _ _ _ h₁ h₃ ↦ (gagaPair X).bij_X₂ hS h₁ h₃) ι (fun M hM ↦ ?_) N (hrange ▸ hN)
  have : M.IsQuasicoherent := Scheme.Modules.IsCoherent.isQuasicoherent
  have : M.IsFiniteType := Scheme.Modules.IsCoherent.isFiniteType
  have : ((Scheme.Modules.pullback ι).obj M).IsCoherent := ⟨inferInstance, inferInstance⟩
  exact gagaPair_bij_pushforward ι _ ((gagaPair_bij_iff _).mpr fun q ↦
    projectiveCohomologyComparisonStatement Z _ q)

end Point

/-- **XII.4.3 for proper `X`**, in terms of `gagaPair`: the comparison is bijective at every coherent
module. Induction on the support. -/
theorem gagaPair_bij (N : X.Modules) [N.IsCoherent] : (gagaPair X).Bij N := by
  have : IsNoetherian X := isNoetherian_of_isProper
  suffices H : ∀ T : TopologicalSpace.Closeds X, ∀ N : X.Modules, N.IsCoherent →
      VanishesOff N T → (gagaPair X).Bij N from
    H ⊤ N inferInstance (vanishesOff_univ N)
  intro T
  induction T using WellFoundedLT.induction with
  | _ T ih =>
  intro N hN hNT
  have h₂ : ∀ S : ShortComplex X.Modules, S.ShortExact → S.X₁.IsCoherent → S.X₂.IsCoherent →
      S.X₃.IsCoherent → (gagaPair X).Bij S.X₁ → (gagaPair X).Bij S.X₃ → (gagaPair X).Bij S.X₂ :=
    fun S hS _ _ _ h₁ h₃ ↦ (gagaPair X).bij_X₂ hS h₁ h₃
  by_cases hne : (T : Set X).Nonempty
  swap
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [hne] at hNT
    exact gagaPair_bij_of_forall_eq_zero N fun V s ↦ hNT V (Set.disjoint_empty _) s
  by_cases hpre : IsPreirreducible (T : Set X)
  · have hirr : IsIrreducible (T : Set X) := ⟨hne, hpre⟩
    by_cases hpt : ∃ x ∈ (T : Set X), x ≠ hirr.genericPoint
    · obtain ⟨x, hxT, hx⟩ := hpt
      refine gagaPair_bij_of_isIrreducible (T : Set X) (fun T' hT' hT'T hne' M hM hMT ↦ ?_)
        T.2 hirr hxT hx N hNT
      exact ih ⟨T', hT'⟩ (lt_of_le_of_ne hT'T fun e ↦ hne' (congrArg SetLike.coe e)) M hM hMT
    · push Not at hpt
      exact gagaPair_bij_of_subsingleton (T : Set X) T.2 hirr
        (fun x hx y hy ↦ (hpt x hx).trans (hpt y hy).symm) N hNT
  · obtain ⟨u, v, hu, hv, hTu, hTv, huv⟩ : ∃ u v : Set X, IsOpen u ∧ IsOpen v ∧
        ((T : Set X) ∩ u).Nonempty ∧ ((T : Set X) ∩ v).Nonempty ∧
        ¬ ((T : Set X) ∩ (u ∩ v)).Nonempty := by
      simpa [IsPreirreducible] using hpre
    let T₁ : TopologicalSpace.Closeds X := ⟨(T : Set X) ∩ uᶜ, T.2.inter hu.isClosed_compl⟩
    let T₂ : TopologicalSpace.Closeds X := ⟨(T : Set X) ∩ vᶜ, T.2.inter hv.isClosed_compl⟩
    have hlt₁ : T₁ < T := lt_of_le_of_ne (fun x hx ↦ hx.1) fun he ↦ by
      obtain ⟨x, hxT, hxu⟩ := hTu
      have : x ∈ (T₁ : Set X) := he ▸ hxT
      exact this.2 hxu
    have hlt₂ : T₂ < T := lt_of_le_of_ne (fun x hx ↦ hx.1) fun he ↦ by
      obtain ⟨x, hxT, hxv⟩ := hTv
      have : x ∈ (T₂ : Set X) := he ▸ hxT
      exact this.2 hxv
    have hunion : (T : Set X) ⊆ (T₁ : Set X) ∪ (T₂ : Set X) := fun x hx ↦ by
      by_contra h
      simp only [Set.mem_union, not_or] at h
      exact huv ⟨x, hx, not_not.mp fun h' ↦ h.1 ⟨hx, h'⟩, not_not.mp fun h' ↦ h.2 ⟨hx, h'⟩⟩
    exact prop_of_vanishesOff_union (gagaPair X).Bij h₂ T₂.2
      (fun N' hN' h' ↦ ih T₁ hlt₁ N' hN' h') (fun N' hN' h' ↦ ih T₂ hlt₂ N' hN' h') N
      (hNT.mono hunion)

end AnalyticGluing

open AnalyticGluing

/-- **XII.4.3** (GAGA, comparison of cohomology): for `X` proper over `ℂ` and `F` a coherent
`𝒪_X`-module, `H^p(X, F) → H^p(X^an, F^an)` is bijective for every `p`. This proves
`CohomologyComparisonStatement`, stated in universe `0`; `F^an` is the inverse image of `F` on the
analytic space `X^an`, which is built for separated `X`. -/
theorem cohomologyComparisonStatement : CohomologyComparisonStatement :=
  fun _ _ _ F _ ↦ (gagaPair_bij_iff F).mp (gagaPair_bij F)

/-- **XII.4.4, full faithfulness**: for `X` proper over `ℂ` and coherent `𝒪_X`-modules `F`, `G`, the
map `Hom(F, G) → Hom(F^an, G^an)` is bijective. SGA also says that every coherent analytic sheaf is
some `F^an`; that is proved in `SGA.SGA1.ExposeXII.GAGAProperEssSurj`. -/
theorem bijective_analytification_map_of_isProper (X : Scheme.{0}) [X.Over (Spec (.of ℂ))]
    [IsProper (X ↘ Spec (.of ℂ))] (F G : X.Modules) [F.IsCoherent] [G.IsCoherent] :
    Function.Bijective ((analytification X).map : (F ⟶ G) → _) := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of ℂ))
  have := isFinitePresentation_of_isCoherent F
  have := LocallyRingedSpace.Modules.isCoherent_sheafHom (Z := X) F G
  have h0 := (LocallyRingedSpace.Modules.bijective_pullbackCohomologyMap_zero_iff (toScheme X)
    (LocallyRingedSpace.Modules.sheafHom (X := X.toLocallyRingedSpace) F G)).mp
      (cohomologyComparisonStatement X _ 0)
  exact LocallyRingedSpace.Modules.bijective_pullback_map_of_sheafHomPullback (toScheme X)
    (LocallyRingedSpace.Modules.sheafHomPullbackStatement_of_comparison
      LocallyRingedSpace.Modules.sheafHomPullbackComparisonStatement) flat_stalkMap_toScheme F G h0

end SGA.SGA1.ExposeXII
