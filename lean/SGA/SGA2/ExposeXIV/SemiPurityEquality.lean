/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Etale.Representable
import SGA.SGA1.ExposeV.QuotientResidueField
import SGA.SGA2.ExposeXIV.ModuleDepth
import SGA.SGA2.ExposeXIV.SemiPurity
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Purity.GlobalPurity

/-!
# SGA 2, XIV.1.10: cohomological semi-purity for smooth schemes over a field, the equality

Let `X` be a smooth scheme over a field `k`, and `Y` a closed subset. `SemiPurity` shows that the étale
`Y`-depth of `X` is at least `2 codim(Y, X)`. Here we show that it is not larger.

* `not_hasEtaleDepthComplex_of_smooth_pair`: the case of a smooth irreducible closed subscheme, over an
  algebraically closed field;
* `not_hasSchemeEtaleDepth_of_ringKrullDim_le`: if `Y` has a point `y` such that the local ring of `X` at `y`
  has dimension `≤ c`, then `X` does not have étale `Y`-depth `≥ 2c + 1`;
* `hasSchemeEtaleDepth_iff_of_smooth` (XIV.1.10).

Proof. Over an algebraically closed field, let `Z` be a smooth irreducible closed subscheme of codimension
`c`. There is a purity class in `Ext^{2c}(i_* Λ, Λ)`, and it is not zero. If the depth were `≥ 2c + 1`, this
group would be zero.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry Stacks.EtaleCohomology Pretriangulated Triangulated Opposite
open Stacks.EtaleCohomology.ExtensionTorsor
open TopologicalSpace (Closeds NoetherianSpace)

attribute [local instance] HasDerivedCategory.standard

namespace SGA.SGA2.ExposeXIV

section Pair

variable {X T : Scheme.{u}} (i : T ⟶ X) (U : X.Opens)

/-- The restriction of `i_* G` to an open set which does not meet the image of `i` is zero. -/
theorem isZero_inverseImage_directImage (Λ : Type) [CommRing Λ] (hU : ∀ t : T, i t ∉ U)
    (G : EtaleModules.{u, 0} Λ T) :
    IsZero ((etaleModuleInverseImage.{u, 0} Λ U.ι).obj ((etaleModuleDirectImage.{u, 0} Λ i).obj G)) := by
  refine IsZero.of_iso ?_ ((etaleModuleInverseImageRestrictionIso.{u, 0} Λ U.ι).app _)
  refine IsZero.of_full_of_faithful_of_isZero (sheafToPresheaf _ _) _
    ((Functor.isZero_iff _).2 fun V => ?_)
  let V' : X.Etale := (Scheme.Etale.smallEtaleCompose U.ι).obj V.unop
  let W : T.Etale := (smallEtaleBaseChange i).obj V'
  have hW : IsEmpty W.left := by
    refine ⟨fun w => ?_⟩
    have hw : W.left = pullback V'.hom i := rfl
    let a : W.left ⟶ V'.left := pullback.fst V'.hom i
    let b : W.left ⟶ T := pullback.snd V'.hom i
    have h₁ : a ≫ V'.hom = b ≫ i := pullback.condition
    have h₂ : V'.hom = V.unop.hom ≫ U.ι := rfl
    have h₃ : i (b w) = U.ι (V.unop.hom (a w)) := by
      have h₄ := congr($h₁ w)
      rw [h₂] at h₄
      exact ((Scheme.Hom.comp_apply b i w).symm.trans h₄.symm).trans
        ((Scheme.Hom.comp_apply _ _ w).trans (Scheme.Hom.comp_apply _ _ _))
    exact hU (b w) (h₃ ▸ (V.unop.hom (a w)).2)
  exact (G.isTerminalOfBotCover W (Scheme.mem_smallEtaleTopology_of_isEmpty T ⊥)).isZero

variable (ℓ : ℕ)

/-- The abelian complex under the constant sheaf of modules `ℤ/ℓ`. -/
def forgetUnitSheafIso (X : Scheme.{u}) :
    (etaleModuleForgetDerived.{u, 0} (ZMod ℓ) X).obj
        ((DerivedCategory.singleFunctor _ 0).obj (unitSheaf (X := X) ℓ)) ≅
      constComplex X (AddCommGrpCat.of (ULift.{u + 1} (ZMod ℓ))) :=
  ((etaleModuleForgetAb.{u, 0} (ZMod ℓ) X).mapDerivedCategorySingleFunctor 0).app _ ≪≫
    (DerivedCategory.singleFunctor _ 0).mapIso
      ((constantCommuteCompose X.smallEtaleTopology
        (forget₂ (ModuleCat.{u + 1} (ZMod ℓ)) AddCommGrpCat.{u + 1})).app
          (ModuleCat.of (ZMod ℓ) (ULift.{u + 1} (ZMod ℓ))))

/-- Let `k` be algebraically closed, `X` smooth over `k` of dimension `d + c`, and `i : T ⟶ X` a closed
immersion such that `T` is irreducible, quasi-compact and smooth over `k` of dimension `d`. Then the constant
sheaf `ℤ/ℓ` does not have étale depth `≥ 2c + 1` along `T`, if `ℓ` is a prime number which is not zero in
`k`. -/
theorem not_hasEtaleDepthComplex_of_smooth_pair {k : Type u} [Field k] [IsAlgClosed k] [Fact ℓ.Prime]
    (hℓ : IsUnit (ℓ : k)) (p : X ⟶ Spec (.of k)) [IsClosedImmersion i] (d c : ℕ)
    [SmoothOfRelativeDimension (d + c) p] [SmoothOfRelativeDimension d (i ≫ p)] [CompactSpace T]
    [IrreducibleSpace T] (hU : ∀ t : T, i t ∉ U) :
    ¬ HasEtaleDepthComplex U (constComplex X (AddCommGrpCat.of (ULift.{u + 1} (ZMod ℓ)))) (2 * c + 1) := by
  intro h
  obtain ⟨γ, hγ, -⟩ := Purity.exists_isPurityClass_of_smooth k ℓ hℓ X T p i d c
  have h' := h.of_iso (forgetUnitSheafIso ℓ X).symm
  let P := (DerivedCategory.singleFunctor _ 0).obj
    ((etaleModuleDirectImage.{u, 0} (ZMod ℓ) i).obj (unitSheaf (X := T) ℓ))
  have hP : IsZero ((etaleModuleInverseImage.{u, 0} (ZMod ℓ) U.ι).mapDerivedCategory.obj P) :=
    ((DerivedCategory.singleFunctor _ 0).map_isZero
      (isZero_inverseImage_directImage i U (ZMod ℓ) hU _)).of_iso
        (((etaleModuleInverseImage.{u, 0} (ZMod ℓ) U.ι).mapDerivedCategorySingleFunctor 0).app _)
  have hγ₀ : γ.hom = 0 :=
    hom_eq_zero_of_hasEtaleDepthComplex (ZMod ℓ) _ h' P hP _ (by push_cast; lia) γ.hom
  have hγ₁ : γ = 0 := by
    ext
    rw [hγ₀, Abelian.Ext.zero_hom]
  subst hγ₁
  -- the class `0` would not be a purity class
  have h₁ : Abelian.Ext.mk₀ (𝟙 (unitSheaf (X := T) ℓ)) = 0 := by
    refine (hγ (unitSheaf (X := T) ℓ) 0).injective ?_
    simp
  have h₂ : 𝟙 (unitSheaf (X := T) ℓ) = 0 :=
    (Abelian.Ext.mk₀_bijective _ _).injective (h₁.trans (Abelian.Ext.mk₀_zero _ _).symm)
  have : NeZero ℓ := ⟨(Fact.out : ℓ.Prime).ne_zero⟩
  have h₃ : (1 : ZMod ℓ) = 0 := Purity.eq_zero_of_smul_id_unitSheaf (N := ℓ) T 1 (by rw [one_smul, h₂])
  exact one_ne_zero h₃

end Pair

/-! ### The codimension at a point -/

section Dimension

variable {k : Type u} [Field k] {X : Scheme.{u}}

/-- The local ring of the spectrum of a field has dimension `0`. -/
theorem ringKrullDim_stalk_spec_field (y : Spec (.of k)) :
    ringKrullDim ((Spec (.of k)).presheaf.stalk y) = 0 := by
  rw [ringKrullDim_stalk_eq_coheight y]
  have h : Order.coheight y = 0 := by
    rw [Order.coheight_eq_zero]
    exact fun b _ ↦ (Subsingleton.elim b y).le
  rw [h]
  rfl

/-- If `r + a = r' + a'` for natural numbers, and `a' ≤ a`, then `r ≤ r'`. -/
private theorem le_of_add_eq {r r' : WithBot ℕ∞} {a a' : ℕ∞} {m m' : ℕ}
    (h : r + a = (m : ℕ)) (h' : r' + a' = (m' : ℕ)) (ha : a' ≤ a) (hm : m ≤ m') : r ≤ r' := by
  induction r with
  | bot => exact bot_le
  | coe r =>
    induction r' with
    | bot =>
      rw [WithBot.bot_add] at h'
      exact absurd h'.symm (WithBot.coe_ne_bot (a := ((m' : ℕ) : ℕ∞)))
    | coe r' =>
      have h₁ : r + a = (m : ℕ) := by exact_mod_cast h
      have h₂ : r' + a' = (m' : ℕ) := by exact_mod_cast h'
      have hr : r ≠ ⊤ := fun hr ↦ by
        rw [hr, top_add] at h₁
        exact ENat.top_ne_natCast m h₁
      have hr' : r' ≠ ⊤ := fun hr ↦ by
        rw [hr, top_add] at h₂
        exact ENat.top_ne_natCast m' h₂
      have ha₁ : a ≠ ⊤ := fun hr ↦ by
        rw [hr, add_top] at h₁
        exact ENat.top_ne_natCast m h₁
      have ha₂ : a' ≠ ⊤ := fun hr ↦ by
        rw [hr, add_top] at h₂
        exact ENat.top_ne_natCast m' h₂
      lift r to ℕ using hr
      lift r' to ℕ using hr'
      lift a to ℕ using ha₁
      lift a' to ℕ using ha₂
      norm_cast at h₁ h₂ ha ⊢
      omega

/-- Let `X` and `Z ⊆ X` be smooth over a field, of dimensions `m + n` and `m`. At a point `z` where the local
ring of `Z` has dimension `0`, the local ring of `X` has dimension `≥ n`. -/
theorem le_ringKrullDim_stalk_of_smooth_pair {Z : Scheme.{u}} (p : X ⟶ Spec (.of k)) (i : Z ⟶ X)
    [IsClosedImmersion i] (m n : ℕ) [SmoothOfRelativeDimension (m + n) p]
    [SmoothOfRelativeDimension m (i ≫ p)] (z : Z) (hz : ringKrullDim (Z.presheaf.stalk z) = 0) :
    (n : WithBot ℕ∞) ≤ ringKrullDim (X.presheaf.stalk (i z)) := by
  have h₁ := SGA.SGA1.ExposeII.ringKrullDim_stalk_add_residueFieldTrdeg_eq_of_smooth p (m + n) (i z)
  have h₂ := SGA.SGA1.ExposeII.ringKrullDim_stalk_add_residueFieldTrdeg_eq_of_smooth (i ≫ p) m z
  have h₃ : (i ≫ p).residueFieldTrdeg z = p.residueFieldTrdeg (i z) := by
    rw [Scheme.Hom.residueFieldTrdeg_comp, Scheme.Hom.residueFieldTrdeg_eq_zero_of_surjective i z
      (Scheme.Hom.residueFieldMap_surjective i z), add_zero]
  rw [h₃, hz, ringKrullDim_stalk_spec_field, zero_add, zero_add] at h₂
  rw [ringKrullDim_stalk_spec_field, zero_add] at h₁
  refine le_of_add_eq (a := (m : ℕ)) (m := m + n) ?_ h₁ (WithBot.coe_le_coe.1 h₂.le) le_rfl
  push_cast
  exact add_comm _ _

/-- Let `X` be smooth over `k`, and let `f : X' ⟶ X` be its base change to an algebraic extension `L` of `k`.
The dimension of a local ring of `X'` is at most the dimension of the local ring of `X` at the image. -/
theorem ringKrullDim_stalk_le_of_isPullback_algebraic {L : Type u} [Field L] [Algebra k L]
    [Algebra.IsAlgebraic k L] {X' : Scheme.{u}} {p' : X' ⟶ Spec (.of L)} {f : X' ⟶ X}
    {p : X ⟶ Spec (.of k)} (e : ℕ) [SmoothOfRelativeDimension e p]
    (sq : IsPullback p' f (Spec.map (CommRingCat.ofHom (algebraMap k L))) p) (x : X') :
    ringKrullDim (X'.presheaf.stalk x) ≤ ringKrullDim (X.presheaf.stalk (f x)) := by
  have hp' : SmoothOfRelativeDimension e p' :=
    (smoothOfRelativeDimension_isStableUnderBaseChange e).of_isPullback sq.flip ‹_›
  have h₁ := SGA.SGA1.ExposeII.ringKrullDim_stalk_add_residueFieldTrdeg_eq_of_smooth p e (f x)
  have h₂ := SGA.SGA1.ExposeII.ringKrullDim_stalk_add_residueFieldTrdeg_eq_of_smooth p' e x
  rw [ringKrullDim_stalk_spec_field, zero_add] at h₁ h₂
  refine le_of_add_eq h₂ h₁ ?_ le_rfl
  let s : Spec (.of L) ⟶ Spec (.of k) := Spec.map (CommRingCat.ofHom (algebraMap k L))
  have h₃ : (p' ≫ s).residueFieldTrdeg x = (f ≫ p).residueFieldTrdeg x := by rw [sq.w]
  have h₄ : s.residueFieldTrdeg (p' x) = 0 := by
    have hs : IsIntegralHom s := by
      rw [IsIntegralHom.SpecMap_iff]
      exact algebraMap_isIntegral_iff.mpr (Algebra.IsAlgebraic.isIntegral (K := k) (A := L))
    let _ := (s.residueFieldMap (p' x)).hom.toAlgebra
    have := SGA.SGA1.ExposeV.isIntegral_residueFieldMap s (p' x)
    exact _root_.trdeg_eq_zero
  rw [Scheme.Hom.residueFieldTrdeg_comp, Scheme.Hom.residueFieldTrdeg_comp, h₄, zero_add] at h₃
  rw [h₃]
  exact Cardinal.toENat.monotone' (self_le_add_right _ _)

end Dimension

/-! ### Over an algebraically closed field -/

section AlgClosed

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}}

/-- Let `X` be smooth over an algebraically closed field `k`, and `y` a point such that the local ring of `X`
at `y` has dimension `≤ c`. If an open set `U` does not contain `y`, then the constant sheaf `ℤ/ℓ` does not
have étale depth `≥ 2c + 1` along the complement of `U`, if `ℓ` is a prime number which is not zero in `k`. -/
theorem not_hasEtaleDepthComplex_of_ringKrullDim_le (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : IsUnit (ℓ : k))
    (p : X ⟶ Spec (.of k)) [Smooth p] {U : X.Opens} (c : ℕ) (y : X) (hy : y ∉ U)
    (hc : ringKrullDim (X.presheaf.stalk y) ≤ c) :
    ¬ HasEtaleDepthComplex U (constComplex X (AddCommGrpCat.of (ULift.{u + 1} (ZMod ℓ)))) (2 * c + 1) := by
  intro h
  have hX : IsLocallyNoetherian X := isLocallyNoetherian_of_smooth_field p
  let Y : Closeds X := ⟨closure {y}, isClosed_closure⟩
  have hUY : U ≤ Y.compl := by
    intro x hx hx'
    have h₁ : y ⤳ x := specializes_iff_mem_closure.2 hx'
    exact hy (h₁.mem_open U.2 hx)
  have h₁ := h.of_le hUY
  obtain ⟨V, Z, i, ⟨x, hxY, hxV⟩, hi, hs, hr⟩ := exists_smooth_part p Y ⟨y, subset_closure rfl⟩
  have hyV : y ∈ V := (specializes_iff_mem_closure.2 hxY).mem_open V.2 hxV
  obtain ⟨z, hz⟩ : (⟨y, hyV⟩ : V) ∈ Set.range i := by
    rw [hr]
    exact subset_closure rfl
  -- the point `z` is generic in `Z`
  have hgen : ∀ z' : Z, z ⤳ z' := by
    intro z'
    rw [← i.isClosedEmbedding.isInducing.specializes_iff, hz]
    have h₂ : i z' ∈ V.ι ⁻¹' (Y : Set X) := hr ▸ ⟨z', rfl⟩
    exact V.ι.isOpenEmbedding.isInducing.specializes_iff.1 (specializes_iff_mem_closure.2 h₂)
  obtain ⟨V', m, n, π, q, hzV', hπ, hq, hπp, hqp, -⟩ := exists_coordinates (U := V.ι ⁻¹ᵁ Y.compl)
    (V.ι ≫ p) i (by rw [hr]; rfl) z
  obtain ⟨W, hW, hzW, hWV'⟩ := exists_isAffineOpen_mem_and_subset (x := i z) (U := V') hzV'
  have hWV : W ≤ V' := hWV'
  let T := (i ⁻¹ᵁ W).toScheme
  let i' : T ⟶ W.toScheme := i ∣_ W
  have hi' : IsClosedImmersion i' := inferInstance
  have hWa : IsAffine W.toScheme := hW
  have hTc : CompactSpace T := i'.isClosedEmbedding.compactSpace
  let t : T := ⟨z, hzW⟩
  have hgen' : ∀ t' : T, t ⤳ t' := fun t' => by
    rw [← (i ⁻¹ᵁ W).ι.isOpenEmbedding.isInducing.specializes_iff]
    exact hgen _
  have hTi : IrreducibleSpace T :=
    { toPreirreducibleSpace := ⟨by
        have h₂ : closure ({t} : Set T) = Set.univ :=
          Set.eq_univ_of_forall fun t' => specializes_iff_mem_closure.1 (hgen' t')
        rw [← h₂]
        exact isPreirreducible_singleton.closure⟩
      toNonempty := ⟨t⟩ }
  have h₂ := Stacks.Chow.smoothOfRelativeDimension_affineSpaceOver (Spec (.of k)) (m + n)
  have h₃ := Stacks.Chow.smoothOfRelativeDimension_affineSpaceOver (Spec (.of k)) m
  have hV's : SmoothOfRelativeDimension (m + n) (V'.ι ≫ V.ι ≫ p) :=
    hπp ▸ SmoothOfRelativeDimension.etale_comp (m + n) π
      (𝔸(ULift.{u} (Fin (m + n)); Spec (.of k)) ↘ Spec (.of k))
  have hZs : SmoothOfRelativeDimension m ((i ⁻¹ᵁ V').ι ≫ i ≫ V.ι ≫ p) :=
    hqp ▸ SmoothOfRelativeDimension.etale_comp m q (𝔸(ULift.{u} (Fin m); Spec (.of k)) ↘ Spec (.of k))
  have hWs : SmoothOfRelativeDimension (m + n) (W.ι ≫ V.ι ≫ p) := by
    rw [← V.toScheme.homOfLE_ι hWV, Category.assoc]
    exact SmoothOfRelativeDimension.etale_comp (m + n) (V.toScheme.homOfLE hWV) (V'.ι ≫ V.ι ≫ p)
  have hTs : SmoothOfRelativeDimension m (i' ≫ W.ι ≫ V.ι ≫ p) := by
    have hle : i ⁻¹ᵁ W ≤ i ⁻¹ᵁ V' := fun t ht => hWV ht
    have e : i' ≫ W.ι ≫ V.ι ≫ p = Z.homOfLE hle ≫ (i ⁻¹ᵁ V').ι ≫ i ≫ V.ι ≫ p := by
      rw [← Category.assoc, morphismRestrict_ι, Category.assoc, ← Category.assoc (Z.homOfLE hle),
        Z.homOfLE_ι]
    rw [e]
    exact SmoothOfRelativeDimension.etale_comp m (Z.homOfLE hle) ((i ⁻¹ᵁ V').ι ≫ i ≫ V.ι ≫ p)
  -- the codimension `n` of `T` in `W`
  have ht₀ : ringKrullDim (T.presheaf.stalk t) = 0 := by
    have hT : Order.coheight t = 0 := by
      rw [Order.coheight_eq_zero]
      intro b _
      exact hgen' b
    rw [ringKrullDim_stalk_eq_coheight t, hT]
    rfl
  have hnc : n ≤ c := by
    have h₄ := le_ringKrullDim_stalk_of_smooth_pair (W.ι ≫ V.ι ≫ p) i' m n t ht₀
    have h₅ : ringKrullDim (W.toScheme.presheaf.stalk (i' t)) = ringKrullDim (X.presheaf.stalk y) := by
      have h₆ : V.ι (W.ι (i' t)) = y := by
        have h₇ : W.ι (i' t) = i z := by
          have h₈ := congr($(morphismRestrict_ι i W) t)
          exact (Scheme.Hom.comp_apply _ _ _).symm.trans (h₈.trans (Scheme.Hom.comp_apply _ _ _))
        rw [h₇, hz]
        rfl
      exact (ringKrullDim_stalk_opens W (i' t)).trans ((ringKrullDim_stalk_opens V (W.ι (i' t))).trans
        (congrArg (fun x => ringKrullDim (X.presheaf.stalk x)) h₆))
    rw [h₅] at h₄
    exact_mod_cast h₄.trans hc
  have h₄ := (h₁.etaleInverseImage (W.ι ≫ V.ι)).of_iso
    (constComplexInverseImageIso (W.ι ≫ V.ι) (AddCommGrpCat.of (ULift.{u + 1} (ZMod ℓ))))
  refine not_hasEtaleDepthComplex_of_smooth_pair i' _ ℓ hℓ (W.ι ≫ V.ι ≫ p) m n (fun t' => ?_)
    (h₄.of_ge (m := 2 * n + 1) (by lia))
  intro ht'
  have h₅ : i ((i ⁻¹ᵁ W).ι t') ∈ V.ι ⁻¹' (Y : Set X) := hr ▸ ⟨(i ⁻¹ᵁ W).ι t', rfl⟩
  have h₆ : W.ι (i' t') = i ((i ⁻¹ᵁ W).ι t') := by
    have h₈ := congr($(morphismRestrict_ι i W) t')
    exact (Scheme.Hom.comp_apply _ _ _).symm.trans (h₈.trans (Scheme.Hom.comp_apply _ _ _))
  have h₇ : (W.ι ≫ V.ι) (i' t') = V.ι (i ((i ⁻¹ᵁ W).ι t')) :=
    (Scheme.Hom.comp_apply _ _ _).trans (congrArg V.ι h₆)
  have h₈ : (W.ι ≫ V.ι) (i' t') ∈ (Y.compl : Set X) := ht'
  rw [h₇] at h₈
  exact h₈ h₅

end AlgClosed

/-! ### Any field -/

section Field

variable {k : Type u} [Field k] {X : Scheme.{u}}

/-- Every point of a smooth scheme over a field has an open neighbourhood which is smooth of some relative
dimension. -/
theorem exists_smoothOfRelativeDimension_nhd (p : X ⟶ Spec (.of k)) [Smooth p] (x : X) :
    ∃ (V : X.Opens) (e : ℕ), x ∈ V ∧ SmoothOfRelativeDimension e (V.ι ≫ p) := by
  obtain ⟨V, m, n, π, q, hxV, hπ, -, hπp, -, -⟩ := exists_coordinates (U := ⊥) p (𝟙 X) (by
    ext y
    exact ⟨fun h => h.elim, fun h => h ⟨y, rfl⟩⟩) x
  have h₂ := Stacks.Chow.smoothOfRelativeDimension_affineSpaceOver (Spec (.of k)) (m + n)
  exact ⟨V, m + n, hxV, hπp ▸ SmoothOfRelativeDimension.etale_comp (m + n) π
    (𝔸(ULift.{u} (Fin (m + n)); Spec (.of k)) ↘ Spec (.of k))⟩

/-- **XIV.1.10**, the inequality `≤`: let `X` be smooth over a field `k`, and `y` a point such that the local
ring of `X` at `y` has dimension `≤ c`. If an open set `U` does not contain `y`, then the constant sheaf `ℤ/ℓ`
does not have étale depth `≥ 2c + 1` along the complement of `U`, if `ℓ` is a prime number which is not zero
in `k`. -/
theorem not_hasEtaleDepthComplex_constComplex_of_ringKrullDim_le (ℓ : ℕ) [Fact ℓ.Prime]
    (hℓ : (ℓ : k) ≠ 0) (p : X ⟶ Spec (.of k)) [Smooth p] {U : X.Opens} (c : ℕ) (y : X) (hy : y ∉ U)
    (hc : ringKrullDim (X.presheaf.stalk y) ≤ c) :
    ¬ HasEtaleDepthComplex U (constComplex X (AddCommGrpCat.of (ULift.{u + 1} (ZMod ℓ)))) (2 * c + 1) := by
  intro h
  -- near `y` the scheme is smooth of one relative dimension
  obtain ⟨V, e, hyV, hV⟩ := exists_smoothOfRelativeDimension_nhd p y
  have h₁ := (h.etaleInverseImage V.ι).of_iso
    (constComplexInverseImageIso V.ι (AddCommGrpCat.of (ULift.{u + 1} (ZMod ℓ))))
  -- pass to an algebraic closure
  let L := AlgebraicClosure k
  let s : Spec (.of L) ⟶ Spec (.of k) := Spec.map (CommRingCat.ofHom (algebraMap k L))
  let X' := pullback s (V.ι ≫ p)
  let f : X' ⟶ V.toScheme := pullback.snd s (V.ι ≫ p)
  let p' : X' ⟶ Spec (.of L) := pullback.fst s (V.ι ≫ p)
  have sq : IsPullback p' f s (V.ι ≫ p) := IsPullback.of_hasPullback s (V.ι ≫ p)
  have hVs : Smooth (V.ι ≫ p) := SmoothOfRelativeDimension.smooth e _
  have hp' : Smooth p' := MorphismProperty.of_isPullback sq.flip inferInstance
  have hs : Surjective s := ⟨fun y => ⟨IsLocalRing.closedPoint L, Subsingleton.elim _ _⟩⟩
  have hf : Surjective f := MorphismProperty.of_isPullback sq inferInstance
  obtain ⟨y', hy'⟩ := f.surjective ⟨y, hyV⟩
  have hc' : ringKrullDim (X'.presheaf.stalk y') ≤ c := by
    refine (ringKrullDim_stalk_le_of_isPullback_algebraic e sq y').trans ?_
    have h₂ : ringKrullDim (V.toScheme.presheaf.stalk (f y')) = ringKrullDim (X.presheaf.stalk y) := by
      rw [hy']
      exact ringKrullDim_stalk_opens V _
    rw [h₂]
    exact hc
  have hℓ' : IsUnit (ℓ : L) := by
    have h₂ := (isUnit_iff_ne_zero.2 hℓ).map (algebraMap k L)
    rwa [map_natCast] at h₂
  -- the depth does not change
  have h₂ : HasEtaleDepthComplex (f ⁻¹ᵁ (V.ι ⁻¹ᵁ U))
      (constComplex X' (AddCommGrpCat.of (ULift.{u + 1} (ZMod ℓ)))) (2 * c + 1) := by
    let A := AddCommGrpCat.of (ULift.{u + 1} (ZMod ℓ))
    let K := constComplex (Spec (.of k)) A
    have hK : K.IsGE 0 :=
      inferInstanceAs (DerivedCategory.IsGE ((DerivedCategory.singleFunctor _ 0).obj
        ((constantSheaf (Scheme.smallEtaleTopology (Spec (.of k))) AddCommGrpCat.{u + 1}).obj _)) 0)
    have hu : IsUnit (ℓ : Γ(Spec (.of k), ⊤)) := by
      have h₃ := (isUnit_iff_ne_zero.2 hℓ).map (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom
      rwa [map_natCast] at h₃
    have ht := hasInvertibleTorsion_constComplex (Spec (.of k)) ℓ (Fact.out : ℓ.Prime).pos hu
    have hVn : IsLocallyNoetherian V.toScheme := isLocallyNoetherian_of_smooth_field (V.ι ≫ p)
    have hqc : QuasiCompact (V.ι ⁻¹ᵁ U).ι := inferInstance
    have h₃ := (hasEtaleDepthComplex_inverseImage_iff_of_field sq
      (isGE_derivedInverseImage (V.ι ≫ p) K 0 hK) (ht.inverseImage (𝟙 _) (V.ι ≫ p))).2
        (h₁.of_iso (constComplexInverseImageIso (V.ι ≫ p) A).symm)
    exact h₃.of_iso ((etaleAbelianDerivedInverseImage.{u, 0} f).mapIso
      (constComplexInverseImageIso (V.ι ≫ p) A) ≪≫ constComplexInverseImageIso f A)
  exact not_hasEtaleDepthComplex_of_ringKrullDim_le ℓ hℓ' p' c y' (fun h₃ => hy (by
    have h₄ : f y' ∈ V.ι ⁻¹ᵁ U := h₃
    rw [hy'] at h₄
    exact h₄)) hc' h₂

/-- **XIV.1.10**, for `X` smooth over a field `k`: let `U` be an open subset of `X` with complement `Y`. Then
`X` has étale `Y`-depth `≥ n` for the prime numbers which are not zero in `k`, if and only if
`n ≤ 2 dim 𝒪_{X,y}` for every point `y` of `Y`. So the depth is twice the codimension of `Y`. -/
theorem hasSchemeEtaleDepth_iff_of_smooth (p : X ⟶ Spec (.of k)) [Smooth p] (U : X.Opens) (n : ℕ) :
    HasSchemeEtaleDepth U {ℓ | (ℓ : k) ≠ 0} n ↔
      ∀ y, y ∉ U → ∀ c : ℕ, ringKrullDim (X.presheaf.stalk y) ≤ c → n ≤ 2 * c := by
  constructor
  · intro h y hy c hc
    by_contra hn
    obtain ⟨ℓ, hℓ, hℓk⟩ : ∃ ℓ : ℕ, ℓ.Prime ∧ (ℓ : k) ≠ 0 := by
      by_cases h₂ : ((2 : ℕ) : k) = 0
      · refine ⟨3, Nat.prime_three, fun h₃ => one_ne_zero (α := k) ?_⟩
        have h₄ : ((3 : ℕ) : k) - ((2 : ℕ) : k) = 1 := by norm_num
        rw [← h₄, h₂, h₃, sub_zero]
      · exact ⟨2, Nat.prime_two, h₂⟩
    have : Fact ℓ.Prime := ⟨hℓ⟩
    exact not_hasEtaleDepthComplex_constComplex_of_ringKrullDim_le ℓ hℓk p c y hy hc
      ((h ℓ hℓk hℓ).of_ge (by lia))
  · intro h
    -- the integer part of `(n + 1) / 2` is a lower bound of the codimension
    refine (hasSchemeEtaleDepth_of_codim p ((n + 1) / 2) fun y hy => ?_).of_ge (by push_cast; lia)
    by_contra hlt
    have h₀ : 0 ≤ ringKrullDim (X.presheaf.stalk y) := ringKrullDim_nonneg_of_nontrivial
    have h₁ : ∀ r : WithBot ℕ∞, 0 ≤ r → ¬ ((((n + 1) / 2 : ℕ) : WithBot ℕ∞) ≤ r) →
        ∃ c : ℕ, r ≤ c ∧ 2 * c < n := by
      intro r hr hlt
      induction r with
      | bot => exact absurd hr (by simp)
      | coe r =>
        induction r with
        | top => exact absurd le_top hlt
        | coe r =>
          have h₂ : r < (n + 1) / 2 := not_le.1 fun h₃ => hlt (by exact_mod_cast h₃)
          exact ⟨r, le_rfl, by omega⟩
    obtain ⟨c, hc, hcn⟩ := h₁ _ h₀ hlt
    have := h y hy c hc
    omega

end Field

end SGA.SGA2.ExposeXIV
