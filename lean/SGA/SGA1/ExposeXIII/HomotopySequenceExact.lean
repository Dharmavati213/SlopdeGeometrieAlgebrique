/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.HomotopySequenceGeneral

/-!
# SGA 1, Exposé XIII, 4.1

* `IsZeroAcyclic`: a morphism `f` is `0`-acyclic (SGA 4 XV 1.3): `F ⟶ f_* f^* F` is an isomorphism for every sheaf of sets `F` on `S`.
* `connectedSpace_pullback_of_isZeroAcyclic`: then `X ×_S W` is connected for every connected `W` étale over `S`.
* `isProLExact_of_isCohomologicallyProper`: the exact sequence `π₁^L(X_s) → π'₁(X) → π₁(S) → 1` (XIII 4.1).
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite PreGaloisCategory
open AlgebraicGeometry.Scheme (etalePullback etalePushforward etaleAdjunction etaleYoneda ConstantValue etaleUnitApp)

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA1.ExposeXIII

section Acyclic

variable {X S : Scheme.{u}}

/-- SGA 4 XV 1.3, for `n = 0`: the morphism `f` is `0`-acyclic if `F ⟶ f_* f^* F` is an isomorphism for every sheaf of sets `F`. -/
def IsZeroAcyclic (f : X ⟶ S) : Prop := ∀ F : Sheaf S.smallEtaleTopology (Type u), IsIso ((etaleAdjunction f).unit.app F)

/-- The inverse image of a sheaf of locally constant functions. -/
noncomputable def constantValuePullback {A : Sheaf S.smallEtaleTopology (Type u)} {E : Type u} (κ : ConstantValue A E) (f : X ⟶ S) :
    ConstantValue ((etalePullback f).obj A) E where
  γ V e := (sheafUnitMap f A).app (W := Scheme.Etale.top S) (V := V) (V.hom ≫ f) (Category.comp_id _) (κ.γ _ e)
  map_γ {V V'} a e := (sheafUnitMap f A).map_app _ _ a _ _ (by rw [← Category.assoc]; exact congrArg (· ≫ f) (MorphismProperty.Over.w a)) _
  exists_local V x v := by
    obtain ⟨V₁, a, W, k, hk, y, ⟨v₁, hv₁⟩, hy⟩ := (isInverseImage_sheafUnitMap f A).exists_local V x v
    obtain ⟨W', b, e, ⟨w', hw'⟩, hb⟩ := κ.exists_local W y (k v₁)
    obtain ⟨V₂, a₂, k₂, v₂, hk₂, hkb, hv₂, -⟩ := exists_pullback_etale k hk b v₁ w' hw'
    refine ⟨V₂, a₂ ≫ a, e, ⟨v₂, (Scheme.Hom.comp_apply _ _ _).trans ((congrArg _ hv₂).trans hv₁)⟩, ?_⟩
    rw [op_comp, Functor.map_comp_apply, hy]
    have e₁ := (sheafUnitMap f A).map_app k hk a₂ (k₂ ≫ b.left) (by rw [Category.assoc, MorphismProperty.Over.w b, hk₂]) hkb.symm y
    have e₂ := (sheafUnitMap f A).app_map k₂ hk₂ b (k₂ ≫ b.left) (by rw [Category.assoc, MorphismProperty.Over.w b, hk₂]) rfl y
    rw [e₁, ← e₂, hb]
    let j : W' ⟶ Scheme.Etale.top S := (Scheme.Etale.isTerminalTop S).from W'
    have hj : j.left = W'.hom := (Category.comp_id _).symm.trans (MorphismProperty.Over.w j)
    rw [← κ.map_γ j]
    exact (sheafUnitMap f A).app_map k₂ hk₂ j (V₂.hom ≫ f) (Category.comp_id _) (by rw [hj, hk₂]) _
  γ_injective V v e e' h := by
    obtain ⟨W', b, w, -, hw⟩ := (isInverseImage_sheafUnitMap f A).eq_local _ _ _ V _ _ h v
    rw [κ.map_γ, κ.map_γ] at hw
    exact κ.γ_injective W' w hw

/-- If `f : X ⟶ S` is `0`-acyclic and `W` is étale over `S` and connected, then `X ×_S W` is connected. -/
theorem connectedSpace_pullback_of_isZeroAcyclic {f : X ⟶ S} (hf : IsZeroAcyclic f) (W : S.Etale) [ConnectedSpace W.left] :
    ConnectedSpace ↥(pullback W.hom f) := by
  classical
  let B := ULift.{u} Bool
  let A := (constantSheaf S.smallEtaleTopology (Type u)).obj B
  obtain ⟨κ⟩ := Scheme.nonempty_constantValue (Iso.refl A)
  let κ' := constantValuePullback κ f
  let P : X.Etale := (Scheme.Etale.pullback f).obj W
  have hu : IsIso ((etaleAdjunction f).unit.app A) := hf A
  have hb : Function.Bijective (etaleUnitApp f A W) :=
    Scheme.RestrictsBijectively.bijective_hom_app (asIso ((etaleAdjunction f).unit.app A)) (op W)
  -- the sections over `W` are constant
  have hW (y : A.obj.obj (op W)) : ∃ e, y = κ.γ W e := by
    obtain ⟨w₀⟩ : Nonempty W.left := inferInstance
    refine ⟨κ.val y w₀, κ.ext fun w ↦ ?_⟩
    rw [κ.val_γ]
    exact (κ.isLocallyConstant_val y).apply_eq_of_isPreconnected isPreconnected_univ (Set.mem_univ _) (Set.mem_univ _)
  have hunit (e : B) : etaleUnitApp f A W (κ.γ W e) = κ'.γ P e := by
    let j : W ⟶ Scheme.Etale.top S := (Scheme.Etale.isTerminalTop S).from W
    have hj : j.left = W.hom := (Category.comp_id _).symm.trans (MorphismProperty.Over.w j)
    have e₁ := (sheafUnitMap f A).app_map (V := P) (pullback.fst W.hom f) pullback.condition j (P.hom ≫ f) (Category.comp_id _)
      (by rw [hj]; exact pullback.condition) (κ.γ _ e)
    rw [κ.map_γ] at e₁
    refine Eq.trans ?_ e₁
    exact (Scheme.SectionMap.ofFamily_app_fst _ _ W (κ.γ W e)).symm
  -- all the sections over `X ×_S W` are constant
  have hP (x : ((etalePullback f).obj A).obj.obj (op P)) : ∃ e, x = κ'.γ P e := by
    obtain ⟨y, rfl⟩ := hb.2 x
    obtain ⟨e, rfl⟩ := hW y
    exact ⟨e, hunit e⟩
  have hne : Nonempty ↥(pullback W.hom f) := by
    by_contra hempty
    have hE : IsEmpty P.left := not_nonempty_iff.1 hempty
    obtain ⟨w₀⟩ : Nonempty W.left := inferInstance
    have h₁ : κ'.γ P ⟨true⟩ = κ'.γ P ⟨false⟩ := κ'.ext fun p ↦ hE.elim p
    rw [← hunit, ← hunit] at h₁
    have h₂ := κ.γ_injective W w₀ (hb.1 h₁)
    exact absurd (congrArg ULift.down h₂) (by decide)
  have hpre : PreconnectedSpace ↥(pullback W.hom f) := by
    rw [preconnectedSpace_iff_clopen]
    intro C hC
    let F : P.left → B := fun p ↦ ⟨decide (p ∈ C)⟩
    have hF : IsLocallyConstant F := by
      rw [IsLocallyConstant.iff_exists_open]
      intro p
      by_cases hp : p ∈ C
      · refine ⟨C, hC.2, hp, fun q hq ↦ ?_⟩
        have hq' : q ∈ C := hq
        simp only [F, hp, hq']
      · refine ⟨Cᶜ, hC.compl.2, hp, fun q hq ↦ ?_⟩
        have hq' : q ∉ C := hq
        simp only [F, hp, hq']
    obtain ⟨x, hx⟩ := κ'.exists_val_eq F hF
    obtain ⟨e, rfl⟩ := hP x
    have hconst (p : P.left) : F p = e := by rw [← hx, κ'.val_γ]
    rcases Set.eq_empty_or_nonempty C with h | ⟨p, hp⟩
    · exact Or.inl h
    · refine Or.inr (Set.eq_univ_of_forall fun q ↦ ?_)
      have h₁ : F q = F p := (hconst q).trans (hconst p).symm
      have h₂ : decide (q ∈ C) = decide (p ∈ C) := congrArg ULift.down h₁
      simpa [hp] using h₂
  exact { toPreconnectedSpace := hpre, toNonempty := hne }

end Acyclic

section Main

variable {X S : Scheme.{u}} {f : X ⟶ S}

/-- For a `0`-acyclic morphism to a connected scheme, `π₁(X) → π₁(S)` is surjective. -/
theorem surjective_fundamentalGroup_map_of_isZeroAcyclic [ConnectedSpace S] [ConnectedSpace X] (hf : IsZeroAcyclic f) {Ω : Type u} [Field Ω]
    [IsSepClosed Ω] (y : Spec (.of Ω) ⟶ X) : Function.Surjective (FundamentalGroup.map f y) := by
  refine (autHom_surjective_iff (ExposeV.FEt.pullback f) (fiberPullbackIso f y)).2 fun S' hS' ↦ ?_
  have h₁ : ConnectedSpace S'.left := ExposeV.FEt.connectedSpace_of_isConnected S'
  have h₁' : ConnectedSpace (fEtObj S').left := h₁
  have h₂ : ConnectedSpace ((ExposeV.FEt.pullback f).obj S').left := connectedSpace_pullback_of_isZeroAcyclic hf (fEtObj S')
  exact ExposeV.FEt.isConnected_of_connectedSpace _

/-- **XIII 4.1**: let `S` be a connected scheme and `f : X ⟶ S` a morphism which is universally locally `0`-acyclic and `0`-acyclic. Let `L` be a
set of primes. Suppose that, for every étale covering `S'` of `S` and every étale covering `E` of `X' = X ×_S S'` which is a quotient of a Galois
covering whose group is an `L`-group, `(E, f')` is cohomologically proper relative to `S'` in dimension `≤ 0` and `f'_* E` is constructible. Then
for every geometric point `s` of `S`, with `X_s` connected, and every geometric point `a` of `X_s`, the sequence
`π₁^L(X_s, a) → π'₁(X, a) → π₁(S, a) → 1` is exact (see `isProLExact_iff`).

Differences from SGA. SGA assumes that `f` is locally `0`-acyclic; here this holds after every change of base. SGA assumes that `X_s` is
connected without saying so: it is part of the definition of `π₁(X_s, a)`. "Quotient of a Galois covering" is stated with the fundamental group
(`IsLGaloisQuotient`). `f'_* E` is constructible locally for the étale topology. The point `s` has values in a separably closed field. -/
theorem isProLExact_of_isCohomologicallyProper [ConnectedSpace S] (hf : f.IsUniversallyLocallyZeroAcyclic) (hf₀ : IsZeroAcyclic f)
    (L : Set ℕ) (hE : ∀ (S' : FEt S) (E : FEt (pullback S'.hom f)), IsLGaloisQuotient L E →
      IsCohomologicallyProperLEZero (𝟙 S'.left) (pullback.fst S'.hom f) ((etaleYoneda _).obj (fEtObj E)) ∧
        IsEtaleLocallyConstructible ((etalePushforward (pullback.fst S'.hom f)).obj ((etaleYoneda _).obj (fEtObj E))))
    {Ω₀ : Type u} [Field Ω₀] [IsSepClosed Ω₀] (s : Spec (.of Ω₀) ⟶ S) [ConnectedSpace ↥(pullback f s)] {Ω : Type u} [Field Ω]
    [IsSepClosed Ω] (a : Spec (.of Ω) ⟶ pullback f s) :
    IsProLExact L (FundamentalGroup.map (pullback.fst f s) a) (FundamentalGroup.map f (a ≫ pullback.fst f s)) := by
  have hX : ConnectedSpace X := by
    have : ConnectedSpace (Scheme.Etale.top S).left := ‹ConnectedSpace S›
    have h₁ : ConnectedSpace ↥(pullback (𝟙 S) f) := connectedSpace_pullback_of_isZeroAcyclic hf₀ (Scheme.Etale.top S)
    exact (asIso (pullback.snd (𝟙 S) f)).hom.homeomorph.connectedSpace_iff.1 h₁
  have hcomp := FundamentalGroup.map_comp_map_fst_eq_one f s Ω a
  refine ⟨hcomp, surjective_fundamentalGroup_map_of_isZeroAcyclic hf₀ _, ?_⟩
  let h' := FundamentalGroup.map (pullback.fst f s) a
  let h := FundamentalGroup.map f (a ≫ pullback.fst f s)
  rw [ker_le_range_sup_primeKernel_iff L h' h (FundamentalGroup.continuous_map _ _) (FundamentalGroup.continuous_map _ _) hcomp]
  intro V hVo hK W hWn hWo hWL hsK
  let d : FundamentalGroup a →* V := h'.codRestrict V fun x ↦ hK (range_le_ker_of_comp_eq_one h' h hcomp ⟨x, rfl⟩)
  let R : Subgroup (V ⧸ W) := ((QuotientGroup.mk' W).comp d).range
  let W' : Subgroup V := R.comap (QuotientGroup.mk' W)
  let U : Subgroup (FundamentalGroup (a ≫ pullback.fst f s)) := W'.map V.subtype
  have hWW' : W ≤ W' := fun w hw ↦ by
    have h₁ : QuotientGroup.mk' W w = 1 := (QuotientGroup.eq_one_iff w).2 hw
    change QuotientGroup.mk' W w ∈ R
    rw [h₁]
    exact R.one_mem
  have hRU (x : FundamentalGroup a) : h' x ∈ U := ⟨d x, ⟨x, rfl⟩, rfl⟩
  have key : h.ker ≤ U := by
    refine ker_le_of_section hf L hE (IsPullback.of_hasPullback f s) (a ≫ pullback.fst f s) a rfl V hVo hK W hWo hWL U
      (Subgroup.map_mono hWW') (Subgroup.map_subtype_le W') fun E₀ e he ↦ ?_
    -- the point `e` is fixed by `π₁(X_s)`, so it lies on a section
    let H' := ExposeV.FEt.pullback (pullback.fst f s)
    let u' := fiberPullbackIso (pullback.fst f s) a
    let e' : (ExposeV.FEt.fiber Ω a).obj (H'.obj E₀) := (fiberEquiv H' u' E₀).symm e
    have hfix (σ : FundamentalGroup a) : σ • e' = e' := by
      rw [smul_fiberEquiv_symm]
      congr 1
      exact he (hRU σ)
    obtain ⟨τ, ⟨p, hp⟩⟩ := exists_section_of_fixed (ExposeV.FEt.fiber Ω a) e' hfix
    let T₀ : FEt (pullback f s) := MorphismProperty.Over.mk ⊤ (𝟙 (pullback f s)) (ExposeV.finiteEtaleHom.id_mem _)
    let τ₀ : T₀ ⟶ H'.obj E₀ := terminal.from T₀ ≫ τ
    obtain ⟨p₀, hp₀⟩ := exists_fiberPoint_mk_eq (ExposeV.finiteEtaleHom.id_mem (pullback f s)) a (Category.comp_id a)
    have hp₁ : (ExposeV.FEt.fiber Ω a).map τ₀ p₀ = e' := by
      rw [Functor.map_comp_apply]
      refine Eq.trans ?_ hp
      exact congrArg _ (Subsingleton.elim (α := (ExposeV.FEt.fiber Ω a).obj (⊤_ _)) _ _)
    have hτ : τ₀.left ≫ (H'.obj E₀).hom = 𝟙 _ := MorphismProperty.Over.w τ₀
    let σ : pullback f s ⟶ E₀.left := τ₀.left ≫ pullback.fst E₀.hom (pullback.fst f s)
    refine ⟨σ, ?_, ?_⟩
    · rw [Category.assoc, pullback.condition, ← Category.assoc]
      exact (congrArg (· ≫ pullback.fst f s) hτ).trans (Category.id_comp _)
    · have h₁ : ExposeV.FEt.fiberPoint Ω e' = a ≫ τ₀.left := by
        rw [← hp₁, ExposeV.FEt.fiberPoint_map, hp₀]
      have h₂ := ExposeV.FEt.fiberPoint_pullbackFiberIso Ω (pullback.fst f s) a E₀ e'
      have h₃ : (ExposeV.FEt.pullbackFiberIso Ω (pullback.fst f s) a).hom.app E₀ e' = e := (fiberEquiv H' u' E₀).apply_symm_apply e
      rw [h₃, h₁] at h₂
      rw [h₂]
      exact (Category.assoc _ _ _).symm
  intro q
  obtain ⟨κ, rfl⟩ := hsK q
  obtain ⟨w, hw, hwκ⟩ := key κ.2
  have h₁ : w = Subgroup.inclusion hK κ := Subtype.ext hwκ
  have h₂ : QuotientGroup.mk' W w ∈ R := hw
  rw [h₁] at h₂
  exact h₂

end Main

end SGA.SGA1.ExposeXIII
