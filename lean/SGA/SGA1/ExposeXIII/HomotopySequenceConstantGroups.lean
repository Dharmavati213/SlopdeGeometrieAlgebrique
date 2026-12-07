/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.CohomologicalPropernessRestrict
import SGA.SGA1.ExposeXIII.GaloisQuotientTorsor
import SGA.SGA1.ExposeXIII.HomotopySequenceExact

/-!
# SGA 1, Exposé XIII, 4.2

* `isProLExact_of_connectedSpace`: 4.1, with the condition on `E` only for the coverings `S'` such that `X' = X ×_S S'` is connected.
* `isCohomologicallyProperLEZero_of_isLGaloisQuotient`: the quotients of Galois coverings with group an `L`-group are cohomologically proper in
  dimension `≤ 0`, if the constant `L`-groups are cohomologically proper in dimension `≤ 1`.
* `isProLExact_of_locConstGroup`: 4.2.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite PreGaloisCategory
open AlgebraicGeometry.Scheme (etalePushforward etaleYoneda locConstGroup isSheaf_locConstGroup)

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA1.ExposeXIII

open SGA.SGA1.ExposeV (finiteEtaleHom)

variable {X S : Scheme.{u}} {f : X ⟶ S}

section Main

/-- The main step of XIII 4.1: as `ker_le_of_section`, with the condition on `E` only for the coverings `S'` such that `X' = X ×_S S'` is
connected. -/
theorem ker_le_of_section_of_connectedSpace [ConnectedSpace X] [ConnectedSpace S] (hf : f.IsUniversallyLocallyZeroAcyclic) (hf₀ : IsZeroAcyclic f) (L : Set ℕ)
    (hE : ∀ (S' : FEt S) (E : FEt (pullback S'.hom f)), ConnectedSpace ↥(pullback S'.hom f) → IsLGaloisQuotient L E →
      IsCohomologicallyProperLEZero (𝟙 S'.left) (pullback.fst S'.hom f) ((etaleYoneda _).obj (fEtObj E)) ∧
        IsEtaleLocallyConstructible ((etalePushforward (pullback.fst S'.hom f)).obj ((etaleYoneda _).obj (fEtObj E))))
    {Ω₀ : Type u} [Field Ω₀] [IsSepClosed Ω₀] {s : Spec (.of Ω₀) ⟶ S} {Xs : Scheme.{u}} [ConnectedSpace Xs] {m : Xs ⟶ X}
    {fs : Xs ⟶ Spec (.of Ω₀)} (hXs : IsPullback m fs f s) {Ω : Type u} [Field Ω] [IsSepClosed Ω] (y : Spec (.of Ω) ⟶ X)
    (a : Spec (.of Ω) ⟶ Xs) (ha : a ≫ m = y) (V : Subgroup (FundamentalGroup y)) (hVo : IsOpen (V : Set (FundamentalGroup y)))
    (hK : (FundamentalGroup.map f y).ker ≤ V) (W : Subgroup V) [W.Normal] (hWo : IsOpen (W : Set V)) (hWL : IsLIndex L W)
    (U : Subgroup (FundamentalGroup y)) (hWU : W.map V.subtype ≤ U) (hUV : U ≤ V)
    (hsec : ∀ (E₀ : FEt X) (e : (ExposeV.FEt.fiber Ω y).obj E₀), U ≤ MulAction.stabilizer (FundamentalGroup y) e →
      ∃ σ : Xs ⟶ E₀.left, σ ≫ E₀.hom = m ∧ a ≫ σ = ExposeV.FEt.fiberPoint Ω e) :
    (FundamentalGroup.map f y).ker ≤ U := by
  let H := ExposeV.FEt.pullback f
  -- the covering `S₀` of `S` given by `V`
  obtain ⟨V₀, hV₀⟩ := exists_openSubgroup_comap_eq (ExposeV.FEt.fiber Ω (y ≫ f)) (FundamentalGroup.map f y) (FundamentalGroup.continuous_map f y)
    V hVo hK
  obtain ⟨S₀, s₀, hS₀, hs₀⟩ := exists_isConnected_stabilizer_eq (ExposeV.FEt.fiber Ω (y ≫ f)) V₀
  let x₀ : (ExposeV.FEt.fiber Ω y).obj (H.obj S₀) := (fiberEquiv H (fiberPullbackIso f y) S₀).symm s₀
  have hx₀ : MulAction.stabilizer (FundamentalGroup y) x₀ = V := by
    rw [← hV₀, ← hs₀]
    exact stabilizer_fiberEquiv_symm H (fiberPullbackIso f y) s₀
  -- the covering `E₀` of `X` given by `U`
  have hWo' : IsOpen ((W.map V.subtype : Subgroup (FundamentalGroup y)) : Set (FundamentalGroup y)) := by
    rw [Subgroup.coe_map]
    exact hVo.isOpenEmbedding_subtypeVal.isOpenMap _ hWo
  have hUo : IsOpen (U : Set (FundamentalGroup y)) := Subgroup.isOpen_mono hWU hWo'
  obtain ⟨E₀, e, hE₀, he⟩ := exists_isConnected_stabilizer_eq (ExposeV.FEt.fiber Ω y) ⟨U, hUo⟩
  have heU : MulAction.stabilizer (FundamentalGroup y) e = U := he
  obtain ⟨φ, hφ⟩ := exists_hom_of_stabilizer_le (ExposeV.FEt.fiber Ω y) e x₀ (by
    rw [hx₀]
    exact heU.trans_le hUV)
  -- the point of `X' = X ×_S S₀`
  obtain ⟨x', hx'⟩ : ∃ x' : Spec (.of Ω) ⟶ (H.obj S₀).left, x' = ExposeV.FEt.fiberPoint Ω x₀ := ⟨_, rfl⟩
  have hx'y : x' ≫ (H.obj S₀).hom = y := by
    rw [hx']
    exact ExposeV.FEt.fiberPoint_comp Ω x₀
  subst hx'y
  -- the covering `E₀` of `X'`
  let X' : Scheme.{u} := pullback S₀.hom f
  let f' : X' ⟶ S₀.left := pullback.fst S₀.hom f
  let g : X' ⟶ X := pullback.snd S₀.hom f
  let E : FEt X' := overCovering φ
  have hgE : φ.left ≫ g = E₀.hom := MorphismProperty.Over.w φ
  have hpe : ExposeV.FEt.fiberPoint Ω e ≫ φ.left = x' :=
    (ExposeV.FEt.fiberPoint_map Ω φ e).symm.trans ((congrArg (ExposeV.FEt.fiberPoint Ω) hφ).trans hx'.symm)
  have hc : finiteEtaleHom g := (H.obj S₀).prop
  -- it is a quotient of a Galois covering whose group is an `L`-group
  have hE₀c : ConnectedSpace E₀.left := ExposeV.FEt.connectedSpace_of_isConnected E₀
  have hrange (σ : FundamentalGroup x') : FundamentalGroup.map g x' σ ∈ V := by
    rw [← hx₀]
    have h₁ := (ExposeV.etaleFundamentalGroup.injective_map_and_range_eq_stabilizer Ω g hc x').2
    have h₂ : ExposeV.FEt.coveringPoint Ω g hc x' = x₀ :=
      ExposeV.FEt.fiber_ext_point Ω ((ExposeV.FEt.fiberPoint_coveringPoint Ω g hc x').trans hx')
    rw [h₂] at h₁
    exact h₁ ▸ ⟨σ, rfl⟩
  have hEL : IsLGaloisQuotient L E := isLGaloisQuotient_overCovering φ L hrange W hWo hWL e hpe fun v hv ↦ by
    have h₁ : (v : FundamentalGroup (x' ≫ (H.obj S₀).hom)) ∈ U := hWU ⟨v, hv, rfl⟩
    rw [← heU] at h₁
    exact h₁
  have hS₀c : ConnectedSpace (fEtObj S₀).left := ExposeV.FEt.connectedSpace_of_isConnected S₀
  obtain ⟨hcp, hcons⟩ := hE S₀ E (connectedSpace_pullback_of_isZeroAcyclic hf₀ (fEtObj S₀)) hEL
  have hEf : IsFinite (fEtObj E).hom := (finiteEtaleHom_left φ).1
  have hlc := isLocallyConstantFiniteSheaf_pushforward
    (Scheme.isLocallyConstantFiniteSheaf_etaleYoneda (fEtObj E)).isLocallyConstantSheaf hcp
    (hf.of_isPullback (IsPullback.of_hasPullback S₀.hom f).flip) hcons
  -- the section over the geometric fibre
  obtain ⟨σ, hσ, hσa⟩ := hsec E₀ e heU.ge
  obtain ⟨T, t, ψ, k, hψ, ht, hk₁, hk₂, hk₃⟩ := exists_map_of_section hXs S₀ (fEtObj E) σ (by
    rw [← hσ]
    exact congrArg (σ ≫ ·) hgE) hcp hlc
  -- the map of coverings of `X`, and the point of the fibre
  let ψ₀ : H.obj T ⟶ E₀ := MorphismProperty.Over.homMk ψ (by
    refine Eq.trans ?_ hψ
    exact congrArg (ψ ≫ ·) hgE.symm) trivial
  obtain ⟨z, hz⟩ := exists_fiberPoint_eq (x := x' ≫ (H.obj S₀).hom) (E := H.obj T) (a ≫ k) (by
    refine (Category.assoc _ _ _).trans ((congrArg (a ≫ ·) hk₂).trans ha))
  have hze : (ExposeV.FEt.fiber Ω (x' ≫ (H.obj S₀).hom)).map ψ₀ z = e := by
    refine ExposeV.FEt.fiber_ext_point Ω ((ExposeV.FEt.fiberPoint_map Ω ψ₀ z).trans ?_)
    rw [hz]
    refine (Category.assoc _ _ _).trans ((congrArg (a ≫ ·) hk₃).trans hσa)
  intro κ hκ
  have h₁ : κ • z = z := smul_eq_of_mem_ker H (fiberPullbackIso f (x' ≫ (H.obj S₀).hom)) hκ z
  have h₂ : κ • e = e := by rw [← hze, mulAction_naturality, h₁]
  have h₃ : κ ∈ MulAction.stabilizer (FundamentalGroup (x' ≫ (H.obj S₀).hom)) e := h₂
  rwa [heU] at h₃

/-- **XIII 4.1**, with the condition on `E` only for the coverings `S'` such that `X' = X ×_S S'` is connected (a Galois covering of SGA is a
covering of a connected scheme). See `isProLExact_of_isCohomologicallyProper` for the other differences from SGA. -/
theorem isProLExact_of_connectedSpace [ConnectedSpace S] (hf : f.IsUniversallyLocallyZeroAcyclic) (hf₀ : IsZeroAcyclic f)
    (L : Set ℕ) (hE : ∀ (S' : FEt S) (E : FEt (pullback S'.hom f)), ConnectedSpace ↥(pullback S'.hom f) → IsLGaloisQuotient L E →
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
    refine ker_le_of_section_of_connectedSpace hf hf₀ L hE (IsPullback.of_hasPullback f s) (a ≫ pullback.fst f s) a rfl V hVo hK W hWo hWL U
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

section Constant

variable {L : Set ℕ}

/-- Let `S'` be étale over `S`, and `E` a quotient of a Galois covering of `X' = X ×_S S'` whose group is an `L`-group. If the constant `L`-groups on
`X` are cohomologically proper in dimension `≤ 1`, then `E` is cohomologically proper relative to `S'` in dimension `≤ 0`. -/
theorem isCohomologicallyProperLEZero_of_isLGaloisQuotient
    (hF : ∀ (C : Type u) [Group C], IsLGroup L C → IsCohomologicallyProperLEOneGroup (𝟙 S) f (isSheaf_locConstGroup X C))
    {S' X' : Scheme.{u}} {e : S' ⟶ S} [Etale e] {e' : X' ⟶ X} [Etale e'] {f' : X' ⟶ S'} (hsq : IsPullback e' f' f e) [ConnectedSpace X']
    {E : FEt X'} (hE : IsLGaloisQuotient L E) : IsCohomologicallyProperLEZero (𝟙 S') f' ((etaleYoneda X').obj (fEtObj E)) := by
  obtain ⟨hEc, Q, hQ, q, hL⟩ := hE.exists_isGalois
  have hH : IsLGroup L (autOver q) := hL.of_injective (autOver q).subtype (Subgroup.subtype_injective _)
  have h₁ := (hF (autOver q) hH).restrict hsq
  have h₂ := ((hF (Aut Q) hL).restrict hsq).1
  have h₃ : IsCohomologicallyProperLEZero (e ≫ 𝟙 S) f' ((etaleYoneda X').obj (fEtObj E)) :=
    isCohomologicallyProperLEZero_of_isQuotient (F := locConstGroup X' (autOver q)) (G := locConstGroup X' (Aut Q))
      (hF := isSheaf_locConstGroup X' (autOver q)) (hG := isSheaf_locConstGroup X' (Aut Q)) (φ := locConstSubgroupHom X' (autOver q))
      (locConstSubgroupHom_injective X' (autOver q)) h₁ h₂ (isQuotient_galoisQuotientMap q hEc)
  refine IsCohomologicallyProperLEZero.of_comp_etale_base (σ := e) ?_
  rwa [Category.comp_id, ← Category.id_comp e] at h₃

/-- **XIII 4.2**: let `S` be a connected scheme and `f : X ⟶ S` a morphism which is universally locally `0`-acyclic and `0`-acyclic. Let `L` be a
set of primes. Suppose that the constant sheaves of `L`-groups on `X` are cohomologically proper relative to `S` in dimension `≤ 1`. Suppose that,
for every étale covering `S'` of `S` such that `X' = X ×_S S'` is connected, and every étale covering `E` of `X'` which is a quotient of a Galois
covering whose group is an `L`-group, `f'_* E` is constructible. Then for every geometric point `s` of `S`, with `X_s` connected, and every geometric
point `a` of `X_s`, the sequence `π₁^L(X_s, a) → π'₁(X, a) → π₁(S, a) → 1` is exact (see `isProLExact_iff`).

Differences from SGA. SGA assumes that `f` is locally `0`-acyclic; here this holds after every change of base. SGA assumes that `X_s` is
connected without saying so. "Quotient of a Galois covering" is stated with the fundamental group (`IsLGaloisQuotient`). `f'_* E` is constructible
locally for the étale topology. The point `s` has values in a separably closed field. The constant sheaf with value `C` is the sheaf of the locally
constant functions with values in `C`. -/
theorem isProLExact_of_locConstGroup [ConnectedSpace S] (hf : f.IsUniversallyLocallyZeroAcyclic) (hf₀ : IsZeroAcyclic f)
    (hF : ∀ (C : Type u) [Group C], IsLGroup L C → IsCohomologicallyProperLEOneGroup (𝟙 S) f (isSheaf_locConstGroup X C))
    (hE : ∀ (S' : FEt S) (E : FEt (pullback S'.hom f)), ConnectedSpace ↥(pullback S'.hom f) → IsLGaloisQuotient L E →
      IsEtaleLocallyConstructible ((etalePushforward (pullback.fst S'.hom f)).obj ((etaleYoneda _).obj (fEtObj E))))
    {Ω₀ : Type u} [Field Ω₀] [IsSepClosed Ω₀] (s : Spec (.of Ω₀) ⟶ S) [ConnectedSpace ↥(pullback f s)] {Ω : Type u} [Field Ω]
    [IsSepClosed Ω] (a : Spec (.of Ω) ⟶ pullback f s) :
    IsProLExact L (FundamentalGroup.map (pullback.fst f s) a) (FundamentalGroup.map f (a ≫ pullback.fst f s)) := by
  refine isProLExact_of_connectedSpace hf hf₀ L (fun S' E hc hEL ↦ ⟨?_, hE S' E hc hEL⟩) s a
  have hS' : Etale S'.hom := S'.prop.2
  exact isCohomologicallyProperLEZero_of_isLGaloisQuotient hF (IsPullback.of_hasPullback S'.hom f).flip hEL

end Constant

end SGA.SGA1.ExposeXIII
