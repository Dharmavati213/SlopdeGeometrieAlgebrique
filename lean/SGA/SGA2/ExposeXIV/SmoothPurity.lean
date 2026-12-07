/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA2.ExposeXIV.EtaleCoveringsDepth
import SGA.SGA2.ExposeXIV.CoherentDepth
import SGA.SGA4.ExposeXVI.RelativePurity
import SGA.SGA1.ExposeXIII.KunnethNormal

/-!
# SGA 2, XIV.1.20: homotopical purity for a smooth morphism to a normal scheme

Let `U` be an open subset of `X`, with complement `Y`.

* `hasHomotopicalDepthThree_of_hasPurity`: if `X` is locally noetherian, its local rings at the points of `Y` have depth `≥ 2`,
  and for `W` étale over `X` the local rings of `W` over `Y` have the purity property of Stacks (étale coverings of the
  punctured spectrum extend), then `prof hop_Y(X) ≥ 3`;
* `hasHomotopicalDepthThree_of_smooth` (XIV.1.20): let `f : X → S` be smooth, `S` locally noetherian and normal. If
  `codim(Y_s, X_s) ≥ 2` over the maximal points `s` of `S`, and `≥ 1` over the other points, then `prof hop_Y(X) ≥ 3`.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry AlgebraicGeometry.Scheme IsLocalRing TensorProduct
open SGA.SGA1.ExposeV SGA.SGA1.ExposeXIII

namespace SGA.SGA2.ExposeXIV

-- As in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

/-- A numbering of a sheaf gives a numbering of an isomorphic sheaf. -/
theorem _root_.AlgebraicGeometry.Scheme.IsFrame.of_iso {X : Scheme.{u}} {F F' : Sheaf X.smallEtaleTopology (Type u)}
    (e : F ≅ F') {K : Type u} {M : X.Etale} {s : K → F.obj.obj (op M)} (h : IsFrame F s) :
    IsFrame F' fun i ↦ e.hom.hom.app (op M) (s i) where
  eq_of_map_eq {V} a v i j hij := by
    refine h.eq_of_map_eq a v ((RestrictsBijectively.bijective_hom_app e (op V)).1 ?_)
    rw [NatTrans.naturality_apply, NatTrans.naturality_apply]
    exact hij
  exists_local {V} a x v := by
    obtain ⟨y, rfl⟩ := (RestrictsBijectively.bijective_hom_app e (op V)).2 x
    obtain ⟨V', b, i, hv, hb⟩ := h.exists_local a y v
    refine ⟨V', b, i, hv, ?_⟩
    rw [← NatTrans.naturality_apply, hb, NatTrans.naturality_apply]

section General

variable {X : Scheme.{u}} {U : X.Opens}

theorem HasHomotopicalDepthThree.mono {L L' : Set ℕ} (hL : L ⊆ L') (h : HasHomotopicalDepthThree U L') :
    HasHomotopicalDepthThree U L :=
  fun C _ hC G hG γ ↦ h C ⟨hC.1, fun p hp hd ↦ hL (hC.2 p hp hd)⟩ G hG γ

/-- `prof hop_Y(X) ≥ 3`, from the same property for all prime numbers. -/
theorem HasHomotopicalDepthThree.of_forall_prime (h : HasHomotopicalDepthThree U {p | p.Prime}) (L : Set ℕ) :
    HasHomotopicalDepthThree U L :=
  fun C _ hC G hG γ ↦ h C ⟨hC.1, fun _ hp _ ↦ hp⟩ G hG γ

/-- Let `X` be locally noetherian. If its local rings at the points of `Y` have depth `≥ 2`, and the local rings over `Y` of
the schemes étale over `X` have the purity property, then `prof hop_Y(X) ≥ 3`. -/
theorem hasHomotopicalDepthThree_of_hasPurity [IsLocallyNoetherian X] (L : Set ℕ)
    (hd : ∀ x, x ∉ U → 2 ≤ Module.depth (X.presheaf.stalk x) (maximalIdeal (X.presheaf.stalk x)) (X.presheaf.stalk x))
    (hp : ∀ (W : X.Etale) (w : W.left), W.hom w ∉ U → HasPurity (W.left.presheaf.stalk w)) :
    HasHomotopicalDepthThree U L := by
  refine HasHomotopicalDepthThree.of_forall_prime ?_ L
  -- constant sheaves have depth `≥ 2`
  have hc (K : Type u) [Finite K] : HasEtaleDepth U (constSheaf X K) 2 := by
    let C : Type u := ULift.{u} Bool ⊕ K
    have hC : Nontrivial C := ⟨⟨Sum.inl ⟨true⟩, Sum.inl ⟨false⟩, fun e ↦ by
      have e₁ : (true : Bool) = false := congrArg ULift.down (Sum.inl_injective e)
      exact absurd e₁ (by decide)⟩⟩
    have h₁ : HasEtaleDepth U (constSheaf X C) 2 := hasEtaleDepth_two_constantSheaf_of_two_le_depth C hd
    exact hasEtaleDepth_constantSheaf_of_injective (ι := (Sum.inr : K → C)) Sum.inr_injective
      ((hasEtaleDepth_one_constantSheaf_iff (E := C)).1 (h₁.mono U _ one_le_two)) h₁
  have hqc : QuasiCompact U.ι := inferInstance
  refine (hasHomotopicalDepthThree_iff_isEquivalence U).2 fun W ↦ ?_
  have hW : Etale W.hom := W.prop
  let e₀ : W.left ⟶ X := W.hom
  have hWn : IsLocallyNoetherian W.left := LocallyOfFiniteType.isLocallyNoetherian e₀
  let T := W.left
  let V : T.Opens := W.hom ⁻¹ᵁ U
  have h₁ (K : Type u) [Finite K] : HasEtaleDepth V (constSheaf T K) 2 := hasEtaleDepth_constSheaf_etale (hc K) W.hom
  have e₁ : (coveringRestrict U W).Full := full_pullback_of_depth h₁
  have e₂ : (coveringRestrict U W).Faithful := faithful_pullback_of_depth fun K _ ↦ (h₁ K).mono _ _ one_le_two
  have e₃ : (coveringRestrict U W).EssSurj := by
    refine ⟨fun E ↦ mem_essImage_of_frames h₁ E fun t ↦ ?_⟩
    let F := (finiteEtaleSheaf V.toScheme).obj E
    -- an affine neighbourhood of `t`
    obtain ⟨T₀, hT₀, htT₀⟩ : ∃ T₀ : T.Opens, IsAffineOpen T₀ ∧ t ∈ T₀ := by
      obtain ⟨_, ⟨T₀, hT₀, rfl⟩, htT₀, -⟩ := T.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ t) isOpen_univ
      exact ⟨T₀, hT₀, htT₀⟩
    have hT₀a : IsAffine T₀ := hT₀
    have hT₀n : IsLocallyNoetherian T₀ := inferInstance
    have hT₀N : IsNoetherian T₀ := {}
    let V₀ : T₀.toScheme.Opens := T₀.ι ⁻¹ᵁ V
    let j : V₀.toScheme ⟶ V.toScheme := T₀.ι ∣_ V
    have hje : Etale j := inferInstanceAs (Etale (T₀.ι ∣_ V))
    have hs : (FEt.pullback V₀.ι).EssSurj := by
      refine essSurj_finiteEtaleBaseChange_of_hasPurity V₀.ι fun x hx ↦ ?_
      rw [Scheme.Opens.opensRange_ι] at hx
      exact hp (Etale.mk (T₀.ι ≫ W.hom)) x fun hU ↦ hx hU
    let E₀ := (FEt.pullback V₀.ι).objPreimage ((FEt.pullback j).obj E)
    let θ : (FEt.pullback V₀.ι).obj E₀ ≅ (FEt.pullback j).obj E := (FEt.pullback V₀.ι).objObjPreimageIso _
    let F₀ := (finiteEtaleSheaf T₀.toScheme).obj E₀
    obtain ⟨N₀, m, K, hm, hK, ⟨s⟩⟩ := exists_frame (isLocallyConstantFiniteSheaf_finiteEtaleSheaf E₀) ⟨t, htT₀⟩
    let P : V₀.toScheme.Etale := (Etale.pullback V₀.ι).obj N₀
    let c₀ : (Etale.map V₀.ι).obj P ⟶ N₀ := (Etale.mapPullbackAdj V₀.ι).counit.app N₀
    let ψ : (etaleRestrict V₀.ι).obj F₀ ≅ (etaleRestrict j).obj F :=
      ((etalePullbackIsoRestrict V₀.ι).app F₀).symm ≪≫ etalePullbackYonedaIso V₀.ι (coveringEt E₀) ≪≫
        (finiteEtaleSheaf V₀.toScheme).mapIso θ ≪≫ (etalePullbackYonedaIso j (coveringEt E)).symm ≪≫
        (etalePullbackIsoRestrict j).app F
    have hfr := ((s.2.map c₀).restrict V₀.ι (M := P)).of_iso ψ
    obtain ⟨c⟩ := nonempty_openPart_hom (V := V) (Etale.mk T₀.ι) N₀
    refine ⟨(Etale.map T₀.ι).obj N₀, m, K, ?_, hK, ⟨⟨_, (IsFrame.of_restrict j (M := P) hfr).map c⟩⟩⟩
    exact (Scheme.Hom.comp_apply N₀.hom T₀.ι m).trans (congrArg T₀.ι hm)
  exact { }

end General

/-- An étale morphism does not change the dimension of local rings. -/
theorem ringKrullDim_stalk_eq_of_etale {X Y : Scheme.{u}} (f : X ⟶ Y) [IsLocallyNoetherian Y] [Etale f] (x : X) :
    ringKrullDim (Y.presheaf.stalk (f x)) = ringKrullDim (X.presheaf.stalk x) := by
  have := LocallyOfFiniteType.isLocallyNoetherian f
  have h₁ := Flat.stalkMap f x
  have h₂ := FormallyUnramified.stalkMap f x
  have h₃ := LocallyOfFiniteType.stalkMap f x
  algebraize [(f.stalkMap x).hom]
  have : IsLocalHom (algebraMap (Y.presheaf.stalk (f x)) (X.presheaf.stalk x)) :=
    inferInstanceAs (IsLocalHom (f.stalkMap x).hom)
  exact SGA.SGA1.ExposeI.ringKrullDim_eq_of_flat_of_map_maximalIdeal Algebra.FormallyUnramified.map_maximalIdeal

theorem withBot_enat_add_left_cancel {a b c : WithBot ℕ∞} (ha : a ≠ ⊤) (ha' : a ≠ ⊥) (h : a + b = a + c) : b = c := by
  obtain ⟨a, rfl⟩ := WithBot.ne_bot_iff_exists.1 ha'
  have ha₁ : a ≠ ⊤ := fun e ↦ ha (by rw [e]; rfl)
  induction b with
  | bot =>
    rw [WithBot.add_bot] at h
    induction c with
    | bot => rfl
    | coe c =>
      rw [← WithBot.coe_add] at h
      exact (WithBot.bot_ne_coe h).elim
  | coe b =>
    induction c with
    | bot =>
      rw [WithBot.add_bot, ← WithBot.coe_add] at h
      exact (WithBot.coe_ne_bot h).elim
    | coe c =>
      rw [← WithBot.coe_add, ← WithBot.coe_add, WithBot.coe_inj] at h
      obtain ⟨n, rfl⟩ := ENat.ne_top_iff_exists.1 ha₁
      induction b using ENat.recTopCoe with
      | top =>
        induction c using ENat.recTopCoe with
        | top => rfl
        | coe c =>
          rw [add_top, ← Nat.cast_add] at h
          exact (ENat.coe_ne_top _ h.symm).elim
      | coe b =>
        induction c using ENat.recTopCoe with
        | top =>
          rw [add_top, ← Nat.cast_add] at h
          exact (ENat.coe_ne_top _ h).elim
        | coe c =>
          have h' : n + b = n + c := by exact_mod_cast h
          rw [Nat.add_left_cancel h']

/-- **XIV.1.20**: let `f : X → S` be smooth, with `S` locally noetherian and normal. Suppose that at every point `x` of `Y` (the
complement of `U`), with `s = f(x)`, the local ring `𝒪_{X_s, x}` of the fibre has dimension `≥ 1`, and `≥ 2` if `s` is a maximal
point of `S` (`dim 𝒪_{S, s} = 0`). Then `prof hop_Y(X) ≥ 3`.

Compared with SGA: `f` is smooth (SGA: regular) and `S` is normal. For a normal `S`, the hypothesis is SGA's conditions a) and b):
`prof_s(S) ≥ 1` means that `s` is not a maximal point. SGA's condition c) is not treated. -/
theorem hasHomotopicalDepthThree_of_smooth {X S : Scheme.{u}} (f : X ⟶ S) [Smooth f] [IsLocallyNoetherian S]
    (hS : ∀ s : S, IsDomain (S.presheaf.stalk s) ∧ IsIntegrallyClosed (S.presheaf.stalk s)) (U : X.Opens) (L : Set ℕ)
    (h₁ : ∀ (s : S) (y : f.fiber s), f.fiberι s y ∉ U → 1 ≤ ringKrullDim ((f.fiber s).presheaf.stalk y))
    (h₀ : ∀ (s : S) (y : f.fiber s), f.fiberι s y ∉ U → ringKrullDim (S.presheaf.stalk s) = 0 →
      2 ≤ ringKrullDim ((f.fiber s).presheaf.stalk y)) : HasHomotopicalDepthThree U L := by
  have hXn : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  -- the dimension of the fibre at a point of `Y`
  have hfib (x : X) (hx : x ∉ U) : 1 ≤ ringKrullDim ((f.fiber (f x)).presheaf.stalk (f.asFiber x)) :=
    h₁ (f x) (f.asFiber x) (by rw [Scheme.Hom.fiberι_asFiber]; exact hx)
  have hfib₀ (x : X) (hx : x ∉ U) (h : ringKrullDim (S.presheaf.stalk (f x)) = 0) :
      2 ≤ ringKrullDim ((f.fiber (f x)).presheaf.stalk (f.asFiber x)) :=
    h₀ (f x) (f.asFiber x) (by rw [Scheme.Hom.fiberι_asFiber]; exact hx) h
  have hp (W : X.Etale) (w : W.left) (hw : W.hom w ∉ U) : HasPurity (W.left.presheaf.stalk w) := by
    have hW : Etale W.hom := W.prop
    let e : W.left ⟶ X := W.hom
    let g : W.left ⟶ S := e ≫ f
    have hg : Smooth g := inferInstance
    have hWn : IsLocallyNoetherian W.left := LocallyOfFiniteType.isLocallyNoetherian e
    let A := S.presheaf.stalk (g w)
    let B := W.left.presheaf.stalk w
    let : Algebra A B := (g.stalkMap w).hom.toAlgebra
    have hloc : IsLocalHom (algebraMap A B) := inferInstanceAs (IsLocalHom (g.stalkMap w).hom)
    have hfs : Algebra.FormallySmooth A B := by
      have h₁ : w ∈ g.smoothLocus := by
        rw [g.smoothLocus_eq_top]
        trivial
      exact Scheme.Hom.mem_smoothLocus.1 h₁
    obtain ⟨_, _⟩ := hS (g w)
    obtain ⟨hflat, hreg⟩ := Algebra.FormallySmooth.flat_and_isGeometricallyRegular (A := A) (B := B)
    -- the closed fibre at `w` has the same dimension as the fibre at the image of `w`
    have hgw : g w = f (e w) := Scheme.Hom.comp_apply e f w
    have hdA : ringKrullDim A = ringKrullDim (S.presheaf.stalk (f (e w))) := by rw [← hgw]
    have d₁ : ringKrullDim B = ringKrullDim A + ringKrullDim (ResidueField A ⊗[A] B) :=
      ringKrullDim_eq_add_ringKrullDim_residueField_tensorProduct
    have d₂ : ringKrullDim (X.presheaf.stalk (e w)) = ringKrullDim (S.presheaf.stalk (f (e w))) +
        ringKrullDim ((f.fiber (f (e w))).presheaf.stalk (f.asFiber (e w))) :=
      f.ringKrullDim_stalk_eq_add_of_flat (e w)
    have d₃ : ringKrullDim (X.presheaf.stalk (e w)) = ringKrullDim B := ringKrullDim_stalk_eq_of_etale e w
    have d₄ : ringKrullDim (ResidueField A ⊗[A] B) =
        ringKrullDim ((f.fiber (f (e w))).presheaf.stalk (f.asFiber (e w))) := by
      refine withBot_enat_add_left_cancel (a := ringKrullDim A) ringKrullDim_ne_top ringKrullDim_ne_bot ?_
      rw [← d₁, ← d₃, d₂, hdA]
    refine hasPurity_of_flat_of_isGeometricallyRegular_of_isIntegrallyClosed (A := A) (B := B) (fun h ↦ ?_) ?_
    · rw [d₄]
      exact hfib₀ (e w) hw (hdA ▸ h)
    · rw [d₄]
      exact hfib (e w) hw
  refine hasHomotopicalDepthThree_of_hasPurity L (fun x hx ↦ ?_) hp
  obtain ⟨_, _⟩ := isNormalScheme_of_smooth_of_isNormalScheme f hS x
  refine Stacks.NormalDepth.two_le_depth_of_isIntegrallyClosed _ ?_
  rw [f.ringKrullDim_stalk_eq_add_of_flat x]
  rcases eq_or_ne (ringKrullDim (S.presheaf.stalk (f x))) 0 with h | h
  · rw [h, zero_add]
    exact hfib₀ x hx h
  · have h2 : (1 : WithBot ℕ∞) ≤ ringKrullDim (S.presheaf.stalk (f x)) := by
      have h3 : (0 : WithBot ℕ∞) < ringKrullDim (S.presheaf.stalk (f x)) :=
        lt_of_le_of_ne ringKrullDim_nonneg_of_nontrivial (Ne.symm h)
      simpa using (ENat.WithBot.add_one_le_iff (n := 0)).mpr h3
    calc (2 : WithBot ℕ∞) = 1 + 1 := rfl
      _ ≤ _ := add_le_add h2 (hfib x hx)

end SGA.SGA2.ExposeXIV
