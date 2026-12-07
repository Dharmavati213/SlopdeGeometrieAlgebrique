/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA2.ExposeXIV.EtaleDepthFlat
import SGA.Foundations.Etale.LocallyConstantFunctions

/-!
# SGA 2, XIV.1: étale depth of constant sheaves

Let `U` be an open subset of `X` with complement `Y`, and `E` a set with at least two elements.

* `hasEtaleDepth_one_constantSheaf_iff` (XIV.1.6 b), `n = 1`): the constant sheaf `E` has étale `Y`-depth `≥ 1` if
  and only if `U` is dense.
* `hasEtaleDepth_two_constantSheaf_iff` (XIV.1.6 b), `n = 2`), for `U` retrocompact: it has étale `Y`-depth `≥ 2` if
  and only if, on the strict localizations at the points of `Y`, the part over `U` is connected and not empty.
* `hasEtaleDepth_two_constantSheaf_of_flat` (XIV.1.19).
* `HasEtaleDepthGroup.of_le` (XIV.1.3 for sheaves of groups, for retrocompact open sets).
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry AlgebraicGeometry.Scheme IsLocalRing

namespace SGA.SGA2.ExposeXIV

-- As in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

variable {X : Scheme.{u}} {U : X.Opens}

/-- **XIV.1.3**, sheaves of groups, for retrocompact open sets: if `F` has étale `Y`-depth `≥ n`, it has étale
`Z`-depth `≥ n` for every closed subset `Z` of `Y`; here `V ⊇ U` are the complements of `Z ⊆ Y`. (SGA does not
suppose that `U` and `V` are retrocompact.) -/
theorem HasEtaleDepthGroup.of_le {V : X.Opens} (hUV : U ≤ V) [QuasiCompact U.ι] [QuasiCompact V.ι]
    {F : X.Etaleᵒᵖ ⥤ GrpCat.{u}}
    {hF : Presieve.IsSheaf X.smallEtaleTopology (F ⋙ CategoryTheory.forget GrpCat)} {n : ℕ}
    (h : HasEtaleDepthGroup U F hF n) : HasEtaleDepthGroup V F hF n :=
  (hasEtaleDepthGroup_iff_hasEtaleDepthGroupAt V F hF n).2 fun y hy ↦
    (hasEtaleDepthGroup_iff_hasEtaleDepthGroupAt U F hF n).1 h y fun hU ↦ hy (hUV hU)

section Constant

variable {A : Sheaf X.smallEtaleTopology (Type u)} {E : Type u} (κ : ConstantValue A E)

include κ in
/-- **XIV.1.6 b)**, `n = 1`, one direction: if `U` is dense, constant sheaves have étale depth `≥ 1`. -/
theorem hasEtaleDepth_one_of_dense (hU : Dense (U : Set X)) : HasEtaleDepth U A 1 := by
  refine (hasEtaleDepth_iff U A 1).2 fun W ↦ ⟨fun _ ↦ ?_, fun h2 ↦ absurd h2 (by norm_num)⟩
  intro x y hxy
  have hW : Etale (W.hom : W.left ⟶ X) := W.prop
  have hd : Dense (Set.range (openPartι U W).left) := by
    rw [(isOpenPart_openPartι U W).range_eq]
    exact hU.preimage (W.hom : W.left ⟶ X).isOpenMap
  have hcl : IsClopen {w | κ.val x w = κ.val y w} := by
    have h₁ : IsLocallyConstant fun w ↦ (κ.val x w, κ.val y w) :=
      (κ.isLocallyConstant_val x).prodMk (κ.isLocallyConstant_val y)
    exact ⟨⟨h₁ {p | p.1 = p.2}ᶜ⟩, h₁ {p | p.1 = p.2}⟩
  have hsub : Set.range (openPartι U W).left ⊆ {w | κ.val x w = κ.val y w} := by
    rintro _ ⟨v, rfl⟩
    have h₁ := κ.val_map (openPartι U W) x v
    have h₂ := κ.val_map (openPartι U W) y v
    have h₃ : A.obj.map (openPartι U W).op x = A.obj.map (openPartι U W).op y := hxy
    exact h₁.symm.trans ((congrArg (fun z ↦ κ.val z v) h₃).trans h₂)
  refine κ.ext fun w ↦ ?_
  have h₁ := hcl.1.closure_subset_iff.2 hsub
  rw [hd.closure_eq] at h₁
  exact h₁ (Set.mem_univ w)

include κ in
/-- **XIV.1.6 b)**, `n = 1`: a constant sheaf, with at least two values, has étale depth `≥ 1` along the complement of
`U` if and only if `U` is dense. -/
theorem hasEtaleDepth_one_iff_dense [Nontrivial E] : HasEtaleDepth U A 1 ↔ Dense (U : Set X) := by
  refine ⟨fun h ↦ ?_, hasEtaleDepth_one_of_dense κ⟩
  by_contra hU
  obtain ⟨x, hx⟩ : ((closure (U : Set X))ᶜ).Nonempty := by
    rw [Set.nonempty_compl]
    exact fun hc ↦ hU (dense_iff_closure_eq.2 hc)
  -- over the complement of the closure, two constant sections agree over `U`
  let O : X.Opens := ⟨(closure (U : Set X))ᶜ, isClosed_closure.isOpen_compl⟩
  let W : X.Etale := Etale.mk O.ι
  obtain ⟨e, e', hne⟩ := exists_pair_ne E
  have hemp : IsEmpty (openPart U W).left := by
    refine ⟨fun v ↦ ?_⟩
    have h₁ : (openPartι U W).left v ∈ W.hom ⁻¹' (U : Set X) := by
      rw [← (isOpenPart_openPartι U W).range_eq]
      exact ⟨v, rfl⟩
    exact ((openPartι U W).left v).2 (subset_closure h₁)
  have h₁ : κ.γ W e = κ.γ W e' := ((hasEtaleDepth_iff U A 1).1 h W).1 le_rfl (κ.ext fun v ↦ (hemp.false v).elim)
  have h₂ := congrArg (fun z ↦ κ.val z (⟨x, hx⟩ : O.toScheme)) h₁
  exact hne ((κ.val_γ e _).symm.trans (h₂.trans (κ.val_γ e' _)))

/-- On a connected scheme, the sections of a constant sheaf are constant. -/
theorem exists_eq_γ [ConnectedSpace X] (x : A.obj.obj (op (Etale.top X))) : ∃ e, x = κ.γ _ e := by
  have hT : PreconnectedSpace (Etale.top X).left := inferInstanceAs (PreconnectedSpace X)
  obtain ⟨t⟩ : Nonempty X := inferInstance
  refine ⟨κ.val x t, κ.ext fun w ↦ ?_⟩
  rw [κ.val_γ]
  exact (κ.isLocallyConstant_val x).apply_eq_of_isPreconnected isPreconnected_univ (Set.mem_univ _)
    (Set.mem_univ _)

include κ in
/-- On a connected scheme, restriction to `U` is injective (bijective) on the sections of a constant sheaf, if and
only if `U` is not empty (and connected). -/
theorem hasSectionDepth_one_iff [ConnectedSpace X] [Nontrivial E] :
    HasSectionDepth U A 1 ↔ (U : Set X).Nonempty := by
  have hr := (isOpenPart_openPartι U (Etale.top X)).range_eq
  constructor
  · intro h
    by_contra hU
    rw [Set.not_nonempty_iff_eq_empty] at hU
    have hemp : IsEmpty (openPart U (Etale.top X)).left := by
      refine ⟨fun v ↦ ?_⟩
      have h₁ : (openPartι U (Etale.top X)).left v ∈ (Etale.top X).hom ⁻¹' (U : Set X) := by
        rw [← hr]
        exact ⟨v, rfl⟩
      rw [hU] at h₁
      exact h₁
    obtain ⟨e, e', hne⟩ := exists_pair_ne E
    obtain ⟨t⟩ : Nonempty X := inferInstance
    have h₁ : κ.γ (Etale.top X) e = κ.γ _ e' := h.1 le_rfl (κ.ext fun v ↦ (hemp.false v).elim)
    have h₂ := congrArg (fun z ↦ κ.val z t) h₁
    exact hne ((κ.val_γ e _).symm.trans (h₂.trans (κ.val_γ e' _)))
  · rintro ⟨u, hu⟩
    refine ⟨fun _ x y hxy ↦ ?_, fun h2 ↦ absurd h2 (by norm_num)⟩
    obtain ⟨e, rfl⟩ := exists_eq_γ κ x
    obtain ⟨e', rfl⟩ := exists_eq_γ κ y
    obtain ⟨v, -⟩ := mem_range_openPartι (U := U) (W := Etale.top X) (w := u) hu
    have h₁ := congrArg (fun z ↦ κ.val z v) hxy
    dsimp only at h₁
    rw [κ.map_γ, κ.map_γ, κ.val_γ, κ.val_γ] at h₁
    rw [h₁]

include κ in
/-- On a connected scheme, the sections of a constant sheaf with at least two values are the same on `U` if and only
if `U` is connected and not empty. -/
theorem hasSectionDepth_two_iff [ConnectedSpace X] [Nontrivial E] :
    HasSectionDepth U A 2 ↔ _root_.IsConnected (U : Set X) := by
  have hr := (isOpenPart_openPartι U (Etale.top X)).range_eq
  have hop := (isOpenPart_openPartι U (Etale.top X)).isOpenImmersion
  let P := openPart U (Etale.top X)
  let ι : P.left ⟶ X := (openPartι U (Etale.top X)).left
  have hr' : Set.range ι = (U : Set X) := hr
  constructor
  · intro h
    refine ⟨(hasSectionDepth_one_iff κ).1 (h.mono one_le_two), ?_⟩
    have hP : PreconnectedSpace P.left := by
      refine preconnectedSpace_iff_clopen.2 fun s hs ↦ ?_
      classical
      obtain ⟨e, e', hne⟩ := exists_pair_ne E
      let F : P.left → E := fun w ↦ if w ∈ s then e else e'
      have hF : IsLocallyConstant F := by
        refine (IsLocallyConstant.iff_exists_open F).2 fun w ↦ ?_
        by_cases hw : w ∈ s
        · exact ⟨s, hs.isOpen, hw, fun w' hw' ↦ by simp [F, hw, hw']⟩
        · exact ⟨sᶜ, hs.compl.isOpen, hw, fun w' hw' ↦ by
            have hw'' : w' ∉ s := hw'
            simp [F, hw, hw'']⟩
      obtain ⟨z, hz⟩ := κ.exists_val_eq F hF
      obtain ⟨x, hx⟩ := (h.2 le_rfl).2 z
      obtain ⟨e₀, rfl⟩ := exists_eq_γ κ x
      have hF₀ : ∀ w, F w = e₀ := fun w ↦ by
        rw [← hz, ← hx]
        exact (congrArg (fun y ↦ κ.val y w) (κ.map_γ (openPartι U (Etale.top X)) e₀)).trans (κ.val_γ e₀ w)
      by_cases he : e₀ = e
      · right
        refine Set.eq_univ_of_forall fun w ↦ ?_
        by_contra hw
        have h₁ := hF₀ w
        simp only [F, hw, ite_false] at h₁
        exact hne (he.symm.trans h₁.symm)
      · left
        refine Set.eq_empty_of_forall_notMem fun w hw ↦ ?_
        have h₁ := hF₀ w
        simp only [F, hw, ite_true] at h₁
        exact he h₁.symm
    rw [← hr']
    exact isPreconnected_range ι.continuous
  · intro hU
    have hinj := ((hasSectionDepth_one_iff κ).2 hU.nonempty).1 le_rfl
    refine ⟨fun _ ↦ hinj, fun _ ↦ ⟨hinj, fun z ↦ ?_⟩⟩
    have hP : _root_.IsPreconnected (Set.univ : Set P.left) := by
      refine ι.isOpenEmbedding.isInducing.isPreconnected_image.1 ?_
      rw [Set.image_univ, hr']
      exact hU.isPreconnected
    obtain ⟨u, hu⟩ := hU.nonempty
    obtain ⟨v, -⟩ := mem_range_openPartι (U := U) (W := Etale.top X) (w := u) hu
    refine ⟨κ.γ _ (κ.val z v), (κ.map_γ _ _).trans (κ.ext fun w ↦ ?_)⟩
    rw [κ.val_γ]
    exact (κ.isLocallyConstant_val z).apply_eq_of_isPreconnected hP (Set.mem_univ _) (Set.mem_univ _)

end Constant

/-! ### XIV.1.6 b) and 1.19 -/

section Main

variable (E : Type u) [Nontrivial E]

/-- The spectrum of a local ring is connected. -/
theorem connectedSpace_spec (A : CommRingCat.{u}) [IsLocalRing A] : ConnectedSpace (Spec A) := by
  have h : PreconnectedSpace (Spec A) := by
    refine preconnectedSpace_iff_clopen.2 fun s hs ↦ ?_
    by_cases hc : closedPoint A ∈ s
    · exact Or.inr (Set.eq_univ_of_forall fun z ↦
        (IsLocalRing.specializes_closedPoint z).mem_open hs.isOpen hc)
    · refine Or.inl (Set.eq_empty_of_forall_notMem fun z hz ↦ ?_)
      exact hc ((IsLocalRing.specializes_closedPoint z).mem_closed hs.isClosed hz)
  exact { toNonempty := ⟨closedPoint A⟩ }

/-- The constant sheaf with value `E`. -/
abbrev constSheaf (X : Scheme.{u}) (E : Type u) : Sheaf X.smallEtaleTopology (Type u) :=
  (constantSheaf X.smallEtaleTopology (Type u)).obj E

/-- A constant sheaf is constant on every étale scheme. -/
theorem nonempty_constantValue_constSheaf (X : Scheme.{u}) (E : Type u) :
    Nonempty (ConstantValue (constSheaf X E) E) := nonempty_constantValue (Iso.refl _)

/-- **XIV.1.6 b)**, `n = 1`: the constant sheaf `E`, with at least two elements, has étale depth `≥ 1` along the
complement of `U` if and only if `U` is dense. (SGA: the sheaves `ℤ/ℓ`.) -/
theorem hasEtaleDepth_one_constantSheaf_iff : HasEtaleDepth U (constSheaf X E) 1 ↔ Dense (U : Set X) := by
  obtain ⟨κ⟩ := nonempty_constantValue_constSheaf X E
  exact hasEtaleDepth_one_iff_dense κ

/-- The inverse image of a constant sheaf is constant. -/
theorem nonempty_constantValue_etalePullback {X' : Scheme.{u}} (p : X' ⟶ X) (E : Type u) :
    Nonempty (ConstantValue ((etalePullback p).obj (constSheaf X E)) E) :=
  nonempty_constantValue ((etalePullbackConstantSheafIso p).app E).symm

/-- **XIV.1.6 b)**, `n = 2`, for `U` retrocompact: the constant sheaf `E`, with at least two elements, has étale depth
`≥ 2` along the complement `Y` of `U` if and only if, for every geometric point of `Y`, the part over `U` of the strict
localization is connected and not empty. (SGA: the sheaves `ℤ/ℓ`.) -/
theorem hasEtaleDepth_two_constantSheaf_iff [QuasiCompact U.ι] :
    HasEtaleDepth U (constSheaf X E) 2 ↔ ∀ (Ω : Type u) [Field Ω] [IsSepClosed Ω] (ξ : Spec (.of Ω) ⟶ X),
      ξ.imagePoint ∉ U → _root_.IsConnected
        ((ξ.fromSpecStrictLocalization ⁻¹ᵁ U : (Spec ξ.strictLocalization).Opens) :
          Set (Spec ξ.strictLocalization)) := by
  rw [hasEtaleDepth_iff_strictLocalization]
  refine forall_congr' fun Ω ↦ forall_congr' fun _ ↦ forall_congr' fun _ ↦ forall_congr' fun ξ ↦
    forall_congr' fun _ ↦ ?_
  obtain ⟨κ⟩ := nonempty_constantValue_etalePullback ξ.fromSpecStrictLocalization E
  have hc : ConnectedSpace (Spec ξ.strictLocalization) := connectedSpace_spec ξ.strictLocalization
  exact hasSectionDepth_two_iff κ

/-- A constant sheaf has étale depth `≥ 1` at every point that is not a maximal point. -/
theorem hasEtaleDepthAt_one_constantSheaf {x x' : X} (h : x' ⤳ x) (hne : x' ≠ x) :
    HasEtaleDepthAt (constSheaf X E) x 1 := by
  refine (hasEtaleDepthAt_iff _ x 1).2 fun Ω _ _ ξ hξ ↦ ?_
  obtain ⟨κ⟩ := nonempty_constantValue_etalePullback ξ.fromSpecStrictLocalization E
  have hc : ConnectedSpace (Spec ξ.strictLocalization) := connectedSpace_spec ξ.strictLocalization
  refine (hasSectionDepth_one_iff κ).2 ?_
  have hcl : ξ.fromSpecStrictLocalization (closedPoint ξ.strictLocalization) = x :=
    ξ.fromSpecStrictLocalization_closedPoint.trans hξ
  obtain ⟨z, -, hz⟩ := Flat.generalizingMap ξ.fromSpecStrictLocalization
    (hcl.symm ▸ h : x' ⤳ ξ.fromSpecStrictLocalization (closedPoint ξ.strictLocalization))
  refine ⟨z, fun hzc ↦ hne ?_⟩
  rw [Set.mem_singleton_iff] at hzc
  rw [← hz, hzc, hcl]

/-- The fibre has depth `≥ 1` at a point that is not a maximal point of its fibre. -/
theorem hasFibreDepth_one {S : Scheme.{u}} (f : X ⟶ S) {y y' : X} (h : y' ⤳ y) (hne : y' ≠ y)
    (hf : f y' = f y) : HasFibreDepth f y 1 := by
  refine fun Ω _ _ ξ hξ ↦ ⟨fun _ ↦ ?_, fun h2 ↦ absurd h2 (by norm_num)⟩
  have hcl : ξ.fromSpecStrictLocalization (closedPoint ξ.strictLocalization) = y :=
    ξ.fromSpecStrictLocalization_closedPoint.trans hξ
  obtain ⟨z, hzs, hz⟩ := Flat.generalizingMap ξ.fromSpecStrictLocalization
    (hcl.symm ▸ h : y' ⤳ ξ.fromSpecStrictLocalization (closedPoint ξ.strictLocalization))
  refine ⟨z, ?_, fun hzc ↦ hne (by rw [← hz, hzc, hcl])⟩
  -- the image in the strict localization of `S` is over the image of `y`
  refine WeaklyEtale.eq_of_specializes (ξ ≫ f).fromSpecStrictLocalization
    (IsLocalRing.specializes_closedPoint _) ?_
  have h₁ : (ξ ≫ f).fromSpecStrictLocalization (closedPoint (ξ ≫ f).strictLocalization) = f y :=
    (ξ ≫ f).fromSpecStrictLocalization_closedPoint.trans ((Scheme.Hom.imagePoint_comp ξ f).trans
      (congrArg f hξ))
  have h₂ := congr($(Scheme.Hom.strictLocalizationMap_fromSpecStrictLocalization ξ f) z)
  rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, hz] at h₂
  rw [h₂, hf, h₁]

/-- **XIV.1.19**: let `f : X ⟶ S` be flat and locally `0`-acyclic, `U` a retrocompact open subset of `X`, with
complement `Y`. Suppose that each `y ∈ Y` is not a maximal point of its fibre and that one of two conditions holds:
(a) `f(y)` is not a maximal point of `S`; (b) the fibre has depth `≥ 2` at `y`. Then constant sheaves with at least two
values have étale `Y`-depth `≥ 2`. SGA supposes `X` and `S` locally noetherian and `f` flat with separable fibres, and
uses that `f` is then locally `0`-acyclic (SGA 4 XV 4.1). Its conditions, `Y_s` rare in `X_s`, (a) the closure of
`f(Y)` rare in `S`, (b) `X_s` geometrically unibranch at the points of `Y_s`, imply the conditions here. -/
theorem hasEtaleDepth_two_constantSheaf_of_flat {S : Scheme.{u}} (f : X ⟶ S) [Flat f]
    (hf : f.IsLocallyZeroAcyclic) [QuasiCompact U.ι]
    (h : ∀ y, y ∉ U → (∃ y', y' ⤳ y ∧ y' ≠ y ∧ f y' = f y) ∧
      ((∃ s, s ⤳ f y ∧ s ≠ f y) ∨ HasFibreDepth f y 2)) : HasEtaleDepth U (constSheaf X E) 2 := by
  have h₁ : HasEtaleDepth U ((etalePullback f).obj (constSheaf S E)) 2 := by
    refine hasEtaleDepth_two_etalePullback f _ hf U fun y hy ↦ ?_
    obtain ⟨⟨y', hy', hne, hfy⟩, hs⟩ := h y hy
    refine Or.inr (hs.imp ?_ id)
    rintro ⟨s, hs, hsne⟩
    exact ⟨hasEtaleDepthAt_one_constantSheaf E hs hsne, hasFibreDepth_one f hy' hne hfy⟩
  refine (hasEtaleDepth_iff_hasSectionDepth U _ 2).2 fun W ↦ ?_
  have hW : Etale W.hom := W.prop
  exact ((hasEtaleDepth_iff_hasSectionDepth U _ 2).1 h₁ W).of_iso
    ((etaleRestrict W.hom).mapIso ((etalePullbackConstantSheafIso f).app E))

end Main

end SGA.SGA2.ExposeXIV
