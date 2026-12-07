/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA4.ExposeXVIII.ConnectedNeighbourhood

/-!
# SGA 4, Exposé XVIII, 1.6.8: a neighbourhood of a section with connected fibres

Let `f : X → S` be any smooth morphism with a section `x`. There is an open subset of `X` that contains
`x(S)` and has geometrically connected fibres over `S`
(`exists_open_geometricallyConnected_of_smooth`). The file `ConnectedNeighbourhood` has this for `f`
quasi-compact and quasi-separated.

Proof: near each point of `S` there is such an open subset. All of them contain the section, so their
union has connected fibres too.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry

namespace SGA.SGA4.ExposeXVIII

/-- If `g ≫ j` is smooth and `j` is a monomorphism, then `g` is smooth. -/
theorem smooth_of_comp_mono {A B C : Scheme.{u}} (g : A ⟶ B) (j : B ⟶ C) [Mono j]
    (h : Smooth (g ≫ j)) : Smooth g := by
  have sq : IsPullback (𝟙 A) g (g ≫ j) j := by
    refine ⟨⟨by simp⟩, ⟨PullbackCone.IsLimit.mk _ (fun s => s.fst) (fun s => Category.comp_id _)
      (fun s => ?_) (fun s m hm _ => ?_)⟩⟩
    · rw [← cancel_mono j, Category.assoc, s.condition]
    · rw [← hm]
      exact (Category.comp_id _).symm
  exact MorphismProperty.of_isPullback (P := @Smooth) sq h

/-- Near a point `s` of `S`: an open neighbourhood `T` of `s`, and an open subset `W` of `X` that lies over
`T`, contains `x(T)`, and has geometrically connected fibres over `T`. -/
theorem exists_open_geometricallyConnected_near {X S : Scheme.{u}} (f : X ⟶ S) [Smooth f]
    (x : S ⟶ X) (hx : x ≫ f = 𝟙 S) (s : S) :
    ∃ (T : S.Opens) (W : X.Opens) (h : (W : Scheme.{u}) ⟶ T), s ∈ T ∧ T ≤ x ⁻¹ᵁ W ∧
      h ≫ T.ι = W.ι ≫ f ∧ GeometricallyConnected h := by
  -- affine open sets `T₀ ∋ s` and `V ∋ x(s)`, with `V` over `T₀`
  obtain ⟨T₀, hT₀, hsT₀, -⟩ := S.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ s) isOpen_univ
  obtain ⟨T₀, rfl⟩ : ∃ T : S.Opens, (T : Set S) = T₀ := by
    obtain ⟨T, -, hT⟩ := hT₀
    exact ⟨T, hT⟩
  have hTa : IsAffineOpen T₀ := by
    obtain ⟨T, hT, hT'⟩ := hT₀
    obtain rfl : T = T₀ := TopologicalSpace.Opens.ext hT'
    exact hT
  have hfx : f (x s) = s := by
    rw [← Scheme.Hom.comp_apply, hx]
    rfl
  obtain ⟨_, ⟨V₀, hV, rfl⟩, hxV, hVT⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
    (show x s ∈ (f ⁻¹ᵁ T₀ : Set X) from (by rw [← hfx] at hsT₀; exact hsT₀)) (f ⁻¹ᵁ T₀).isOpen
  let V : X.Opens := V₀
  have hVa : IsAffineOpen V := hV
  -- the affine morphism `V → T₀`
  have : IsAffine (T₀ : Scheme.{u}) := hTa
  have : IsAffine (V : Scheme.{u}) := hVa
  let h : (V : Scheme.{u}) ⟶ T₀ := IsOpenImmersion.lift T₀.ι (V.ι ≫ f) (by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨v, rfl⟩
    rw [Scheme.Hom.comp_apply]
    exact hVT v.2)
  have hh : h ≫ T₀.ι = V.ι ≫ f := IsOpenImmersion.lift_fac _ _ _
  have hha : IsAffineHom h := inferInstance
  -- an open neighbourhood of `s` on which the section is in `V`
  let T : S.Opens := T₀ ⊓ x ⁻¹ᵁ V
  have hsT : s ∈ T := ⟨hsT₀, hxV⟩
  let k : (T : Scheme.{u}) ⟶ T₀ := S.homOfLE inf_le_left
  have hk : k ≫ T₀.ι = T.ι := S.homOfLE_ι _
  let V' := pullback h k
  let g : V' ⟶ T := pullback.snd h k
  let i : V' ⟶ X := pullback.fst h k ≫ V.ι
  have hi : IsOpenImmersion i := inferInstance
  have hgi : g ≫ T.ι = i ≫ f := by
    rw [← hk, ← Category.assoc, ← pullback.condition, Category.assoc, hh, Category.assoc]
  have hg : Smooth g := smooth_of_comp_mono g T.ι (by
    rw [hgi]
    infer_instance)
  -- the section of `V'` over `T`
  let x₁ : (T : Scheme.{u}) ⟶ V := IsOpenImmersion.lift V.ι (T.ι ≫ x) (by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨t, rfl⟩
    rw [Scheme.Hom.comp_apply]
    exact t.2.2)
  have hx₁ : x₁ ≫ V.ι = T.ι ≫ x := IsOpenImmersion.lift_fac _ _ _
  let x' : (T : Scheme.{u}) ⟶ V' := pullback.lift x₁ (𝟙 _) (by
    rw [← cancel_mono T₀.ι, Category.assoc, hh, ← Category.assoc, hx₁, Category.assoc, hx,
      Category.comp_id, Category.id_comp, hk])
  have hx' : x' ≫ g = 𝟙 _ := pullback.lift_snd _ _ _
  have hx'i : x' ≫ i = T.ι ≫ x := by
    rw [← Category.assoc, pullback.lift_fst, hx₁]
  obtain ⟨U, hU, hUc⟩ := exists_open_geometricallyConnected g x' hx'
  -- the image of `U` in `X`
  let W : X.Opens := (U.ι ≫ i).opensRange
  let e : (U : Scheme.{u}) ≅ W := (U.ι ≫ i).isoOpensRange
  have he : e.hom ≫ W.ι = U.ι ≫ i := (U.ι ≫ i).isoOpensRange_hom_ι
  refine ⟨T, W, e.inv ≫ U.ι ≫ g, hsT, ?_, ?_, ?_⟩
  · intro t ht
    obtain ⟨t', rfl⟩ : ∃ t' : (T : Scheme.{u}), T.ι t' = t := ⟨⟨t, ht⟩, rfl⟩
    obtain ⟨u, hu⟩ : ∃ u : (U : Scheme.{u}), U.ι u = x' t' := ⟨⟨x' t', hU ⟨t', rfl⟩⟩, rfl⟩
    exact ⟨u, (Scheme.Hom.comp_apply U.ι i u).trans ((congrArg i hu).trans
      ((Scheme.Hom.comp_apply x' i t').symm.trans (congr($hx'i t').trans
        (Scheme.Hom.comp_apply T.ι x t'))))⟩
  · rw [Category.assoc, Category.assoc, hgi, ← Category.assoc U.ι, ← he, Category.assoc,
      Iso.inv_hom_id_assoc]
  · have : MorphismProperty.RespectsIso @GeometricallyConnected.{u} :=
      MorphismProperty.IsStableUnderBaseChange.respectsIso
    exact (MorphismProperty.cancel_left_of_respectsIso @GeometricallyConnected e.inv _).2 hUc

/-- XVIII.1.6.8: let `f : X → S` be a smooth morphism and `x` a section of `f`. There is an open `U ⊆ X`
which contains the image of `x`, and whose geometric fibres over `S` are connected. -/
theorem exists_open_geometricallyConnected_of_smooth {X S : Scheme.{u}} (f : X ⟶ S) [Smooth f]
    (x : S ⟶ X) (hx : x ≫ f = 𝟙 S) :
    ∃ U : X.Opens, Set.range x ⊆ (U : Set X) ∧ GeometricallyConnected (U.ι ≫ f) := by
  choose T W h hsT hTW hh hc using exists_open_geometricallyConnected_near f x hx
  let U : X.Opens := ⨆ s, W s
  have hWU (s : S) : W s ≤ U := le_iSup W s
  have hxU : Set.range x ⊆ (U : Set X) := by
    rintro _ ⟨s, rfl⟩
    exact hWU s (hTW s (hsT s))
  refine ⟨U, hxU, ⟨fun {K} _ y Z p q sq => ?_⟩⟩
  -- the point of `Z` on the section
  let xU : S ⟶ U := IsOpenImmersion.lift U.ι x (by rwa [Scheme.Opens.range_ι])
  have hxU' : xU ≫ U.ι = x := IsOpenImmersion.lift_fac _ _ _
  let z₁ : Spec (.of K) ⟶ Z := sq.lift (y ≫ xU) (𝟙 _) (by
    rw [Category.assoc, ← Category.assoc xU, hxU', hx, Category.comp_id, Category.id_comp])
  have hz₁ : z₁ ≫ p = y ≫ xU := sq.lift_fst _ _ _
  have hz₂ : z₁ ≫ q = 𝟙 _ := sq.lift_snd _ _ _
  let o : Spec (.of K) := default
  have hne : Nonempty Z := ⟨z₁ o⟩
  have hconn : _root_.IsPreconnected (Set.univ : Set Z) := by
    refine isPreconnected_of_forall (z₁ o) fun z _ => ?_
    -- the part of `Z` over some `W s` that contains the image of `z`
    obtain ⟨s, hs⟩ := TopologicalSpace.Opens.mem_iSup.1 (p z).2
    let w : (W s : Scheme.{u}) ⟶ U := X.homOfLE (hWU s)
    have hw : w ≫ U.ι = (W s).ι := X.homOfLE_ι _
    let Q := pullback p w
    let a : Q ⟶ W s := pullback.snd p w
    let b : Q ⟶ Spec (.of K) := pullback.fst p w ≫ q
    have sqQ : IsPullback a b ((W s).ι ≫ f) y := by
      have h₁ : IsPullback (pullback.snd p w) (pullback.fst p w) w p :=
        (IsPullback.of_hasPullback p w).flip
      have h₂ := h₁.paste_vert sq.flip.flip
      have h₃ : w ≫ U.ι ≫ f = (W s).ι ≫ f := by rw [← Category.assoc, hw]
      have h₄ : IsPullback (pullback.snd p w) (pullback.fst p w ≫ q) (w ≫ U.ι ≫ f) y := by
        exact (h₁.flip.paste_horiz sq.flip).flip
      rwa [h₃] at h₄
    -- the field point lies over `T s`
    obtain ⟨z', hz'⟩ : ∃ z' : Q, pullback.fst p w z' = z := by
      have hr : z ∈ Set.range (pullback.fst p w) := by
        rw [Scheme.Pullback.range_fst]
        let v : (W s : Scheme.{u}) := ⟨U.ι (p z), hs⟩
        refine ⟨v, U.ι.isOpenEmbedding.injective ?_⟩
        exact (Scheme.Hom.comp_apply w U.ι v).symm.trans congr($hw v)
      exact hr
    have hyT : y o ∈ T s := by
      have h₁ : y (b z') = ((W s).ι ≫ f) (a z') := by
        rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, sqQ.w]
      have h₂ : y o = y (b z') := congrArg y (Subsingleton.elim _ _)
      rw [h₂, h₁, ← hh, Scheme.Hom.comp_apply]
      exact (h s (a z')).2
    let y' : Spec (.of K) ⟶ T s := IsOpenImmersion.lift (T s).ι y (by
      rw [Scheme.Opens.range_ι]
      rintro _ ⟨t, rfl⟩
      obtain rfl : t = o := Subsingleton.elim _ _
      exact hyT)
    have hy' : y' ≫ (T s).ι = y := IsOpenImmersion.lift_fac _ _ _
    have sqQ' : IsPullback a b (h s) y' := by
      refine ⟨⟨?_⟩, ⟨PullbackCone.IsLimit.mk _ (fun c => sqQ.lift c.fst c.snd ?_) (fun c => ?_)
        (fun c => ?_) (fun c m hm₁ hm₂ => ?_)⟩⟩
      · rw [← cancel_mono (T s).ι, Category.assoc, Category.assoc, hh, hy', sqQ.w]
      · rw [← hh, ← hy', ← Category.assoc, ← Category.assoc, c.condition]
      · exact sqQ.lift_fst _ _ _
      · exact sqQ.lift_snd _ _ _
      · exact sqQ.hom_ext (hm₁.trans (sqQ.lift_fst _ _ _).symm)
          (hm₂.trans (sqQ.lift_snd _ _ _).symm)
    have hQ : ConnectedSpace Q := (hc s).geometrically_connectedSpace y' a b sqQ'
    refine ⟨Set.range (pullback.fst p w), Set.subset_univ _, ?_, ⟨z', hz'⟩,
      isPreconnected_range (pullback.fst p w).continuous⟩
    -- the section lies in `W s`
    rw [Scheme.Pullback.range_fst]
    have h₁ : x (y o) ∈ W s := hTW s hyT
    let v : (W s : Scheme.{u}) := ⟨x (y o), h₁⟩
    refine ⟨v, U.ι.isOpenEmbedding.injective ?_⟩
    have h₂ : U.ι (w v) = x (y o) := (Scheme.Hom.comp_apply w U.ι v).symm.trans congr($hw v)
    have h₃ : (z₁ ≫ p) ≫ U.ι = y ≫ x := by rw [hz₁, Category.assoc, hxU']
    have h₄ : U.ι (p (z₁ o)) = x (y o) := by
      rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply,
        ← Category.assoc, h₃]
    exact h₂.trans h₄.symm
  exact { isPreconnected_univ := hconn, toNonempty := hne }

end SGA.SGA4.ExposeXVIII
