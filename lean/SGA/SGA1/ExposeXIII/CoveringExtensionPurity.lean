/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.CommAlg.PuncturedSpectrum
import SGA.Foundations.Etale.WeaklyEtaleFibres
import SGA.SGA1.ExposeXIII.CoveringExtensionSection

/-!
# SGA 1, Exposé XIII, 4.7.4: the extension of a Galois covering of `X_U` to `X`

Let `f : X ⟶ S` be a morphism with a section `g`, and `U` an open part of `S`, with complement `T`. This file proves the geometric part of XIII 4.7.4: under the conditions
a)–e) of SGA, a Galois covering of `X_U`, whose restriction to the section extends to `S` and whose restriction to the geometric fibres comes from `L`-groups, extends
to `X` (`exists_fEt_of_section`).

* `IsPureAt x`: the condition `prof hop_x(X) ≥ 3` of SGA 2 XIV 1.2, in the form which is used.
* The covering extends near the section by `hasSections_of_section`. At a point of the largest open part to which it extends, which is a generization of no other such
  point, it extends by the condition `IsPureAt`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite PreGaloisCategory IsLocalRing TopologicalSpace

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA1.ExposeXIII

section Definition

/-- **SGA 2 XIV 1.2, `prof hop_x(X) ≥ 3`**, in the form used in XIII 4.7.4: at each geometric point over `x`, the étale coverings of the strict localization without its closed
point extend to the strict localization. (The full condition says that the restriction of étale coverings is an equivalence.) -/
def IsPureAt {X : Scheme.{u}} (x : X) : Prop :=
  ∀ (Ω : Type u) [Field Ω] [IsSepClosed Ω] (ξ : Spec (.of Ω) ⟶ X), ξ.imagePoint = x →
    (ExposeV.FEt.pullback (puncturedSpectrum ξ.strictLocalization).ι).EssSurj

/-- The point of the geometric point with values in an algebraic closure of the residue field. -/
lemma imagePoint_fromSpecAlgClosure_eq {X : Scheme.{u}} (x : X) : (X.fromSpecAlgClosure x).imagePoint = x :=
  ((X.fromSpecAlgClosure x).apply_eq_imagePoint (closedPoint _)).symm.trans (Scheme.fromSpecAlgClosure_apply X x)

/-- A nonempty closed subset of a scheme has a point which is the specialization of no other point of the subset. -/
lemma exists_maximal_point_of_isClosed {T : Scheme.{u}} {C : Set T} (hC : IsClosed C) (hne : C.Nonempty) : ∃ w ∈ C, ∀ w' ∈ C, w' ⤳ w → w' = w := by
  obtain ⟨z, hz⟩ := hne
  have hs : QuasiSober C := hC.isClosedEmbedding_subtypeVal.quasiSober
  let Z : Set C := irreducibleComponent ⟨z, hz⟩
  have hZ : IsIrreducible Z := isIrreducible_irreducibleComponent
  obtain ⟨g, hg⟩ := QuasiSober.sober hZ isClosed_irreducibleComponent
  refine ⟨g.1, g.2, fun w' hw' h ↦ ?_⟩
  let g' : C := ⟨w', hw'⟩
  have h₁ : g' ⤳ g := (Topology.IsInducing.subtypeVal.specializes_iff).1 h
  have h₂ : Z ⊆ closure {g'} := by
    rw [← hg.def]
    exact closure_minimal (Set.singleton_subset_iff.2 h₁.mem_closure) isClosed_closure
  have h₃ : closure {g'} = Z := eq_irreducibleComponent isIrreducible_singleton.closure.isPreirreducible h₂
  have h₄ : g ⤳ g' := by
    rw [specializes_iff_mem_closure, hg.def, ← h₃]
    exact subset_closure rfl
  exact congrArg Subtype.val (h₁.antisymm h₄).eq

end Definition

section Opens

variable {X V : Scheme.{u}} {j : V ⟶ X} {T : X.Opens} {j' : V ⟶ T} (hj : j' ≫ T.ι = j)

include hj in
/-- The unique extension of locally constant functions, for a smaller target. -/
lemma bijective_constantRestrict_of_opens {C : Type u} (h : ∀ W : X.Etale, Function.Bijective (constantRestrict j C W)) (W : (T : Scheme.{u}).Etale) :
    Function.Bijective (constantRestrict j' C W) := by
  subst hj
  have hW : Etale W.hom := W.prop
  let W₀ : X.Etale := (Scheme.Etale.map T.ι).obj W
  let θ : pullback W.hom j' ⟶ pullback (W.hom ≫ T.ι) (j' ≫ T.ι) := pullback.lift (pullback.fst _ _) (pullback.snd _ _) (by rw [pullback.condition_assoc])
  let θ' : pullback (W.hom ≫ T.ι) (j' ≫ T.ι) ⟶ pullback W.hom j' := pullback.lift (pullback.fst _ _) (pullback.snd _ _) (by
    rw [← cancel_mono T.ι, Category.assoc, Category.assoc, pullback.condition])
  have h₁ : θ ≫ θ' = 𝟙 _ := by apply pullback.hom_ext <;> simp [θ, θ']
  have h₂ : θ' ≫ θ = 𝟙 _ := by apply pullback.hom_ext <;> simp [θ, θ']
  have hθ : IsIso θ := ⟨θ', h₁, h₂⟩
  have hfst : θ ≫ pullback.fst (W.hom ≫ T.ι) (j' ≫ T.ι) = pullback.fst W.hom j' := pullback.lift_fst _ _ _
  let Θ : LocallyConstant ↥(pullback (W.hom ≫ T.ι) (j' ≫ T.ι) : Scheme.{u}) C → LocallyConstant ↥(pullback W.hom j' : Scheme.{u}) C := fun d ↦
    d.comap ⟨θ, θ.continuous⟩
  have hΘ : Function.Bijective Θ := by
    have hinv (y) : θ' (θ y) = y := (Scheme.Hom.comp_apply θ θ' y).symm.trans congr($h₁ y)
    have hinv' (y) : θ (θ' y) = y := (Scheme.Hom.comp_apply θ' θ y).symm.trans congr($h₂ y)
    refine Function.bijective_iff_has_inverse.2 ⟨fun d ↦ d.comap ⟨θ', θ'.continuous⟩, fun d ↦ LocallyConstant.ext fun y ↦ ?_,
      fun d ↦ LocallyConstant.ext fun y ↦ ?_⟩
    · exact congrArg d (hinv' y)
    · exact congrArg d (hinv y)
  have heq : constantRestrict j' C W = Θ ∘ constantRestrict (j' ≫ T.ι) C W₀ := by
    funext d
    refine LocallyConstant.ext fun y ↦ ?_
    change d (pullback.fst W.hom j' y) = d (pullback.fst (W.hom ≫ T.ι) (j' ≫ T.ι) (θ y))
    exact congrArg d ((congr($hfst y)).symm.trans (Scheme.Hom.comp_apply _ _ y))
  rw [heq]
  exact hΘ.comp (h W₀)

include hj in
/-- A section over `W ×_X V` gives one over the part of `W` over an open part. -/
lemma exists_section_of_opens (Q : FEt V) {W : X.Etale} {w : W.left} {x : X} (hw : W.hom w = x) (hx : x ∈ T)
    (hs : Nonempty ((Scheme.Etale.pullback j).obj W ⟶ fEtObj Q)) :
    ∃ (W' : (T : Scheme.{u}).Etale) (w' : W'.left), W'.hom w' = ⟨x, hx⟩ ∧ Nonempty ((Scheme.Etale.pullback j').obj W' ⟶ fEtObj Q) := by
  subst hj
  obtain ⟨s⟩ := hs
  let W' := (Scheme.Etale.pullback T.ι).obj W
  obtain ⟨w', -, hw'⟩ := Scheme.Pullback.exists_preimage_pullback (f := W.hom) (g := T.ι) w (⟨x, hx⟩ : T) hw
  refine ⟨W', w', hw', ?_⟩
  let l : pullback (pullback.snd W.hom T.ι) j' ⟶ pullback W.hom (j' ≫ T.ι) := pullback.lift (pullback.fst _ _ ≫ pullback.fst W.hom T.ι) (pullback.snd _ _) (by
    rw [Category.assoc, pullback.condition, pullback.condition_assoc])
  have hl : l ≫ pullback.snd W.hom (j' ≫ T.ι) = pullback.snd _ _ := pullback.lift_snd _ _ _
  have hs' : s.left ≫ Q.hom = pullback.snd W.hom (j' ≫ T.ι) := MorphismProperty.Over.w s
  exact ⟨MorphismProperty.Over.homMk (l ≫ s.left) (by
    refine (Category.assoc _ _ _).trans ((congrArg (l ≫ ·) hs').trans ?_)
    exact hl)⟩

end Opens

section Main

variable {X S U XU : Scheme.{u}} {f : X ⟶ S} {i : U ⟶ S} {j : XU ⟶ X} {fU : XU ⟶ U} (hsq : IsPullback fU j i f) {g : S ⟶ X} (hg : g ≫ f = 𝟙 S)
  {gU : U ⟶ XU} (hgU : gU ≫ fU = 𝟙 U) (hgj : gU ≫ j = i ≫ g) {L : Set ℕ}

/-- The covering at a point where the covering of the punctured strict localization extends. -/
lemma hasSections_of_isPureAt {j : XU ⟶ X} [ConnectedSpace XU] {T : X.Opens} {j' : XU ⟶ T} (hj : j' ≫ T.ι = j) (Q : FEt XU) [IsGalois Q] (E : FEt (T : Scheme.{u}))
    (e : (ExposeV.FEt.pullback j').obj E ≅ Q) {Ω : Type u} [Field Ω] [IsSepClosed Ω] (ξ : Spec (.of Ω) ⟶ X) (hξ : ξ.imagePoint ∉ T)
    (hmax : ∀ y ∉ T, y ⤳ ξ.imagePoint → y = ξ.imagePoint) (hpure : IsPureAt ξ.imagePoint) :
    HasSections (pullback.snd Q.hom (pullback.snd ξ.fromSpecStrictLocalization j)) := by
  intro v
  let σX := ξ.fromSpecStrictLocalization
  let A := ξ.strictLocalization
  have hσ : σX (closedPoint A) = ξ.imagePoint := ξ.fromSpecStrictLocalization_closedPoint
  let P := puncturedSpectrum A
  -- the map from the punctured strict localization
  have hPT : Set.range (P.ι ≫ σX) ⊆ Set.range T.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨y, rfl⟩
    by_contra hy
    have h₁ : σX y.1 ⤳ ξ.imagePoint := hσ ▸ (IsLocalRing.specializes_closedPoint (R := A) y.1).map σX.continuous
    have h₂ : σX y.1 = σX (closedPoint A) := (hmax _ hy h₁).trans hσ.symm
    exact y.2 (WeaklyEtale.eq_of_specializes σX (IsLocalRing.specializes_closedPoint (R := A) y.1) h₂)
  let h : (P : Scheme.{u}) ⟶ T := IsOpenImmersion.lift T.ι (P.ι ≫ σX) hPT
  have hh : h ≫ T.ι = P.ι ≫ σX := IsOpenImmersion.lift_fac _ _ _
  have hess := hpure Ω ξ rfl
  let E' := (ExposeV.FEt.pullback P.ι).objPreimage ((ExposeV.FEt.pullback h).obj E)
  let ε : (ExposeV.FEt.pullback P.ι).obj E' ≅ (ExposeV.FEt.pullback h).obj E := (ExposeV.FEt.pullback P.ι).objObjPreimageIso _
  have hE'₁ : IsFinite E'.hom := E'.prop.1
  have hE'₂ : Etale E'.hom := E'.prop.2
  -- the scheme over `XU`
  let N := pullback σX j
  have hN : pullback.fst σX j ≫ σX = pullback.snd σX j ≫ j := pullback.condition
  have hNP : Set.range (pullback.fst σX j) ⊆ Set.range P.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨y, rfl⟩ hy
    have hy' : pullback.fst σX j y = closedPoint A := hy
    refine hξ ?_
    have h₁ : (pullback.snd σX j ≫ j') ≫ T.ι = pullback.fst σX j ≫ σX := by rw [Category.assoc, hj, hN]
    have h₂ : σX (pullback.fst σX j y) = ((pullback.snd σX j ≫ j') y).1 :=
      (Scheme.Hom.comp_apply _ _ y).symm.trans ((congr($h₁ y)).symm.trans (Scheme.Hom.comp_apply _ T.ι y))
    rw [← hσ, ← hy', h₂]
    exact ((pullback.snd σX j ≫ j') y).2
  let nP : N ⟶ P := IsOpenImmersion.lift P.ι (pullback.fst σX j) hNP
  have hnP : nP ≫ P.ι = pullback.fst σX j := IsOpenImmersion.lift_fac _ _ _
  have hnh : nP ≫ h = pullback.snd σX j ≫ j' := by
    rw [← cancel_mono T.ι, Category.assoc, hh, reassoc_of% hnP, hN, Category.assoc, hj]
  -- a section of the covering of the strict localization
  have hne : Nonempty E'.left := by
    let y : N := pullback.snd Q.hom (pullback.snd σX j) v
    have hQconn : ConnectedSpace Q.left := ExposeV.FEt.connectedSpace_of_isConnected Q
    obtain ⟨z, hz⟩ : ∃ z, Q.hom z = pullback.snd σX j y := (Set.range_eq_univ.1 (ExposeV.FEt.range_eq_univ Q)) _
    let z₁ : E.left := pullback.fst E.hom j' (e.inv.left z)
    have hz₁ : E.hom z₁ = h (nP y) := by
      have h₁ : e.inv.left ≫ pullback.snd E.hom j' = Q.hom := MorphismProperty.Over.w e.inv
      have h₂ : (e.inv.left ≫ pullback.fst E.hom j') ≫ E.hom = Q.hom ≫ j' := by rw [Category.assoc, pullback.condition, reassoc_of% h₁]
      have h₃ : E.hom z₁ = ((e.inv.left ≫ pullback.fst E.hom j') ≫ E.hom) z :=
        ((Scheme.Hom.comp_apply _ _ z).trans (congrArg E.hom (Scheme.Hom.comp_apply _ _ z))).symm
      have h₄ : j' (pullback.snd σX j y) = h (nP y) :=
        (Scheme.Hom.comp_apply _ _ y).symm.trans ((congr($hnh y)).symm.trans (Scheme.Hom.comp_apply _ _ y))
      exact h₃.trans ((congr($h₂ z)).trans ((Scheme.Hom.comp_apply Q.hom j' z).trans ((congrArg j' hz).trans h₄)))
    obtain ⟨z₂, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := E.hom) (g := h) z₁ (nP y) hz₁
    exact ⟨pullback.fst E'.hom P.ι (ε.inv.left z₂)⟩
  have hcl : closedPoint A ∈ Set.range E'.hom := by
    obtain ⟨z⟩ := hne
    exact (IsLocalRing.specializes_closedPoint (R := A) (E'.hom z)).mem_closed E'.hom.isClosedMap.isClosed_range ⟨z, rfl⟩
  obtain ⟨s, hs⟩ := exists_section_of_isStrictlyHenselian (A := A) E'.hom hcl
  -- the section over `N`
  let m : N ⟶ pullback E'.hom P.ι := pullback.lift (pullback.fst σX j ≫ s) nP (by rw [Category.assoc, hs, Category.comp_id, hnP])
  have hm : m ≫ pullback.snd E'.hom P.ι = nP := pullback.lift_snd _ _ _
  have hε : ε.hom.left ≫ pullback.snd E.hom h = pullback.snd E'.hom P.ι := MorphismProperty.Over.w ε.hom
  have hm' : (m ≫ ε.hom.left ≫ pullback.fst E.hom h) ≫ E.hom = pullback.snd σX j ≫ j' := by
    rw [Category.assoc, Category.assoc, pullback.condition, reassoc_of% hε, reassoc_of% hm, hnh]
  let m' : N ⟶ pullback E.hom j' := pullback.lift (m ≫ ε.hom.left ≫ pullback.fst E.hom h) (pullback.snd σX j) hm'
  have hm'₂ : m' ≫ pullback.snd E.hom j' = pullback.snd σX j := pullback.lift_snd _ _ _
  have he : e.hom.left ≫ Q.hom = pullback.snd E.hom j' := MorphismProperty.Over.w e.hom
  exact hasSections_of_galois_section Q (pullback.snd σX j) (m' ≫ e.hom.left) (by rw [Category.assoc, he, hm'₂]) v

include hsq hg hgU hgj in
/-- **XIII 4.7.4, the geometric part**: let `f : X ⟶ S` be flat and locally `0`-acyclic, with a section `g`, `S` connected, `U` a retrocompact open part of `S` with complement
`T`, and `X_U` connected. Suppose that:

* c) `prof ét_T(S) ≥ 2` (`ExtendsConstantSections`);
* d) `f` is locally `1`-aspherical for `L` at the points `g(t)`, for `t ∈ T`;
* e) for `t ∈ T`, the maximal points of the fibre `X_t` specialize to `g(t)`, and at the points of `X_t - {g(t)}` which are not maximal one has `prof hop_x(X) ≥ 3`
  (`IsPureAt`).

Let `Q` be a Galois covering of `X_U`, such that its inverse image by `g_U` receives a map from a nonempty étale covering of `S` (this is so if it extends to `S`), and such that
the kernel of `π₁(X_s) → π₁^L(X_s)` acts trivially on the fibres of its restriction to each geometric fibre `X_s`, for `s` over `U`. Then `Q` is the restriction of an étale
covering of `X`. (SGA does not suppose that `f` is flat. SGA supposes that the local rings of `X` are noetherian in e), which is not needed.) -/
theorem exists_fEt_of_section [ConnectedSpace S] [ConnectedSpace XU] [IsOpenImmersion i] [QuasiCompact i] [Flat f] (hf : f.IsLocallyZeroAcyclic)
    (hc : ExtendsConstantSections i) (hd : ∀ t ∉ Set.range i, IsLocallyOneAsphericalAt L f (g t))
    (he₁ : ∀ x : X, f x ∉ Set.range i → (∀ y, f y = f x → y ⤳ x → y = x) → x ⤳ g (f x))
    (he₂ : ∀ x : X, f x ∉ Set.range i → x ≠ g (f x) → ¬ (∀ y, f y = f x → y ⤳ x → y = x) → IsPureAt x)
    (Q : FEt XU) [IsGalois Q] (Z : FEt S) [Nonempty Z.left] (e : (ExposeV.FEt.pullback i).obj Z ⟶ (ExposeV.FEt.pullback gU).obj Q)
    (hQ : ∀ (K : Type u) [Field K] [IsSepClosed K] (s : Spec (.of K) ⟶ U) (Ω : Type u) [Field Ω] [IsSepClosed Ω] (a : Spec (.of Ω) ⟶ pullback fU s)
      (σ : FundamentalGroup a), σ ∈ proLKernel L (FundamentalGroup a) →
        ∀ z : (ExposeV.FEt.fiber Ω a).obj ((ExposeV.FEt.pullback (pullback.fst fU s)).obj Q), σ.hom.app _ z = z) :
    ∃ E : FEt X, Nonempty ((ExposeV.FEt.pullback j).obj E ≅ Q) := by
  have hjo : IsOpenImmersion j := MorphismProperty.of_isPullback (P := @IsOpenImmersion) hsq.flip.flip inferInstance
  have hjq : QuasiCompact j := MorphismProperty.of_isPullback (P := @QuasiCompact) hsq.flip.flip inferInstance
  have hD (W : X.Etale) : Function.Bijective (constantRestrict j (Aut Q) W) :=
    bijective_constantRestrict_of_isPullback hsq (Aut Q) hf (fun W ↦ hc (Aut Q) W) W
  have hrange (x : X) (hx : f x ∈ Set.range i) : x ∈ Set.range j := by
    obtain ⟨s, hs⟩ := hx
    obtain ⟨y, -, hy⟩ := Scheme.exists_preimage_of_isPullback hsq s x hs
    exact ⟨y, hy⟩
  have hD₂ (W : X.Etale) : Function.Injective (constantRestrict j (ULift.{u} Bool) W) := by
    have h₁ := fun W ↦ hc (Multiplicative (ULift.{u} (ZMod 2))) W
    have h₂ := (bijective_constantRestrict_of_isPullback hsq (Multiplicative (ULift.{u} (ZMod 2))) hf h₁ W).1
    intro d d' hdd
    let φ : ULift.{u} Bool → Multiplicative (ULift.{u} (ZMod 2)) := fun b ↦ Multiplicative.ofAdd ⟨bif b.down then 1 else 0⟩
    have hφ : Function.Injective φ := by
      rintro ⟨a⟩ ⟨b⟩ hab
      have h₃ : (bif a then (1 : ZMod 2) else 0) = bif b then 1 else 0 := congrArg ULift.down (Multiplicative.ofAdd.injective hab)
      revert h₃
      cases a <;> cases b <;> simp
    have h₄ : d.map φ = d'.map φ := h₂ (by
      refine LocallyConstant.ext fun z ↦ ?_
      exact congrArg φ (congrArg (fun r : LocallyConstant ((Scheme.Etale.pullback j).obj W).left (ULift.{u} Bool) ↦ r z) hdd))
    exact LocallyConstant.ext fun w ↦ hφ (congrArg (fun r : LocallyConstant W.left _ ↦ r w) h₄)
  have hne (W : X.Etale) (w : W.left) : Nonempty ((Scheme.Etale.pullback j).obj W).left := nonempty_of_injective_constantRestrict (hD₂ W) w
  -- the points where the covering extends
  let T₀ : Set X := {x | ∃ (W : X.Etale) (w : W.left), W.hom w = x ∧ Nonempty ((Scheme.Etale.pullback j).obj W ⟶ fEtObj Q)}
  have hT₀ : IsOpen T₀ := by
    rw [isOpen_iff_forall_mem_open]
    rintro x ⟨W, w, hw, hs⟩
    have hW : Etale W.hom := W.prop
    refine ⟨Set.range W.hom, ?_, W.hom.isOpenMap.isOpen_range, ⟨w, hw⟩⟩
    rintro _ ⟨w', rfl⟩
    exact ⟨W, w', rfl, hs⟩
  let T : X.Opens := ⟨T₀, hT₀⟩
  have hQconn : ConnectedSpace Q.left := ExposeV.FEt.connectedSpace_of_isConnected Q
  have hjT (x : X) (hx : x ∈ Set.range j) : x ∈ T := by
    obtain ⟨y, rfl⟩ := hx
    obtain ⟨z, hz⟩ : ∃ z, Q.hom z = y := (Set.range_eq_univ.1 (ExposeV.FEt.range_eq_univ Q)) y
    exact ⟨(Scheme.Etale.map j).obj (fEtObj Q), z, (Scheme.Hom.comp_apply Q.hom j z).trans (congrArg j hz), ⟨etalePullbackMap (fEtObj Q)⟩⟩
  have hgT (t : S) : g t ∈ T := by
    have hfg : f (g t) = t := (Scheme.Hom.comp_apply g f t).symm.trans congr($hg t)
    by_cases ht : t ∈ Set.range i
    · exact hjT _ (hrange _ (by rw [hfg]; exact ht))
    · let τ := S.fromSpecAlgClosure t
      have hτ : (τ ≫ g).imagePoint = g t := by rw [Scheme.Hom.imagePoint_comp, imagePoint_fromSpecAlgClosure_eq]
      have h₁ := hasSections_of_section hsq hg hgU hgj hf Q Z e hQ τ (hτ ▸ hd t ht)
      obtain ⟨W, w, hw, hs⟩ := exists_etale_section_of_hasSections Q hne (τ ≫ g) h₁
      exact ⟨W, w, hw.trans hτ, hs⟩
  -- the covering on the open part
  let j' : XU ⟶ T := IsOpenImmersion.lift T.ι j (by
    rw [Scheme.Opens.range_ι]
    exact fun x hx ↦ hjT x hx)
  have hj' : j' ≫ T.ι = j := IsOpenImmersion.lift_fac _ _ _
  have hj'o : IsOpenImmersion j' := by
    have h₁ : IsOpenImmersion (j' ≫ T.ι) := by rw [hj']; exact hjo
    exact IsOpenImmersion.of_comp j' T.ι
  obtain ⟨E, ⟨ε⟩⟩ := exists_fEt_of_forall_section (j := j') Q (bijective_constantRestrict_of_opens hj' hD) fun x ↦ by
    obtain ⟨W, w, hw, hs⟩ := x.2
    exact exists_section_of_opens hj' Q hw x.2 hs
  -- the open part is everything
  have hT : (T : Set X) = Set.univ := by
    by_contra hTu
    obtain ⟨x, hx, hmax⟩ := exists_maximal_point_of_isClosed T.2.isClosed_compl (Set.nonempty_compl.2 hTu)
    have hxi : f x ∉ Set.range i := fun h ↦ hx (hjT x (hrange x h))
    have hxg : x ≠ g (f x) := fun h ↦ hx (h ▸ hgT (f x))
    have hxm : ¬ (∀ y, f y = f x → y ⤳ x → y = x) := fun h ↦ hx ((he₁ x hxi h).mem_open T.2 (hgT (f x)))
    let ξ := X.fromSpecAlgClosure x
    have hξ : ξ.imagePoint = x := imagePoint_fromSpecAlgClosure_eq x
    have h₁ := hasSections_of_isPureAt hj' Q E ε ξ (hξ.symm ▸ hx) (fun y hy hyx ↦ (hmax y hy (hξ ▸ hyx)).trans hξ.symm) (hξ.symm ▸ he₂ x hxi hxg hxm)
    obtain ⟨W, w, hw, hs⟩ := exists_etale_section_of_hasSections Q hne ξ h₁
    exact hx ⟨W, w, hw.trans hξ, hs⟩
  refine exists_fEt_of_forall_section Q hD fun x ↦ ?_
  have hx : x ∈ (T : Set X) := hT ▸ Set.mem_univ x
  exact hx

end Main

end SGA.SGA1.ExposeXIII
