/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXI.AbelianVarietyRigidity
import SGA.SGA1.ExposeXI.CartierDualSplitting
import SGA.SGA1.ExposeXI.MultiplicativeTorsors
import SGA.SGA1.ExposeXI.Representability

/-!
# SGA 1, Exposé XI.6.11: line bundles on the product with a finite scheme

Let `k` be an algebraically closed field, `A` a finite `k`-algebra and `D = Spec A`.

* `exists_open_section`: a `𝔾_m`-torsor on `T × D` is trivial over `V × D`, for some open neighbourhood `V` of each point of `T`.
* `nonempty_pt_of_finite`: every `𝔾_m`-torsor on `D` is trivial.
* `exists_eq_map_snd`: if `S` is quasi-compact and quasi-separated over `k` and `H⁰(S, 𝒪_S) = k`, then every invertible function
  on `S × N` comes from `N`, for every affine scheme `N` over `k`.
-/

universe u

open CategoryTheory Limits Opposite MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry TopologicalSpace

namespace SGA.SGA1.ExposeXI

variable {k : Type u} [Field k]

/-- An open subscheme, as a point. -/
noncomputable abbrev openPt (X : Over (Spec (.of k))) (U : X.left.Opens) : Over.mk (U.ι ≫ X.hom) ⟶ X := Over.homMk U.ι rfl

/-- A `𝔾_m`-torsor over an object `X`, as a torsor on the scheme `X`. -/
noncomputable def schemeTorsor {X : Over (Spec (.of k))} (Q : OverTorsor (fpqc (Spec (.of k))) (Gm (Spec (.of k))) X) :
    Torsor (fpqc X.left) (Gm X.left) :=
  Q.restrict (fpqc X.left) (Over.iteratedSliceBackward X)

/-- Hilbert's theorem 90: a `𝔾_m`-torsor has a section over a neighbourhood of each point. -/
lemma exists_open_pt {X : Over (Spec (.of k))} (Q : OverTorsor (fpqc (Spec (.of k))) (Gm (Spec (.of k))) X) (x : X.left) :
    ∃ U : X.left.Opens, x ∈ U ∧ Nonempty (Q.pt (openPt X U)) :=
  isLocallyTrivial_Gm (schemeTorsor Q) x

section Finite

variable [IsAlgClosed k] {A : Type u} [CommRing A] [Algebra k A] [Module.Finite k A]

/-- The map `t ↦ (t, d)`, for a rational point `d`. -/
noncomputable abbrev graphPt (T : Over (Spec (.of k))) {D : Over (Spec (.of k))} (d : 𝟙_ (Over (Spec (.of k))) ⟶ D) :
    T ⟶ T ⊗ D := lift (𝟙 T) (toUnit T ≫ d)

omit [IsAlgClosed k] in
lemma isPullback_graphPt (T : Over (Spec (.of k))) {D : Over (Spec (.of k))} (d : 𝟙_ (Over (Spec (.of k))) ⟶ D) :
    IsPullback (graphPt T d) (toUnit T) (snd T D) d := by
  refine IsPullback.of_isLimit' ⟨by simp⟩ (PullbackCone.IsLimit.mk _ (fun s ↦ s.fst ≫ fst T D)
    (fun s ↦ ?_) (fun s ↦ toUnit_unique _ _) (fun s m h₁ h₂ ↦ ?_))
  · rw [comp_lift, Category.comp_id, ← Category.assoc, toUnit_unique ((s.fst ≫ fst T D) ≫ toUnit T) s.snd]
    ext1
    · simp
    · rw [lift_snd, s.condition]
  · rw [← h₁, Category.assoc, lift_fst, Category.comp_id]

/-- A `𝔾_m`-torsor on the product of `T` and a finite scheme `D` is trivial over `V × D`, for some neighbourhood `V` of each
point of `T`. -/
theorem exists_open_section (T : Over (Spec (.of k)))
    (Q : OverTorsor (fpqc (Spec (.of k))) (Gm (Spec (.of k))) (T ⊗ specOver k A)) (t : T.left) :
    ∃ V : T.left.Opens, t ∈ V ∧ Nonempty (Q.pt (openPt T V ▷ specOver k A)) := by
  let D : Over (Spec (.of k)) := specOver k A
  let X := T ⊗ D
  have hArt : IsArtinianRing A := IsArtinianRing.of_finite k A
  have hdisc : DiscreteTopology D.left := inferInstanceAs (DiscreteTopology (PrimeSpectrum A))
  have hfin : IsFinite D.hom := by
    change IsFinite (Spec.map (CommRingCat.ofHom (algebraMap k A)))
    rw [IsFinite.SpecMap_iff]
    exact RingHom.finite_algebraMap.2 inferInstance
  have hlft : LocallyOfFiniteType D.hom := inferInstance
  -- the rational points of `D`
  let r (d : D.left) : 𝟙_ (Over (Spec (.of k))) ⟶ D :=
    Over.homMk (pointOfClosedPoint D.hom d (isClosed_discrete _)) (pointOfClosedPoint_comp _ _ _)
  have hr (d : D.left) (z : Spec (.of k)) : (r d).left z = d := pointOfClosedPoint_apply _ _ _ _
  let p : X.left ⟶ T.left := (fst T D).left
  let q : X.left ⟶ D.left := (snd T D).left
  have hp : IsFinite p := inferInstanceAs (IsFinite (pullback.fst T.hom D.hom))
  choose U hU hs using fun d : D.left ↦ exists_open_pt Q ((graphPt T (r d)).left t)
  let W (d : D.left) : X.left.Opens := U d ⊓ q ⁻¹ᵁ ⟨{d}, isOpen_discrete _⟩
  let W' : X.left.Opens := ⨆ d, W d
  have hfib (x : X.left) (hx : p x = t) : x ∈ W' := by
    obtain ⟨t', ht', -⟩ := Scheme.exists_preimage_of_isPullback ((isPullback_graphPt T (r (q x))).map (Over.forget _)) x
      (IsLocalRing.closedPoint k) (hr (q x) _).symm
    have e : (graphPt T (r (q x))).left t' = x := ht'
    have e' : p x = t' := by
      rw [← e]
      change (graphPt T (r (q x)) ≫ fst T D).left t' = t'
      rw [lift_fst]
      rfl
    obtain rfl : t' = t := e'.symm.trans hx
    refine Opens.mem_iSup.2 ⟨q x, ?_, rfl⟩
    have := hU (q x)
    rwa [e] at this
  let V : T.left.Opens := ⟨(p '' (W' : Set X.left)ᶜ)ᶜ, (p.isClosedMap _ W'.isOpen.isClosed_compl).isOpen_compl⟩
  have htV : t ∈ V := by
    rintro ⟨x, hx, hxt⟩
    exact hx (hfib x hxt)
  have hVW : ∀ x, p x ∈ V → x ∈ W' := fun x hx ↦ by
    by_contra h
    exact hx ⟨x, h, rfl⟩
  refine ⟨V, htV, ?_⟩
  -- glue the sections
  let F := (schemeTorsor Q).obj
  let V' : X.left.Opens := p ⁻¹ᵁ V
  let Y : Over X.left := Over.mk V'.ι
  let Z (d : D.left) : Over X.left := Over.mk (V' ⊓ W d).ι
  let j (d : D.left) : Z d ⟶ Y := Over.homMk (X.left.homOfLE inf_le_left) (X.left.homOfLE_ι _)
  have hj (d : D.left) : IsOpenImmersion (j d).left := inferInstanceAs (IsOpenImmersion (X.left.homOfLE (inf_le_left : V' ⊓ W d ≤ V')))
  let l (d : D.left) : Z d ⟶ Over.mk (U d).ι :=
    Over.homMk (X.left.homOfLE (inf_le_right.trans inf_le_left)) (X.left.homOfLE_ι _)
  let s (d : D.left) : F.obj (op (Over.mk (U d).ι)) := (hs d).some
  have hZ {d : D.left} {B : Over X.left} (a : B ⟶ Z d) (b : B.left) : q (B.hom b) = d := by
    have hw : a.left ≫ (V' ⊓ W d).ι = B.hom := Over.w a
    rw [← hw, Scheme.Hom.comp_apply]
    exact (a.left b).2.2.2
  obtain ⟨u, -⟩ := exists_glue_of_isOpenImmersion (schemeTorsor Q).isSheaf j (fun y ↦ by
    have hy : y.1 ∈ W' := hVW y.1 y.2
    obtain ⟨d, hd⟩ := Opens.mem_iSup.1 hy
    refine ⟨d, (⟨y.1, y.2, hd⟩ : (V' ⊓ W d : X.left.Opens)), Subtype.ext ?_⟩
    exact congrArg (fun f : ((V' ⊓ W d : X.left.Opens) : Scheme) ⟶ X.left ↦
      f (⟨y.1, y.2, hd⟩ : (V' ⊓ W d : X.left.Opens))) (X.left.homOfLE_ι (inf_le_left : V' ⊓ W d ≤ V'))) (fun d ↦ F.map (l d).op (s d)) (by
    intro d d' B a b hab
    by_cases hdd : d = d'
    · subst hdd
      have : a = b := by
        have : Mono (j d) := by
          have : Mono (j d).left := inferInstance
          exact (Over.forget X.left).mono_of_mono_map this
        exact (cancel_mono (j d)).1 hab
      rw [this]
    · refine @eq_of_forall_map_eq_of_isOpenImmersion _ _ (schemeTorsor Q).isSheaf B PEmpty.{u + 1} (fun e ↦ e.elim)
        (fun e ↦ e.elim) (fun e ↦ e.elim) (fun b' ↦ ?_) _ _ fun e ↦ e.elim
      exact (hdd ((hZ a b').symm.trans (hZ b b'))).elim)
  let u' : Q.pt (openPt X V') := u
  -- restrict to `V × D`
  let Y' : Over (Spec (.of k)) := Over.mk (V.ι ≫ T.hom) ⊗ D
  have hrange : Set.range (openPt T V ▷ D).left ⊆ Set.range V'.ι := by
    rintro _ ⟨y, rfl⟩
    rw [Scheme.Opens.range_ι]
    change p ((openPt T V ▷ D).left y) ∈ V
    have e : (openPt T V ▷ D) ≫ fst T D = fst _ _ ≫ openPt T V := whiskerRight_fst _ _
    have e' := congrArg CommaMorphism.left e
    have e'' : p ((openPt T V ▷ D).left y) = V.ι ((fst (Over.mk (V.ι ≫ T.hom)) D).left y) :=
      congrArg (fun f : Y'.left ⟶ T.left ↦ f y) e'
    rw [e'']
    exact ((fst (Over.mk (V.ι ≫ T.hom)) D).left y).2
  let c : Y' ⟶ Over.mk (V'.ι ≫ X.hom) := Over.homMk (IsOpenImmersion.lift V'.ι (openPt T V ▷ D).left hrange) (by
    change _ ≫ V'.ι ≫ X.hom = Y'.hom
    rw [← Category.assoc, IsOpenImmersion.lift_fac]
    exact Over.w (openPt T V ▷ D))
  have hc : c ≫ openPt X V' = openPt T V ▷ D := by
    refine Over.OverMorphism.ext ?_
    exact IsOpenImmersion.lift_fac V'.ι (openPt T V ▷ D).left hrange
  exact ⟨Q.res c hc u'⟩

/-- Every `𝔾_m`-torsor on a finite scheme over an algebraically closed field is trivial. -/
theorem nonempty_pt_of_finite (Q : OverTorsor (fpqc (Spec (.of k))) (Gm (Spec (.of k))) (specOver k A)) :
    Nonempty (Q.pt (𝟙 (specOver k A))) := by
  let D : Over (Spec (.of k)) := specOver k A
  let Q' : OverTorsor (fpqc (Spec (.of k))) (Gm (Spec (.of k))) (𝟙_ (Over (Spec (.of k))) ⊗ D) :=
    Torsor.overMap (snd (𝟙_ _) D) Q
  obtain ⟨V, hV, ⟨x⟩⟩ := exists_open_section (A := A) (𝟙_ (Over (Spec (.of k)))) Q' (IsLocalRing.closedPoint k)
  have hV' : V = ⊤ := by
    refine Opens.ext (Set.eq_univ_of_forall fun z ↦ ?_)
    rwa [Subsingleton.elim (α := Spec (.of k)) z (IsLocalRing.closedPoint k)]
  subst hV'
  have : IsIso (openPt (𝟙_ (Over (Spec (.of k)))) ⊤) := by
    have : IsIso ((Over.forget _).map (openPt (𝟙_ (Over (Spec (.of k)))) ⊤)) :=
      inferInstanceAs (IsIso (Scheme.topIso (𝟙_ (Over (Spec (.of k)))).left).hom)
    exact isIso_of_reflects_iso _ (Over.forget _)
  let x' : Q.pt ((openPt (𝟙_ (Over (Spec (.of k)))) ⊤ ▷ D) ≫ snd (𝟙_ _) D) := x
  let a : D ⟶ Over.mk ((⊤ : (𝟙_ (Over (Spec (.of k)))).left.Opens).ι ≫ (𝟙_ (Over (Spec (.of k)))).hom) ⊗ D :=
    lift (toUnit D ≫ inv (openPt (𝟙_ (Over (Spec (.of k)))) ⊤)) (𝟙 D)
  have ha : a ≫ (openPt (𝟙_ (Over (Spec (.of k)))) ⊤ ▷ D) ≫ snd (𝟙_ _) D = 𝟙 D := by
    rw [whiskerRight_snd]
    exact lift_snd _ _
  exact ⟨Q.res a ha x'⟩

end Finite

section Functions

lemma appLE_top_eq_appTop {X Y : Scheme.{u}} (f : X ⟶ Y) : f.appLE ⊤ ⊤ le_top = f.appTop := by
  refine Eq.trans (b := f.app ⊤ ≫ X.presheaf.map (𝟙 _)) rfl ?_
  rw [X.presheaf.map_id, Category.comp_id]

/-- If `S` is quasi-compact and quasi-separated over `k` and `H⁰(S, 𝒪_S) = k`, every invertible function on `S × N` comes from
`N`, for every affine scheme `N`. -/
theorem exists_eq_map_snd {S N : Over (Spec (.of k))} [QuasiCompact S.hom] [QuasiSeparated S.hom] [IsAffine N.left]
    (hS : IsIso S.hom.appTop) (f : (Gm (Spec (.of k))).obj (op (S ⊗ N))) :
    ∃ f₀, f = (Gm (Spec (.of k))).map (snd S N).op f₀ := by
  have H : IsPullback (fst S N).left (snd S N).left S.hom N.hom := IsPullback.of_hasPullback S.hom N.hom
  have hflat : Flat N.hom := inferInstance
  have hc : CompactSpace S.left := (quasiCompact_iff_compactSpace S.hom).1 inferInstance
  have hq : QuasiSeparatedSpace S.left := (quasiSeparated_iff_quasiSeparatedSpace S.hom).1 inferInstance
  have h := isIso_pushoutSection_of_isQuasiSeparated_of_flat_right H (US := ⊤) (UT := ⊤) (UX := ⊤) (UY := ⊤) le_top le_top
    (by simp) (isAffineOpen_top _) (isAffineOpen_top _) CompactSpace.isCompact_univ
    ((isQuasiSeparated_univ_iff (α := S.left)).2 hq)
  have h' := (isIso_pushoutSection_iff ..).1 h
  have hi : IsIso (S.hom.appLE ⊤ ⊤ le_top) := by
    rwa [appLE_top_eq_appTop]
  have hsnd : IsIso ((snd S N).left.appLE ⊤ ⊤ le_top) := h'.isIso_inr_of_isIso
  have hsnd' : IsIso (snd S N).left.appTop := by
    rwa [← appLE_top_eq_appTop]
  let e : Γ(N.left, ⊤) ≃+* Γ((S ⊗ N).left, ⊤) := (asIso (snd S N).left.appTop).commRingCatIsoToRingEquiv
  let f' : Γ((S ⊗ N).left, ⊤)ˣ := f
  refine ⟨(Units.mapEquiv e.toMulEquiv).symm f', ?_⟩
  exact ((Units.mapEquiv e.toMulEquiv).apply_symm_apply f').symm

end Functions

end SGA.SGA1.ExposeXI
