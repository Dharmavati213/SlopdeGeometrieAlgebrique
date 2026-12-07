/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.HomotopySequenceShortExact

/-!
# SGA 1, Exposé XIII, 2.10: the specialization maps of `π₁^L`

Let `A` be a strictly henselian local ring, `f : X ⟶ Spec A`, and `X_s` the fibre at a geometric point over the closed point. Suppose that `X` and `X_s` are
connected, and that the constant sheaves of `L`-groups on `X` are cohomologically proper in dimension `≤ 1`.

* `isProLShortExact_of_isStrictlyHenselian`: the sequence `1 → π₁^L(X_s) → π'₁(X) → π₁(Spec A) → 1` is exact.
* `bijective_proLMap_of_isStrictlyHenselian`: the map `π₁^L(X_s) → π₁^L(X)` is an isomorphism.
* `specializationMap`: XIII 2.10, the specialization map `π₁^L(X_{s₁}) → π₁^L(X_{s₂})`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite TopologicalSpace IsLocalRing PreGaloisCategory
open AlgebraicGeometry.Scheme (SectionMap etalePullback etalePushforward etaleYoneda RestrictsBijectively locConstGroup isSheaf_locConstGroup)

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA1.ExposeXIII

section Trivial

/-- The fundamental group of the spectrum of a strictly henselian local ring is trivial. -/
lemma fundamentalGroup_eq_one_of_isStrictlyHenselian {A : CommRingCat.{u}} [IsStrictlyHenselian A] {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (x : Spec (.of Ω) ⟶ Spec A) (σ : FundamentalGroup x) : σ = 1 := by
  have : ConnectedSpace ↥(Spec A) := inferInstanceAs (ConnectedSpace (PrimeSpectrum A))
  have h₁ := (isStrictlyHenselian_iff A).1 ‹_›
  have := h₁.1
  have := h₁.2
  exact ExposeV.aut_eq_one_of_forall_iso_sigma_terminal _ (ExposeX.FEt.exists_iso_sigma_terminal_of_henselianLocalRing A) σ

/-- If the group on the right of the exact sequence is trivial, the map of the maximal pro-`L` quotients is bijective. -/
theorem bijective_proLMap_of_isProLShortExact {L : Set ℕ} {G'' G' G : Type*} [Group G''] [Group G'] [Group G] [TopologicalSpace G''] [TopologicalSpace G']
    [IsTopologicalGroup G'] {h' : G'' →* G'} {h : G' →* G} (hh' : Continuous h') (hex : IsProLShortExact L h' h) (htriv : ∀ σ : G, σ = 1) :
    Function.Bijective (proLMap L h' hh') := by
  obtain ⟨⟨-, -, hsurj⟩, hinj⟩ := hex
  have hker : h.ker = ⊤ := eq_top_iff.2 fun g _ ↦ MonoidHom.mem_ker.2 (htriv _)
  have hle : primeKernel L h ≤ proLKernel L G' := by
    rintro _ ⟨x, hx, rfl⟩
    exact proLKernel_le_comap L h.ker.subtype continuous_subtype_val hx
  have hge : proLKernel L G' ≤ primeKernel L h := fun g hg ↦ by
    have hgk : g ∈ h.ker := hker ▸ Subgroup.mem_top g
    have hb : Function.Bijective h.ker.subtype := ⟨h.ker.subtype_injective, fun y ↦ ⟨⟨y, hker ▸ Subgroup.mem_top y⟩, rfl⟩⟩
    have h₁ : IsOpen (h.ker : Set G') := by
      rw [hker]
      exact isOpen_univ
    exact ⟨⟨g, hgk⟩, comap_proLKernel_le_of_isOpenMap L h.ker.subtype hb h₁.isOpenMap_subtype_val hg, rfl⟩
  refine ⟨(injective_iff_map_eq_one _).2 fun q hq ↦ ?_, fun q ↦ ?_⟩
  · induction q using QuotientGroup.induction_on with
    | H x => exact (QuotientGroup.eq_one_iff x).2 (hinj (hge ((QuotientGroup.eq_one_iff (h' x)).1 hq)))
  · induction q using QuotientGroup.induction_on with
    | H g =>
      obtain ⟨_, ⟨x, rfl⟩, k, hk, hg⟩ := Subgroup.mem_sup_of_normal_right.1 (hsurj (hker ▸ Subgroup.mem_top g))
      refine ⟨QuotientGroup.mk x, ?_⟩
      change (QuotientGroup.mk (h' x) : G' ⧸ proLKernel L G') = QuotientGroup.mk g
      refine (QuotientGroup.eq).2 ?_
      rw [← hg, inv_mul_cancel_left]
      exact hle hk

end Trivial

section Main

variable {A : CommRingCat.{u}} [IsStrictlyHenselian A] {X Xs : Scheme.{u}} {f : X ⟶ Spec A} {Ω₀ : Type u} [Field Ω₀] [IsSepClosed Ω₀]
  {α : A ⟶ .of Ω₀} [IsLocalHom α.hom] {m : Xs ⟶ X} {fs : Xs ⟶ Spec (.of Ω₀)} (hXs : IsPullback m fs f (Spec.map α)) [ConnectedSpace X] [ConnectedSpace Xs]
  {L : Set ℕ} (hF : ∀ (C : Type u) [Group C], IsLGroup L C → IsCohomologicallyProperLEOneGroup (𝟙 (Spec A)) f (isSheaf_locConstGroup X C))
  {Ω : Type u} [Field Ω] [IsSepClosed Ω] (a : Spec (.of Ω) ⟶ Xs)

include hXs hF

omit [ConnectedSpace Xs] [ConnectedSpace X] in
/-- Each torsor under an `L`-group on `X_s` comes from a torsor on `X`. -/
theorem exists_torsor_of_fibre_isStrictlyHenselian {C : Type u} [Group C] (hC : IsLGroup L C) (Q : Torsor Xs.smallEtaleTopology (locConstGroup Xs C)) :
    ∃ P : R1Torsor f (locConstGroup X C) (Scheme.Etale.top (Spec A)), IsInverseTorsor (lcMap C m)
      (fibreToOver hXs.w (U := Scheme.Etale.top (Spec A)) (Spec.map α) (Category.comp_id _))
      (fibreToOver_proj hXs.w (U := Scheme.Etale.top (Spec A)) (Spec.map α) (Category.comp_id _)) P Q := by
  have hΩ : IsStrictlyHenselian (CommRingCat.of Ω₀) := isStrictlyHenselian_of_isSepClosed Ω₀
  obtain ⟨N, k, hk, P, n, hn, hnk, hP⟩ := exists_torsor_nbhd_of_isStrictlyHenselian hXs (isSheaf_locConstGroup Xs C) (isInverseImage_lcMap C m)
    (isGroupMap_lcMap C m) (hF C hC).2 Q
  have hN : Etale N.hom := N.prop
  obtain ⟨σ, hσ, hσk⟩ := exists_lift_of_isLocalHom α (𝟙 (Spec A)) N.hom k (hk.trans (Category.comp_id _).symm)
  let b : Scheme.Etale.top (Spec A) ⟶ N := MorphismProperty.Over.homMk σ hσ
  obtain ⟨P₁, hP₁⟩ := exists_isRestriction (isSheaf_locConstGroup X C) b P
  refine ⟨P₁, hP₁.desc (isSheaf_locConstGroup X C) (isSheaf_locConstGroup Xs C) (isInverseImage_lcMap C m) (isGroupMap_lcMap C m) hP _ ?_⟩
  apply pullback.hom_ext
  · change (_ ≫ overMap f b) ≫ overBase f N = n ≫ overBase f N
    rw [Category.assoc, overMap_base, hnk, ← Category.assoc]
    have h₁ : fibreToOver hXs.w (U := Scheme.Etale.top (Spec A)) (Spec.map α) (Category.comp_id _) ≫ overBase f (Scheme.Etale.top (Spec A)) =
        fs ≫ Spec.map α := pullback.lift_fst _ _ _
    rw [h₁, Category.assoc]
    exact congrArg (fs ≫ ·) hσk
  · change (_ ≫ overMap f b) ≫ overProj f N = n ≫ overProj f N
    rw [Category.assoc, overMap_proj, hn]
    exact fibreToOver_proj _ _ _

omit [ConnectedSpace Xs] in
/-- A connected covering of `X`, a quotient of a Galois covering whose group is an `L`-group, which has a section over `X_s`, is trivial. -/
theorem exists_section_of_fibre_isStrictlyHenselian {E : FEt X} (hE : IsLGaloisQuotient L E) (σ : Xs ⟶ E.left) (hσ : σ ≫ E.hom = m) :
    ∃ τ : X ⟶ E.left, τ ≫ E.hom = 𝟙 X ∧ m ≫ τ = σ := by
  have hEe : Etale E.hom := E.prop.2
  have hΩ : IsStrictlyHenselian (CommRingCat.of Ω₀) := isStrictlyHenselian_of_isSepClosed Ω₀
  have hcp : IsCohomologicallyProperLEZero (𝟙 (Spec A)) f ((etaleYoneda X).obj (fEtObj E)) :=
    isCohomologicallyProperLEZero_of_isLGaloisQuotient hF (e := 𝟙 (Spec A)) (e' := 𝟙 X) (IsPullback.of_horiz_isIso ⟨by simp⟩) hE
  have hiso := hcp.isIso_etaleBaseChangeMap hXs
  have hb : RestrictsBijectively m ((etaleYoneda X).obj (fEtObj E)) :=
    RestrictsBijectively.of_isIso_etaleBaseChangeMap hXs.w _ (RestrictsBijectively.of_isLocalHom α _)
  have hm : m ≫ (Scheme.Etale.top X).hom = (Scheme.Etale.top Xs).hom ≫ m := (Category.comp_id m).trans (Category.id_comp m).symm
  -- the inverse image of the sheaf represented by `E`
  let B := (Scheme.Etale.pullback m).obj (fEtObj E)
  let Θ : SectionMap m ((etaleYoneda X).obj (fEtObj E)).obj ((etaleYoneda Xs).obj B).obj :=
    { app := fun {W V} k hk z ↦ Scheme.Etale.toPullback (W := fEtObj E) (k ≫ (show W ⟶ fEtObj E from z).left) (by
        rw [Category.assoc, MorphismProperty.Over.w (show W ⟶ fEtObj E from z), hk])
      map_app := fun {W V V'} k hk b k' hk' h z ↦ Scheme.Etale.toPullback_hom_ext (by
        refine (Category.assoc _ _ _).trans ((congrArg (b.left ≫ ·) (Scheme.Etale.toPullback_left_fst _ _)).trans ?_)
        rw [← Category.assoc, h]
        exact (Scheme.Etale.toPullback_left_fst _ _).symm)
      app_map := fun {W W' V} k hk b k' hk' h z ↦ Scheme.Etale.toPullback_hom_ext (by
        refine (Scheme.Etale.toPullback_left_fst _ _).trans (Eq.trans ?_ (Scheme.Etale.toPullback_left_fst _ _).symm)
        rw [← h, Category.assoc]
        rfl) }
  have HΘ : Θ.IsInverseImage := by
    refine ⟨fun V x' v ↦ ?_, fun W x y V k hk h v ↦ ?_⟩
    · have hx : (show V ⟶ B from x').left ≫ pullback.snd E.hom m = V.hom := MorphismProperty.Over.w (show V ⟶ B from x')
      refine ⟨V, 𝟙 V, fEtObj E, (show V ⟶ B from x').left ≫ pullback.fst E.hom m, ?_, 𝟙 (fEtObj E), ⟨v, rfl⟩, ?_⟩
      · change (_ ≫ pullback.fst E.hom m) ≫ E.hom = _
        rw [Category.assoc, pullback.condition, reassoc_of% hx]
      · refine Scheme.Etale.toPullback_hom_ext ?_
        refine Eq.trans ?_ (Scheme.Etale.toPullback_left_fst _ _).symm
        exact (congrArg (fun q : V ⟶ B ↦ q.left ≫ pullback.fst E.hom m) (Category.id_comp (show V ⟶ B from x'))).trans (Category.comp_id _).symm
    · -- two maps to a separated étale scheme that agree on `V` agree near the image
      have h₁ : k ≫ (show W ⟶ fEtObj E from x).left = k ≫ (show W ⟶ fEtObj E from y).left := by
        have h₂ := congrArg (fun q : V ⟶ B ↦ q.left ≫ pullback.fst E.hom m) h
        exact (Scheme.Etale.toPullback_left_fst _ _).symm.trans (h₂.trans (Scheme.Etale.toPullback_left_fst _ _))
      let P := fEtObj E
      let l : W ⟶ Scheme.Etale.fibreProd P P := Scheme.Etale.prodLift x y
      let Δ : P ⟶ Scheme.Etale.fibreProd P P := Scheme.Etale.prodLift (𝟙 P) (𝟙 P)
      have hl : k ≫ l.left = (k ≫ (show W ⟶ P from x).left) ≫ Δ.left := by
        refine pullback.hom_ext ?_ ?_
        · have e₁ : l.left ≫ pullback.fst P.hom P.hom = (show W ⟶ P from x).left := congrArg (fun r : W ⟶ P ↦ r.left) (Scheme.Etale.prodLift_fst x y)
          have e₂ : Δ.left ≫ pullback.fst P.hom P.hom = 𝟙 _ := congrArg (fun r : P ⟶ P ↦ r.left) (Scheme.Etale.prodLift_fst (𝟙 P) (𝟙 P))
          rw [Category.assoc, Category.assoc, e₁, e₂]
          exact (Category.comp_id _).symm
        · have e₁ : l.left ≫ pullback.snd P.hom P.hom = (show W ⟶ P from y).left := congrArg (fun r : W ⟶ P ↦ r.left) (Scheme.Etale.prodLift_snd x y)
          have e₂ : Δ.left ≫ pullback.snd P.hom P.hom = 𝟙 _ := congrArg (fun r : P ⟶ P ↦ r.left) (Scheme.Etale.prodLift_snd (𝟙 P) (𝟙 P))
          rw [Category.assoc, Category.assoc, e₁, e₂, ← h₁]
          exact (Category.comp_id _).symm
      obtain ⟨w, hw, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := l.left) (g := Δ.left) (k v) ((k ≫ (show W ⟶ P from x).left) v) (by
        rw [← Scheme.Hom.comp_apply, hl, Scheme.Hom.comp_apply])
      refine ⟨Scheme.Etale.fibreOver l Δ, Scheme.Etale.fibreOverFst l Δ, w, hw, ?_⟩
      have h₃ := Scheme.Etale.fibreOver_condition l Δ
      have h₄ := congrArg (· ≫ Scheme.Etale.fibreFst P P) h₃
      have h₅ := congrArg (· ≫ Scheme.Etale.fibreSnd P P) h₃
      simp only [Category.assoc, l, Δ, Scheme.Etale.prodLift_fst, Scheme.Etale.prodLift_snd, Category.comp_id] at h₄ h₅
      exact h₄.trans h₅.symm
  have hb' := (SectionMap.bijective_app_top_iff HΘ hm).2 hb
  let s' : Scheme.Etale.top Xs ⟶ B := MorphismProperty.Over.homMk (pullback.lift σ (𝟙 Xs) (hσ.trans (Category.id_comp m).symm)) (pullback.lift_snd _ _ _)
  obtain ⟨t, ht⟩ := hb'.2 s'
  refine ⟨(show Scheme.Etale.top X ⟶ fEtObj E from t).left, MorphismProperty.Over.w (show Scheme.Etale.top X ⟶ fEtObj E from t), ?_⟩
  have h₁ := congrArg (fun q : Scheme.Etale.top Xs ⟶ B ↦ q.left ≫ pullback.fst E.hom m) ht
  exact (Scheme.Etale.toPullback_left_fst _ _).symm.trans (h₁.trans (pullback.lift_fst _ _ _))

/-- **XIII 4.3 over a strictly henselian base**: the sequence `1 → π₁^L(X_s) → π'₁(X) → π₁(Spec A) → 1` is exact. Here `f` is not assumed to be acyclic. -/
theorem isProLShortExact_of_isStrictlyHenselian :
    IsProLShortExact L (FundamentalGroup.map m a) (FundamentalGroup.map f (a ≫ m)) := by
  let h' := FundamentalGroup.map m a
  let h := FundamentalGroup.map f (a ≫ m)
  have htriv (σ : FundamentalGroup ((a ≫ m) ≫ f)) : σ = 1 := fundamentalGroup_eq_one_of_isStrictlyHenselian _ σ
  have hcomp : h.comp h' = 1 := MonoidHom.ext fun x ↦ htriv _
  refine ⟨⟨hcomp, fun σ ↦ ⟨1, (htriv _).trans (htriv _).symm⟩, ?_⟩, ?_⟩
  · rw [ker_le_range_sup_primeKernel_iff L h' h (FundamentalGroup.continuous_map _ _) (FundamentalGroup.continuous_map _ _) hcomp]
    intro V hVo hK W hWn hWo hWL hsK
    let d : FundamentalGroup a →* V := h'.codRestrict V fun x ↦ hK (range_le_ker_of_comp_eq_one h' h hcomp ⟨x, rfl⟩)
    let R : Subgroup (V ⧸ W) := ((QuotientGroup.mk' W).comp d).range
    let W' : Subgroup V := R.comap (QuotientGroup.mk' W)
    let U : Subgroup (FundamentalGroup (a ≫ m)) := W'.map V.subtype
    have hWW' : W ≤ W' := fun w hw ↦ by
      have h₁ : QuotientGroup.mk' W w = 1 := (QuotientGroup.eq_one_iff w).2 hw
      change QuotientGroup.mk' W w ∈ R
      rw [h₁]
      exact R.one_mem
    have hRU (x : FundamentalGroup a) : h' x ∈ U := ⟨d x, ⟨x, rfl⟩, rfl⟩
    have hVtop : V = ⊤ := eq_top_iff.2 fun g _ ↦ hK (MonoidHom.mem_ker.2 (htriv _))
    -- `U` is everything
    have hU : U = ⊤ := by
      let N : Subgroup (FundamentalGroup (a ≫ m)) := W.map V.subtype
      have hNU : N ≤ U := Subgroup.map_mono hWW'
      have hNo : IsOpen (N : Set (FundamentalGroup (a ≫ m))) := by
        have h₁ : (N : Set (FundamentalGroup (a ≫ m))) = Subtype.val '' (W : Set V) := rfl
        rw [h₁]
        exact hVo.isOpenMap_subtype_val _ hWo
      have hNn : N.Normal := by
        refine ⟨fun n hn g ↦ ?_⟩
        obtain ⟨w, hw, rfl⟩ := hn
        have hg : g ∈ V := hVtop ▸ Subgroup.mem_top g
        exact ⟨⟨g, hg⟩ * w * ⟨g, hg⟩⁻¹, hWn.conj_mem w hw ⟨g, hg⟩, rfl⟩
      have hNL : IsLIndex L N := by
        have h₁ : N.index = W.index := by
          have h₂ : N.relIndex V = W.index := by
            rw [Subgroup.relIndex, Subgroup.subgroupOf, Subgroup.comap_map_eq_self_of_injective V.subtype_injective]
          rw [← h₂, hVtop, Subgroup.relIndex_top_right]
        unfold IsLIndex at hWL ⊢
        rw [h₁]
        exact hWL
      have hUo : IsOpen (U : Set (FundamentalGroup (a ≫ m))) := Subgroup.isOpen_mono hNU hNo
      obtain ⟨E, e, hE, he⟩ := exists_isConnected_stabilizer_eq (ExposeV.FEt.fiber Ω (a ≫ m)) ⟨U, hUo⟩
      have he' : MulAction.stabilizer (FundamentalGroup (a ≫ m)) e = U := he
      have hEc : ConnectedSpace E.left := ExposeV.FEt.connectedSpace_of_isConnected E
      have hEL : IsLGaloisQuotient L E := ⟨hEc, Ω, inferInstance, inferInstance, a ≫ m, e, N, hNn, hNo, hNL, hNU.trans he'.ge⟩
      -- the section over `X_s`
      let H' := ExposeV.FEt.pullback m
      let u' := fiberPullbackIso m a
      let e' : (ExposeV.FEt.fiber Ω a).obj (H'.obj E) := (fiberEquiv H' u' E).symm e
      have hfix (σ : FundamentalGroup a) : σ • e' = e' := by
        rw [smul_fiberEquiv_symm]
        congr 1
        exact he'.ge (hRU σ)
      obtain ⟨τ, ⟨q, hq⟩⟩ := exists_section_of_fixed (ExposeV.FEt.fiber Ω a) e' hfix
      let T₀ : FEt Xs := MorphismProperty.Over.mk ⊤ (𝟙 Xs) (ExposeV.finiteEtaleHom.id_mem _)
      let τ₀ : T₀ ⟶ H'.obj E := terminal.from T₀ ≫ τ
      obtain ⟨q₀, hq₀⟩ := exists_fiberPoint_mk_eq (ExposeV.finiteEtaleHom.id_mem Xs) a (Category.comp_id a)
      have hq₁ : (ExposeV.FEt.fiber Ω a).map τ₀ q₀ = e' := by
        rw [Functor.map_comp_apply]
        refine Eq.trans ?_ hq
        exact congrArg _ (Subsingleton.elim (α := (ExposeV.FEt.fiber Ω a).obj (⊤_ _)) _ _)
      have hτ : τ₀.left ≫ (H'.obj E).hom = 𝟙 _ := MorphismProperty.Over.w τ₀
      let σ : Xs ⟶ E.left := τ₀.left ≫ pullback.fst E.hom m
      have hσ : σ ≫ E.hom = m := by
        rw [Category.assoc, pullback.condition, ← Category.assoc]
        exact (congrArg (· ≫ m) hτ).trans (Category.id_comp _)
      have hσe : a ≫ σ = ExposeV.FEt.fiberPoint Ω e := by
        have h₁ : ExposeV.FEt.fiberPoint Ω e' = a ≫ τ₀.left := by rw [← hq₁, ExposeV.FEt.fiberPoint_map, hq₀]
        have h₂ := ExposeV.FEt.fiberPoint_pullbackFiberIso Ω m a E e'
        have h₃ : (ExposeV.FEt.pullbackFiberIso Ω m a).hom.app E e' = e := (fiberEquiv H' u' E).apply_symm_apply e
        rw [h₃, h₁] at h₂
        rw [h₂]
        exact (Category.assoc _ _ _).symm
      -- it comes from a section over `X`, so the point is fixed
      obtain ⟨t, ht, hmt⟩ := exists_section_of_fibre_isStrictlyHenselian hXs hF hEL σ hσ
      let T₁ : FEt X := MorphismProperty.Over.mk ⊤ (𝟙 X) (ExposeV.finiteEtaleHom.id_mem _)
      let t₁ : T₁ ⟶ E := MorphismProperty.Over.homMk t ht trivial
      obtain ⟨z, hz⟩ := exists_fiberPoint_mk_eq (ExposeV.finiteEtaleHom.id_mem X) (a ≫ m) (Category.comp_id (a ≫ m))
      have hze : (ExposeV.FEt.fiber Ω (a ≫ m)).map t₁ z = e := by
        refine ExposeV.FEt.fiber_ext_point Ω ?_
        rw [ExposeV.FEt.fiberPoint_map, hz, ← hσe, ← hmt]
        exact Category.assoc _ _ _
      have hT₁ : Subsingleton ((ExposeV.FEt.fiber Ω (a ≫ m)).obj T₁) := by
        refine ⟨fun y y' ↦ ExposeV.FEt.fiber_ext_point Ω ?_⟩
        have e₁ := ExposeV.FEt.fiberPoint_comp Ω y
        have e₂ := ExposeV.FEt.fiberPoint_comp Ω y'
        exact (Category.comp_id _).symm.trans (e₁.trans (e₂.symm.trans (Category.comp_id _)))
      rw [← he', eq_top_iff]
      intro g _
      rw [MulAction.mem_stabilizer_iff, ← hze, mulAction_naturality]
      congr 1
      exact Subsingleton.elim _ _
    intro q
    obtain ⟨κ, rfl⟩ := hsK q
    obtain ⟨w, hw, hwκ⟩ : κ.1 ∈ U := hU ▸ Subgroup.mem_top κ.1
    have h₁ : w = Subgroup.inclusion hK κ := Subtype.ext hwκ
    have h₂ : QuotientGroup.mk' W w ∈ R := hw
    rw [h₁] at h₂
    exact h₂
  · refine comap_primeKernel_le_proLKernel_of_exists_covering hXs.w (fun C _ hC Q ↦ ?_) a
    obtain ⟨P, hP⟩ := exists_torsor_of_fibre_isStrictlyHenselian hXs hF hC Q
    exact ⟨Scheme.Etale.top (Spec A), inferInstanceAs (IsFinite (𝟙 (Spec A))), Spec.map α, Category.comp_id _, P, hP⟩

/-- **XIII 2.10, the isomorphism `π₁^L(X_s) ≅ π₁^L(X)`** for a strictly henselian base. -/
theorem bijective_proLMap_of_isStrictlyHenselian :
    Function.Bijective (proLMap L (FundamentalGroup.map m a) (FundamentalGroup.continuous_map m a)) :=
  bijective_proLMap_of_isProLShortExact (FundamentalGroup.continuous_map m a) (isProLShortExact_of_isStrictlyHenselian hXs hF a)
    fun σ ↦ fundamentalGroup_eq_one_of_isStrictlyHenselian _ σ

end Main

section Map

variable {A : CommRingCat.{u}} [IsStrictlyHenselian A] {X Xs X₁ : Scheme.{u}} {f : X ⟶ Spec A} {Ω₀ : Type u} [Field Ω₀] [IsSepClosed Ω₀]
  {α : A ⟶ .of Ω₀} [IsLocalHom α.hom] {m : Xs ⟶ X} {fs : Xs ⟶ Spec (.of Ω₀)} (hXs : IsPullback m fs f (Spec.map α)) [ConnectedSpace X] [ConnectedSpace Xs]
  {L : Set ℕ} (hF : ∀ (C : Type u) [Group C], IsLGroup L C → IsCohomologicallyProperLEOneGroup (𝟙 (Spec A)) f (isSheaf_locConstGroup X C))
  {Ω : Type u} [Field Ω] [IsSepClosed Ω] (a : Spec (.of Ω) ⟶ Xs) {Ω₁ : Type u} [Field Ω₁] [IsSepClosed Ω₁] (m₁ : X₁ ⟶ X) (a₁ : Spec (.of Ω₁) ⟶ X₁)
  (φ : ExposeV.FEt.fiber Ω₁ (a₁ ≫ m₁) ≅ ExposeV.FEt.fiber Ω (a ≫ m))

variable (L) in
/-- The map `π₁^L(X₁, a₁) → π₁^L(X, a)`, for a map `X₁ ⟶ X` and a path `φ` from the image of `a₁` to the image of `a`. -/
noncomputable def pathMap : ProLQuotient L (FundamentalGroup a₁) →* ProLQuotient L (FundamentalGroup (a ≫ m)) :=
  (proLMap L φ.conjAut.toMonoidHom (ExposeIX.continuous_conjAut φ)).comp
    (proLMap L (FundamentalGroup.map m₁ a₁) (FundamentalGroup.continuous_map m₁ a₁))

/-- **XIII 2.10, the specialization map** `π = π₂⁻¹ π₁₂ π₁ : π₁^L(X_{s₁}, a₁) → π₁^L(X_{s₂}, a)`. Here `A` is the strict localization of the base at `s₂`, `X` is the
scheme over `A`, `X_s` is its geometric closed fibre, and `X₁` is any scheme with a map to `X` (in SGA, another geometric fibre). The class of paths `π₁₂` is given by
an isomorphism `φ` of fibre functors. Differences from SGA: SGA asks that the fibres are geometrically connected, here only
`X` and `X_s` are connected; SGA asks that the constant sheaves are cohomologically proper over the base, here over `A`; that a path exists is not proved here.
The second case of 2.10, for the tame `π₁`, is not treated. -/
noncomputable def specializationMap : ProLQuotient L (FundamentalGroup a₁) →* ProLQuotient L (FundamentalGroup a) :=
  (MulEquiv.ofBijective _ (bijective_proLMap_of_isStrictlyHenselian hXs hF a)).symm.toMonoidHom.comp (pathMap L a m₁ a₁ φ)

omit [IsSepClosed Ω₁] in
/-- The specialization map is the only map that gives `π₁₂ π₁` after the isomorphism `π₂`. -/
theorem proLMap_specializationMap (x : ProLQuotient L (FundamentalGroup a₁)) :
    proLMap L (FundamentalGroup.map m a) (FundamentalGroup.continuous_map m a) (specializationMap hXs hF a m₁ a₁ φ x) = pathMap L a m₁ a₁ φ x :=
  (MulEquiv.ofBijective _ (bijective_proLMap_of_isStrictlyHenselian hXs hF a)).apply_symm_apply _

omit [IsSepClosed Ω₁] [IsSepClosed Ω] [ConnectedSpace X] [ConnectedSpace Xs] in
/-- Another path changes `π₁₂ π₁` by an inner automorphism. -/
lemma exists_pathMap_eq_conj (ψ : ExposeV.FEt.fiber Ω₁ (a₁ ≫ m₁) ≅ ExposeV.FEt.fiber Ω (a ≫ m)) :
    ∃ c : ProLQuotient L (FundamentalGroup (a ≫ m)), ∀ x, pathMap L a m₁ a₁ ψ x = c * pathMap L a m₁ a₁ φ x * c⁻¹ := by
  let δ : FundamentalGroup (a ≫ m) := φ.symm ≪≫ ψ
  refine ⟨QuotientGroup.mk δ, fun x ↦ ?_⟩
  induction x using QuotientGroup.induction_on with
  | H σ =>
    have h₁ (τ : FundamentalGroup (a₁ ≫ m₁)) : ψ.conjAut τ = δ * φ.conjAut τ * δ⁻¹ := by
      refine Iso.ext ?_
      change ψ.inv ≫ τ.hom ≫ ψ.hom = (φ.symm ≪≫ ψ).inv ≫ (φ.inv ≫ τ.hom ≫ φ.hom) ≫ (φ.symm ≪≫ ψ).hom
      simp
    exact congrArg (QuotientGroup.mk (s := proLKernel L (FundamentalGroup (a ≫ m)))) (h₁ (FundamentalGroup.map m₁ a₁ σ))

omit [IsSepClosed Ω₁] in
/-- XIII 2.10: another path changes the specialization map by an inner automorphism of `π₁^L(X_{s₂})`. -/
theorem exists_specializationMap_eq_conj (ψ : ExposeV.FEt.fiber Ω₁ (a₁ ≫ m₁) ≅ ExposeV.FEt.fiber Ω (a ≫ m)) :
    ∃ c : ProLQuotient L (FundamentalGroup a), ∀ x, specializationMap hXs hF a m₁ a₁ ψ x = c * specializationMap hXs hF a m₁ a₁ φ x * c⁻¹ := by
  have hb := bijective_proLMap_of_isStrictlyHenselian hXs hF a
  obtain ⟨c, hc⟩ := exists_pathMap_eq_conj (L := L) a m₁ a₁ φ ψ
  obtain ⟨d, rfl⟩ := hb.2 c
  refine ⟨d, fun x ↦ hb.1 ?_⟩
  rw [proLMap_specializationMap, map_mul, map_mul, map_inv, proLMap_specializationMap, hc]

end Map

end SGA.SGA1.ExposeXIII
