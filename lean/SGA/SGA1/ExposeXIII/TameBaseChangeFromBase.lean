/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Etale.SectionsRestrict
import SGA.SGA1.ExposeXIII.CohomologicalProperness
import SGA.SGA1.ExposeXIII.KummerConnectedCoverings

/-!
# SGA 1, Exposé XIII, 2.4 1), case a), for sheaves of sets

Let `Y = Supp D` for a divisor `D` of `X` with normal crossings relative to `S`, `U = X - Y` and
`i : U ⟶ X`. If a sheaf of sets `F` on `U` is, locally for the étale topology on `X` and on `S`, the
inverse image of a sheaf on `S`, then `(F, i)` is cohomologically proper relative to `S` in
dimension `≤ 0` (`isCohomologicallyProperLEZero_of_isLocallyInverseImageFromBase`). `S` is
arbitrary. This is half of `TameBaseChangeStatement`; the other half, case b), depends on XIII.5.5
and is not proved here.

The proof is the one of XIII 2.4.1: for `F = g^* G` the map `f^* G ⟶ i_* F` is bijective on the
stalks (SGA quotes SGA 4 XVI 3.2; here this is `restrictsBijectively_fst_complement`, from the
connectedness of the geometric fibres of `U₁ ⟶ S₁`), over `S` and over every `S'`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry IsLocalRing Opposite
open AlgebraicGeometry.Scheme (etalePullback etalePushforward etaleBaseChangeMap
  RestrictsBijectively etalePullbackComp)

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA1.ExposeXIII

variable {X S : Scheme.{u}}

section QuasiCompact

/-- The inclusion of the complement of the zero loci of finitely many global functions is
quasi-compact and quasi-separated: it is the open subset where their product does not vanish. -/
lemma quasiCompact_ι_iInf_basicOpen {ι : Type*} [Finite ι] (f : ι → Γ(X, ⊤)) :
    QuasiCompact (⨅ i, X.basicOpen (f i) : X.Opens).ι := by
  have := Fintype.ofFinite ι
  have h : (⨅ i, X.basicOpen (f i) : X.Opens) = X.basicOpen (∏ i, f i) := by
    apply TopologicalSpace.Opens.ext
    ext z
    simp only [TopologicalSpace.Opens.coe_iInf, Set.mem_iInter, SetLike.mem_coe,
      Scheme.mem_basicOpen_top, map_prod, IsUnit.prod_univ_iff]
  rw [h]
  infer_instance

end QuasiCompact

section Local

variable {Ω : Type u} [Field Ω] [IsSepClosed Ω] (ξ : Spec (.of Ω) ⟶ X) (p : X ⟶ S)

omit [IsSepClosed Ω] in
/-- If `p` is smooth near `x`, then `Spec 𝒪^{sh}_{X,x̄} ⟶ Spec 𝒪^{sh}_{S,s̄}` is flat. -/
lemma flat_strictLocalizationMap_of_smooth_opens {W : X.Opens} [Smooth (W.ι ≫ p)]
    (hξ : ξ.imagePoint ∈ W) : Flat (p.strictLocalizationMap ξ) := by
  have hr : Set.range ξ ⊆ Set.range W.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨y, rfl⟩
    have : y = closedPoint Ω := Subsingleton.elim _ _
    subst this
    exact hξ
  obtain ⟨ξ', rfl⟩ : ∃ ξ' : Spec (.of Ω) ⟶ W, ξ' ≫ W.ι = ξ :=
    ⟨IsOpenImmersion.lift W.ι ξ hr, IsOpenImmersion.lift_fac _ _ _⟩
  have hcomp := Scheme.Hom.strictLocalizationMap_comp p W.ι ξ'
  have h : Flat (W.ι.strictLocalizationMap ξ' ≫ p.strictLocalizationMap (ξ' ≫ W.ι) ≫
      (Scheme.Hom.strictLocalizationIsoOfEq (Category.assoc ξ' W.ι p)).hom) :=
    hcomp ▸ inferInstance
  have h₁ := (MorphismProperty.cancel_left_of_respectsIso @Flat _ _).1 h
  exact (MorphismProperty.cancel_right_of_respectsIso @Flat _ _).1 h₁

/-- If `p` is smooth near `x`, then `Spec 𝒪^{sh}_{X,x̄} ⟶ Spec 𝒪^{sh}_{S,s̄}` has geometrically
connected fibres. -/
lemma geometricallyConnected_strictLocalizationMap_of_smooth_opens {W : X.Opens}
    [Smooth (W.ι ≫ p)] (hξ : ξ.imagePoint ∈ W) :
    GeometricallyConnected (p.strictLocalizationMap ξ) :=
  geometricallyConnected_of_forall_isSepClosed _ fun _ _ _ t ↦
    p.connectedSpace_milnorFibre_of_smooth_opens ξ hξ t

variable {p} {ι : Type} [Finite ι] {f : ι → Γ(X, ⊤)} (hf : IsStrictNormalCrossings p f)

include hf in
/-- XIII 2.4.1, on stalks: for a sheaf `G` on `S`, the sections of `p^* G` over `X₁` and over `U₁`
agree. -/
theorem restrictsBijectively_fst_complement (G : Sheaf S.smallEtaleTopology (Type u)) :
    RestrictsBijectively (pullback.fst ξ.fromSpecStrictLocalization (⨅ i, X.basicOpen (f i)).ι)
      ((etalePullback ξ.fromSpecStrictLocalization).obj ((etalePullback p).obj G)) := by
  let U : X.Opens := ⨅ i, X.basicOpen (f i)
  by_cases hξ : ξ.imagePoint ∈ ⋃ i, X.zeroLocus {f i}
  · obtain ⟨n, -, ⟨W, hW, hs⟩, -⟩ := hf ξ.imagePoint hξ
    have : Smooth (W.ι ≫ p) := SmoothOfRelativeDimension.smooth n _
    have hflat := flat_strictLocalizationMap_of_smooth_opens ξ p hW
    have hconn := geometricallyConnected_strictLocalizationMap_of_smooth_opens ξ p hW
    have hconn' := geometricallyConnected_complement ξ p hf hξ
    let ι₁ := (complementOpens ξ f).ι
    let G₁ := (etalePullback (ξ ≫ p).fromSpecStrictLocalization).obj G
    have hqc : QuasiCompact ι₁ := by
      have := quasiCompact_ι_iInf_basicOpen f
      exact MorphismProperty.of_isPullback (P := @QuasiCompact)
        (isPullback_morphismRestrict ξ.fromSpecStrictLocalization U) this
    have h₁ : RestrictsBijectively (p.strictLocalizationMap ξ) G₁ :=
      .of_geometricallyConnected _ _
    have h₂ : RestrictsBijectively (ι₁ ≫ p.strictLocalizationMap ξ) G₁ :=
      .of_geometricallyConnected _ _
    have h₃ : RestrictsBijectively ι₁
        ((etalePullback (p.strictLocalizationMap ξ)).obj G₁) := h₁.comp_iff_left.1 h₂
    have h₄ : RestrictsBijectively ι₁ ((etalePullback ξ.fromSpecStrictLocalization).obj
        ((etalePullback p).obj G)) := by
      rw [RestrictsBijectively.comp_sheaf_iff] at h₃ ⊢
      rwa [Scheme.Hom.strictLocalizationMap_fromSpecStrictLocalization] at h₃
    -- `U₁` is the fibre product
    have hsq := isPullback_morphismRestrict ξ.fromSpecStrictLocalization U
    let c := hsq.flip.isoPullback
    have hc : c.hom ≫ pullback.fst _ _ = ι₁ := hsq.flip.isoPullback_hom_fst
    have h₅ : RestrictsBijectively (c.hom ≫ pullback.fst ξ.fromSpecStrictLocalization U.ι) _ :=
      h₄.of_eq hc.symm
    exact (RestrictsBijectively.comp_iff_right (.of_isIso _ _)).1 h₅
  · -- `x` lies in `U`, hence `X₁` maps into `U`
    have hU : ξ.imagePoint ∈ U := by
      rw [← SetLike.mem_coe, TopologicalSpace.Opens.coe_iInf, Set.mem_iInter]
      intro i
      have hi : ξ.imagePoint ∉ X.zeroLocus {f i} := fun h ↦ hξ (Set.mem_iUnion.2 ⟨i, h⟩)
      rw [Scheme.zeroLocus_singleton] at hi
      exact not_not.1 hi
    have hr : Set.range ξ.fromSpecStrictLocalization ⊆ Set.range U.ι := by
      rw [Scheme.Opens.range_ι]
      rintro _ ⟨y, rfl⟩
      exact fromSpecStrictLocalization_mem_opens ξ hU y
    have : IsIso (pullback.fst ξ.fromSpecStrictLocalization U.ι) := by
      refine isIso_of_isOpenImmersion_of_opensRange_eq_top _ (TopologicalSpace.Opens.ext ?_)
      refine Set.eq_univ_of_forall fun y ↦ ?_
      obtain ⟨u, hu⟩ := hr ⟨y, rfl⟩
      obtain ⟨z, hz, -⟩ := Scheme.Pullback.exists_preimage_pullback
        (f := ξ.fromSpecStrictLocalization) (g := U.ι) y u hu.symm
      exact ⟨z, hz⟩
    exact .of_isIso _ _

include hf in
/-- `restrictsBijectively_fst_complement` for any open immersion onto the complement of `Supp D`. -/
theorem restrictsBijectively_fst_of_opensRange_eq {U₀ : Scheme.{u}} (j : U₀ ⟶ X)
    [IsOpenImmersion j] (hj : Set.range j = (⨅ i, X.basicOpen (f i) : X.Opens))
    (G : Sheaf S.smallEtaleTopology (Type u)) :
    RestrictsBijectively (pullback.fst ξ.fromSpecStrictLocalization j)
      ((etalePullback ξ.fromSpecStrictLocalization).obj ((etalePullback p).obj G)) := by
  let U : X.Opens := ⨅ i, X.basicOpen (f i)
  let c : U₀ ≅ (U : Scheme.{u}) := IsOpenImmersion.isoOfRangeEq j U.ι (by
    rw [hj, Scheme.Opens.range_ι])
  have hc : c.hom ≫ U.ι = j := IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _
  have hb := restrictsBijectively_fst_complement ξ hf G
  let m : pullback ξ.fromSpecStrictLocalization j ⟶ pullback ξ.fromSpecStrictLocalization U.ι :=
    pullback.map _ _ _ _ (𝟙 _) c.hom (𝟙 _) (by simp) (by rw [Category.comp_id, hc])
  have : IsIso m := pullback.map_isIso _ _ _ _ _ _ _ _ _
  have hm : m ≫ pullback.fst _ _ = pullback.fst ξ.fromSpecStrictLocalization j :=
    (pullback.lift_fst _ _ _).trans (Category.comp_id _)
  exact (hb.comp_iff_left.2 (.of_isIso m _)).of_eq hm

end Local

section Main

variable {p : X ⟶ S}

/-- XIII 2.4.1, when `D` has strictly normal crossings and `F` is the inverse image of a sheaf `G`
on `S`: `(F, i)` is cohomologically proper relative to `S` in dimension `≤ 0`. Here `U` is any
scheme with an open immersion `j` onto the complement of `Supp D`. -/
theorem isCohomologicallyProperLEZero_of_isStrictNormalCrossings {ι : Type} [Finite ι]
    {f : ι → Γ(X, ⊤)} (hf : IsStrictNormalCrossings p f) {U : Scheme.{u}} (j : U ⟶ X)
    [IsOpenImmersion j] (hj : Set.range j = (⨅ i, X.basicOpen (f i) : X.Opens))
    (G : Sheaf S.smallEtaleTopology (Type u)) :
    IsCohomologicallyProperLEZero p j ((etalePullback j).obj ((etalePullback p).obj G)) := by
  intro S' X' U' t s' g h i' hX hU
  have hqc : QuasiCompact j := by
    have := quasiCompact_ι_iInf_basicOpen f
    have hc := IsOpenImmersion.isoOfRangeEq_hom_fac j (⨅ i, X.basicOpen (f i) : X.Opens).ι (by
      rw [hj, Scheme.Opens.range_ι])
    rw [← hc]
    infer_instance
  have hi' : IsOpenImmersion i' := MorphismProperty.of_isPullback hU ‹IsOpenImmersion j›
  refine Scheme.isIso_etaleBaseChangeMap_of_forall_bijective_of_quasiSeparated _ hU
    fun Ω _ _ y ↦ ?_
  rw [Scheme.bijective_etaleSquareRestrict_iff]
  -- notation: `P ⟶ X₁`, `P' ⟶ X'₁` the fibre products with `U` and `U'`
  let H := (etalePullback p).obj G
  let x := y ≫ g
  let a : pullback x.fromSpecStrictLocalization j ⟶ Spec x.strictLocalization := pullback.fst _ _
  let a' : pullback y.fromSpecStrictLocalization i' ⟶ Spec y.strictLocalization :=
    pullback.fst _ _
  let q := Scheme.strictLocalizationPullbackMap hU.w y
  have hq : q ≫ a = a' ≫ g.strictLocalizationMap y :=
    Scheme.strictLocalizationPullbackMap_fst hU.w y
  have ha : RestrictsBijectively a ((etalePullback x.fromSpecStrictLocalization).obj H) :=
    restrictsBijectively_fst_of_opensRange_eq x hf j hj G
  -- the same over `S'`
  have hf' : IsStrictNormalCrossings s' fun i ↦ g.appTop (f i) := hf.of_isPullback hX
  have hr : Set.range i' = (⨅ i, X'.basicOpen (g.appTop (f i)) : X'.Opens) := by
    ext z
    have h₁ : z ∈ Set.range i' ↔ g z ∈ Set.range j := by
      constructor
      · rintro ⟨w, rfl⟩
        exact ⟨h w, by rw [← Scheme.Hom.comp_apply, hU.w, Scheme.Hom.comp_apply]⟩
      · rintro ⟨w, hw⟩
        obtain ⟨w', -, hw'⟩ := Scheme.exists_preimage_of_isPullback hU w z hw
        exact ⟨w', hw'⟩
    rw [h₁, hj, TopologicalSpace.Opens.coe_iInf, TopologicalSpace.Opens.coe_iInf, Set.mem_iInter,
      Set.mem_iInter]
    refine forall_congr' fun i ↦ ?_
    rw [← Scheme.preimage_basicOpen_top]
    rfl
  have ha' : RestrictsBijectively a' ((etalePullback y.fromSpecStrictLocalization).obj
      ((etalePullback s').obj ((etalePullback t).obj G))) :=
    restrictsBijectively_fst_of_opensRange_eq y hf' i' hr ((etalePullback t).obj G)
  have hslm : RestrictsBijectively (g.strictLocalizationMap y)
      ((etalePullback x.fromSpecStrictLocalization).obj H) :=
    Scheme.restrictsBijectively_strictLocalizationMap g y H
  have h₁ : RestrictsBijectively a' ((etalePullback (g.strictLocalizationMap y)).obj
      ((etalePullback x.fromSpecStrictLocalization).obj H)) := by
    have k₁ := ha'.of_iso ((etalePullback y.fromSpecStrictLocalization).mapIso
      ((etalePullbackComp s' t).app G))
    have k₂ : RestrictsBijectively a' ((etalePullback y.fromSpecStrictLocalization).obj
        ((etalePullback (g ≫ p)).obj G)) := by
      rw [hX.w]
      exact k₁
    have k₃ := k₂.of_iso ((etalePullback y.fromSpecStrictLocalization).mapIso
      ((etalePullbackComp g p).app G).symm)
    have k₄ : RestrictsBijectively a' ((etalePullback (y.fromSpecStrictLocalization ≫ g)).obj H) :=
      (RestrictsBijectively.comp_sheaf_iff _ _ _ _).1 k₃
    rw [RestrictsBijectively.comp_sheaf_iff,
      Scheme.Hom.strictLocalizationMap_fromSpecStrictLocalization]
    exact k₄
  have h₂ : RestrictsBijectively (q ≫ a) ((etalePullback x.fromSpecStrictLocalization).obj H) :=
    (hslm.comp_iff_left.2 h₁).of_eq hq.symm
  have h₃ := ha.comp_iff_left.1 h₂
  rw [RestrictsBijectively.comp_sheaf_iff] at h₃ ⊢
  rw [pullback.condition] at h₃
  exact h₃

/-- A morphism to an étale `S`-scheme `S₁` which has a divisor with strictly normal crossings
relative to `S` has it relative to `S₁`. -/
lemma IsStrictNormalCrossings.of_comp_etale {S₁ : Scheme.{u}} {p₁ : X ⟶ S₁} (t : S₁ ⟶ S) [Etale t]
    {ι : Type*} [Finite ι] {f : ι → Γ(X, ⊤)} (hf : IsStrictNormalCrossings (p₁ ≫ t) f) :
    IsStrictNormalCrossings p₁ f := by
  let γ : X ⟶ pullback (p₁ ≫ t) t := pullback.lift (𝟙 X) p₁ (by simp)
  have hγ₁ : γ ≫ pullback.fst _ _ = 𝟙 X := pullback.lift_fst _ _ _
  have hγ₂ : γ ≫ pullback.snd _ _ = p₁ := pullback.lift_snd _ _ _
  have : Etale (γ ≫ pullback.fst (p₁ ≫ t) t) := by
    rw [hγ₁]
    infer_instance
  have : Etale γ := Etale.of_comp γ (pullback.fst (p₁ ≫ t) t)
  have h := (hf.of_isPullback (IsPullback.of_hasPullback (p₁ ≫ t) t)).comp_etale γ
  rw [hγ₂] at h
  have hid : (fun i ↦ γ.appTop ((pullback.fst (p₁ ≫ t) t).appTop (f i))) = f := by
    funext i
    have := congr_arg (fun m ↦ m.appTop (f i)) hγ₁
    simpa only [Scheme.Hom.comp_appTop, Scheme.Hom.id_appTop, CommRingCat.comp_apply,
      CommRingCat.id_apply] using this
  rw [hid] at h
  exact h

/-- XIII 2.4 1), case a), for sheaves of sets, over every `S`: let `Y` be the support of a divisor
of `X` with normal crossings relative to `S`, `U = X - Y` and `F` a sheaf of sets on `U` which is,
locally for the étale topology on `X` and on `S`, the inverse image of a sheaf on `S`. Then `(F,
i)` is cohomologically proper relative to `S` in dimension `≤ 0`, for `i : U ⟶ X` the inclusion. -/
theorem isCohomologicallyProperLEZero_of_isLocallyInverseImageFromBase (Y : Set X) (U : X.Opens)
    (hY : IsNormalCrossingsSupport p Y) (hU : (U : Set X) = Yᶜ)
    (F : Sheaf (U : Scheme.{u}).smallEtaleTopology (Type u))
    (hF : IsLocallyInverseImageFromBase p U F) : IsCohomologicallyProperLEZero p U.ι F := by
  obtain ⟨α, W, e, he, hcov, hloc⟩ := hY
  obtain ⟨S₁, t, _, _, X₂, r, _, _, G, ⟨i⟩⟩ := hF
  -- the étale covering of `X` by the `W a ×_X X₂`
  let k : X₂ ⟶ X := r ≫ pullback.fst p t
  let V : α → Scheme.{u} := fun a ↦ pullback (e a) k
  let v : ∀ a, V a ⟶ X := fun a ↦ pullback.snd (e a) k ≫ k
  have hv : ∀ a, Etale (v a) := fun a ↦ by
    have := he a
    infer_instance
  have hvcov : ∀ x : X, ∃ a z, v a z = x := by
    intro x
    obtain ⟨a, w, hw⟩ := Set.mem_iUnion.1 (hcov ▸ Set.mem_univ x : x ∈ ⋃ a, Set.range (e a))
    obtain ⟨x₂, hx₂⟩ := k.surjective x
    obtain ⟨z, -, hz⟩ := Scheme.Pullback.exists_preimage_pullback (f := e a) (g := k) w x₂
      (hw.trans hx₂.symm)
    exact ⟨a, z, by rw [Scheme.Hom.comp_apply, hz, hx₂]⟩
  rw [isCohomologicallyProperLEZero_iff_of_etale_cover v hvcov]
  intro a
  have := he a
  obtain ⟨ι, _, f, hf, hYa⟩ := hloc a
  -- over `V a`, the divisor has strictly normal crossings relative to `S₁`
  let p₁ : V a ⟶ S₁ := pullback.snd (e a) k ≫ r ≫ pullback.snd p t
  have hp₁ : p₁ ≫ t = v a ≫ p := by
    simp only [p₁, v, k, Category.assoc, pullback.condition]
  let f' : ι → Γ(V a, ⊤) := fun i ↦ (pullback.fst (e a) k).appTop (f i)
  have hf' : IsStrictNormalCrossings p₁ f' := by
    refine IsStrictNormalCrossings.of_comp_etale t ?_
    have h := hf.comp_etale (pullback.fst (e a) k)
    rw [hp₁]
    have : pullback.fst (e a) k ≫ e a ≫ p = v a ≫ p := by
      rw [← Category.assoc, pullback.condition]
    rwa [this] at h
  -- the inverse image of `U` is the complement of the divisor
  let j : pullback U.ι (v a) ⟶ V a := pullback.snd _ _
  have hva : v a = pullback.fst (e a) k ≫ e a := pullback.condition.symm
  have hj : Set.range j = (⨅ i, (V a).basicOpen (f' i) : (V a).Opens) := by
    ext z
    have h₁ : z ∈ Set.range j ↔ v a z ∈ U := by
      rw [Scheme.Pullback.range_snd, Scheme.Opens.range_ι]
      rfl
    have h₂ : v a z ∈ U ↔ pullback.fst (e a) k z ∉ (e a) ⁻¹' Y := by
      rw [← SetLike.mem_coe, hU, hva, Scheme.Hom.comp_apply]
      rfl
    rw [h₁, h₂, hYa, Set.mem_iUnion, not_exists, TopologicalSpace.Opens.coe_iInf, Set.mem_iInter]
    refine forall_congr' fun i ↦ ?_
    rw [← mem_zeroLocus_appTop_iff, Scheme.zeroLocus_singleton]
    exact not_not
  have key := isCohomologicallyProperLEZero_of_isStrictNormalCrossings hf' j hj G
  have key' := key.of_comp_base t
  rw [hp₁] at key'
  -- and the inverse image of `F` is the one of `G`
  let m : pullback U.ι (v a) ⟶ pullback U.ι k :=
    pullback.map _ _ _ _ (𝟙 _) (pullback.snd (e a) k) (𝟙 _) (by simp) (by simp [v])
  have hm₁ : m ≫ pullback.fst U.ι k = pullback.fst U.ι (v a) :=
    (pullback.lift_fst _ _ _).trans (Category.comp_id _)
  have hm₂ : m ≫ pullback.snd U.ι k ≫ r ≫ pullback.snd p t = j ≫ p₁ := by
    rw [← Category.assoc]
    have : m ≫ pullback.snd U.ι k = j ≫ pullback.snd (e a) k := pullback.lift_snd _ _ _
    rw [this, Category.assoc]
  refine key'.of_iso ?_
  refine (etalePullbackComp j p₁).app G ≪≫ eqToIso (by rw [hm₂]) ≪≫
    ((etalePullbackComp m (pullback.snd U.ι k ≫ r ≫ pullback.snd p t)).app G).symm ≪≫
    (etalePullback m).mapIso i.symm ≪≫ (etalePullbackComp m (pullback.fst U.ι k)).app F ≪≫
    eqToIso (by rw [hm₁])

end Main

end SGA.SGA1.ExposeXIII
