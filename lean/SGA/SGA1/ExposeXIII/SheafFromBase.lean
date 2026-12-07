/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Etale.SectionsPointwiseSepClosed
import SGA.Foundations.Etale.WeaklyEtaleBaseChange
import SGA.SGA1.ExposeXIII.HomotopySequenceNoetherian

/-!
# SGA 4 XV 1.15: sheaves which are constant on the geometric fibres

Let `f : X ⟶ S` be flat, quasi-compact and quasi-separated, locally `0`-acyclic, with geometrically connected fibres. A sheaf of sets on `X` which is constant on the
geometric fibres is the inverse image of a sheaf on `S` (`isInverseImage_pushMap_of_constant`). This is used in SGA 1 XIII 4.7.4.

* `exists_surjective_sepClosed_stalks`: every quasi-compact scheme is the image of an affine scheme whose local rings are separably closed fields.
* `isInverseImage_pushMap_of_sepClosed_stalks`: the case of such a base.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite
open AlgebraicGeometry.Scheme (SectionMap ConstantValue etalePullback etalePushforward IsPointwiseSepClosed)

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA1.ExposeXIII

section Cover

/-- If every prime ideal of a reduced ring is maximal, then its local rings are fields. -/
lemma isField_localization_of_isPointwiseSepClosed {A : Type u} [CommRing A] [IsReduced A] (hA : IsPointwiseSepClosed A) (p : Ideal A) [p.IsPrime] :
    IsField (Localization.AtPrime p) := by
  let L := Localization.AtPrime p
  have hred : IsReduced L := isReduced_localizationPreserves p.primeCompl L ‹_›
  -- the only prime ideal
  have hprime (q : Ideal L) [hq : q.IsPrime] : q = IsLocalRing.maximalIdeal L := by
    let qR := IsLocalization.AtPrime.orderIsoOfPrime L p ⟨q, hq⟩
    have hqeq : qR.1 = p := by
      have : qR.1.IsPrime := qR.2.1
      exact (hA.isMaximal qR.1).eq_of_le (Ideal.IsPrime.ne_top inferInstance) qR.2.2
    exact (Localization.AtPrime.eq_maximalIdeal_iff_under_eq (I := p)).1 hqeq
  refine IsLocalRing.isField_iff_maximalIdeal_eq.2 (eq_bot_iff.2 fun x hx ↦ ?_)
  have h₁ : IsNilpotent x := by
    rw [nilpotent_iff_mem_prime]
    intro q hq
    rw [hprime q]
    exact hx
  exact (Submodule.mem_bot L).2 h₁.eq_zero

/-- The localization at a prime ideal, for such a ring, as a separably closed field. -/
lemma exists_sepClosed_localization {A : Type u} [CommRing A] [IsReduced A] (hA : IsPointwiseSepClosed A) (p : PrimeSpectrum A) :
    ∃ (K : Type u) (_ : Field K) (_ : IsSepClosed K) (j : Spec (.of K) ⟶ Spec (.of A)) (_ : WeaklyEtale j), p ∈ Set.range j := by
  let L := Localization.AtPrime p.asIdeal
  let _ : Field L := (isField_localization_of_isPointwiseSepClosed hA p.asIdeal).toField
  have hsep : IsSepClosed L := by
    have h₀ : IsSepClosed (IsLocalRing.ResidueField L) := hA.isSepClosed p.asIdeal
    let e : L →+* IsLocalRing.ResidueField L := IsLocalRing.residue L
    have he : Function.Bijective e := ⟨e.injective, IsLocalRing.residue_surjective⟩
    let e' := (RingEquiv.ofBijective e he).symm
    exact IsSepClosed.of_bijective_ringHom e'.toRingHom e'.bijective
  let j : Spec (.of L) ⟶ Spec (.of A) := Spec.map (CommRingCat.ofHom (algebraMap A L))
  have hjf : Flat j := by
    rw [Flat.SpecMap_iff]
    have : Module.Flat A L := IsLocalization.flat L p.asIdeal.primeCompl
    exact RingHom.flat_algebraMap_iff.2 this
  have hjm : IsPreimmersion j := IsPreimmersion.of_isLocalization p.asIdeal.primeCompl
  have hjw : WeaklyEtale j := by
    have h₁ : IsIso (pullback.diagonal j) := (pullback.isIso_diagonal_iff j).2 inferInstance
    exact ⟨inferInstance, inferInstance⟩
  refine ⟨L, inferInstance, hsep, j, hjw, ⟨IsLocalRing.closedPoint L, ?_⟩⟩
  exact PrimeSpectrum.ext (IsLocalization.AtPrime.under_maximalIdeal L p.asIdeal)

/-- Every quasi-compact scheme is the image of an affine scheme whose local rings are separably closed fields. -/
theorem exists_surjective_sepClosed_stalks (S : Scheme.{u}) [CompactSpace S] :
    ∃ (Λ : Scheme.{u}) (_ : IsAffine Λ) (u : Λ ⟶ S) (_ : Surjective u), ∀ l : Λ, ∃ (K : Type u) (_ : Field K) (_ : IsSepClosed K)
      (j : Spec (.of K) ⟶ Λ) (_ : WeaklyEtale j), l ∈ Set.range j := by
  let 𝒰 := S.affineCover.finiteSubcover
  let X₀ : Scheme.{u} := ∐ 𝒰.X
  let π : X₀ ⟶ S := Sigma.desc 𝒰.f
  have : IsAffine X₀ := inferInstance
  have hπ : Surjective π := inferInstance
  let R := Γ(X₀, ⊤)
  let K (p : PrimeSpectrum R) : Type u := AlgebraicClosure p.asIdeal.ResidueField
  let ψ : R →+* (∀ p, K p) := RingHom.pi fun p ↦ (algebraMap p.asIdeal.ResidueField (K p)).comp (algebraMap R p.asIdeal.ResidueField)
  let Λ : Scheme.{u} := Spec (.of (∀ p, K p))
  let v : Λ ⟶ Spec R := Spec.map (CommRingCat.ofHom ψ)
  have hv : Surjective v := ⟨fun p ↦ by
    refine ⟨PrimeSpectrum.comap (Pi.evalRingHom K p) ⊥, PrimeSpectrum.ext (Ideal.ext fun x ↦ ?_)⟩
    have h₁ : x ∈ (v (PrimeSpectrum.comap (Pi.evalRingHom K p) ⊥)).asIdeal ↔
        algebraMap p.asIdeal.ResidueField (K p) (algebraMap R p.asIdeal.ResidueField x) = 0 := Iff.rfl
    rw [h₁, map_eq_zero, Ideal.algebraMap_residueField_eq_zero]⟩
  exact ⟨Λ, inferInstance, v ≫ X₀.isoSpec.inv ≫ π, inferInstance, fun l ↦ exists_sepClosed_localization (IsPointwiseSepClosed.pi K) l⟩

end Cover

section Push

variable {X S : Scheme.{u}} (f : X ⟶ S) (F : Sheaf X.smallEtaleTopology (Type u))

/-- The map of sections from the direct image of `F` to `F`. -/
noncomputable def pushMap : SectionMap f ((etalePushforward f).obj F).obj F.obj :=
  SectionMap.ofFamily (fun _ x ↦ x) (fun _ _ _ _ ↦ rfl)

lemma pushMap_app {W : S.Etale} {V : X.Etale} (k : V.left ⟶ W.left) (hk : k ≫ W.hom = V.hom ≫ f)
    (x : F.obj.obj (op ((Scheme.Etale.pullback f).obj W))) : (pushMap f F).app k hk x = F.obj.map (Scheme.Etale.toPullback k hk).op x := rfl

/-- The sheaf `F` is constant on the geometric fibres of `f`. -/
def IsFibrewiseConstant : Prop :=
  ∀ (K : Type u) [Field K] [IsSepClosed K] (s : Spec (.of K) ⟶ S), ∃ E : Type u, Nonempty (ConstantValue ((etalePullback (pullback.fst f s)).obj F) E)

end Push

section Stalks

variable {X Λ : Scheme.{u}} {f : X ⟶ Λ} [QuasiCompact f] [QuasiSeparated f] {F : Sheaf X.smallEtaleTopology (Type u)}

/-- If `F` is constant on the geometric fibres, and the local rings of the base are separably closed fields: every section of `F` comes locally from the base. -/
lemma exists_local_pushMap (HΛ : ∀ l : Λ, ∃ (K : Type u) (_ : Field K) (_ : IsSepClosed K) (j : Spec (.of K) ⟶ Λ) (_ : WeaklyEtale j), l ∈ Set.range j)
    (hF : IsFibrewiseConstant f F) (V : X.Etale) (x' : F.obj.obj (op V)) (v : V.left) :
    ∃ (V' : X.Etale) (a : V' ⟶ V) (W : Λ.Etale) (k : V'.left ⟶ W.left) (hk : k ≫ W.hom = V'.hom ≫ f) (x : ((etalePushforward f).obj F).obj.obj (op W)),
      v ∈ Set.range a.left ∧ F.obj.map a.op x' = (pushMap f F).app k hk x := by
  obtain ⟨K, _, _, j, hj, pt, hpt⟩ := HΛ (f (V.hom v))
  let h : pullback f j ⟶ X := pullback.fst f j
  let fk : pullback f j ⟶ Spec (.of K) := pullback.snd f j
  have hsq : IsPullback h fk f j := IsPullback.of_hasPullback f j
  let Fk := (etalePullback h).obj F
  let Θ : SectionMap h F.obj Fk.obj := SectionMap.unitSheaf h F
  have hΘ : Θ.IsInverseImage := SectionMap.isInverseImage_unitSheaf h F
  have hiso : IsIso ((Scheme.etaleBaseChangeMap hsq.w).app F) := Scheme.isIso_etaleBaseChangeMap_of_weaklyEtale hsq F
  have hpush := SectionMap.IsInverseImage.pushSquare (A := F) (A' := Fk) hΘ hsq.w
  obtain ⟨E, ⟨κ⟩⟩ := hF K j
  -- the section on the fibre is constant near the point
  obtain ⟨xk, hxk, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := f) (g := j) (V.hom v) pt hpt.symm
  obtain ⟨vk, hvk, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := V.hom) (g := h) v xk hxk.symm
  let Vk := (Scheme.Etale.pullback h).obj V
  let xk' : Fk.obj.obj (op Vk) := Θ.app (W := V) (V := Vk) (pullback.fst V.hom h) pullback.condition x'
  obtain ⟨N, n, e, ⟨n₀, hn₀⟩, hne⟩ := κ.exists_local Vk xk' vk
  -- the constant section on the whole fibre comes from the base
  let T := Scheme.Etale.top (Spec (.of K))
  let Pt := (Scheme.Etale.pullback fk).obj T
  obtain ⟨T', a, W, k, hk, y, ⟨t', ht'⟩, hy⟩ := hpush.exists_local T (κ.γ Pt e) pt
  let XT := (Scheme.Etale.pullback fk).obj T'
  let XW := (Scheme.Etale.pullback f).obj W
  let d : XT.left ⟶ XW.left := SectionMap.directImageMap hsq.w k hk
  have hd : d ≫ XW.hom = XT.hom ≫ h := SectionMap.directImageMap_hom hsq.w k hk
  have hdy : Θ.app d hd y = κ.γ XT e := by
    have h₁ : Fk.obj.map ((Scheme.Etale.pullback fk).map a).op (κ.γ Pt e) = Θ.app d hd y := hy
    rw [← h₁, κ.map_γ]
  -- compare on a fibre product
  let V₂ := Scheme.Etale.fibreProd V XW
  let p₁ : V₂ ⟶ V := Scheme.Etale.fibreFst V XW
  let p₂ : V₂ ⟶ XW := Scheme.Etale.fibreSnd V XW
  let N' := Scheme.Etale.fibreProd N XT
  let q₁ : N' ⟶ N := Scheme.Etale.fibreFst N XT
  let q₂ : N' ⟶ XT := Scheme.Etale.fibreSnd N XT
  have hq₁ : q₁.left ≫ N.hom = N'.hom := MorphismProperty.Over.w q₁
  have hq₂ : q₂.left ≫ XT.hom = N'.hom := MorphismProperty.Over.w q₂
  have hn : n.left ≫ pullback.snd V.hom h = N.hom := MorphismProperty.Over.w n
  have hc₁ : (q₁.left ≫ n.left ≫ pullback.fst V.hom h) ≫ V.hom = N'.hom ≫ h := by
    rw [Category.assoc, Category.assoc, pullback.condition, reassoc_of% hn, reassoc_of% hq₁]
  have hc₂ : (q₂.left ≫ d) ≫ XW.hom = N'.hom ≫ h := by rw [Category.assoc, hd, reassoc_of% hq₂]
  let m : N'.left ⟶ V₂.left := pullback.lift (q₁.left ≫ n.left ≫ pullback.fst V.hom h) (q₂.left ≫ d) (hc₁.trans hc₂.symm)
  have hm₁ : m ≫ p₁.left = q₁.left ≫ n.left ≫ pullback.fst V.hom h := pullback.lift_fst _ _ _
  have hm₂ : m ≫ p₂.left = q₂.left ≫ d := pullback.lift_snd _ _ _
  have hp₁ : p₁.left ≫ V.hom = V₂.hom := MorphismProperty.Over.w p₁
  have hm : m ≫ V₂.hom = N'.hom ≫ h := by
    rw [← hp₁, ← Category.assoc, hm₁]
    exact hc₁
  have heq₁ : Θ.app m hm (F.obj.map p₁.op x') = κ.γ N' e := by
    have hqn : (q₁ ≫ n).left ≫ pullback.fst V.hom h = q₁.left ≫ n.left ≫ pullback.fst V.hom h := Category.assoc _ _ _
    rw [Θ.app_map m hm p₁ (q₁.left ≫ n.left ≫ pullback.fst V.hom h) hc₁ hm₁ x',
      ← Θ.map_app (pullback.fst V.hom h) pullback.condition (q₁ ≫ n) _ hc₁ hqn x']
    rw [op_comp, Functor.map_comp_apply]
    exact (congrArg (Fk.obj.map q₁.op) hne).trans (κ.map_γ q₁ e)
  have heq₂ : Θ.app m hm (F.obj.map p₂.op y) = κ.γ N' e := by
    rw [Θ.app_map m hm p₂ (q₂.left ≫ d) hc₂ hm₂ y, ← Θ.map_app d hd q₂ _ hc₂ rfl y, hdy, κ.map_γ]
  obtain ⟨n₁, hn₁, -⟩ : ∃ n₁ : N'.left, q₁.left n₁ = n₀ ∧ True := by
    have h₁ : T'.hom t' = fk (N.hom n₀) := Subsingleton.elim (α := ↥(Spec (.of K))) _ _
    obtain ⟨x₁, -, hx₁⟩ := Scheme.Pullback.exists_preimage_pullback (f := T'.hom) (g := fk) t' (N.hom n₀) h₁
    obtain ⟨n₁, hn₁, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := N.hom) (g := XT.hom) n₀ x₁ hx₁.symm
    exact ⟨n₁, hn₁, trivial⟩
  obtain ⟨V₃, b, v₃, hv₃, hb⟩ := hΘ.eq_local V₂ (F.obj.map p₁.op x') (F.obj.map p₂.op y) N' m hm (heq₁.trans heq₂.symm) n₁
  have hk' : ((b ≫ p₂).left ≫ pullback.fst W.hom f) ≫ W.hom = V₃.hom ≫ f := by
    have h₁ : (b ≫ p₂).left ≫ pullback.snd W.hom f = V₃.hom := MorphismProperty.Over.w (b ≫ p₂)
    rw [Category.assoc, pullback.condition, reassoc_of% h₁]
  refine ⟨V₃, b ≫ p₁, W, (b ≫ p₂).left ≫ pullback.fst W.hom f, hk', y, ⟨v₃, ?_⟩, ?_⟩
  · have h₁ : (b ≫ p₁).left v₃ = p₁.left (b.left v₃) := Scheme.Hom.comp_apply _ _ _
    have h₂ : p₁.left (m n₁) = pullback.fst V.hom h (n.left (q₁.left n₁)) := by
      rw [← Scheme.Hom.comp_apply, hm₁, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply]
      rfl
    rw [h₁, hv₃, h₂, hn₁, hn₀, hvk]
  · have h₁ : Scheme.Etale.toPullback ((b ≫ p₂).left ≫ pullback.fst W.hom f) hk' = b ≫ p₂ :=
      Scheme.Etale.toPullback_hom_ext (Scheme.Etale.toPullback_left_fst _ _)
    rw [pushMap_app, h₁, op_comp, op_comp, Functor.map_comp_apply, Functor.map_comp_apply, hb]

/-- Two sections of a constant sheaf over a connected scheme which agree near a point are equal. -/
lemma constantValue_eq_of_agree {T : Scheme.{u}} {A : Sheaf T.smallEtaleTopology (Type u)} {E : Type u} (κ : ConstantValue A E) {W : T.Etale}
    [PreconnectedSpace W.left] {x y : A.obj.obj (op W)} (w : W.left) (hw : w ∈ Scheme.etaleAgreementLocus A x y) : x = y := by
  have h₁ : IsClopen (Scheme.etaleAgreementLocus A x y) := ⟨isClosed_etaleAgreementLocus_of_constantValue κ x y, Scheme.isOpen_etaleAgreementLocus x y⟩
  have h₂ := h₁.eq_univ ⟨w, hw⟩
  exact Scheme.eq_of_etaleAgreementLocus_eq_univ fun z ↦ h₂ ▸ Set.mem_univ z

/-- A geometric point of an étale scheme over a separably closed field comes from a rational point. -/
lemma exists_rational_point {K : Type u} [Field K] [IsSepClosed K] (E : (Spec (.of K)).Etale) {Z : Scheme.{u}} [PreconnectedSpace Z] [Nonempty Z]
    (c : Z ⟶ Spec (.of K)) (ω : Z ⟶ E.left) (hω : ω ≫ E.hom = c) (hs : Subsingleton Z) : ∃ σ : Spec (.of K) ⟶ E.left, σ ≫ E.hom = 𝟙 _ ∧ c ≫ σ = ω := by
  have hE : Etale E.hom := E.prop
  obtain ⟨z⟩ : Nonempty Z := inferInstance
  obtain ⟨σ, hσ, hσp⟩ := Scheme.exists_fac_of_etale_of_isSepClosed E.hom (𝟙 (Spec (.of K))) (ω z) (Subsingleton.elim (α := ↥(Spec (.of K))) _ _)
  have hσe : Etale σ := by
    have h₁ : Etale (σ ≫ E.hom) := by rw [hσ]; infer_instance
    exact Etale.of_comp σ E.hom
  have hσm : Mono σ := by
    have h₁ : Mono (σ ≫ E.hom) := by rw [hσ]; infer_instance
    exact mono_of_mono σ E.hom
  have hσo : IsOpenImmersion σ := SGA.SGA1.ExposeI.isOpenImmersion_of_etale_of_universallyInjective σ
  have hr : Set.range ω ⊆ Set.range σ := by
    rintro _ ⟨z', rfl⟩
    exact ⟨_, hσp.trans (congrArg ω (Subsingleton.elim z z'))⟩
  refine ⟨σ, hσ, ?_⟩
  obtain ⟨l, hl⟩ : ∃ l, l ≫ σ = ω := ⟨_, IsOpenImmersion.lift_fac σ ω hr⟩
  have h₂ : l = c := by rw [← hω, ← hl, Category.assoc, hσ, Category.comp_id]
  rw [← h₂, hl]

omit [QuasiCompact f] [QuasiSeparated f] in
/-- Two sections of `F` on `X ×_Λ W` which agree on a scheme étale over `X`, with a map to `W`: on a fibre, they agree near the point. -/
lemma mem_agreementLocus_fibre {K : Type u} [Field K] [IsSepClosed K] {j : Spec (.of K) ⟶ Λ} {Fk : Sheaf (pullback f j).smallEtaleTopology (Type u)}
    (Θ : SectionMap (pullback.fst f j) F.obj Fk.obj) (W : Λ.Etale) (x y : F.obj.obj (op ((Scheme.Etale.pullback f).obj W))) (V : X.Etale)
    (k : V.left ⟶ W.left) (hk : k ≫ W.hom = V.hom ≫ f) (hxy : F.obj.map (Scheme.Etale.toPullback k hk).op x = F.obj.map (Scheme.Etale.toPullback k hk).op y)
    (PT : (pullback f j).Etale) (d : PT.left ⟶ ((Scheme.Etale.pullback f).obj W).left) (hd : d ≫ ((Scheme.Etale.pullback f).obj W).hom = PT.hom ≫ pullback.fst f j)
    (τ : (Scheme.Etale.pullback (pullback.fst f j)).obj V ⟶ PT) {Z : Scheme.{u}} (ω : Z ⟶ ((Scheme.Etale.pullback (pullback.fst f j)).obj V).left) (z : Z)
    (hω : ω ≫ pullback.fst V.hom (pullback.fst f j) ≫ k = ω ≫ τ.left ≫ d ≫ pullback.fst W.hom f) :
    (τ.left (ω z)) ∈ Scheme.etaleAgreementLocus Fk (Θ.app d hd x) (Θ.app d hd y) := by
  let h := pullback.fst f j
  let Vk := (Scheme.Etale.pullback h).obj V
  let XW := (Scheme.Etale.pullback f).obj W
  let B := (Scheme.Etale.pullback h).obj XW
  let α : Vk ⟶ B := (Scheme.Etale.pullback h).map (Scheme.Etale.toPullback k hk)
  let δ : PT ⟶ B := Scheme.Etale.toPullback d hd
  have hα : α.left ≫ pullback.fst XW.hom h = pullback.fst V.hom h ≫ (Scheme.Etale.toPullback k hk).left := Scheme.Etale.pullback_map_left_fst h _
  have hδ : δ.left ≫ pullback.fst XW.hom h = d := Scheme.Etale.toPullback_left_fst d hd
  have hτ : τ.left ≫ PT.hom = Vk.hom := MorphismProperty.Over.w τ
  have hagree : ω ≫ α.left = ω ≫ (τ ≫ δ).left := by
    apply pullback.hom_ext
    · change (ω ≫ α.left) ≫ pullback.fst XW.hom h = (ω ≫ τ.left ≫ δ.left) ≫ pullback.fst XW.hom h
      rw [Category.assoc, Category.assoc, Category.assoc, hα, hδ]
      apply pullback.hom_ext
      · change (ω ≫ pullback.fst V.hom h ≫ (Scheme.Etale.toPullback k hk).left) ≫ pullback.fst W.hom f = (ω ≫ τ.left ≫ d) ≫ pullback.fst W.hom f
        rw [Category.assoc, Category.assoc, Scheme.Etale.toPullback_left_fst, hω, Category.assoc, Category.assoc]
      · change (ω ≫ pullback.fst V.hom h ≫ (Scheme.Etale.toPullback k hk).left) ≫ XW.hom = (ω ≫ τ.left ≫ d) ≫ XW.hom
        have h₁ : (Scheme.Etale.toPullback k hk).left ≫ XW.hom = V.hom := MorphismProperty.Over.w (Scheme.Etale.toPullback k hk)
        rw [Category.assoc, Category.assoc, h₁, Category.assoc, Category.assoc, hd, reassoc_of% hτ, pullback.condition]
        rfl
    · exact (Category.assoc _ _ _).trans ((congrArg (ω ≫ ·) ((MorphismProperty.Over.w α).trans (MorphismProperty.Over.w (τ ≫ δ)).symm)).trans (Category.assoc _ _ _).symm)
  obtain ⟨N, a, ⟨n, hn⟩, ha⟩ := exists_comp_eq_of_agree α (τ ≫ δ) ω hagree z
  refine ⟨N, a ≫ τ, n, ?_, ?_⟩
  · have key (s : F.obj.obj (op XW)) : Fk.obj.map (a ≫ τ).op (Θ.app d hd s) =
        Fk.obj.map a.op (Θ.app (W := V) (V := Vk) (pullback.fst V.hom h) pullback.condition (F.obj.map (Scheme.Etale.toPullback k hk).op s)) := by
      have e₁ : Θ.app d hd s = Fk.obj.map δ.op (Θ.app (W := XW) (V := B) (pullback.fst XW.hom h) pullback.condition s) :=
        (Θ.map_app (pullback.fst XW.hom h) pullback.condition δ d hd hδ s).symm
      have hc : (α.left ≫ pullback.fst XW.hom h) ≫ XW.hom = Vk.hom ≫ h := by
        have h₂ : α.left ≫ pullback.snd XW.hom h = Vk.hom := MorphismProperty.Over.w α
        rw [Category.assoc, pullback.condition, reassoc_of% h₂]
      have e₂ : Fk.obj.map α.op (Θ.app (W := XW) (V := B) (pullback.fst XW.hom h) pullback.condition s) =
          Θ.app (W := V) (V := Vk) (pullback.fst V.hom h) pullback.condition (F.obj.map (Scheme.Etale.toPullback k hk).op s) :=
        (Θ.map_app (pullback.fst XW.hom h) pullback.condition α _ hc rfl s).trans
          (Θ.app_map (pullback.fst V.hom h) pullback.condition (Scheme.Etale.toPullback k hk) _ hc hα.symm s).symm
      have e₃ : (a ≫ τ) ≫ δ = a ≫ α := by rw [Category.assoc, ha]
      rw [e₁, ← e₂, ← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp, e₃]
    rw [key, key, hxy]
  · exact (Scheme.Hom.comp_apply _ _ _).trans (congrArg τ.left hn)

omit [QuasiCompact f] [QuasiSeparated f] in
/-- A point of the fibre, as a geometric point, and the rational point of `W` under it. -/
lemma exists_point_data {K : Type u} [Field K] [IsSepClosed K] (j : Spec (.of K) ⟶ Λ) (W : Λ.Etale) (V : X.Etale) (k : V.left ⟶ W.left)
    (hk : k ≫ W.hom = V.hom ≫ f) (v : V.left) (pt : Spec (.of K)) (hpt : j pt = f (V.hom v)) :
    ∃ (σ : Spec (.of K) ⟶ W.left) (_ : σ ≫ W.hom = j) (Z : Scheme.{u}) (ω : Z ⟶ ((Scheme.Etale.pullback (pullback.fst f j)).obj V).left) (z : Z),
      (ω ≫ ((Scheme.Etale.pullback (pullback.fst f j)).obj V).hom ≫ pullback.snd f j) ≫ σ = ω ≫ pullback.fst V.hom (pullback.fst f j) ≫ k ∧
        pullback.fst V.hom (pullback.fst f j) (ω z) = v := by
  obtain ⟨xk, hxk, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := f) (g := j) (V.hom v) pt hpt.symm
  obtain ⟨vk, hvk, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := V.hom) (g := pullback.fst f j) v xk hxk.symm
  obtain ⟨Z, ω, z, hZ₁, hZ₂, hωz⟩ : ∃ (Z : Scheme.{u}) (ω : Z ⟶ pullback V.hom (pullback.fst f j)) (z : Z), Subsingleton Z ∧ PreconnectedSpace Z ∧ ω z = vk :=
    ⟨_, (pullback V.hom (pullback.fst f j)).fromSpecAlgClosure vk, IsLocalRing.closedPoint _, inferInstance, inferInstance,
      Scheme.fromSpecAlgClosure_apply _ _⟩
  have hZ₃ : Nonempty Z := ⟨z⟩
  let c : Z ⟶ Spec (.of K) := ω ≫ pullback.snd V.hom (pullback.fst f j) ≫ pullback.snd f j
  have hcW : (ω ≫ pullback.fst V.hom (pullback.fst f j) ≫ k) ≫ W.hom = c ≫ j := by
    simp only [c, Category.assoc]
    rw [hk, pullback.condition_assoc, pullback.condition]
  let ωW : Z ⟶ pullback W.hom j := pullback.lift (ω ≫ pullback.fst V.hom (pullback.fst f j) ≫ k) c hcW
  obtain ⟨σ₀, hσ₀, hσ₀c⟩ := exists_rational_point ((Scheme.Etale.pullback j).obj W) c ωW (pullback.lift_snd _ _ _) hZ₁
  have h₁ : σ₀ ≫ pullback.snd W.hom j = 𝟙 _ := hσ₀
  refine ⟨σ₀ ≫ pullback.fst W.hom j, ?_, Z, ω, z, ?_, ?_⟩
  · rw [Category.assoc, pullback.condition, reassoc_of% h₁]
  · have h₂ : ωW ≫ pullback.fst W.hom j = ω ≫ pullback.fst V.hom (pullback.fst f j) ≫ k := pullback.lift_fst _ _ _
    rw [← h₂, ← hσ₀c]
    exact (Category.assoc _ _ _).symm
  · exact (congrArg (pullback.fst V.hom (pullback.fst f j)) hωz).trans hvk

omit [QuasiCompact f] [QuasiSeparated f] in
/-- Two sections of `F` on `X ×_Λ W` which agree on a scheme étale over `X`, with a map to `W`, are equal on a fibre. -/
lemma app_eq_app_fibre {K : Type u} [Field K] [IsSepClosed K] {j : Spec (.of K) ⟶ Λ} [PreconnectedSpace ↥(pullback f j)]
    {Fk : Sheaf (pullback f j).smallEtaleTopology (Type u)} {E : Type u} (κ : ConstantValue Fk E)
    (Θ : SectionMap (pullback.fst f j) F.obj Fk.obj) (W : Λ.Etale) (x y : F.obj.obj (op ((Scheme.Etale.pullback f).obj W))) (V : X.Etale)
    (k : V.left ⟶ W.left) (hk : k ≫ W.hom = V.hom ≫ f) (hxy : F.obj.map (Scheme.Etale.toPullback k hk).op x = F.obj.map (Scheme.Etale.toPullback k hk).op y)
    (T : (Spec (.of K)).Etale) [IsIso T.hom] (d : ((Scheme.Etale.pullback (pullback.snd f j)).obj T).left ⟶ ((Scheme.Etale.pullback f).obj W).left)
    (hd : d ≫ ((Scheme.Etale.pullback f).obj W).hom = ((Scheme.Etale.pullback (pullback.snd f j)).obj T).hom ≫ pullback.fst f j)
    (σ : T.left ⟶ W.left) (hdW : d ≫ pullback.fst W.hom f = pullback.fst T.hom (pullback.snd f j) ≫ σ) {Z : Scheme.{u}}
    (ω : Z ⟶ ((Scheme.Etale.pullback (pullback.fst f j)).obj V).left) (z : Z)
    (hω : (ω ≫ ((Scheme.Etale.pullback (pullback.fst f j)).obj V).hom ≫ pullback.snd f j) ≫ inv T.hom ≫ σ = ω ≫ pullback.fst V.hom (pullback.fst f j) ≫ k) :
    Θ.app d hd x = Θ.app d hd y := by
  let PT := (Scheme.Etale.pullback (pullback.snd f j)).obj T
  have hi : IsIso (pullback.snd T.hom (pullback.snd f j)) := inferInstance
  have hPT : PreconnectedSpace PT.left := by
    let e := (asIso (pullback.snd T.hom (pullback.snd f j))).hom.homeomorph.symm
    exact ⟨by
      rw [← e.surjective.range_eq, ← Set.image_univ]
      exact isPreconnected_univ.image _ e.continuous.continuousOn⟩
  let Vk := (Scheme.Etale.pullback (pullback.fst f j)).obj V
  let τ : Vk ⟶ PT := MorphismProperty.Over.homMk (pullback.lift ((Vk.hom ≫ pullback.snd f j) ≫ inv T.hom) Vk.hom (by
    rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id])) (pullback.lift_snd _ _ _)
  have hτ : τ.left ≫ pullback.fst T.hom (pullback.snd f j) = (Vk.hom ≫ pullback.snd f j) ≫ inv T.hom := pullback.lift_fst _ _ _
  refine constantValue_eq_of_agree κ (τ.left (ω z)) (mem_agreementLocus_fibre Θ W x y V k hk hxy PT d hd τ ω z ?_)
  rw [hdW, reassoc_of% hτ, ← hω]
  simp only [Category.assoc]
  rfl

omit [QuasiCompact f] [QuasiSeparated f] in
/-- Two sections of the direct image which agree after a base change agree near the point, if the direct image commutes with this base change. -/
lemma eq_local_of_pushSquare {X' Λ' : Scheme.{u}} {h : X' ⟶ X} {f' : X' ⟶ Λ'} {j : Λ' ⟶ Λ} (hsq : IsPullback h f' f j)
    {Fk : Sheaf X'.smallEtaleTopology (Type u)} (Θ : SectionMap h F.obj Fk.obj) (hΘ : Θ.IsInverseImage) [IsIso ((Scheme.etaleBaseChangeMap hsq.w).app F)]
    (W : Λ.Etale) (x y : F.obj.obj (op ((Scheme.Etale.pullback f).obj W))) (T : Λ'.Etale) (σ : T.left ⟶ W.left) (hσ : σ ≫ W.hom = T.hom ≫ j)
    (heq : Θ.app (SectionMap.directImageMap hsq.w σ hσ) (SectionMap.directImageMap_hom hsq.w σ hσ) x =
      Θ.app (SectionMap.directImageMap hsq.w σ hσ) (SectionMap.directImageMap_hom hsq.w σ hσ) y) (pt : T.left) :
    ∃ (W' : Λ.Etale) (b : W' ⟶ W) (w : W'.left), b.left w = σ pt ∧
      F.obj.map ((Scheme.Etale.pullback f).map b).op x = F.obj.map ((Scheme.Etale.pullback f).map b).op y :=
  (SectionMap.IsInverseImage.pushSquare (A := F) (A' := Fk) hΘ hsq.w).eq_local W x y T σ hσ heq pt

omit [QuasiCompact f] [QuasiSeparated f] in
/-- The end of the proof of `eq_local_pushMap`, for a fixed point. -/
lemma eq_local_of_point {K : Type u} [Field K] [IsSepClosed K] {j : Spec (.of K) ⟶ Λ} (hsq : IsPullback (pullback.fst f j) (pullback.snd f j) f j)
    [IsIso ((Scheme.etaleBaseChangeMap hsq.w).app F)] [PreconnectedSpace ↥(pullback f j)] {Fk : Sheaf (pullback f j).smallEtaleTopology (Type u)} {E : Type u}
    (κ : ConstantValue Fk E) {Θ : SectionMap (pullback.fst f j) F.obj Fk.obj} (hΘ : Θ.IsInverseImage) (W : Λ.Etale)
    (x y : F.obj.obj (op ((Scheme.Etale.pullback f).obj W))) (V : X.Etale) (k : V.left ⟶ W.left) (hk : k ≫ W.hom = V.hom ≫ f)
    (hxy : F.obj.map (Scheme.Etale.toPullback k hk).op x = F.obj.map (Scheme.Etale.toPullback k hk).op y) (v : V.left) (σ : Spec (.of K) ⟶ W.left)
    (hσ : σ ≫ W.hom = j) {Z : Scheme.{u}} (ω : Z ⟶ ((Scheme.Etale.pullback (pullback.fst f j)).obj V).left) (z : Z)
    (hω : (ω ≫ ((Scheme.Etale.pullback (pullback.fst f j)).obj V).hom ≫ pullback.snd f j) ≫ σ = ω ≫ pullback.fst V.hom (pullback.fst f j) ≫ k)
    (hz : pullback.fst V.hom (pullback.fst f j) (ω z) = v) (pt : Spec (.of K)) :
    ∃ (W' : Λ.Etale) (b : W' ⟶ W) (w : W'.left), b.left w = k v ∧
      F.obj.map ((Scheme.Etale.pullback f).map b).op x = F.obj.map ((Scheme.Etale.pullback f).map b).op y := by
  obtain ⟨T, hTi⟩ : ∃ T : (Spec (.of K)).Etale, IsIso T.hom := ⟨Scheme.Etale.mk (𝟙 _), inferInstanceAs (IsIso (𝟙 _))⟩
  have hσ' : (T.hom ≫ σ) ≫ W.hom = T.hom ≫ j := by rw [Category.assoc, hσ]
  have heq := app_eq_app_fibre κ Θ W x y V k hk hxy T (SectionMap.directImageMap hsq.w (T.hom ≫ σ) hσ')
    (SectionMap.directImageMap_hom hsq.w (T.hom ≫ σ) hσ') (T.hom ≫ σ) (SectionMap.directImageMap_fst hsq.w (T.hom ≫ σ) hσ') ω z (by
      rw [IsIso.inv_hom_id_assoc]
      exact hω)
  obtain ⟨W', b, w, hw, hb⟩ := eq_local_of_pushSquare hsq Θ hΘ W x y T (T.hom ≫ σ) hσ' heq (inv T.hom pt)
  refine ⟨W', b, w, hw.trans ?_, hb⟩
  have h₁ : σ ((ω ≫ ((Scheme.Etale.pullback (pullback.fst f j)).obj V).hom ≫ pullback.snd f j) z) =
      k (pullback.fst V.hom (pullback.fst f j) (ω z)) := by
    have h₂ := congr($hω z)
    rwa [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply] at h₂
  rw [hz] at h₁
  exact (Scheme.Hom.comp_apply _ _ _).trans ((congrArg σ (Subsingleton.elim (α := ↥(Spec (.of K))) _ _)).trans h₁)

/-- If `F` is constant on the geometric fibres, which are connected, and the local rings of the base are separably closed fields: two sections over the base which agree
near a point agree near its image. -/
lemma eq_local_pushMap (HΛ : ∀ l : Λ, ∃ (K : Type u) (_ : Field K) (_ : IsSepClosed K) (j : Spec (.of K) ⟶ Λ) (_ : WeaklyEtale j), l ∈ Set.range j)
    (hconn : ∀ (K : Type u) [Field K] [IsSepClosed K] (s : Spec (.of K) ⟶ Λ), ConnectedSpace ↥(pullback f s))
    (hF : IsFibrewiseConstant f F) (W : Λ.Etale) (x y : F.obj.obj (op ((Scheme.Etale.pullback f).obj W))) (V : X.Etale) (k : V.left ⟶ W.left)
    (hk : k ≫ W.hom = V.hom ≫ f) (hxy : F.obj.map (Scheme.Etale.toPullback k hk).op x = F.obj.map (Scheme.Etale.toPullback k hk).op y) (v : V.left) :
    ∃ (W' : Λ.Etale) (b : W' ⟶ W) (w : W'.left), b.left w = k v ∧
      F.obj.map ((Scheme.Etale.pullback f).map b).op x = F.obj.map ((Scheme.Etale.pullback f).map b).op y := by
  obtain ⟨K, _, _, j, hj, pt, hpt⟩ := HΛ (f (V.hom v))
  have hsq : IsPullback (pullback.fst f j) (pullback.snd f j) f j := IsPullback.of_hasPullback f j
  have hc := hconn K j
  have hiso : IsIso ((Scheme.etaleBaseChangeMap hsq.w).app F) := Scheme.isIso_etaleBaseChangeMap_of_weaklyEtale hsq F
  obtain ⟨E, ⟨κ⟩⟩ := hF K j
  obtain ⟨σ, hσ, Z, ω, z, hω, hz⟩ := exists_point_data j W V k hk v pt hpt
  exact eq_local_of_point hsq κ (SectionMap.isInverseImage_unitSheaf (pullback.fst f j) F) W x y V k hk hxy v σ hσ ω z hω hz pt

/-- **SGA 4 XV 1.15**, over a base whose local rings are separably closed fields. -/
theorem isInverseImage_pushMap_of_sepClosed_stalks
    (HΛ : ∀ l : Λ, ∃ (K : Type u) (_ : Field K) (_ : IsSepClosed K) (j : Spec (.of K) ⟶ Λ) (_ : WeaklyEtale j), l ∈ Set.range j)
    (hconn : ∀ (K : Type u) [Field K] [IsSepClosed K] (s : Spec (.of K) ⟶ Λ), ConnectedSpace ↥(pullback f s)) (hF : IsFibrewiseConstant f F) :
    (pushMap f F).IsInverseImage where
  exists_local V x' v := exists_local_pushMap HΛ hF V x' v
  eq_local W x y V k hk hxy v := eq_local_pushMap HΛ hconn hF W x y V k hk hxy v

end Stalks

end SGA.SGA1.ExposeXIII
