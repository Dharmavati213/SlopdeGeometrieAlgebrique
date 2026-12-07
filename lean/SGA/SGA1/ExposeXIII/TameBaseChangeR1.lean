/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.TameOnOpen

/-!
# SGA 1, Exposé XIII, 2.4 1), for sheaves of groups, case b)

Let `Y` be the support of a divisor of `X` with normal crossings relative to `S`, `U = X - Y`, `i : U ⟶ X`, and `F` a sheaf of groups
on `U`, locally constant with finite values and tamely ramified. SGA says that `Ψ : k^*(R¹_tame i_* F) ⟶ R¹_tame i'_* F'` is an
isomorphism, for every change of base. As for `a₁` in §1, this is stated on stalks.

* `IsSurjectiveTameBaseChangeR1`, `isSurjectiveTameBaseChangeR1`: `Ψ` is surjective. Near each point, a tame torsor under `F'` is the
  inverse image of a tame torsor under `F`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite TopologicalSpace
open AlgebraicGeometry.Scheme (SectionMap etalePullback etalePullbackTorsor etaleRestrictTorsor)

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA1.ExposeXIII

open SGA.SGA1.ExposeV

section Prep

variable {X S U : Scheme.{u}} {p : X ⟶ S} {ι : Type} [Finite ι] {f : ι → Γ(X, ⊤)} (hf : IsStrictNormalCrossings p f)
  {i : U ⟶ X} [IsOpenImmersion i] (hi : Set.range i = (⨅ j, X.basicOpen (f j) : X.Opens)) {Ω : Type u} [Field Ω] [IsSepClosed Ω]

omit [IsOpenImmersion i] in
include hi in
lemma range_nbhd {W : Scheme.{u}} (v : W ⟶ X) :
    Set.range (pullback.fst v i) = (⨅ j, W.basicOpen (pullbackFunctions v f j) : W.Opens) := by
  ext z
  rw [Scheme.Pullback.range_fst, Set.mem_preimage, hi, Opens.coe_iInf, Opens.coe_iInf, Set.mem_iInter, Set.mem_iInter]
  refine forall_congr' fun j ↦ ?_
  rw [pullbackFunctions, ← Scheme.preimage_basicOpen_top]
  rfl

include hf in
/-- `isTameNear_of_nbhd` for a point `ξ` equal to `ξ₀ ≫ v`. -/
lemma isTameNear_of_nbhd_of_eq {W : Scheme.{u}} (v : W ⟶ X) [Etale v] (ξ₀ : Spec (.of Ω) ⟶ W) {ξ : Spec (.of Ω) ⟶ X}
    (w : ξ₀ ≫ v = ξ) (hiV : Set.range (pullback.fst v i) = (⨅ j, W.basicOpen (pullbackFunctions v f j) : W.Opens))
    {A : Sheaf (pullback v i).smallEtaleTopology (Type u)} (hA : IsLocallyConstantConstructible A)
    {π : (complementOpens ξ f : Scheme.{u}) ⟶ pullback v i}
    (hπ : π ≫ pullback.fst v i = (complementOpens ξ f).ι ≫ ξ.etaleNbhdHom (Scheme.Etale.mk v) (Over.homMk ξ₀ w))
    (h : IsTamelyRamifiedSheaf (ξ.fromSpecStrictLocalization ≫ p)
      (ξ.fromSpecStrictLocalization ⁻¹' ⋃ j, X.zeroLocus {f j}) (complementOpens ξ f) ((etalePullback π).obj A)) :
    IsTameNear ξ₀ (v ≫ p) hiV A := by
  subst w
  exact isTameNear_of_nbhd hf v ξ₀ hiV hA hπ h

include hf hi in
/-- Let `ξ` be a geometric point of the divisor, `k` an étale neighbourhood of `ξ`, and `A` a locally constant sheaf of finite sets on
`U ×_X V_k`, whose inverse image on `Ū` is tame. Then `A` is tame over a neighbourhood of the point in `V_k`. -/
theorem exists_isTameOn_nbhd (ξ : Spec (.of Ω) ⟶ X) (hξ : ξ.imagePoint ∈ ⋃ j, X.zeroLocus {f j}) (k : ξ.AffineEtaleNbhd)
    {A : Sheaf ((ξ.affineEtaleNbhdPullbackDiagram i).obj k).smallEtaleTopology (Type u)} (hA : IsLocallyConstantConstructible A)
    (hAt : IsTamelyRamifiedSheaf (ξ.fromSpecStrictLocalization ≫ p) (ξ.fromSpecStrictLocalization ⁻¹' ⋃ j, X.zeroLocus {f j})
      (complementOpens ξ f) ((etalePullback (nbhdProj (complementIso ξ hi).hom k)).obj A)) :
    ∃ (V : Scheme.{u}) (v : V ⟶ k.nbhd.left) (_ : Etale v) (z : Spec (.of Ω) ⟶ V), z ≫ v = k.point.left ∧
      haveI : IsOpenImmersion (nbhdFst i k) := inferInstanceAs (IsOpenImmersion (pullback.fst k.nbhd.hom i))
      IsTameOn (v ≫ k.nbhd.hom ≫ p) (v ⁻¹' (k.nbhd.hom ⁻¹' ⋃ j, X.zeroLocus {f j})) (pullback.snd (nbhdFst i k) v)
        ((etalePullback (pullback.fst (nbhdFst i k) v)).obj A) := by
  let W : Scheme.{u} := k.nbhd.left
  let w : W ⟶ X := k.nbhd.hom
  have hw : Etale w := k.nbhd.prop
  let ξ₀ : Spec (.of Ω) ⟶ W := k.point.left
  have hξ₀ : ξ₀ ≫ w = ξ := Over.w k.point
  let j₀ : pullback w i ⟶ W := pullback.fst w i
  have hiW := range_nbhd hi w
  have hY := isNormalCrossingsSupport_iUnion_zeroLocus hf
  have hfW : IsStrictNormalCrossings (w ≫ p) (pullbackFunctions w f) := hf.comp_etale w
  have hπ : nbhdProj (complementIso ξ hi).hom k ≫ pullback.fst w i =
      (complementOpens ξ f).ι ≫ ξ.etaleNbhdHom (Scheme.Etale.mk w) (Over.homMk ξ₀ hξ₀) := by
    have e₁ : (ξ.affineEtaleNbhdPullbackCone i).π.app k ≫ nbhdFst i k =
        pullback.fst ξ.fromSpecStrictLocalization i ≫ ξ.etaleNbhdHom k.nbhd k.point := by simp [pullback.map]
    have e₂ := complementIso_hom_fst ξ hi
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) e₁).trans ?_)
    rw [← Category.assoc, e₂]
    rfl
  have ht : IsTameNear ξ₀ (w ≫ p) hiW A := isTameNear_of_nbhd_of_eq hf w ξ₀ hξ₀ hiW hA hπ hAt
  have hmem (z : W) : z ∈ ⋃ j, W.zeroLocus {pullbackFunctions w f j} ↔ w z ∈ ⋃ j, X.zeroLocus {f j} := by
    rw [Set.mem_iUnion, Set.mem_iUnion]
    exact exists_congr fun j ↦ mem_zeroLocus_appTop_iff (f j) z
  have hξ₀m : ξ₀.imagePoint ∈ ⋃ j, W.zeroLocus {pullbackFunctions w f j} := by
    rw [hmem, ← Scheme.Hom.imagePoint_comp, hξ₀]
    exact hξ
  obtain ⟨l, hl⟩ := exists_isTamelyRamifiedSheaf_nbhd hfW hiW ξ₀ hξ₀m hA ht
  let V : Scheme.{u} := l.nbhd.left
  let v : V ⟶ W := l.nbhd.hom
  have hv : Etale v := l.nbhd.prop
  refine ⟨V, v, hv, l.point.left, Over.w l.point, ?_⟩
  let O : V.Opens := v ⁻¹ᵁ ⨅ j, W.basicOpen (pullbackFunctions w f j)
  have hOr : Set.range (O.ι ≫ v) ⊆ Set.range j₀ := by
    rw [hiW]
    rintro _ ⟨z, rfl⟩
    exact z.2
  let c : (O : Scheme.{u}) ⟶ pullback w i := IsOpenImmersion.lift j₀ (O.ι ≫ v) hOr
  have hc : c ≫ j₀ = O.ι ≫ v := IsOpenImmersion.lift_fac _ _ _
  have hO := hl c hc
  have hYW : IsNormalCrossingsSupport (v ≫ w ≫ p) (v ⁻¹' ⋃ j, W.zeroLocus {pullbackFunctions w f j}) :=
    (isNormalCrossingsSupport_iUnion_zeroLocus hfW).comp_etale v
  have hO' := isTameOn_ι hYW (hA.etalePullback c) hO
  -- the two models of the open subset of `V`
  let q₁ := pullback.fst j₀ v
  let q₂ := pullback.snd j₀ v
  have hq : q₁ ≫ j₀ = q₂ ≫ v := pullback.condition
  have hr : Set.range q₂ ⊆ Set.range O.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨z, rfl⟩
    have h₁ : v (q₂ z) = j₀ (q₁ z) := by rw [← Scheme.Hom.comp_apply, ← hq, Scheme.Hom.comp_apply]
    change v (q₂ z) ∈ (⨅ j, W.basicOpen (pullbackFunctions w f j) : W.Opens)
    rw [← SetLike.mem_coe, ← hiW, h₁]
    exact ⟨q₁ z, rfl⟩
  let d : pullback j₀ v ⟶ (O : Scheme.{u}) := IsOpenImmersion.lift O.ι q₂ hr
  have hd : d ≫ O.ι = q₂ := IsOpenImmersion.lift_fac _ _ _
  have hdc : d ≫ c = q₁ := by rw [← cancel_mono j₀, Category.assoc, hc, reassoc_of% hd, hq]
  have h₁ := hO'.of_weaklyEtale hYW (hA.etalePullback c) (𝟙 V) q₂ d (by rw [Category.comp_id, hd])
  have h₂ : IsTameOn (v ≫ w ≫ p) (v ⁻¹' ⋃ j, W.zeroLocus {pullbackFunctions w f j}) q₂ ((etalePullback q₁).obj A) :=
    IsTameOn.of_iso ((Scheme.etalePullbackComp d c).app A ≪≫ eqToIso (by rw [hdc]))
      (IsTamelyRamifiedSheaf.congr (Category.id_comp _) (by ext; rfl) h₁)
  have h₃ : v ⁻¹' (w ⁻¹' ⋃ j, X.zeroLocus {f j}) = v ⁻¹' ⋃ j, W.zeroLocus {pullbackFunctions w f j} := by
    ext z
    exact (hmem (v z)).symm
  exact IsTamelyRamifiedSheaf.congr rfl h₃.symm h₂

omit [Finite ι] in
/-- A sheaf is tame along a divisor that is empty. -/
lemma isTameOn_of_forall_notMem {Y : Set X} (hY : ∀ x, x ∉ Y) (A : Sheaf U.smallEtaleTopology (Type u)) : IsTameOn p Y i A :=
  fun _ _ _ _ _ hy ↦ (hY _ hy.1).elim

end Prep

section Main

variable {X S : Scheme.{u}} (p : X ⟶ S) (Y : Set X) {U : X.Opens}
  {F : (U : Scheme.{u}).Etaleᵒᵖ ⥤ GrpCat.{u}} (hF : Presieve.IsSheaf (U : Scheme.{u}).smallEtaleTopology (F ⋙ forget GrpCat))

/-- The map `Ψ : k^*(R¹_tame i_* F) ⟶ R¹_tame i'_* F'` is surjective, for every change of base `S' ⟶ S`, for `i : U ⟶ X`.

This is stated on stalks, like `IsSurjectiveBaseChangeR1`. Let `X' = X ×_S S'`, `U' = U ×_S S'`, let `X₁` be étale over `X'`, `P'` a torsor
on `U₁ = U' ×_{X'} X₁` under the inverse image of `F`, tame along the divisor relative to `S'`, and `y'` a point of `X₁`. Then there are a
scheme `Y₁` étale over `X`, a tame torsor `P` under `F` on `U ×_X Y₁`, an étale neighbourhood `Y'₂` of `y'` in `X₁` and a map `Y'₂ ⟶ Y₁`
over `X`, such that the inverse images of `P` and `P'` over `Y'₂` are isomorphic. -/
def IsSurjectiveTameBaseChangeR1 : Prop :=
  ∀ ⦃S' X' U' : Scheme.{u}⦄ (t : S' ⟶ S) (p' : X' ⟶ S') (g : X' ⟶ X) (h : U' ⟶ U) (i' : U' ⟶ X'),
    IsPullback g p' p t → IsPullback h i' U.ι g →
    ∀ ⦃X₁ U₁ : Scheme.{u}⦄ (e₁ : X₁ ⟶ X') [Etale e₁] (e'₁ : U₁ ⟶ U') [Etale e'₁] (f₁ : U₁ ⟶ X₁) [IsOpenImmersion f₁],
      IsPullback e'₁ f₁ i' e₁ →
    ∀ P' : Torsor U₁.smallEtaleTopology (restrictGroup (Scheme.etalePullbackGroup h hF) e'₁),
      IsTameOn (e₁ ≫ p') (e₁ ⁻¹' (g ⁻¹' Y)) f₁ P'.toSheaf → ∀ y' : X₁,
    ∃ (Y₁ V₁ : Scheme.{u}) (e : Y₁ ⟶ X) (_ : Etale e) (e' : V₁ ⟶ U) (_ : Etale e') (j₁ : V₁ ⟶ Y₁) (_ : IsOpenImmersion j₁)
      (_ : IsPullback e' j₁ U.ι e) (P : Torsor V₁.smallEtaleTopology (restrictGroup F e'))
      (_ : IsTameOn (e ≫ p) (e ⁻¹' Y) j₁ P.toSheaf)
      (Y'₂ V'₂ : Scheme.{u}) (a : Y'₂ ⟶ X₁) (_ : Etale a) (b : Y'₂ ⟶ Y₁) (_ : b ≫ e = a ≫ e₁ ≫ g)
      (a' : V'₂ ⟶ U₁) (_ : Etale a') (j'₂ : V'₂ ⟶ Y'₂) (_ : IsPullback a' j'₂ f₁ a)
      (b' : V'₂ ⟶ V₁) (_ : b' ≫ j₁ = j'₂ ≫ b) (w : b' ≫ e' = a' ≫ e'₁ ≫ h),
      y' ∈ Set.range a ∧ Nonempty (TorsorInverseImageMap hF w P P')

variable {p Y} (hU : (U : Set X) = Yᶜ) (hY : IsNormalCrossingsSupport p Y)
  (hfin : IsLocallyConstantConstructible (groupSheaf hF)) (htame : IsTamelyRamifiedSheaf p Y U (groupSheaf hF))

include hU hY hfin htame in
/-- XIII 2.4 1) for groups, case b), surjectivity of `Ψ` on stalks: for a locally constant sheaf of finite groups `F`, tamely
ramified. -/
theorem isSurjectiveTameBaseChangeR1 : IsSurjectiveTameBaseChangeR1 p Y hF := by
  intro S' X' U' t p' g h i' hX hU' X₁ U₁ e₁ _ e'₁ _ f₁ _ hsq P' hP' y'
  have hi' : IsOpenImmersion i' := MorphismProperty.of_isPullback hU' inferInstance
  have hrange (z : X₁) : z ∈ Set.range f₁ ↔ g (e₁ z) ∈ U := by
    constructor
    · rintro ⟨y, rfl⟩
      have h₁ : g (e₁ (f₁ y)) = U.ι (h (e'₁ y)) := by
        have h₂ : e₁ (f₁ y) = i' (e'₁ y) := by rw [← Scheme.Hom.comp_apply, ← hsq.w, Scheme.Hom.comp_apply]
        rw [h₂, ← Scheme.Hom.comp_apply, ← hU'.w, Scheme.Hom.comp_apply]
      rw [h₁]
      exact (h (e'₁ y)).2
    · intro hz
      obtain ⟨y, -, hy⟩ := Scheme.exists_preimage_of_isPullback hU' ⟨g (e₁ z), hz⟩ (e₁ z) rfl
      obtain ⟨y₁, -, hy₁⟩ := Scheme.exists_preimage_of_isPullback hsq y z hy
      exact ⟨y₁, hy₁⟩
  by_cases hy : g (e₁ y') ∈ Y
  swap
  · -- off the divisor
    have hyU : g (e₁ y') ∈ U := by
      rw [← SetLike.mem_coe, hU]
      exact hy
    obtain ⟨z, hz⟩ := (hrange y').mpr hyU
    obtain ⟨V, c, v, ⟨σ⟩, hv⟩ := (Scheme.mem_smallEtaleTopology_iff _ _).1 (P'.nonemptySieve_mem (Scheme.Etale.top U₁)) z
    let Vs : Scheme.{u} := V.left
    let vh : Vs ⟶ U₁ := V.hom
    have hV : Etale vh := V.prop
    have hVe : Scheme.Etale.mk vh ≅ V := MorphismProperty.Over.isoMk (Iso.refl _) (by simp [vh])
    have hVz : vh v = z := by
      have h₁ : c.left = vh := (Category.comp_id _).symm.trans (MorphismProperty.Over.w c)
      exact congr($h₁.symm v).trans hv
    have hb : (vh ≫ e'₁ ≫ h) ≫ U.ι = (vh ≫ f₁) ≫ e₁ ≫ g := by
      simp only [Category.assoc, hU'.w, reassoc_of% hsq.w]
    have hk₁ : IsPullback (𝟙 (U : Scheme.{u})) (𝟙 _) U.ι U.ι := IsKernelPair.id_of_mono U.ι
    have hk₂ : IsPullback vh (𝟙 Vs) f₁ (vh ≫ f₁) := by
      have h₁ : IsPullback vh (𝟙 Vs) (𝟙 U₁) vh := IsPullback.of_vert_isIso ⟨by simp⟩
      have h₂ := h₁.paste_horiz (IsKernelPair.id_of_mono f₁)
      have h₃ : vh ≫ 𝟙 U₁ = vh := Category.comp_id vh
      rwa [h₃] at h₂
    refine ⟨U, U, U.ι, inferInstance, 𝟙 _, inferInstance, 𝟙 _, inferInstance, hk₁,
      Torsor.trivial _ _ (isSheaf_restrictGroup hF (𝟙 _)), ?_, Vs, Vs, vh ≫ f₁, inferInstance, vh ≫ e'₁ ≫ h, hb, vh, hV, 𝟙 _, hk₂,
      vh ≫ e'₁ ≫ h, (Category.comp_id _).trans (Category.id_comp _).symm, Category.comp_id _, ⟨v, ?_⟩,
      ⟨torsorInverseImageMapTrivial hF _ (P'.obj.map hVe.hom.op σ)⟩⟩
    · refine isTameOn_of_forall_notMem (fun x hx ↦ ?_) _
      have h₁ : (U.ι x : X) ∈ (U : Set X) := x.2
      rw [hU] at h₁
      exact h₁ hx
    · exact (Scheme.Hom.comp_apply vh f₁ v).trans ((congrArg f₁ hVz).trans hz)
  · -- near the divisor: a chart
    obtain ⟨α, Wα, wα, hwα, hcov, hloc⟩ := id hY
    obtain ⟨α₀, w₀, hw₀⟩ := Set.mem_iUnion.1 (hcov ▸ Set.mem_univ (g (e₁ y')) :)
    obtain ⟨ι, _, f, hf, hYW⟩ := hloc α₀
    let W := Wα α₀
    let eW : W ⟶ X := wα α₀
    have heW : Etale eW := hwα α₀
    let W₁ := pullback eW (e₁ ≫ g)
    let gW : W₁ ⟶ W := pullback.fst eW (e₁ ≫ g)
    let aW : W₁ ⟶ X₁ := pullback.snd eW (e₁ ≫ g)
    have hgW : gW ≫ eW = aW ≫ e₁ ≫ g := pullback.condition
    obtain ⟨w₁, -, hw₁⟩ := Scheme.Pullback.exists_preimage_pullback (f := eW) (g := e₁ ≫ g) w₀ y'
      (hw₀.trans (Scheme.Hom.comp_apply _ _ _).symm)
    -- the divisor on `W₁`
    have hf' : IsStrictNormalCrossings (aW ≫ e₁ ≫ p') (pullbackFunctions gW f) := by
      let W₂ := pullback eW g
      let n : W₁ ⟶ W₂ := pullback.lift gW (aW ≫ e₁) (by rw [hgW, Category.assoc])
      have hn₁ : n ≫ pullback.fst eW g = gW := pullback.lift_fst _ _ _
      have hn₂ : n ≫ pullback.snd eW g = aW ≫ e₁ := pullback.lift_snd _ _ _
      have hn : IsPullback n aW (pullback.snd eW g) e₁ := by
        refine IsPullback.of_right (h₁₂ := pullback.fst eW g) (h₂₂ := g) (v₁₃ := eW) ?_ hn₂ (IsPullback.of_hasPullback eW g).flip.flip
        rw [hn₁]
        exact IsPullback.of_hasPullback eW (e₁ ≫ g)
      have hnet : Etale n := MorphismProperty.of_isPullback hn.flip inferInstance
      have hsq₂ : IsPullback (pullback.fst eW g) (pullback.snd eW g ≫ p') (eW ≫ p) t :=
        (IsPullback.of_hasPullback eW g).paste_vert hX
      have h₁ := (hf.of_isPullback hsq₂).comp_etale n
      rw [reassoc_of% hn₂] at h₁
      have h₂ : (fun j ↦ n.appTop ((pullback.fst eW g).appTop (f j))) = pullbackFunctions gW f := by
        funext j
        change (((pullback.fst eW g).appTop ≫ n.appTop) (f j)) = gW.appTop (f j)
        rw [← Scheme.Hom.comp_appTop, hn₁]
      rwa [h₂] at h₁
    have hYW₁ : (gW ≫ eW) ⁻¹' Y = ⋃ j, W₁.zeroLocus {pullbackFunctions gW f j} := by
      ext z
      have h₁ : z ∈ (gW ≫ eW) ⁻¹' Y ↔ gW z ∈ eW ⁻¹' Y := by
        rw [Set.mem_preimage, Scheme.Hom.comp_apply]
        rfl
      rw [h₁, hYW, Set.mem_iUnion, Set.mem_iUnion]
      exact exists_congr fun j ↦ (mem_zeroLocus_appTop_iff (f j) z).symm
    -- the point
    let ξ' := geometricPointAt W₁ w₁
    have hξ' : ξ'.imagePoint = w₁ := imagePoint_geometricPointAt w₁
    have hξ : (ξ' ≫ gW).imagePoint ∈ ⋃ j, W.zeroLocus {f j} := by
      rw [← hYW, Scheme.Hom.imagePoint_comp, hξ']
      have h₁ : eW (gW w₁) = g (e₁ y') := by
        rw [← Scheme.Hom.comp_apply, hgW, Scheme.Hom.comp_apply, hw₁, Scheme.Hom.comp_apply]
      change eW (gW w₁) ∈ Y
      rw [h₁]
      exact hy
    -- the open subsets
    let u := pullback.fst U.ι eW
    let i := pullback.snd U.ι eW
    let u' := pullback.fst f₁ aW
    let i'W := pullback.snd f₁ aW
    have hi : Set.range i = (⨅ j, W.basicOpen (f j) : W.Opens) := range_eq_iInf_basicOpen hU eW hYW i fun z ↦ by
      rw [Scheme.Pullback.range_snd, Scheme.Opens.range_ι]
      rfl
    have hi'W : Set.range i'W = (⨅ j, W₁.basicOpen (pullbackFunctions gW f j) : W₁.Opens) :=
      range_eq_iInf_basicOpen hU (gW ≫ eW) hYW₁ i'W fun z ↦ by
        rw [Scheme.Pullback.range_snd, Set.mem_preimage, hrange, hgW, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply]
    let hW : pullback f₁ aW ⟶ pullback U.ι eW := pullback.lift (u' ≫ e'₁ ≫ h) (i'W ≫ gW) (by
      have h₁ : u' ≫ f₁ = i'W ≫ aW := pullback.condition
      simp only [Category.assoc, hU'.w, hgW, reassoc_of% hsq.w, reassoc_of% h₁])
    have hWu : hW ≫ u = u' ≫ e'₁ ≫ h := pullback.lift_fst _ _ _
    have hWi : hW ≫ i = i'W ≫ gW := pullback.lift_snd _ _ _
    have hui : u ≫ U.ι = i ≫ eW := pullback.condition
    have hu'i : u' ≫ f₁ = i'W ≫ aW := pullback.condition
    -- the groups
    have hF₁ := isSheaf_restrictGroup hF u
    have hF' := isSheaf_restrictGroup (isSheaf_restrictGroup (Scheme.isSheaf_etalePullbackGroup h hF) e'₁) u'
    let Φ := (unitGroupOn hF h e'₁).restrict u u' hW hWu
    have H : Φ.IsInverseImage := (isInverseImage_unitGroupOn hF e'₁).restrict u u' hW hWu
    have hΦ : SectionMap.IsGroupMap (G := restrictGroup F u)
        (G' := restrictGroup (restrictGroup (Scheme.etalePullbackGroup h hF) e'₁) u') Φ :=
      (isGroupMap_unitGroupOn hF e'₁).restrict u u' hW hWu
    let i₁ : (etalePullback u).obj (groupSheaf hF) ≅ groupSheaf hF₁ := (Scheme.etalePullbackIsoRestrict u).app (groupSheaf hF)
    have hfin₁ : IsLocallyConstantConstructible (groupSheaf hF₁) := (Scheme.IsLocallyConstantFiniteSheaf.etalePullback hfin u).of_iso i₁
    obtain ⟨i₂⟩ := nonempty_groupSheaf_iso hF₁ hF' H
    have ht₁ : IsTameNear (ξ' ≫ gW) (eW ≫ p) hi (groupSheaf hF₁) :=
      (isTameNear_of_isTamelyRamifiedSheaf hY hfin htame eW hYW hi u hui (ξ' ≫ gW)).of_iso i₁
    have ht' : IsTameNear ξ' (aW ≫ e₁ ≫ p') hi'W (groupSheaf hF') :=
      (IsTameNear.of_baseChange gW ξ' hf hf' hξ hi hi'W hWi hfin₁ ht₁).of_iso i₂
    -- the torsor is tame near the point, so it comes from `U`
    have hY₁ : IsNormalCrossingsSupport (e₁ ≫ p') (e₁ ⁻¹' (g ⁻¹' Y)) := (hY.of_isPullback hX).comp_etale e₁
    have hF'₁ := isSheaf_restrictGroup (Scheme.isSheaf_etalePullbackGroup h hF) e'₁
    have hfin'₁ : IsLocallyConstantConstructible (groupSheaf hF'₁) := by
      obtain ⟨i₄⟩ := nonempty_groupSheaf_iso hF hF'₁ (isInverseImage_unitGroupOn hF e'₁)
      exact (Scheme.IsLocallyConstantFiniteSheaf.etalePullback hfin _).of_iso i₄
    have hP'fin := Scheme.isLocallyConstantFiniteSheaf_torsor hF'₁ hfin'₁ P'
    have hYaW : aW ⁻¹' (e₁ ⁻¹' (g ⁻¹' Y)) = ⋃ j, W₁.zeroLocus {pullbackFunctions gW f j} := by
      rw [← hYW₁, hgW]
      rfl
    have hPt : IsTameNear ξ' (aW ≫ e₁ ≫ p') hi'W (etaleRestrictTorsor u' P').toSheaf :=
      (hP'.isTameNear hY₁ hP'fin aW hYaW hi'W u' hu'i ξ').of_iso ((Scheme.etalePullbackIsoRestrict u').app P'.toSheaf)
    obtain ⟨k, P, l, b, m, hm, Θ, hb, hmb, hbp, hΘ, hPtame⟩ := exists_torsor_near_of_isTamelyRamifiedSheaf gW ξ' hf hf' hξ hi hi'W hWi hF₁ hF'
      H hΦ hfin₁ ht₁ (etaleRestrictTorsor u' P') hPt
    -- the torsor on `U` is tame over a smaller neighbourhood
    have hPfin := Scheme.isLocallyConstantFiniteSheaf_torsor (isSheaf_restrictGroup hF₁ (nbhdSnd i k))
      ((Scheme.IsLocallyConstantFiniteSheaf.etalePullback hfin₁ (nbhdSnd i k)).of_iso
        ((Scheme.etalePullbackIsoRestrict (nbhdSnd i k)).app (groupSheaf hF₁))) P
    obtain ⟨V, v, hv, z₀, hz₀, hVt⟩ := exists_isTameOn_nbhd hf hi (ξ' ≫ gW) hξ k hPfin hPtame
    let Wk : Scheme.{u} := k.nbhd.left
    let wk : Wk ⟶ W := k.nbhd.hom
    have hke : Etale wk := k.nbhd.prop
    let Wl : Scheme.{u} := l.nbhd.left
    let wl : Wl ⟶ W₁ := l.nbhd.hom
    have hle : Etale wl := l.nbhd.prop
    let bl : Wl ⟶ Wk := b
    have hw : m ≫ nbhdSnd i k ≫ u = (nbhdSnd i'W l ≫ u') ≫ e'₁ ≫ h := by
      rw [reassoc_of% hm, hWu, Category.assoc]
    have hΘ₁ := isEquivariant_restrictTwice hF hWu hm hw hΘ
    -- the neighbourhood of the point of `W₁`
    let V' := pullback bl v
    let vl : V' ⟶ Wl := pullback.fst bl v
    let bv : V' ⟶ V := pullback.snd bl v
    have hvl : vl ≫ bl = bv ≫ v := pullback.condition
    let jk : (((ξ' ≫ gW).affineEtaleNbhdPullbackDiagram i).obj k) ⟶ Wk := nbhdFst i k
    let jl : ((ξ'.affineEtaleNbhdPullbackDiagram i'W).obj l) ⟶ Wl := nbhdFst i'W l
    have hjk : IsOpenImmersion jk := inferInstanceAs (IsOpenImmersion (pullback.fst k.nbhd.hom i))
    have hmj : m ≫ jk = jl ≫ bl := hmb
    let Uv := pullback jk v
    let Uv' := pullback jl vl
    let uv : Uv ⟶ _ := pullback.fst jk v
    let uv' : Uv' ⟶ _ := pullback.fst jl vl
    let mv : Uv' ⟶ Uv := pullback.lift (uv' ≫ m) (pullback.snd jl vl ≫ bv) (by
      rw [Category.assoc, hmj, pullback.condition_assoc, Category.assoc, hvl])
    have hmv₁ : mv ≫ uv = uv' ≫ m := pullback.lift_fst _ _ _
    have hmv₂ : mv ≫ pullback.snd jk v = pullback.snd jl vl ≫ bv := pullback.lift_snd _ _ _
    have hw' : mv ≫ uv ≫ nbhdSnd i k ≫ u = (uv' ≫ nbhdSnd i'W l ≫ u') ≫ e'₁ ≫ h := by
      rw [reassoc_of% hmv₁, hw]
      simp only [Category.assoc]
    have hΘ₂ := hΘ₁.restrict uv uv' mv hmv₁
    have hsq₁ : IsPullback (nbhdSnd i k ≫ u) jk U.ι (wk ≫ eW) :=
      (IsPullback.of_hasPullback k.nbhd.hom i).flip.paste_horiz (IsPullback.of_hasPullback U.ι eW)
    have hsq₂ : IsPullback (nbhdSnd i'W l ≫ u') jl f₁ (wl ≫ aW) :=
      (IsPullback.of_hasPullback l.nbhd.hom i'W).flip.paste_horiz (IsPullback.of_hasPullback f₁ aW)
    have hsq₃ : IsPullback (uv ≫ nbhdSnd i k ≫ u) (pullback.snd jk v) U.ι (v ≫ wk ≫ eW) :=
      (IsPullback.of_hasPullback jk v).paste_horiz hsq₁
    have hsq₄ : IsPullback (uv' ≫ nbhdSnd i'W l ≫ u') (pullback.snd jl vl) f₁ (vl ≫ wl ≫ aW) :=
      (IsPullback.of_hasPullback jl vl).paste_horiz hsq₂
    let P₁ : Torsor _ (restrictGroup F (nbhdSnd i k ≫ u)) := P.ofGroupHom (restrictGroupComp F u (nbhdSnd i k)).hom
    let P₂ : Torsor Uv.smallEtaleTopology (restrictGroup F (uv ≫ nbhdSnd i k ≫ u)) :=
      (etaleRestrictTorsor uv P₁).ofGroupHom (restrictGroupComp F (nbhdSnd i k ≫ u) uv).hom
    have hbk : b ≫ k.nbhd.hom = l.nbhd.hom ≫ gW := hb
    refine ⟨V, Uv, v ≫ wk ≫ eW, inferInstance, uv ≫ nbhdSnd i k ≫ u, inferInstance, pullback.snd jk v, inferInstance, hsq₃, P₂, ?_,
      V', Uv', vl ≫ wl ≫ aW, inferInstance, bv, ?_, uv' ≫ nbhdSnd i'W l ≫ u', inferInstance, pullback.snd jl vl, hsq₄, mv, hmv₂, hw',
      ?_, nonempty_torsorInverseImageMap_of_two_steps hF hw hmv₁ hw' _ hΘ₂⟩
    · -- tameness
      refine IsTameOn.of_iso (A := (etalePullback uv).obj P.toSheaf) ((Scheme.etalePullbackIsoRestrict uv).app P.toSheaf) ?_
      refine IsTamelyRamifiedSheaf.congr ?_ ?_ hVt
      · simp only [Category.assoc, wk]
        rfl
      · rw [← hYW]
        ext z
        change eW (wk (v z)) ∈ Y ↔ (v ≫ wk ≫ eW) z ∈ Y
        rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply]
    · rw [← reassoc_of% hvl]
      change vl ≫ b ≫ k.nbhd.hom ≫ eW = _
      rw [reassoc_of% hbk, hgW]
      simp only [Category.assoc, wl]
    · -- the point
      have hlz : l.point.left ≫ bl = z₀ ≫ v := hbp.trans hz₀.symm
      let z₁ : Spec (.of _) ⟶ V' := pullback.lift l.point.left z₀ hlz
      have hz₁ : z₁ ≫ vl = l.point.left := pullback.lift_fst _ _ _
      have hlp : l.point.left ≫ wl = ξ' := Over.w l.point
      refine ⟨z₁ (IsLocalRing.closedPoint _), ?_⟩
      have hξz : ξ' (IsLocalRing.closedPoint _) = w₁ := (ξ'.apply_eq_imagePoint _).trans hξ'
      have hz₂ : (z₁ ≫ vl ≫ wl ≫ aW) (IsLocalRing.closedPoint _) = y' := by
        rw [reassoc_of% hz₁, reassoc_of% hlp, Scheme.Hom.comp_apply, hξz, hw₁]
      rw [← Scheme.Hom.comp_apply]
      exact hz₂

end Main

end SGA.SGA1.ExposeXIII
