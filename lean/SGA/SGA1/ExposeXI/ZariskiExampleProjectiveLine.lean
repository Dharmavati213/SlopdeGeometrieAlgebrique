/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXI.FermatHypersurfaceSmooth
import SGA.SGA1.ExposeXI.ProjectiveLinePowerMap

/-!
# SGA 1, XI.3: Zariski's example over the projective line

Let `k` be an algebraically closed field, `n` an integer that is not zero in `k`, and `V' ⟶ V` a quotient by a
free action of `μ_n(k)`, where `V` is proper over `k` and `V'` is connected. The group `μ_n(k)` also acts on
the projective line, by `z ↦ ζ z`. Let `X` be the quotient of `V' × ℙ¹` by the action on both factors. The map
`z ↦ zⁿ` gives a morphism `f : X ⟶ ℙ¹`.

* `zariskiExample_projectiveLine`: `f` is proper and flat, with geometrically connected fibres. The covering
  `V' × ℙ¹ ⟶ X` has a section over every geometric fibre of `f` off `0` and `∞`, but it does not come from a
  covering of `ℙ¹`.
* `fermatCurve_zariskiExample`: for the Fermat curve `x₀ⁿ + x₁ⁿ + x₂ⁿ = 0`, `n ≥ 3` a prime number, `X` is a
  smooth proper surface.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry MvPolynomial

noncomputable section

namespace SGA.SGA1.ExposeXI.ZariskiExampleProjectiveLine

open ExposeV FreeProduct
open CuspidalCubic (vs vt LGr line)
open LinePower (powLine)

section General

variable {k : Type u} [Field k] {G : Type*} [Group G] {V' V W B : Scheme.{u}} {v : V ⟶ Spec (.of k)}
  {b : B ⟶ Spec (.of k)} {q : V' ⟶ V} {w : W ⟶ B} {T : G → (V' ⟶ V')} {R : G → (W ⟶ W)}
  (hT : IsRightAction T) (hTq : ∀ g, T g ≫ q = q) (hR : IsRightAction R) (hRw : ∀ g, R g ≫ w = w)
  [Finite G] [IsFinite q] [IsFinite w] (s₀ : Spec (.of k) ⟶ W) (hs₀ : s₀ ≫ w ≫ b = 𝟙 _)
  (hs₀R : ∀ g, s₀ ≫ R g = s₀) (hq : IsQuotient T q)

include hT hR in
/-- The covering `V' × W ⟶ X` has no section over the fibre at a point of `W` that is fixed by the group. -/
theorem not_exists_section_special [ConnectedSpace V'] [Nontrivial G]
    (hfree : ∀ x g, g ∈ inertiaGroup T x → g = 1) (hsec : ∀ U, SectionsAreInvariant T q hTq U) :
    ¬ ∃ s : V ⟶ prod v b q w, s ≫ proj v b hTq hRw = special v b hTq hRw s₀ hs₀ hs₀R hq := by
  rintro ⟨s, hs⟩
  have hi := isPullback_special (v := v) (b := b) hT hTq hR hRw s₀ hs₀ hs₀R hq hfree hsec
  exact not_exists_section hT hTq hfree hsec ⟨hi.lift s (𝟙 V) (by rw [hs, Category.id_comp]),
    hi.lift_snd _ _ _⟩

include hT hR hs₀ hs₀R hq in
/-- The covering `V' × W ⟶ X` does not come from a covering of `B`, if `W` has a point that is fixed by the
group. -/
theorem not_exists_iso_pullback [IsSepClosed k] [ConnectedSpace V'] [Nontrivial G]
    (hfree : ∀ x g, g ∈ inertiaGroup T x → g = 1) (hsec : ∀ U, SectionsAreInvariant T q hTq U) :
    ¬ ∃ (Y' : Scheme.{u}) (y : Y' ⟶ B) (_ : IsFinite y) (_ : Etale y)
      (φ : prod v b q w ≅ pullback y (toBase v b hTq hRw)),
      φ.hom ≫ pullback.snd _ _ = proj v b hTq hRw := by
  rintro ⟨Y', y, _, _, φ, hφ⟩
  let β : Spec (.of k) ⟶ B := s₀ ≫ w
  let V₀ := special v b hTq hRw s₀ hs₀ hs₀R hq
  have hV₀ : V₀ ≫ toBase v b hTq hRw = v ≫ β := special_toBase hTq hRw s₀ hs₀ hs₀R hq
  have hi := isPullback_special (v := v) (b := b) hT hTq hR hRw s₀ hs₀ hs₀R hq hfree hsec
  let i : V' ⟶ prod v b q w := specialCover v b q w s₀ hs₀
  have hiw : i ≫ proj v b hTq hRw = q ≫ V₀ := hi.w
  -- a point of `Y'` over the image of `s₀`
  obtain ⟨z⟩ : Nonempty ↥(pullback y β) := by
    obtain ⟨x'⟩ : Nonempty V' := ConnectedSpace.toNonempty
    let y' : Y' := pullback.fst y _ (φ.hom (i x'))
    have h₁ : y y' = β ((q ≫ v) x') := by
      have h : i ≫ φ.hom ≫ pullback.fst _ _ ≫ y = q ≫ v ≫ β := by
        rw [pullback.condition, reassoc_of% hφ, reassoc_of% hiw, hV₀]
      have h₂ := congr($h x')
      simpa only [Scheme.Hom.comp_apply] using h₂
    exact ⟨(Scheme.Pullback.exists_preimage_pullback (f := y) (g := β) y' _ h₁).choose⟩
  obtain ⟨σ, hσ, -⟩ := Scheme.exists_fac_of_etale_of_isSepClosed (pullback.snd y β) (𝟙 _) z
    (Subsingleton.elim (α := PrimeSpectrum k) _ _)
  have hσ' : (σ ≫ pullback.fst y β) ≫ y = β := by
    rw [Category.assoc, pullback.condition, reassoc_of% hσ]
  refine not_exists_section_special (v := v) (b := b) hT hTq hR hRw s₀ hs₀ hs₀R hq hfree hsec
    ⟨pullback.lift (v ≫ σ ≫ pullback.fst y β) V₀ ?_ ≫ φ.inv, ?_⟩
  · rw [Category.assoc, hσ', hV₀]
  · rw [← hφ, Category.assoc, Iso.inv_hom_id_assoc, pullback.lift_snd]

include hT hR in
/-- The fibre of `X` at a geometric point over which `W ⟶ B` is étale with a free action is `V'`, and the
covering has a section over it. -/
theorem exists_iso_and_section [Surjective w] (hfree : ∀ x g, g ∈ inertiaGroup T x → g = 1)
    (htrans : ∀ (Ω : Type u) [Field Ω] (z z' : Spec (.of Ω) ⟶ W),
      z ≫ w = z' ≫ w → ∃ g, z ≫ R g = z')
    {K : Type u} [Field K] [IsAlgClosed K] (t : Spec (.of K) ⟶ B) [Etale (pullback.snd w t)]
    (hRfree : ∀ (Ω : Type u) [Field Ω] (z : Spec (.of Ω) ⟶ W) (κ : Spec (.of Ω) ⟶ Spec (.of K)) (g : G),
      z ≫ w = κ ≫ t → z ≫ R g = z → g = 1) :
    Nonempty (pullback (toBase v b hTq hRw) t ≅ pullback (q ≫ v) (t ≫ b)) ∧
      ∃ s : pullback (toBase v b hTq hRw) t ⟶ prod v b q w, s ≫ proj v b hTq hRw = pullback.fst _ _ := by
  obtain ⟨s, hs⟩ := exists_lift_of_isFinite w t
  have hiso := isIso_fibreMap (v := v) (b := b) hT hTq hR hRw t s hs hfree htrans fun Ω _ κ g h ↦
    hRfree Ω (κ ≫ s) κ g (by rw [Category.assoc, hs]) (by rw [Category.assoc, h])
  let e := asIso (fibreMap v b hTq hRw t s hs)
  have h₁ : s ≫ w ≫ b = t ≫ b := by rw [← Category.assoc, hs]
  refine ⟨⟨e.symm ≪≫ pullback.congrHom rfl h₁⟩, e.inv ≫ fibreCoverToProd v b q w s, ?_⟩
  rw [Category.assoc, Iso.inv_comp_eq]
  exact (fibreMap_fst hTq hRw t s hs).symm

omit [Group G] [Finite G] in
/-- The product of connected schemes over an algebraically closed field is connected. -/
lemma connectedSpace_prod [IsAlgClosed k] {Y Z : Scheme.{u}} (f : Y ⟶ Spec (.of k)) (g : Z ⟶ Spec (.of k))
    [ConnectedSpace Y] [ConnectedSpace Z] : ConnectedSpace ↥(pullback f g) := by
  have : GeometricallyConnected f := geometricallyConnected_of_isAlgClosed f
  have hG : GeometricallyConnected (pullback.snd f g) := inferInstance
  have hU : UniversallyOpen f := inferInstance
  have hO : UniversallyOpen (pullback.snd f g) := inferInstance
  exact GeometricallyConnected.connectedSpace (pullback.snd f g) (pullback.snd f g).isOpenMap

end General

section Line

variable {k : Type u} [Field k] {V' V : Scheme.{u}} {v : V ⟶ Spec (.of k)} {q : V' ⟶ V} {n : ℕ}
  {T : rootsOfUnity n k → (V' ⟶ V')} (hT : IsRightAction T) (hTq : ∀ ζ, T ζ ≫ q = q) [NeZero n] [IsFinite q]

include hT in
/-- **XI.3, Zariski's example over the projective line.** Let `k` be algebraically closed, `n ≥ 2` not zero in
`k`, `V` proper over `k`, and `q : V' ⟶ V` a quotient by a free action of `μ_n(k)`, with `V'` connected. There
are a proper and flat morphism `f : X ⟶ ℙ¹` with geometrically connected fibres, and a connected étale covering
`X' ⟶ X`, such that

* at every geometric point `t` of `ℙ¹` off `0` and `∞` the fibre of `f` is the base change of `V'`, and the
  covering has a section over it;
* there is a morphism `V ⟶ X` into the fibre at `0` over which the covering is `V' ⟶ V`, so has no section;
* the covering does not come from a covering of `ℙ¹`;
* if `V'` is smooth over `k`, so is `X`.

So X.1.3, X.1.4 and X.2.4 are false if one replaces "separable" by "flat". If `V'` is a smooth curve, `f` is a
morphism from a smooth proper surface to `ℙ¹`, as in SGA. SGA starts with a rational function on a surface
whose divisor is a multiple of `n`; our `X` is the quotient of `V' × ℙ¹` by the group `μ_n(k)`. -/
theorem zariskiExample_projectiveLine [IsAlgClosed k] [NeZero (n : k)] [IsProper v] [ConnectedSpace V']
    [Nontrivial (rootsOfUnity n k)] (hfree : ∀ x ζ, ζ ∈ inertiaGroup T x → ζ = 1)
    (hsec : ∀ U, SectionsAreInvariant T q hTq U) (hq : IsQuotient T q) :
    ∃ (X X' : Scheme.{u}) (f : X ⟶ line.{u} k) (c : X' ⟶ X) (j : V ⟶ X) (i : V' ⟶ X'),
      IsProper f ∧ Flat f ∧ GeometricallyConnected f ∧ IsFinite c ∧ Etale c ∧ Surjective c ∧
      ConnectedSpace X' ∧
      (∀ (K : Type u) [Field K] [IsAlgClosed K] (t : Spec (.of K) ⟶ line.{u} k),
        t default ∈ Proj.basicOpen (LGr.{u} k) (MvPolynomial.X vs) →
        t default ∈ Proj.basicOpen (LGr.{u} k) (MvPolynomial.X vt) →
        Nonempty (pullback f t ≅ pullback (q ≫ v) (t ≫ Proj.toSpecBase (LGr.{u} k))) ∧
        ∃ s : pullback f t ⟶ X', s ≫ c = pullback.fst _ _) ∧
      j ≫ f = v ≫ LinePower.zero k ∧
      IsPullback i q c j ∧ (¬ ∃ s : V ⟶ X', s ≫ c = j) ∧
      (¬ ∃ (Y' : Scheme.{u}) (y : Y' ⟶ line.{u} k) (_ : IsFinite y) (_ : Etale y)
        (φ : X' ≅ pullback y f), φ.hom ≫ pullback.snd _ _ = c) ∧
      (Smooth (q ≫ v) → Smooth (f ≫ Proj.toSpecBase (LGr.{u} k))) := by
  let b := Proj.toSpecBase (LGr.{u} k)
  let w := powLine.{u} k n
  have hR := LinePower.isRightAction_act (k := k) (n := n)
  have hRw := fun ζ ↦ LinePower.act_powLine (k := k) (n := n) ζ
  have hwb : w ≫ b = b := LinePower.powLine_toSpecBase k n
  have hs₀ : LinePower.zero k ≫ w ≫ b = 𝟙 _ := by rw [hwb, LinePower.zero_toSpecBase]
  have hs₀R := fun ζ ↦ LinePower.zero_act (k := k) (n := n) ζ
  have htrans (Ω : Type u) [Field Ω] (z z' : Spec (.of Ω) ⟶ line.{u} k) (h : z ≫ w = z' ≫ w) :
      ∃ g, z ≫ LinePower.act n g = z' := LinePower.exists_comp_act_eq z z' h
  have hgc : GeometricallyConnected (q ≫ v) := geometricallyConnected_of_isAlgClosed (q ≫ v)
  have hflat : Flat (q ≫ v) := inferInstance
  have hi := isPullback_special (v := v) (b := b) hT hTq hR hRw (LinePower.zero k) hs₀ hs₀R hq hfree hsec
  refine ⟨total v b hTq hRw, prod v b q w, toBase v b hTq hRw, proj v b hTq hRw,
    special v b hTq hRw (LinePower.zero k) hs₀ hs₀R hq, specialCover v b q w (LinePower.zero k) hs₀,
    isProper_toBase hT hTq hR hRw hfree, flat_toBase hT hTq hR hRw hfree,
    geometricallyConnected_toBase hT hTq hR hRw htrans, inferInstance, etale_proj hT hTq hR hRw hfree,
    surjective_proj hT hTq hR hRw, ?_, fun K _ _ t h₀ h₁ ↦ ?_, ?_, hi,
    not_exists_section_special hT hTq hR hRw _ hs₀ hs₀R hq hfree hsec,
    not_exists_iso_pullback hT hTq hR hRw _ hs₀ hs₀R hq hfree hsec, fun hsm ↦ ?_⟩
  · have hline : ConnectedSpace (line.{u} k) :=
      (ProjectiveSpace.isSimplyConnected_proj k CuspidalCubic.Two.{u}).1
    exact connectedSpace_prod (q ≫ v) (w ≫ b)
  · have hnK : (n : K) ≠ 0 := by
      let τ : k →+* K := (Spec.preimage (t ≫ b)).hom
      have h := (map_ne_zero_iff _ τ.injective).mpr (NeZero.ne (n : k))
      rwa [map_natCast] at h
    have := LinePower.etale_pullback_snd_powLine (n := n) hnK t h₀ h₁
    refine exists_iso_and_section hT hTq hR hRw hfree htrans t fun Ω _ z κ ζ hz hζ ↦ ?_
    have hmem (i : CuspidalCubic.Two.{u}) (hti : t default ∈ Proj.basicOpen (LGr.{u} k) (MvPolynomial.X i)) :
        z default ∈ Proj.basicOpen (LGr.{u} k) (MvPolynomial.X i) := by
      rw [← LinePower.powLine_preimage k n i]
      change (z ≫ w) default ∈ Proj.basicOpen (LGr.{u} k) (MvPolynomial.X i)
      rw [hz]
      change t (κ default) ∈ Proj.basicOpen (LGr.{u} k) (MvPolynomial.X i)
      rwa [Subsingleton.elim (κ default) default]
    exact LinePower.eq_one_of_comp_act_eq z (hmem _ h₀) (hmem _ h₁) ζ hζ
  · rw [special_toBase, LinePower.zero_powLine]
  · have : Smooth (w ≫ b) := by rw [hwb]; infer_instance
    exact smooth_toBase_comp hT hTq hR hRw hfree

end Line

section Fermat

open FermatHypersurface
open AlgebraicGeometry.ProjHypersurface (toSpec)

/-- XI.3, Zariski's example for a surface. Let `k` be algebraically closed and `n ≥ 3` a prime number that is
not zero in `k`. There are a smooth proper scheme `X` over `k` (a surface), a proper and flat morphism
`f : X ⟶ ℙ¹` with geometrically connected fibres, and a connected étale covering `X' ⟶ X` such that

* at every geometric point of `ℙ¹` off `0` and `∞` the fibre of `f` is the Fermat curve
  `x₀ⁿ + x₁ⁿ + x₂ⁿ = 0`, and the covering has a section over it;
* the covering has no section over the fibre at `0`;
* the covering does not come from a covering of `ℙ¹`.

SGA takes the quotient of the Fermat surface by `μ_n` and blows up a point. -/
theorem fermatCurve_zariskiExample {k : Type u} [Field k] [IsAlgClosed k] {n : ℕ} [Fact n.Prime]
    (hnk : (n : k) ≠ 0) (hn3 : 3 ≤ n) :
    ∃ (X X' : Scheme.{u}) (f : X ⟶ line.{u} k) (c : X' ⟶ X),
      IsProper f ∧ Flat f ∧ GeometricallyConnected f ∧ Smooth (f ≫ Proj.toSpecBase (LGr.{u} k)) ∧
      IsFinite c ∧ Etale c ∧ Surjective c ∧ ConnectedSpace X' ∧
      (∀ (K : Type u) [Field K] [IsAlgClosed K] (t : Spec (.of K) ⟶ line.{u} k),
        t default ∈ Proj.basicOpen (LGr.{u} k) (MvPolynomial.X vs) →
        t default ∈ Proj.basicOpen (LGr.{u} k) (MvPolynomial.X vt) →
        Nonempty (pullback f t ≅ pullback (toSpec (eqn k 3 n) (eqn_isHomogeneous k 3 n))
          (t ≫ Proj.toSpecBase (LGr.{u} k))) ∧
        ∃ s : pullback f t ⟶ X', s ≫ c = pullback.fst _ _) ∧
      (¬ ∃ s : pullback f (LinePower.zero k) ⟶ X', s ≫ c = pullback.fst _ _) ∧
      ¬ ∃ (Y' : Scheme.{u}) (y : Y' ⟶ line.{u} k) (_ : IsFinite y) (_ : Etale y)
        (φ : X' ≅ pullback y f), φ.hom ≫ pullback.snd _ _ = c := by
  obtain ⟨V, q, v, hTq, hfin, het, hsurj, hprop, hsm, hv, hsec, hq⟩ :=
    exists_quotient (k := k) (M := 3) hnk hn3
  have hn : n.Prime := Fact.out
  have : IsIntegral (hypersurface k 3 n) := isIntegral_hypersurface le_rfl hn.two_le hnk
  have : NeZero (n : k) := ⟨hnk⟩
  have : Nontrivial (_root_.rootsOfUnity n k) := by
    rw [← Finite.one_lt_card_iff_nontrivial, HasEnoughRootsOfUnity.natCard_rootsOfUnity]
    exact hn.one_lt
  obtain ⟨X, X', f, c, j, i, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ :=
    zariskiExample_projectiveLine (v := v) isRightAction_act hTq (act_free hn3) hsec hq
  refine ⟨X, X', f, c, h1, h2, h3, h13 (by rw [hv]; exact smooth_toSpec hnk), h4, h5, h6, h7,
    fun K _ _ t h₀ h₁ ↦ ?_, ?_, h12⟩
  · rw [← hv]
    exact h8 K t h₀ h₁
  · rintro ⟨s, hs⟩
    exact h11 ⟨pullback.lift j v h9 ≫ s, by rw [Category.assoc, hs, pullback.lift_fst]⟩

end Fermat

end SGA.SGA1.ExposeXI.ZariskiExampleProjectiveLine
