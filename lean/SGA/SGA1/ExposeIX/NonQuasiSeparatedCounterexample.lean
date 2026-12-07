/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Cohomology.GeometricConnectedness
import SGA.Foundations.Limits.SpreadingOutGluing
import Mathlib.Algebra.Field.ULift
import SGA.SGA1.ExposeIX.ExactSequence
import SGA.SGA1.ExposeV.ExactFunctors
import SGA.SGA1.ExposeIX.NonQuasiSeparatedRing
import SGA.SGA1.ExposeIX.TwistedCoverDomination
import StacksFrontier.AlgebraicGeometry.Variety.Geometrically.ConnectedPoint

/-!
# SGA 1, IX.6.1: `X₀` has to be quasi-separated

IX.6.1 says that `e → π₁(X̄₀) → π₁(X) → π₁(S)` is exact if `S` is the spectrum of an artinian local
ring and `X₀` is quasi-compact and geometrically connected. The proof uses that `X₀` is also
quasi-separated. Without it, `π₁(X̄₀) → π₁(X)` need not be injective:
`not_exactSequenceStatement`.

Let `k` be a finite field, `K` an algebraic closure of `k`, and `U` the spectrum of `Fan k K`:
infinitely many lines through one point. Let `V` be the complement of this point in `U`, and glue
two copies of `U` along `V`. The result `X` is quasi-compact and connected, and has a rational
point. Let `V_a` be the line with index `a ∈ K`. It is defined over `K`. So `V_a ×_k Spec K` is the
disjoint union of the part where the two images of `a` agree and the part where they differ. Glue
two copies of `U ×_k Spec K` with two more copies: exchange the sheets on the first part of every
line, and keep them on the second. This double covering of `X ×_k Spec K` is not dominated by the
inverse image of a covering of `X`, because a function on a covering of `U ×_k Spec K` that is
locally constant is defined over a finite extension of `k`.
-/

universe u

open CategoryTheory Limits TopologicalSpace AlgebraicGeometry PreGaloisCategory

namespace SGA.SGA1.ExposeIX

namespace Double

variable {U : Scheme.{u}} (V : U.Opens)

/-- Two copies of a scheme, glued along an open set. -/
noncomputable def double : Scheme.{u} := pushout V.ι V.ι

/-- The first copy. -/
noncomputable def inl : U ⟶ double V := pushout.inl _ _

/-- The second copy. -/
noncomputable def inr : U ⟶ double V := pushout.inr _ _

instance : IsOpenImmersion (inl V) :=
  inferInstanceAs (IsOpenImmersion (pushout.inl V.ι V.ι))

instance : IsOpenImmersion (inr V) :=
  inferInstanceAs (IsOpenImmersion (pushout.inr V.ι V.ι))

/-- The morphism that is the same on both copies. -/
noncomputable def desc {S : Scheme.{u}} (s : U ⟶ S) : double V ⟶ S := pushout.desc s s rfl

lemma inl_desc {S : Scheme.{u}} (s : U ⟶ S) : inl V ≫ desc V s = s := pushout.inl_desc _ _ _

lemma inr_desc {S : Scheme.{u}} (s : U ⟶ S) : inr V ≫ desc V s = s := pushout.inr_desc _ _ _

lemma condition : V.ι ≫ inl V = V.ι ≫ inr V := pushout.condition

lemma opensRange_sup : (inl V).opensRange ⊔ (inr V).opensRange = ⊤ :=
  top_le_iff.mp fun z _ ↦ Scheme.pushout_inl_or_inr V.ι V.ι z

lemma mem_of_inl_eq_inr {u v : U} (h : inl V u = inr V v) : u ∈ V := by
  obtain ⟨m, rfl, -⟩ := Scheme.exists_eq_of_pushout_inl_eq_inr V.ι V.ι h
  exact m.2

end Double

namespace FanScheme

open Double

variable (k K : Type u) [Field k] [Field K] [Algebra k K]

/-- The union of the lines, without the common point. -/
noncomputable def puncture : (Spec (.of (Fan k K))).Opens :=
  ⨆ a : K, PrimeSpectrum.basicOpen (Fan.x k a)

/-- The structure morphism of the fan. -/
noncomputable def fanToSpec : Spec (.of (Fan k K)) ⟶ Spec (.of k) :=
  Spec.map (CommRingCat.ofHom (algebraMap k (Fan k K)))

/-- Two copies of the fan, glued outside the common point of the lines. -/
noncomputable abbrev glued : Scheme.{u} := double (puncture k K)

/-- The structure morphism. -/
noncomputable abbrev toSpec : glued k K ⟶ Spec (.of k) := desc (puncture k K) (fanToSpec k K)

variable {K}

/-- The line with index `a`, without the common point, in the fan. -/
noncomputable def lineι (a : K) : Spec (.of (Fan.Line k a)) ⟶ Spec (.of (Fan k K)) :=
  Spec.map (CommRingCat.ofHom (algebraMap (Fan k K) (Fan.Line k a)))

instance (a : K) : IsOpenImmersion (lineι k a) :=
  Scheme.isOpenImmersion_SpecMap_localizationAway (R := .of (Fan k K)) (Fan.x k a)

lemma range_lineι (a : K) :
    Set.range (lineι k a) = (PrimeSpectrum.basicOpen (Fan.x k a)).carrier :=
  PrimeSpectrum.localization_away_comap_range (Fan.Line k a) (Fan.x k a)

/-- The line with index `a` is a scheme over `K`. -/
noncomputable def lineToSpec (a : K) : Spec (.of (Fan.Line k a)) ⟶ Spec (.of K) :=
  Spec.map (CommRingCat.ofHom (Fan.const k a))

/-- The point `1` of the line with index `a`. -/
noncomputable def linePt (a : K) : Spec (.of K) ⟶ Spec (.of (Fan.Line k a)) :=
  Spec.map (CommRingCat.ofHom (Fan.linePoint k a))

lemma linePt_lineToSpec (a : K) : linePt k a ≫ lineToSpec k a = 𝟙 _ := by
  rw [linePt, lineToSpec, ← Spec.map_comp, ← CommRingCat.ofHom_comp, Fan.linePoint_comp_const]
  exact Spec.map_id _

lemma lineToSpec_comp (a : K) :
    lineToSpec k a ≫ Spec.map (CommRingCat.ofHom (algebraMap k K)) =
      lineι k a ≫ fanToSpec k K := by
  rw [lineToSpec, lineι, fanToSpec, ← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
    ← CommRingCat.ofHom_comp, Fan.const_comp_algebraMap]

/-- The line with index `a`, without the common point, in the glued scheme. -/
noncomputable def lineToGlued (a : K) : Spec (.of (Fan.Line k a)) ⟶ glued k K :=
  lineι k a ≫ inl (puncture k K)

instance (a : K) : IsOpenImmersion (lineToGlued k a) := by
  unfold lineToGlued
  infer_instance

lemma lineToGlued_toSpec (a : K) : lineToGlued k a ≫ toSpec k K =
    lineToSpec k a ≫ Spec.map (CommRingCat.ofHom (algebraMap k K)) := by
  rw [lineToGlued, Category.assoc, inl_desc, lineToSpec_comp]

lemma lineι_mem (a : K) (z : Spec (.of (Fan.Line k a))) : lineι k a z ∈ puncture k K := by
  refine Opens.mem_iSup.mpr ⟨a, ?_⟩
  have : lineι k a z ∈ Set.range (lineι k a) := ⟨z, rfl⟩
  rw [range_lineι] at this
  exact this

lemma lineToGlued_eq (a : K) : lineToGlued k a = lineι k a ≫ inr (puncture k K) := by
  have hr : Set.range (lineι k a) ⊆ Set.range (puncture k K).ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨z, rfl⟩
    exact lineι_mem k a z
  rw [lineToGlued, ← IsOpenImmersion.lift_fac (puncture k K).ι (lineι k a) hr, Category.assoc,
    Category.assoc, condition (puncture k K)]

/-- The two copies of the fan meet in the union of the lines without the common point. -/
lemma exists_lineToGlued_eq {z : glued k K} (h₁ : z ∈ (inl (puncture k K)).opensRange)
    (h₂ : z ∈ (inr (puncture k K)).opensRange) :
    ∃ (a : K) (y : Spec (.of (Fan.Line k a))), lineToGlued k a y = z := by
  obtain ⟨u, rfl⟩ := h₁
  obtain ⟨v, hv⟩ := h₂
  obtain ⟨a, ha⟩ := Opens.mem_iSup.mp (mem_of_inl_eq_inr (puncture k K) hv.symm)
  obtain ⟨y, rfl⟩ : u ∈ Set.range (lineι k a) := by
    rw [range_lineι]
    exact ha
  exact ⟨a, y, by rw [lineToGlued, Scheme.Hom.comp_apply]⟩

/-- Different lines do not meet outside the common point. -/
lemma disjoint_lineToGlued {a b : K} (h : a ≠ b) :
    Disjoint (Set.range (lineToGlued k a)) (Set.range (lineToGlued k b)) := by
  rw [Set.disjoint_left]
  rintro _ ⟨y, rfl⟩ ⟨z, hz⟩
  rw [lineToGlued, lineToGlued, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply] at hz
  have h₁ := (inl (puncture k K)).isOpenEmbedding.injective hz
  have h₂ : lineι k a y ∈ PrimeSpectrum.basicOpen (Fan.x k a) := by
    have : lineι k a y ∈ Set.range (lineι k a) := ⟨y, rfl⟩
    rwa [range_lineι] at this
  have h₃ : lineι k a y ∈ PrimeSpectrum.basicOpen (Fan.x k b) := by
    have : lineι k b z ∈ Set.range (lineι k b) := ⟨z, rfl⟩
    rw [range_lineι, h₁] at this
    exact this
  have h₄ : lineι k a y ∈ PrimeSpectrum.basicOpen (Fan.x k a * Fan.x k b) := by
    rw [PrimeSpectrum.basicOpen_mul]
    exact ⟨h₂, h₃⟩
  rw [Fan.x_mul_x k h, PrimeSpectrum.basicOpen_zero] at h₄
  exact h₄

variable (K)

lemma connectedSpace_fan : ConnectedSpace (Spec (.of (Fan k K))) := by
  have : ConnectedSpace (PrimeSpectrum (Fan k K)) :=
    PrimeSpectrum.connectedSpace_iff_isIdempotentElem.mpr
      (Fan.eq_zero_or_one_of_isIdempotentElem k K)
  exact this

instance : CompactSpace (glued k K) := by
  rw [← isCompact_univ_iff]
  have h : (Set.univ : Set (glued k K)) = Set.range (inl (puncture k K)) ∪ Set.range (inr (puncture k K)) :=
    congrArg (fun U : (glued k K).Opens ↦ (U : Set (glued k K))) (opensRange_sup (puncture k K)).symm
  rw [h]
  exact (isCompact_range (inl (puncture k K)).continuous).union (isCompact_range (inr (puncture k K)).continuous)

instance : ConnectedSpace (glued k K) := by
  have := connectedSpace_fan k K
  rw [connectedSpace_iff_univ]
  have h : (Set.univ : Set (glued k K)) = Set.range (inl (puncture k K)) ∪ Set.range (inr (puncture k K)) :=
    congrArg (fun U : (glued k K).Opens ↦ (U : Set (glued k K))) (opensRange_sup (puncture k K)).symm
  rw [h]
  refine (isConnected_range (inl (puncture k K)).continuous).union ?_ (isConnected_range (inr (puncture k K)).continuous)
  let z : Spec (.of (Fan.Line k (0 : K))) := linePt k (0 : K) default
  refine ⟨lineToGlued k (0 : K) z, ⟨lineι k 0 z, ?_⟩, ⟨lineι k 0 z, ?_⟩⟩
  · rw [lineToGlued, Scheme.Hom.comp_apply]
  · rw [lineToGlued_eq, Scheme.Hom.comp_apply]

/-- The glued scheme is geometrically connected: it is connected and has a rational point. -/
instance geometricallyConnected_toSpec : GeometricallyConnected (toSpec k K) := by
  refine geometricallyConnected_of_connectedSpace_of_section (toSpec k K)
    (Spec.map (CommRingCat.ofHom (Fan.vertex k K : Fan k K →+* k)) ≫ inl (puncture k K)) ?_
  rw [Category.assoc, inl_desc, fanToSpec, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  have : (Fan.vertex k K : Fan k K →+* k).comp (algebraMap k (Fan k K)) = RingHom.id k :=
    (Fan.vertex k K).comp_algebraMap
  rw [this]
  exact Spec.map_id _

local notation "FEt" => (SGA.SGA1.ExposeV.finiteEtaleHom : MorphismProperty Scheme)

section Twist

variable {X' : Scheme.{u}} {p : X' ⟶ glued k K} {q : X' ⟶ Spec (.of K)}
  (h : IsPullback p q (toSpec k K) (Spec.map (CommRingCat.ofHom (algebraMap k K))))

include h in
/-- The parts `N₁`, `N₀` of the lines, where the two images of `a` agree or differ. -/
lemma exists_twist [Algebra.IsSeparable k K] : ∃ N₁ N₀ : X'.Opens, Disjoint N₁ N₀ ∧
    N₁ ⊔ N₀ = p ⁻¹ᵁ (inl (puncture k K)).opensRange ⊓ p ⁻¹ᵁ (inr (puncture k K)).opensRange ∧
    ∀ (a : K) (σ : K →+* K) (y : Spec (.of K) ⟶ X'), y ≫ p = linePt k a ≫ lineToGlued k a →
      y ≫ q = Spec.map (CommRingCat.ofHom σ) → (σ a = a → ∀ t, y t ∈ N₁) ∧
        (σ a ≠ a → ∀ t, y t ∈ N₀) := by
  let w (a : K) : pullback p (lineToGlued k a) ⟶ X' := pullback.fst _ _
  let α (a : K) : pullback p (lineToGlued k a) ⟶ Spec (.of K) := pullback.snd _ _ ≫ lineToSpec k a
  let β (a : K) : pullback p (lineToGlued k a) ⟶ Spec (.of K) := w a ≫ q
  have hαβ (a : K) : α a ≫ Spec.map (CommRingCat.ofHom (algebraMap k K)) =
      β a ≫ Spec.map (CommRingCat.ofHom (algebraMap k K)) := by
    rw [Category.assoc, Category.assoc, ← h.w, ← lineToGlued_toSpec, ← pullback.condition_assoc]
  have hsep (a : K) : IsSeparable k a := Algebra.IsSeparable.isSeparable k a
  choose W hW hW' using fun a ↦ exists_opens_compl_basicOpen_sub (α a) (β a) (hαβ a) a (hsep a)
  let D (a : K) : (pullback p (lineToGlued k a)).Opens :=
    (pullback p (lineToGlued k a)).basicOpen (pullElement (α a) a - pullElement (β a) a)
  have hw (a : K) (z) : p (w a z) ∈ Set.range (lineToGlued k a) := by
    rw [← Scheme.Hom.comp_apply, pullback.condition, Scheme.Hom.comp_apply]
    exact ⟨_, rfl⟩
  refine ⟨⨆ a, w a ''ᵁ W a, ⨆ a, w a ''ᵁ D a, ?_, ?_, fun a σ y hy hσ ↦ ?_⟩
  · refine disjoint_iff_inf_le.mpr ?_
    rintro z ⟨hz₁, hz₂⟩
    obtain ⟨a, z₁, hm₁, rfl⟩ := Opens.mem_iSup.mp hz₁
    obtain ⟨b, z₂, hm₂, e⟩ := Opens.mem_iSup.mp hz₂
    obtain rfl : a = b := by
      by_contra hne
      refine Set.disjoint_left.mp (disjoint_lineToGlued k hne) (hw a z₁) ?_
      have e' : w a z₁ = w b z₂ := e.symm
      rw [e']
      exact hw b z₂
    obtain rfl := (w a).isOpenEmbedding.injective e
    exact ((hW' a).le_bot ⟨hm₁, hm₂⟩ : z₂ ∈ (⊥ : (pullback p (lineToGlued k a)).Opens)).elim
  · refine le_antisymm (sup_le ?_ ?_) ?_
    · refine iSup_le fun a ↦ ?_
      rintro _ ⟨z, -, rfl⟩
      obtain ⟨y, hy⟩ := hw a z
      refine ⟨⟨lineι k a y, ?_⟩, ⟨lineι k a y, ?_⟩⟩
      · exact (Scheme.Hom.comp_apply _ _ _).symm.trans hy
      · refine (Scheme.Hom.comp_apply _ _ _).symm.trans (Eq.trans ?_ hy)
        rw [← lineToGlued_eq]
    · refine iSup_le fun a ↦ ?_
      rintro _ ⟨z, -, rfl⟩
      obtain ⟨y, hy⟩ := hw a z
      refine ⟨⟨lineι k a y, ?_⟩, ⟨lineι k a y, ?_⟩⟩
      · exact (Scheme.Hom.comp_apply _ _ _).symm.trans hy
      · refine (Scheme.Hom.comp_apply _ _ _).symm.trans (Eq.trans ?_ hy)
        rw [← lineToGlued_eq]
    · rintro z ⟨hz₁, hz₂⟩
      obtain ⟨a, y, hy⟩ := exists_lineToGlued_eq k hz₁ hz₂
      obtain ⟨z', hz', -⟩ := Scheme.Pullback.exists_preimage_pullback z y hy.symm
      have : z' ∈ W a ⊔ D a := by
        rw [hW a]
        trivial
      rcases this with hz | hz
      · exact Or.inl (Opens.mem_iSup.mpr ⟨a, z', hz, hz'⟩)
      · exact Or.inr (Opens.mem_iSup.mpr ⟨a, z', hz, hz'⟩)
  · let z : Spec (.of K) ⟶ pullback p (lineToGlued k a) := pullback.lift y (linePt k a) hy
    have hzw : z ≫ w a = y := pullback.lift_fst _ _ _
    have hα : z ≫ α a = 𝟙 _ := by
      rw [← Category.assoc, pullback.lift_snd, linePt_lineToSpec]
    have hβ : z ≫ β a = Spec.map (CommRingCat.ofHom σ) := by
      rw [← Category.assoc, hzw, hσ]
    have hval : z.appTop.hom (pullElement (α a) a - pullElement (β a) a) =
        pullElement (𝟙 (Spec (.of K))) (a - σ a) := by
      rw [map_sub, ← pullElement_comp, ← pullElement_comp, hα, hβ, pullElement_map, map_sub]
    have hpre : z ⁻¹ᵁ D a = (Spec (.of K)).basicOpen (pullElement (𝟙 (Spec (.of K))) (a - σ a)) := by
      rw [← hval]
      exact Scheme.preimage_basicOpen_top _ _
    have hyt (t) : y t = w a (z t) := by rw [← Scheme.Hom.comp_apply, hzw]
    refine ⟨fun hfix t ↦ ?_, fun hfix t ↦ ?_⟩
    · rw [hyt]
      refine Opens.mem_iSup.mpr ⟨a, z t, ?_, rfl⟩
      have : z t ∈ W a ⊔ D a := by
        rw [hW a]
        trivial
      refine this.resolve_right fun hz ↦ ?_
      have hz' : t ∈ z ⁻¹ᵁ D a := hz
      rw [hpre, hfix, sub_self, map_zero, Scheme.basicOpen_zero] at hz'
      exact hz'
    · rw [hyt]
      refine Opens.mem_iSup.mpr ⟨a, z t, ?_, rfl⟩
      change t ∈ z ⁻¹ᵁ D a
      rw [hpre, Scheme.basicOpen_of_isUnit _
        ((isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hfix.symm)).map _)]
      trivial

variable [IsAlgClosed K] [IsGalois k K] (hfin : ¬ FiniteDimensional k K)

include h hfin in
/-- There is a covering of `X ×_k Spec K`, such that no component of the inverse image of a covering
of `X` maps to it. -/
theorem exists_not_dominated [ConnectedSpace X'] : ∃ E : MorphismProperty.Over FEt ⊤ X',
    Nonempty E.left ∧ ∀ (Y : MorphismProperty.Over FEt ⊤ (glued k K))
      (Z : MorphismProperty.Over FEt ⊤ X')
      (i : Z ⟶ (MorphismProperty.Over.pullback FEt ⊤ p).obj Y) (_ : Z ⟶ E),
      Mono i → Nonempty Z.left → False := by
  obtain ⟨N₁, N₀, hd, hsup, hpts⟩ := exists_twist k K h
  have hcov : p ⁻¹ᵁ (inl (puncture k K)).opensRange ⊔ p ⁻¹ᵁ (inr (puncture k K)).opensRange = ⊤ := by
    rw [← Scheme.Hom.preimage_sup, opensRange_sup]
    rfl
  obtain ⟨E, π, A, A', B, B', hπ, hπ', hπ'', hA, dA, hB, dB, hN₀, hN₁⟩ :=
    exists_twistedDoubleCover _ _ N₁ N₀ hcov hd hsup
  have hne : Nonempty E := ⟨(π.surjective (Classical.arbitrary X')).choose⟩
  refine ⟨MorphismProperty.Over.mk ⊤ π ⟨hπ, hπ'⟩, hne, fun Y Z i g hi hZ ↦ ?_⟩
  -- points of the lines that are moved by an automorphism fixing a finite set
  have hpt : ∀ F : Finset K, ∃ (σ : K →+* K) (x x' : Spec (.of K) ⟶ X'), (∀ c ∈ F, σ c = c) ∧
      x ≫ p = x' ≫ p ∧ x ≫ q = 𝟙 _ ∧ x' ≫ q = Spec.map (CommRingCat.ofHom σ) ∧
      (∀ t, x t ∈ N₁) ∧ ∀ t, x' t ∈ N₀ := by
    intro F
    let l : IntermediateField k K := IntermediateField.adjoin k (F : Set K)
    have hl : FiniteDimensional k l :=
      IntermediateField.finiteDimensional_adjoin fun c _ ↦ Algebra.IsIntegral.isIntegral c
    obtain ⟨a, ha⟩ : ∃ a : K, a ∉ l := by
      by_contra! hcon
      refine hfin ?_
      have htop : l = ⊤ := top_le_iff.mp fun a _ ↦ hcon a
      rw [htop] at hl
      exact IntermediateField.topEquiv.toLinearEquiv.finiteDimensional
    obtain ⟨σ, hσ, hσa⟩ : ∃ σ ∈ l.fixingSubgroup, σ a ≠ a := by
      by_contra! hcon
      refine ha ?_
      rw [← InfiniteGalois.fixedField_fixingSubgroup l, IntermediateField.mem_fixedField_iff]
      exact hcon
    have hj (τ : K →ₐ[k] K) : Spec.map (CommRingCat.ofHom (τ : K →+* K)) ≫
        Spec.map (CommRingCat.ofHom (algebraMap k K)) =
        Spec.map (CommRingCat.ofHom (algebraMap k K)) := by
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, τ.comp_algebraMap]
    have hv : (linePt k a ≫ lineToGlued k a) ≫ toSpec k K =
        Spec.map (CommRingCat.ofHom (algebraMap k K)) := by
      rw [Category.assoc, lineToGlued_toSpec, ← Category.assoc, linePt_lineToSpec,
        Category.id_comp]
    let x : Spec (.of K) ⟶ X' := h.lift (linePt k a ≫ lineToGlued k a) (𝟙 _) (by
      rw [hv, Category.id_comp])
    let x' : Spec (.of K) ⟶ X' := h.lift (linePt k a ≫ lineToGlued k a)
      (Spec.map (CommRingCat.ofHom ((σ : K →ₐ[k] K) : K →+* K))) (by rw [hv, hj])
    have hx : x ≫ q = 𝟙 _ := h.lift_snd _ _ _
    have hx₁ : x ≫ q = Spec.map (CommRingCat.ofHom (RingHom.id K)) :=
      hx.trans (Spec.map_id _).symm
    refine ⟨((σ : K →ₐ[k] K) : K →+* K), x, x', fun c hc ↦ ?_, ?_, hx, h.lift_snd _ _ _,
      (hpts a (RingHom.id K) x (h.lift_fst _ _ _) hx₁).1 rfl,
      (hpts a _ x' (h.lift_fst _ _ _) (h.lift_snd _ _ _)).2 hσa⟩
    · exact (IntermediateField.mem_fixingSubgroup_iff _ _).mp hσ c
        (IntermediateField.subset_adjoin k _ hc)
    · rw [h.lift_fst, h.lift_fst]
  have : IsFinite Y.hom := Y.prop.1
  let b : ((MorphismProperty.Over.pullback FEt ⊤ p).obj Y).left ⟶ X' :=
    ((MorphismProperty.Over.pullback FEt ⊤ p).obj Y).hom
  let i' : Z.left ⟶ ((MorphismProperty.Over.pullback FEt ⊤ p).obj Y).left := i.left
  have : IsFinite b := ((MorphismProperty.Over.pullback FEt ⊤ p).obj Y).prop.1
  have : Etale b := ((MorphismProperty.Over.pullback FEt ⊤ p).obj Y).prop.2
  have hw : i' ≫ b = Z.hom := MorphismProperty.Over.w i
  have hwE : Etale (i' ≫ b) := by
    rw [hw]
    exact Z.prop.2
  have hwF : IsFinite (i' ≫ b) := by
    rw [hw]
    exact Z.prop.1
  have : Mono i' := inferInstanceAs
    (Mono ((MorphismProperty.Over.forget FEt ⊤ X' ⋙ Over.forget X').map i))
  have : Etale i' := Etale.of_comp i' b
  have : IsFinite i' := IsFinite.of_comp i' b
  have hoi : IsOpenImmersion i' := IsOpenImmersion.of_flat_of_mono _
  have hci : IsClosedImmersion i' := IsClosedImmersion.of_isPreimmersion _
    i'.isClosedMap.isClosed_range
  have hne' : Nonempty Z.left := hZ
  have hcon : PreconnectedSpace X' := inferInstance
  have hsurj : Surjective (i' ≫ b) := by
    have hcl : IsClopen (Set.range (i' ≫ b)) :=
      ⟨(i' ≫ b).isClosedMap.isClosed_range, (i' ≫ b).isOpenMap.isOpen_range⟩
    exact ⟨Set.range_eq_univ.mp ((isClopen_iff.mp hcl).resolve_left
      (Set.nonempty_iff_ne_empty.mp (Set.range_nonempty _)))⟩
  exact false_of_hom_twistedCover h (isAffineOpen_opensRange (inl (puncture k K)))
    (isAffineOpen_opensRange (inr (puncture k K))) hA dA hB dB hN₀ hN₁ (hsup ▸ le_sup_left) hpt Y.hom
    (b' := b) (IsPullback.of_hasPullback Y.hom p) i' g.left
    ((MorphismProperty.Over.w g).trans hw.symm)

end Twist

section ResidueField

variable (k : Type u) [Field k] (s : Spec (.of k))

instance isIso_fromSpecResidueField : IsIso ((Spec (.of k)).fromSpecResidueField s) := by
  have : Subsingleton (Spec (.of k)) := inferInstanceAs (Subsingleton (PrimeSpectrum k))
  have : IsClosedImmersion ((Spec (.of k)).fromSpecResidueField s) :=
    isClosed_singleton_iff_isClosedImmersion.mp (by
      rw [Set.subsingleton_univ.eq_singleton_of_mem (Set.mem_univ s) |>.symm]
      exact isClosed_univ)
  have : Surjective ((Spec (.of k)).fromSpecResidueField s) :=
    ⟨fun x ↦ ⟨Classical.arbitrary _, Subsingleton.elim _ _⟩⟩
  exact isIso_of_isClosedImmersion_of_surjective _

/-- The map from a field `k` to the residue field of the point of `Spec k`. -/
noncomputable def toResidueField : k →+* (Spec (.of k)).residueField s :=
  (Spec.preimage ((Spec (.of k)).fromSpecResidueField s)).hom

lemma map_toResidueField : Spec.map (CommRingCat.ofHom (toResidueField k s)) =
    (Spec (.of k)).fromSpecResidueField s :=
  Spec.map_preimage _

lemma bijective_toResidueField : Function.Bijective (toResidueField k s) := by
  have : IsIso (Spec.map (CommRingCat.ofHom (toResidueField k s))) := by
    rw [map_toResidueField]
    infer_instance
  have h : IsIso (CommRingCat.ofHom (toResidueField k s)) := by
    have : IsIso (Scheme.Spec.map (CommRingCat.ofHom (toResidueField k s)).op) := this
    have := isIso_of_reflects_iso (CommRingCat.ofHom (toResidueField k s)).op Scheme.Spec
    exact isIso_of_op _
  exact ConcreteCategory.bijective_of_isIso (CommRingCat.ofHom (toResidueField k s))

/-- An algebraic closure of the residue field, hence of `k`. -/
abbrev Closure : Type u := AlgebraicClosure ((Spec (.of k)).residueField s)

noncomputable instance : Algebra k (Closure k s) :=
  ((algebraMap ((Spec (.of k)).residueField s) (Closure k s)).comp (toResidueField k s)).toAlgebra

instance : Algebra.IsIntegral k (Closure k s) := ⟨fun x ↦ by
  have hx : IsIntegral ((Spec (.of k)).residueField s) x := Algebra.IsIntegral.isIntegral x
  obtain ⟨P, hP, hPx⟩ := hx
  let e : k ≃+* (Spec (.of k)).residueField s :=
    RingEquiv.ofBijective _ (bijective_toResidueField k s)
  refine ⟨P.map (e.symm : (Spec (.of k)).residueField s →+* k), hP.map _, ?_⟩
  rw [Polynomial.eval₂_map]
  have he : ((algebraMap k (Closure k s)).comp (e.symm : (Spec (.of k)).residueField s →+* k)) =
      algebraMap ((Spec (.of k)).residueField s) (Closure k s) := by
    ext c
    exact congrArg (algebraMap ((Spec (.of k)).residueField s) (Closure k s)) (e.apply_symm_apply c)
  rw [he]
  exact hPx⟩

variable {X : Scheme.{u}} (f : X ⟶ Spec (.of k))

/-- The geometric fibre is the base change to the algebraic closure. -/
lemma isPullback_geometricFiberι : IsPullback (geometricFiberι f s) (pullback.snd _ _) f
    (Spec.map (CommRingCat.ofHom (algebraMap k (Closure k s)))) := by
  have e : Spec.map (CommRingCat.ofHom (algebraMap k (Closure k s))) =
      Spec.map (CommRingCat.ofHom (algebraMap ((Spec (.of k)).residueField s) (Closure k s))) ≫
        (Spec (.of k)).fromSpecResidueField s := by
    rw [← map_toResidueField, ← Spec.map_comp]
    rfl
  rw [e]
  exact (IsPullback.of_hasPullback (f.fiberToSpecResidueField s)
    (Spec.map (CommRingCat.ofHom (algebraMap ((Spec (.of k)).residueField s) (Closure k s))))).paste_horiz
      (IsPullback.of_hasPullback f ((Spec (.of k)).fromSpecResidueField s))

lemma compactSpace_fiber [CompactSpace X] : CompactSpace (f.fiber s) := by
  have : IsIso (f.fiberι s) := inferInstanceAs (IsIso (pullback.fst f _))
  exact (Scheme.homeoOfIso (asIso (f.fiberι s))).symm.compactSpace

end ResidueField

/-- **IX.6.1 is false if `X₀` is not quasi-separated**, over a finite field. There is a quasi-compact
and geometrically connected scheme `X` over a finite field `k` such that `π₁(X ⊗ k̄) → π₁(X)` is not
injective. -/
theorem exists_not_injective (k : Type u) [Field k] [Finite k] (s : Spec (.of k)) :
    ∃ (X : Scheme.{u}) (f : X ⟶ Spec (.of k)), CompactSpace X ∧ GeometricallyConnected f ∧
      ∃ (F : MorphismProperty.Over FEt ⊤ (geometricFiber f s) ⥤ FintypeCat.{u})
        (_ : FiberFunctor F)
        (_ : FiberFunctor (MorphismProperty.Over.pullback FEt ⊤ (geometricFiberι f s) ⋙ F))
        (_ : FiberFunctor (MorphismProperty.Over.pullback FEt ⊤ f ⋙
          MorphismProperty.Over.pullback FEt ⊤ (geometricFiberι f s) ⋙ F)),
        ¬ Function.Injective (autMap (MorphismProperty.Over.pullback FEt ⊤
          (geometricFiberι f s)) F) := by
  let K := Closure k s
  have hperf : PerfectField k := inferInstance
  have hnor : Normal k K := normal_iff.mpr fun x ↦
    ⟨Algebra.IsIntegral.isIntegral x, IsAlgClosed.splits _⟩
  have hgal : _root_.IsGalois k K := { __ := (inferInstance : Algebra.IsSeparable k K) }
  have hinf : Infinite K := IsAlgClosed.instInfinite
  have hfin : ¬ FiniteDimensional k K := fun h ↦ hinf.not_finite (Module.finite_of_finite k)
  let f : glued k K ⟶ Spec (.of k) := toSpec k K
  let p : geometricFiber f s ⟶ glued k K := geometricFiberι f s
  have h := isPullback_geometricFiberι k s f
  have hX' : ConnectedSpace (geometricFiber f s) :=
    (geometricallyConnected_toSpec k K).geometrically_connectedSpace _ _ _ h
  let x : Spec (.of K) ⟶ geometricFiber f s := h.lift
    (linePt k (0 : K) ≫ lineToGlued k (0 : K)) (𝟙 _) (by
      rw [Category.assoc, lineToGlued_toSpec, ← Category.assoc, linePt_lineToSpec])
  let F : MorphismProperty.Over FEt ⊤ (geometricFiber f s) ⥤ FintypeCat.{u} :=
    ExposeV.FEt.fiber K x
  have hF : FiberFunctor F := inferInstanceAs (FiberFunctor (ExposeV.FEt.fiber K x))
  have hF₁ : FiberFunctor (MorphismProperty.Over.pullback FEt ⊤ p ⋙ F) :=
    ExposeV.fiberFunctor_of_iso (ExposeV.FEt.pullbackFiberIso K p x).symm
  have hF₂ : FiberFunctor (MorphismProperty.Over.pullback FEt ⊤ f ⋙
      MorphismProperty.Over.pullback FEt ⊤ p ⋙ F) :=
    ExposeV.fiberFunctor_of_iso ((ExposeV.FEt.pullbackFiberIso K f (x ≫ p)).symm ≪≫
      Functor.isoWhiskerLeft (MorphismProperty.Over.pullback FEt ⊤ f)
        (ExposeV.FEt.pullbackFiberIso K p x).symm)
  refine ⟨glued k K, f, inferInstance, inferInstance, F, hF, hF₁, hF₂, fun hinj ↦ ?_⟩
  have := ExposeV.galoisCategory_of_fiberFunctor F
  have := ExposeV.galoisCategory_of_fiberFunctor (MorphismProperty.Over.pullback FEt ⊤ p ⋙ F)
  obtain ⟨E, ⟨e₀⟩, hE⟩ := exists_not_dominated k K h hfin
  -- a connected component of the covering
  obtain ⟨C, c, hC⟩ : ∃ (C : MorphismProperty.Over FEt ⊤ (geometricFiber f s)) (_ : C ⟶ E),
      IsConnected C := by
    obtain ⟨e⟩ : Nonempty (F.obj E) := (not_initial_iff_fiber_nonempty F E).mp
      ((ExposeV.FEt.nonempty_left_iff_not_isInitial (S := geometricFiber f s) E).mp ⟨e₀⟩)
    obtain ⟨C, c, -, -, hC, -⟩ := fiber_in_connected_component F E e
    exact ⟨C, c, hC⟩
  obtain ⟨Y, Z, i, g, hZ, hi⟩ := (ExposeV.injective_autWhiskerLeft_iff
    (MorphismProperty.Over.pullback FEt ⊤ p) F).mp hinj C hC
  have := connectedSpace_of_isConnected Z
  exact hE Y Z i (g ≫ c) hi inferInstance

end FanScheme

/-- **IX.6.1 is false if `X₀` is not quasi-separated.** `ExactSequenceStatement` is IX.6.1 with the
hypotheses printed in SGA: `X₀` is quasi-compact and geometrically connected. It is false. With the
hypothesis that `X₀` is quasi-separated it is true: `exactSequence_of_quasiSeparatedSpace`. (SGA
uses this in the passage to the limit in the proof.) -/
theorem not_exactSequenceStatement : ¬ ExactSequenceStatement.{u} := by
  intro H
  obtain ⟨k, _, _⟩ : ∃ (k : Type u) (_ : Field k), Finite k := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact ⟨ULift.{u} (ZMod 2), inferInstance, inferInstance⟩
  let s : Spec (.of k) := (Classical.arbitrary (PrimeSpectrum k))
  obtain ⟨X, f, hX, hf, F, hF, hF₁, hF₂, hn⟩ := FanScheme.exists_not_injective k s
  exact hn (H (Spec (.of k)) X f s ⟨.of k, inferInstance,
    inferInstance, ⟨Iso.refl _⟩⟩ (FanScheme.compactSpace_fiber k s f)
    inferInstance F).1

end SGA.SGA1.ExposeIX
