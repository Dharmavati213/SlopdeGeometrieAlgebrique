/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeX.CurveCharZero
import SGA.SGA1.ExposeXI.ProjectiveSpaceSimplyConnected
import SGA.SGA1.ExposeXI.RationalVarieties
import SGA.SGA1.ExposeXI.ZariskiExample

/-!
# SGA 1, XI.3 and X.2.5: Zariski's example over the affine line

* `isSimplyConnected_fibre_and_not_isSimplyConnected_specialFibre`: X.2.5, the case where `f` is flat. If
  `V'` is simply connected, so are the geometric fibres of `f` where `t` is not zero, but not the fibre
  where `t = 0`.
* `zariskiExample`: the results of XI.3 on Zariski's example, for `R = k[t]`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Polynomial

namespace SGA.SGA1.ExposeXI.ZariskiExample

open ExposeV FreeProduct KummerAction

/-- A nonempty scheme that is proper over an algebraically closed field has a rational point. -/
lemma exists_rationalPoint {K : Type u} [Field K] [IsAlgClosed K] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of K)) [IsProper s] [Nonempty X] : Nonempty (Spec (.of K) ⟶ X) := by
  have hc : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace s
  obtain ⟨x, -, hx⟩ := (isClosed_univ (X := X)).exists_closed_singleton Set.univ_nonempty
  exact ⟨pointOfClosedPoint s x hx⟩

/-- X.1.8 for simply connected schemes: a simply connected proper scheme over an algebraically closed
field stays simply connected when the field is extended. -/
lemma isSimplyConnected_pullback {k K : Type u} [Field k] [IsAlgClosed k] [Field K] [IsAlgClosed K]
    [Algebra k K] {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) [IsProper s] (hX : IsSimplyConnected X) :
    IsSimplyConnected (pullback s (Spec.map (CommRingCat.ofHom (algebraMap k K)))) := by
  have hcon : ConnectedSpace X := hX.1
  have : GeometricallyConnected s := geometricallyConnected_of_isAlgClosed s
  have hP : ConnectedSpace ↥(pullback s (Spec.map (CommRingCat.ofHom (algebraMap k K)))) :=
    GeometricallyConnected.geometrically_connectedSpace (f := s) _ _ _ (IsPullback.of_hasPullback _ _)
  have hne : Nonempty X := hcon.toNonempty
  have hneP := hP.toNonempty
  obtain ⟨x⟩ := exists_rationalPoint s
  obtain ⟨y⟩ := exists_rationalPoint
    (pullback.snd s (Spec.map (CommRingCat.ofHom (algebraMap k K))))
  obtain ⟨E⟩ := ExposeX.nonempty_continuousMulEquiv_pullback k K s (Ω₀ := k) x (Ω := K) y
  have hx := (isSimplyConnected_iff_subsingleton k x).mp hX
  exact (isSimplyConnected_iff_subsingleton K y).mpr E.toEquiv.subsingleton

variable {k : Type u} [Field k] {V' V : Scheme.{u}} {v : V ⟶ Spec (.of k)} {q : V' ⟶ V}
  {R : Type u} [CommRing R] [Algebra k R] {n : ℕ} {t : R}
  {T : rootsOfUnity n k → (V' ⟶ V')} (hT : IsRightAction T) (hTq : ∀ ζ, T ζ ≫ q = q)
  [NeZero n] [IsFinite q]

include hT in
/-- X.2.5, the example where `f` is flat. Let `f : X ⟶ Spec R` be as in Zariski's example, with `V'`
simply connected. The geometric fibres of `f` over the points where `t` is not zero are simply
connected; the fibre over a rational point where `t = 0` is not. So no homomorphism from the first
fundamental group to the second is surjective, although `f` is proper and flat with geometrically
connected fibres.

SGA says only that such examples exist. That `X` is smooth over `k` for `R = k[t]` is in
`zariskiExample`. -/
theorem isSimplyConnected_fibre_and_not_isSimplyConnected_specialFibre [IsAlgClosed k]
    [NeZero (n : k)] [IsProper v] [Nontrivial (rootsOfUnity n k)] (hV' : IsSimplyConnected V')
    (hfree : ∀ x ζ, ζ ∈ inertiaGroup T x → ζ = 1) (hsec : ∀ U, SectionsAreInvariant T q hTq U)
    (hq : IsQuotient T q) (ε : R →ₐ[k] k) (hε : ε t = 0) :
    (∀ (K : Type u) [Field K] [IsAlgClosed K] (τ : R →+* K), τ t ≠ 0 →
      IsSimplyConnected (pullback (toSpec v R t hTq) (Spec.map (CommRingCat.ofHom τ)))) ∧
    ¬ IsSimplyConnected (pullback (toSpec v R t hTq) (Spec.map (CommRingCat.ofHom (ε : R →+* k)))) := by
  have hcon : ConnectedSpace V' := hV'.1
  refine ⟨fun K _ _ τ hτ ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨⟨e⟩, -⟩ := exists_isIso_and_section (v := v) hT hTq hfree τ hτ
    refine ProjectiveSpace.isSimplyConnected_of_iso e.symm ?_
    letI : Algebra k K := (τ.comp (algebraMap k R)).toAlgebra
    exact isSimplyConnected_pullback (K := K) (q ≫ v) hV'
  · let β : Spec (.of k) ⟶ Spec (.of R) := Spec.map (CommRingCat.ofHom (ε : R →+* k))
    let c := coveringMap v R t hTq
    have hc : Etale c := etale_coveringMap (v := v) hT hTq hfree
    let j : V ⟶ pullback (toSpec v R t hTq) β := pullback.lift (specialFibre hTq ε hε hq) v
      (specialFibre_toSpec hTq ε hε hq)
    have hj : j ≫ pullback.fst _ _ = specialFibre hTq ε hε hq := pullback.lift_fst _ _ _
    have hcs : Surjective c := surjective_proj hT hTq (isRightAction_act n t) (act_cover n t)
    -- a section of the covering over the special fibre
    obtain ⟨s, hs⟩ : ∃ s : pullback (toSpec v R t hTq) β ⟶ pullback c (pullback.fst _ _),
        s ≫ pullback.snd _ _ = 𝟙 _ := by
      let F := pullback (toSpec v R t hTq) β
      have hF : ConnectedSpace F := h.1
      have hFn : Nonempty F := hF.toNonempty
      have hp : IsProper (toSpec v R t hTq) := isProper_toSpec hT hTq hfree
      obtain ⟨x⟩ := exists_rationalPoint (pullback.snd (toSpec v R t hTq) β)
      let d : pullback c (pullback.fst (toSpec v R t hTq) β) ⟶ F := pullback.snd _ _
      obtain ⟨z₀, -⟩ := d.surjective (x default)
      let Z : ExposeV.FEt F := MorphismProperty.Over.mk ⊤ d ⟨inferInstance, inferInstance⟩
      obtain ⟨z⟩ : Nonempty ((ExposeV.FEt.fiber k x).obj Z) :=
        (PreGaloisCategory.not_initial_iff_fiber_nonempty (ExposeV.FEt.fiber k x) Z).mp
          ((ExposeV.FEt.nonempty_left_iff_not_isInitial Z).mp ⟨z₀⟩)
      obtain ⟨A, hA, ⟨i⟩⟩ := exists_hom_of_isSimplyConnected h k x Z z
      have hi : i.left ≫ d = A.hom := MorphismProperty.Over.w i
      let a : F ⟶ A.left := inv A.hom
      let i' : A.left ⟶ pullback c (pullback.fst (toSpec v R t hTq) β) := i.left
      have ha : a ≫ A.hom = 𝟙 F := IsIso.inv_hom_id A.hom
      have hi' : i' ≫ d = A.hom := hi
      refine ⟨a ≫ i', ?_⟩
      exact (Category.assoc a i' d).trans ((congrArg (a ≫ ·) hi').trans ha)
    refine not_exists_section_specialFibre (v := v) hT hTq ε hε hq hfree hsec
      ⟨j ≫ s ≫ pullback.fst _ _, ?_⟩
    rw [Category.assoc, Category.assoc, pullback.condition, reassoc_of% hs, hj]

section Line

variable (k n) in
lemma eval₂_expand : eval₂ (expand k n : k[X] →+* k[X]) Polynomial.X
    (Polynomial.X ^ n - C Polynomial.X : k[X][X]) = 0 := by
  simp

variable (k n) in
/-- The homomorphism from `k[t][s]/(sⁿ - t)` to `k[s]`. -/
noncomputable def kummerLineHom : KummerAlgebra k[X] n (Polynomial.X : k[X]) →ₐ[k] k[X] :=
  { AdjoinRoot.lift (expand k n : k[X] →+* k[X]) Polynomial.X (eval₂_expand k n) with
    commutes' := fun c ↦ (AdjoinRoot.lift_of (eval₂_expand k n)).trans (expand_C n c) }

lemma kummerLineHom_root : kummerLineHom k n (AdjoinRoot.root _) = Polynomial.X :=
  AdjoinRoot.lift_root (eval₂_expand k n)

lemma kummerLineHom_of (f : k[X]) : kummerLineHom k n (AdjoinRoot.of _ f) = expand k n f :=
  AdjoinRoot.lift_of (eval₂_expand k n)

variable (k n) in
/-- `k[t][s]/(sⁿ - t)` is the polynomial ring `k[s]`. -/
noncomputable def kummerLineEquiv : KummerAlgebra k[X] n (Polynomial.X : k[X]) ≃ₐ[k] k[X] :=
  AlgEquiv.ofAlgHom (kummerLineHom k n) (aeval (AdjoinRoot.root _))
    (by
      ext
      rw [AlgHom.comp_apply, aeval_X, kummerLineHom_root]
      rfl)
    (by
      refine AlgHom.coe_ringHom_injective (AdjoinRoot.ringHom_ext ?_ ?_)
      · refine Polynomial.ringHom_ext (fun c ↦ ?_) ?_
        · change aeval _ (kummerLineHom k n (AdjoinRoot.of _ (C c))) = AdjoinRoot.of _ (C c)
          rw [kummerLineHom_of, expand_C, aeval_C]
          rfl
        · change aeval _ (kummerLineHom k n (AdjoinRoot.of _ Polynomial.X)) =
            AdjoinRoot.of _ Polynomial.X
          rw [kummerLineHom_of, expand_X, map_pow, aeval_X, Kummer.root_pow]
          rfl
      · change aeval _ (kummerLineHom k n (AdjoinRoot.root _)) = AdjoinRoot.root _
        rw [kummerLineHom_root, aeval_X])

variable (k n) in
/-- The covering `k[t][s]/(sⁿ - t)` of the line is connected. -/
instance connectedSpace_kummerLine :
    ConnectedSpace (Spec (.of (KummerAlgebra k[X] n (Polynomial.X : k[X])))) := by
  have : IsDomain (KummerAlgebra k[X] n (Polynomial.X : k[X])) :=
    (kummerLineEquiv k n).toMulEquiv.isDomain k[X]
  have h : IrreducibleSpace (PrimeSpectrum (KummerAlgebra k[X] n (Polynomial.X : k[X]))) :=
    inferInstance
  exact (inferInstance :
    ConnectedSpace (PrimeSpectrum (KummerAlgebra k[X] n (Polynomial.X : k[X]))))

variable (k n) in
/-- The covering `k[t][s]/(sⁿ - t)` of the line is smooth over `k`. -/
instance smooth_kummerLine : Smooth (cover k[X] n (Polynomial.X : k[X]) ≫ baseToSpec (k := k) k[X]) := by
  have h₀ : Algebra.Smooth k k[X] := ⟨inferInstance, inferInstance⟩
  have h₁ : Algebra.Smooth k (KummerAlgebra k[X] n (Polynomial.X : k[X])) :=
    Algebra.Smooth.of_equiv (kummerLineEquiv k n).symm
  rw [cover, baseToSpec, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  exact (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr (RingHom.smooth_algebraMap.mpr h₁)

include hT in
/-- **XI.3, Zariski's example.** Let `k` be algebraically closed, `n ≥ 2` not zero in `k`, `V` proper
over `k`, and `q : V' ⟶ V` a quotient by a free action of `μ_n(k)`, with `V'` connected. There are a
proper and flat morphism `f : X ⟶ Spec k[t]` with geometrically connected fibres, and a connected
étale covering `X' ⟶ X`, such that

* the covering has a section over every geometric fibre of `f` where `t` is not zero;
* it does not come from a covering of `Spec k[t]`; more precisely there is a morphism `V ⟶ X` into
  the fibre where `t = 0`, over which the covering is `V' ⟶ V`, so has no section;
* if `V'` is smooth over `k`, so is `X`.

So X.1.3, X.1.4 and X.2.4 are false if one replaces "separable" by "flat". SGA takes for `f` a rational
function on a surface, so that the base is the projective line. -/
theorem zariskiExample [IsAlgClosed k] [NeZero (n : k)] [IsProper v] [ConnectedSpace V']
    [Nontrivial (rootsOfUnity n k)] (hfree : ∀ x ζ, ζ ∈ inertiaGroup T x → ζ = 1)
    (hsec : ∀ U, SectionsAreInvariant T q hTq U) (hq : IsQuotient T q) :
    ∃ (X X' : Scheme.{u}) (f : X ⟶ Spec (.of k[X])) (c : X' ⟶ X) (j : V ⟶ X) (i : V' ⟶ X'),
      IsProper f ∧ Flat f ∧ GeometricallyConnected f ∧ IsFinite c ∧ Etale c ∧ Surjective c ∧
      ConnectedSpace X' ∧
      (∀ (K : Type u) [Field K] [IsAlgClosed K] (τ : k[X] →+* K), τ Polynomial.X ≠ 0 →
        ∃ s : pullback f (Spec.map (CommRingCat.ofHom τ)) ⟶ X', s ≫ c = pullback.fst _ _) ∧
      j ≫ f = v ≫ Spec.map (CommRingCat.ofHom ((aeval (0 : k) : k[X] →ₐ[k] k) : k[X] →+* k)) ∧
      IsPullback i q c j ∧ (¬ ∃ s : V ⟶ X', s ≫ c = j) ∧
      (¬ ∃ (Y' : Scheme.{u}) (y : Y' ⟶ Spec (.of k[X])) (_ : IsFinite y) (_ : Etale y)
        (φ : X' ≅ pullback y f), φ.hom ≫ pullback.snd _ _ = c) ∧
      (Smooth (q ≫ v) → Smooth (f ≫ baseToSpec (k := k) k[X])) := by
  have hε : (aeval (0 : k) : k[X] →ₐ[k] k) Polynomial.X = 0 := aeval_X 0
  obtain ⟨i, hi⟩ := exists_isPullback_specialFibre (v := v) hT hTq _ hε hq hfree hsec
  exact ⟨total v k[X] (Polynomial.X : k[X]) hTq, covering v q k[X] n (Polynomial.X : k[X]),
    toSpec v _ _ hTq, coveringMap v _ _ hTq, specialFibre hTq _ hε hq, i,
    isProper_toSpec hT hTq hfree, flat_toSpec hT hTq hfree, geometricallyConnected_toSpec hT hTq,
    isFinite_proj hTq (act_cover n _), etale_coveringMap hT hTq hfree,
    surjective_proj hT hTq (isRightAction_act n _) (act_cover n _), connectedSpace_covering,
    fun K _ _ τ hτ ↦ (exists_isIso_and_section hT hTq hfree τ hτ).2,
    specialFibre_toSpec hTq _ hε hq, hi,
    not_exists_section_specialFibre hT hTq _ hε hq hfree hsec,
    not_exists_iso_pullback hT hTq _ hε hq hfree hsec,
    fun _ ↦ smooth_toSpec_comp hT hTq hfree⟩

end Line

end SGA.SGA1.ExposeXI.ZariskiExample
