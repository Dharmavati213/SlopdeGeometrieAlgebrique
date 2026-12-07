/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA2.ExposeXII.CompleteIntersectionCohomology
import StacksFrontier.AlgebraicGeometry.PicardUFD.ProjectiveSpaceRigidity
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.TensorPowerPow
import StacksFrontier.AlgebraicGeometry.AmplePowers.TensorPowerAmple

/-!
# SGA 2, Exposé XII, 3.7: the Picard group of a complete intersection

SGA 2 XII.3.7: if `X` has dimension `≥ 3` and is a complete intersection in `ℙʳ_k`, then `Pic(X)` is
the free group on the class of `𝒪_X(1)`. This is `isPicardGenerator_of_isCompleteIntersectionIn`.

The proof is SGA's: cut with one hypersurface at a time, and apply XII.3.6 at each step. The
induction starts with `Pic(ℙʳ_k) = ℤ` ([Stacks, Tag 0BXJ]).
-/

universe u
open CategoryTheory Limits AlgebraicGeometry Opposite IsLocalRing MonoidalCategory
namespace SGA.SGA2.ExposeXII
open SGA.SGA2.ExposeX SGA.SGA2.ExposeXI
open Stacks.Divisors (twistPow)
open Stacks.Algebraization (tensorPowScheme)
open Stacks.AmpleProjectiveImmersion (projectiveSpaceTwistingSheaf)
open Stacks.AlgebraicGeometry.ProjTwistTensorPow (twistOver)

/-- The class of an invertible module in the Picard group. -/
noncomputable abbrev invertibleClass (X : Scheme.{u}) (L : X.Modules)
    [Stacks.Ample.IsInvertibleModule X L] : X.picardGroup :=
  X.picardClass L (Stacks.RelativeVeryAmple.stacksIsInvertible X L)

/-- The Picard group of `X` is free with basis the class of `L`. -/
def IsPicardGenerator (X : Scheme.{u}) (L : X.Modules) [Stacks.Ample.IsInvertibleModule X L] :
    Prop :=
  Function.Bijective fun m : ℤ ↦ m • invertibleClass X L

theorem schemePullbackClass_invertibleClass {X Y : Scheme.{u}} (g : X ⟶ Y) (L : Y.Modules)
    [Stacks.Ample.IsInvertibleModule Y L] :
    Stacks.Picard.schemePullbackClass g (invertibleClass Y L) =
      invertibleClass X ((Scheme.Modules.pullback g).obj L) :=
  Stacks.Picard.pullbackClass_classOf g.toLRSHom.toShHom L _

/-- If `Pic(Y) → Pic(X)` is bijective and `Pic(Y)` is free on `L`, then `Pic(X)` is free on the
inverse image of `L`. -/
theorem IsPicardGenerator.pullback {X Y : Scheme.{u}} (g : X ⟶ Y) {L : Y.Modules}
    [Stacks.Ample.IsInvertibleModule Y L] (h : IsPicardGenerator Y L)
    (hg : Function.Bijective (Stacks.Picard.schemePullbackClass g)) :
    IsPicardGenerator X ((Scheme.Modules.pullback g).obj L) := by
  refine (congrArg Function.Bijective (funext fun m ↦ ?_)).mp (hg.comp h)
  show Stacks.Picard.schemePullbackClassHom g (m • invertibleClass Y L) = _
  rw [map_zsmul]
  exact congrArg (m • ·) (schemePullbackClass_invertibleClass g L)

theorem invertibleClass_eq_of_iso {X : Scheme.{u}} {L M : X.Modules}
    [Stacks.Ample.IsInvertibleModule X L] [Stacks.Ample.IsInvertibleModule X M] (e : L ≅ M) :
    invertibleClass X L = invertibleClass X M :=
  (X.picardClass_eq_iff _ _ _ _).mpr ⟨e⟩

theorem bijective_schemePullbackClass_of_iso {X Y : Scheme.{u}} (e : X ≅ Y) :
    Function.Bijective (Stacks.Picard.schemePullbackClass e.hom) := by
  refine Function.bijective_iff_has_inverse.mpr ⟨Stacks.Picard.schemePullbackClass e.inv, ?_, ?_⟩
  · intro x
    rw [Stacks.Picard.schemePullbackClass_comp, e.inv_hom_id, Stacks.Picard.schemePullbackClass_id]
  · intro x
    rw [Stacks.Picard.schemePullbackClass_comp, e.hom_inv_id, Stacks.Picard.schemePullbackClass_id]

/-- The Picard group of `ℙʳ_k` is free on the class of `𝒪(1)`, for `r ≥ 1`. -/
theorem isPicardGenerator_projectiveSpace (k : Type u) [Field k] (r : ℕ) (hr : 0 < r) :
    IsPicardGenerator (projectiveSpaceOver r (Spec (CommRingCat.of k)))
      (projectiveSpaceTwistingSheaf r (Spec (CommRingCat.of k))) := by
  let φ := Stacks.ProjectiveCohomology.projModelIso k r
  have h1 := Stacks.PicardUFD.twistPicardHom_bijective_general k r hr
  have h2 : Function.Bijective (Stacks.Picard.schemePullbackClass φ.inv) :=
    bijective_schemePullbackClass_of_iso φ.symm
  let O1 : (AlgebraicGeometry.Proj (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) k)).Modules :=
    ProjectiveSpectrum.Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) k) 1
  have hinv : Stacks.Ample.IsInvertibleModule _ O1 :=
    Stacks.ProjectiveSpace.isInvertibleModule_twistingSheaf_homogeneousSubmodule k r 1
  have hO : IsPicardGenerator
      (AlgebraicGeometry.Proj (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) k)) O1 := by
    refine (congrArg Function.Bijective (funext fun m ↦ ?_)).mp h1
    show Stacks.PicardUFD.twistPicardHom k r m = m • Stacks.PicardUFD.twistPicardHom k r 1
    rw [← map_zsmul, smul_eq_mul, mul_one]
  have hX := hO.pullback φ.inv h2
  obtain ⟨e⟩ :=
    Stacks.ProjectiveCohomology.nonempty_projectiveTwistingSheaf_iso_pullback_projModelIso_inv k r 1
      (Stacks.AlgebraicGeometry.TwistChartLocality.hasPolyTwistTransport k r 1)
  have e' : projectiveSpaceTwistingSheaf r (Spec (CommRingCat.of k)) ≅
      (Scheme.Modules.pullback φ.inv).obj O1 := e
  have hc := invertibleClass_eq_of_iso e'
  unfold IsPicardGenerator at hX ⊢
  rw [hc]
  exact hX


/-- A positive power of an ample invertible module is ample. -/
theorem isAmple_tensorPowScheme {X : Scheme.{u}} (L : X.Modules)
    [Stacks.Ample.IsInvertibleModule X L] (hL : Stacks.Ample.IsAmple X L) (d : ℕ) (hd : 0 < d) :
    haveI := Stacks.Algebraization.isInvertibleModule_tensorPowScheme X L d
    Stacks.Ample.IsAmple X (tensorPowScheme X L d) := by
  have := Stacks.Algebraization.isInvertibleModule_tensorPowScheme X L d
  have e : tensorPowScheme X L d ≅ Stacks.Ample.tensorPowModule X L (d : ℤ) :=
    Stacks.PowerFamilyBridge.tensorPowerIsoTensorPow _ _ _ d
  have hM : Stacks.Ample.IsInvertibleModule X (Stacks.Ample.tensorPowModule X L (d : ℤ)) :=
    inferInstance
  exact (Stacks.RelativeVeryAmple.isAmple_congr _ _ e).mpr
    (Stacks.AmplePowers.isAmple_tensorPowModule_of_isAmple L d hd hL)

theorem bijective_schemePullbackClass_subschemeι_congr {X : Scheme.{u}} {I J : X.IdealSheafData}
    (h : I = J) (hI : Function.Bijective (Stacks.Picard.schemePullbackClass I.subschemeι)) :
    Function.Bijective (Stacks.Picard.schemePullbackClass J.subschemeι) := by
  subst h
  exact hI

theorem isZero_cohomologyOverField_subscheme_congr {k : Type u} [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of k)) {I J : X.IdealSheafData} (h : I = J) (M : X.Modules) (i : ℕ)
    (hI : IsZero (cohomologyOverField k (I.subschemeι ≫ f)
      ((Scheme.Modules.pullback I.subschemeι).obj M) i)) :
    IsZero (cohomologyOverField k (J.subschemeι ≫ f)
      ((Scheme.Modules.pullback J.subschemeι).obj M) i) := by
  subst h
  exact hI

/-- **XII.3.7, the induction step**: let `X` be a complete intersection of dimension `n + 1 ≥ 4`,
and let `X'` be the section of `X` by a hypersurface. Then `Pic(X) → Pic(X')` is bijective. -/
theorem IsGoodIntersection.bijective_schemePullbackClass {k : Type u} [Field k] {n : ℕ}
    {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of k)} {L : X.Modules}
    [Stacks.Ample.IsInvertibleModule X L] (h : IsGoodIntersection k (n + 1) X f L) (hn : 3 ≤ n)
    (d : ℕ) (hd : 0 < d) (t : Γ(tensorPowScheme X L d, ⊤))
    (ht : Mono (Stacks.EnriquesSeveriZariski.sectionHom (tensorPowScheme X L d) t)) :
    Function.Bijective (Stacks.Picard.schemePullbackClass
      (zeroScheme X (tensorPowScheme X L d) t).subschemeι) := by
  have := h.isProper
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have hinv := Stacks.Algebraization.isInvertibleModule_tensorPowScheme X L
  have hA : Stacks.Ample.IsAmple X (tensorPowScheme X L d) :=
    isAmple_tensorPowScheme L h.isAmple d hd
  have h' := h.cut d t ht
  have hvan (m i : ℕ) (h0 : 0 < i) (hi : i < n) :
      LayerCohomologyVanishes (zeroScheme X (tensorPowScheme X L d) t) m i := by
    refine (layerCohomologyVanishes_zeroScheme_iff (tensorPowScheme X L d) t k f ht m i).mpr ?_
    obtain ⟨e⟩ := nonempty_pushforward_pullback_iso_twistPow (tensorPowScheme X L d)
      (zeroScheme X (tensorPowScheme X L d) t) (-((m + 1 : ℕ) : ℤ))
    refine (cohomologyOverFieldIso k f e i).isZero_iff.mp ?_
    refine (cohomologyOverFieldPushforwardIsoOfIsClosedImmersion k _ f _ i).isZero_iff.mp ?_
    refine isZero_cohomologyOverField_subscheme_congr f (pow_one _).symm _ i ?_
    have hpow : tensorPowScheme X (tensorPowScheme X L d) (-((m + 1 : ℕ) : ℤ)) ≅
        tensorPowScheme X L (d * -((m + 1 : ℕ) : ℤ)) :=
      Stacks.SheafOfModules.Invertible.tensorPowerTensorPowerIso X.presheaf
        (Stacks.SheafInternalHom.isSheaf_structureRingPresheaf X) L d (-((m + 1 : ℕ) : ℤ))
    refine IsZero.of_iso (h'.isZero i (d * -((m + 1 : ℕ) : ℤ)) h0 hi)
      (cohomologyOverFieldIso k _ ?_ i)
    exact (Scheme.Modules.pullback _).mapIso hpow ≪≫
      Stacks.Algebraization.pullbackTensorPowSchemeIso _ L _
  have h2 (x : X) (hx : IsClosed ({x} : Set X)) : 2 ≤ Module.depth (X.presheaf.stalk x)
      (maximalIdeal (X.presheaf.stalk x)) (X.presheaf.stalk x) := by
    rw [(h.isRegularQuotient x hx).depth_eq]
    exact_mod_cast (by omega : 2 ≤ n + 1)
  have key := (picardLefschetz_zeroScheme (tensorPowScheme X L d) t k f hA ht h2
    (fun m ↦ hvan m 1 (by omega) (by omega))).2 (fun m ↦ hvan m 2 (by omega) (by omega))
  refine bijective_schemePullbackClass_subschemeι_congr (pow_one _) (key.2 fun x _ hx ↦ ?_)
  refine isParafactorial_of_isCompleteIntersectionRing _
    (h.isRegularQuotient x hx).isCompleteIntersectionRing ?_
  rw [(h.isRegularQuotient x hx).ringKrullDim_eq]
  exact_mod_cast (by omega : 4 ≤ n + 1)

/-- `X` is a complete intersection of dimension `n` in `ℙʳ_k`, with `L = 𝒪_X(1)`: start with `ℙʳ_k`
and cut `r - n` times with a hypersurface, that is, pass from `X` to the zero scheme of a regular
section of `𝒪_X(d)`, `d > 0`. (A regular section is one that does not vanish on any associated
component of `X`.)

Compared with SGA: the sections are taken on the successive intersections. If the intersection has
dimension `≥ 2`, every section of `𝒪_X(d)` comes from a form on `ℙʳ_k`, because the groups
`H¹(X, 𝒪_X(m))` are zero; so this is SGA's notion in the dimensions of XII.3.7. -/
inductive IsCompleteIntersectionIn (k : Type u) [Field k] (r : ℕ) :
    ℕ → (X : Scheme.{u}) → (X ⟶ Spec (CommRingCat.of k)) → X.Modules → Prop
  | projectiveSpace : IsCompleteIntersectionIn k r r
      (projectiveSpaceOver r (Spec (CommRingCat.of k)))
      (projectiveSpaceOver r (Spec (CommRingCat.of k)) ↘ Spec (CommRingCat.of k))
      (projectiveSpaceTwistingSheaf r (Spec (CommRingCat.of k)))
  | hypersurface (n : ℕ) (X : Scheme.{u}) (f : X ⟶ Spec (CommRingCat.of k)) (L : X.Modules)
      [Stacks.Ample.IsInvertibleModule X L] (h : IsCompleteIntersectionIn k r (n + 1) X f L)
      (d : ℕ) (hd : 0 < d) (t : Γ(tensorPowScheme X L d, ⊤))
      (ht : Mono (Stacks.EnriquesSeveriZariski.sectionHom (tensorPowScheme X L d) t)) :
      IsCompleteIntersectionIn k r n (zeroScheme X (tensorPowScheme X L d) t).subscheme
        ((zeroScheme X (tensorPowScheme X L d) t).subschemeι ≫ f)
        ((Scheme.Modules.pullback (zeroScheme X (tensorPowScheme X L d) t).subschemeι).obj L)

theorem IsCompleteIntersectionIn.exists_isGoodIntersection {k : Type u} [Field k] {r n : ℕ}
    {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of k)} {L : X.Modules}
    (h : IsCompleteIntersectionIn k r n X f L) :
    ∃ _ : Stacks.Ample.IsInvertibleModule X L, IsGoodIntersection k n X f L ∧
      (3 ≤ n → IsPicardGenerator X L) := by
  induction h with
  | projectiveSpace =>
    exact ⟨inferInstance, isGoodIntersection_projectiveSpace k r, fun hr ↦
      isPicardGenerator_projectiveSpace k r (by omega)⟩
  | hypersurface n X f L h d hd t ht ih =>
    obtain ⟨_, hgood, hpic⟩ := ih
    exact ⟨inferInstance, hgood.cut d t ht, fun hn ↦ (hpic (by omega)).pullback _
      (hgood.bijective_schemePullbackClass hn d hd t ht)⟩

/-- **XII.3.7**: let `X` be a complete intersection in `ℙʳ_k`, of dimension `n ≥ 3`. Then `Pic(X)`
is the free group on the class of `𝒪_X(1)`. (`IsCompleteIntersectionIn` explains what a complete
intersection is.) -/
theorem isPicardGenerator_of_isCompleteIntersectionIn {k : Type u} [Field k] {r n : ℕ}
    {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of k)} {L : X.Modules}
    [Stacks.Ample.IsInvertibleModule X L] (h : IsCompleteIntersectionIn k r n X f L) (hn : 3 ≤ n) :
    IsPicardGenerator X L :=
  h.exists_isGoodIntersection.choose_spec.2 hn

/-- XII.3.7, the fact used in its proof: on a complete intersection `X` of dimension `n` in `ℙʳ_k`,
`Hⁱ(X, 𝒪_X(m)) = 0` for `0 < i < n` and every integer `m`. -/
theorem isZero_cohomologyOverField_of_isCompleteIntersectionIn {k : Type u} [Field k] {r n : ℕ}
    {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of k)} {L : X.Modules}
    [Stacks.Ample.IsInvertibleModule X L] (h : IsCompleteIntersectionIn k r n X f L) (i : ℕ)
    (h0 : 0 < i) (hi : i < n) (m : ℤ) :
    IsZero (cohomologyOverField k f (tensorPowScheme X L m) i) :=
  h.exists_isGoodIntersection.choose_spec.1.isZero i m h0 hi

end SGA.SGA2.ExposeXII
