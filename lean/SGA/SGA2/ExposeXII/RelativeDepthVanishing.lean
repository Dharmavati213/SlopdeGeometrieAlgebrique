/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA2.ExposeXII.ClosedImmersionFibreDepth
import StacksFrontier.AlgebraicGeometry.ClosedPushforward.Coherent
import StacksFrontier.AlgebraicGeometry.Perfect.ResolutionPropertyAmple

/-!
# SGA 2, Exposé XII, 1.5 and 1.6: depth on the fibres and vanishing of `Rⁱf_*(F(-m))`

Let `f : X → W` be proper, `W` affine and noetherian, `L` an ample invertible module on `X`, and `F` coherent
and flat over `W`. Suppose that on every fibre `X_s` the depth of `F_s` is greater than `n` at the closed
points. Then `Hⁱ(X, F ⊗ L^m) = 0` for `i ≤ n` and `m` small (`exists_isZero_Hgroup_twistPow_of_relativeDepth`).

SGA's proof uses duality on each fibre and an argument of constructibility. The proof here uses neither. First
let `X = ℙʳ_W`. Choose an exact sequence `0 → K → E → F → 0` where `E` is a sum of sheaves `𝒪(-a)`. Then `K` has
fibre depth one more than `F`, and `Hⁱ(F(m))` lies between `Hⁱ(E(m)) = 0` and `Hⁱ⁺¹(K(m))`. After finitely many
steps the kernel is locally free, and then `NegativeTwists` applies. For any `X`, a power of `L` embeds `X` in
some `ℙʳ_W`.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite TopologicalSpace AlgebraicGeometry

namespace SGA.SGA2.ExposeXII

open Stacks.Divisors (twistPow)
open Stacks.Algebraization (tensorPowScheme sheafDepthAt)
open Stacks.AmpleProjectiveImmersion (projectiveSpaceTwistingSheaf)

section Twist

variable {X : Scheme.{u}} (L : X.Modules) [Stacks.Ample.IsInvertibleModule X L]

/-- The functor `F ↦ F ⊗ L^m`. -/
def twistPowFunctor (m : ℤ) : X.Modules ⥤ X.Modules :=
  (Stacks.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.sheaf).flip.obj (tensorPowScheme X L m)

instance preservesZeroMorphisms_twistPowFunctor (m : ℤ) :
    (twistPowFunctor L m).PreservesZeroMorphisms :=
  Stacks.AmpleCohomologicalCriterion.preservesZeroMorphisms_tensorRight X _

instance additive_twistPowFunctor (m : ℤ) : (twistPowFunctor L m).Additive :=
  Stacks.AmpleCohomologicalCriterion.additive_tensorRight X _

theorem shortExact_map_twistPowFunctor (m : ℤ) {T : ShortComplex X.Modules} (hT : T.ShortExact) :
    (T.map (twistPowFunctor L m)).ShortExact :=
  have := Stacks.Algebraization.isInvertibleModule_tensorPowScheme X L m
  Stacks.AmpleCohomologicalCriterion.shortExact_map_tensorRight X (tensorPowScheme X L m) hT

/-- `L^a ⊗ L^b ≅ L^(a + b)`. -/
def twistPowTensorPowIso (a b : ℤ) :
    twistPow L (tensorPowScheme X L a) b ≅ tensorPowScheme X L (a + b) :=
  (Stacks.SheafOfModules.TensorPower.tensorPowerCoherence X.presheaf
    (Stacks.SheafInternalHom.isSheaf_structureRingPresheaf X) L).mulIso a b

/-- If `Hⁱ(E) = 0` and `Hⁱ⁺¹(K) = 0` in a short exact sequence `0 → K → E → F → 0`, then `Hⁱ(F) = 0`. -/
theorem isZero_Hgroup_of_shortExact {T : ShortComplex X.Modules} (hT : T.ShortExact) (i : ℕ)
    (h₂ : IsZero (Hgroup X.ringCatSheaf ⊤ i T.X₂))
    (h₁ : IsZero (Hgroup X.ringCatSheaf ⊤ (i + 1) T.X₁)) :
    IsZero (Hgroup X.ringCatSheaf ⊤ i T.X₃) := by
  let U : X.Modules := SheafOfModules.unit X.ringCatSheaf
  have h₁' : Subsingleton (Abelian.Ext.{u} U T.X₁ (i + 1)) := (subsingleton_ext_unit_iff _ _).mpr h₁
  have h₂' : Subsingleton (Abelian.Ext.{u} U T.X₂ i) := (subsingleton_ext_unit_iff _ _).mpr h₂
  refine (subsingleton_ext_unit_iff T.X₃ i).mp (?_ : Subsingleton (Abelian.Ext.{u} U T.X₃ i))
  refine subsingleton_of_forall_eq 0 fun x ↦ ?_
  obtain ⟨y, rfl⟩ := Abelian.Ext.covariant_sequence_exact₃ _ hT x rfl (h₁'.elim _ _)
  rw [h₂'.elim y 0, Abelian.Ext.zero_comp]

/-- If `E` is a finite direct sum of copies of `L^a`, then `Hⁱ(E ⊗ L^m) = 0` as soon as
`Hⁱ(L^(a + m)) = 0`. -/
theorem isZero_Hgroup_twistPow_of_isBilimit_const {ι : Type u} [Finite ι] (a m : ℤ)
    {b : Bicone fun _ : ι ↦ Stacks.Ample.tensorPowModule X L a} (hb : b.IsBilimit) (i : ℕ)
    (h : IsZero (Hgroup X.ringCatSheaf ⊤ i (tensorPowScheme X L (a + m)))) :
    IsZero (Hgroup X.ringCatSheaf ⊤ i (twistPow L b.pt m)) := by
  have e : twistPow L (Stacks.Ample.tensorPowModule X L a) m ≅ tensorPowScheme X L (a + m) :=
    (twistPowFunctor L m).mapIso (tensorPowSchemeIso L a).symm ≪≫ twistPowTensorPowIso L a m
  have h' : IsZero ((twistPowFunctor L m ⋙ Hfunctor X.ringCatSheaf ⊤ i).obj
      (Stacks.Ample.tensorPowModule X L a)) :=
    h.of_iso ((Hfunctor X.ringCatSheaf ⊤ i).mapIso e)
  let H : X.Modules ⥤ AddCommGrpCat.{u} := Hfunctor X.ringCatSheaf ⊤ i
  have hH : H.Additive :=
    Stacks.AlgebraicGeometry.RelativeSerreVanishing.additive_hfunctor_scheme (X := X) ⊤ i
  let G : X.Modules ⥤ AddCommGrpCat.{u} := twistPowFunctor L m ⋙ H
  have hG : G.Additive := inferInstanceAs (twistPowFunctor L m ⋙ H).Additive
  have : Fintype ι := Fintype.ofFinite ι
  refine (IsZero.iff_id_eq_zero (G.obj b.pt)).mpr ?_
  rw [← G.map_id, ← IsBilimit.total hb, G.map_sum]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [G.map_comp, h'.eq_of_tgt (G.map (b.π j)) 0, zero_comp]

end Twist

section ProjectiveSpace

variable (r : ℕ) (W : Scheme.{u}) [IsAffine W] [IsLocallyNoetherian W]

/-- XII.1.5 on projective space: let `P = ℙʳ_W`, `W` affine and noetherian, let `F` be coherent on `P` and flat
over `W`, of fibre depth at least `d` at the points that are closed in their fibre. Then `Hⁱ(P, F(m)) = 0` for
`i < d` and `m` small. -/
theorem exists_isZero_Hgroup_twistPow_projectiveSpace (j d : ℕ) (hjd : d + j = r)
    (F : (projectiveSpaceOver r W).Modules) (hF : SheafOfModules.IsCoherent F)
    (hflat : IsFlatOver (projectiveSpaceOver r W ↘ W).toLRSHom.toShHom F)
    (hdepth : ∀ (s : W) (z : (projectiveSpaceOver r W ↘ W).fiber s), IsClosed ({z} : Set _) →
      (d : ℕ∞) ≤ sheafFibreDepth (projectiveSpaceOver r W ↘ W) F
        ((projectiveSpaceOver r W ↘ W).fiberι s z)) (i : ℕ) (hi : i < d) :
    ∃ m₀ : ℤ, ∀ m ≤ m₀, IsZero (Hgroup (projectiveSpaceOver r W).ringCatSheaf ⊤ i
      (twistPow (projectiveSpaceTwistingSheaf r W) F m)) := by
  let P := projectiveSpaceOver r W
  let p : P ⟶ W := projectiveSpaceOver r W ↘ W
  have hP : IsLocallyNoetherian P := projectiveSpaceOver_isLocallyNoetherian r W
  have hp : IsProper p := isProper_projectiveSpaceOver r W
  have hsm : SmoothOfRelativeDimension r p := inferInstance
  have hsm' : AlgebraicGeometry.Smooth p := SmoothOfRelativeDimension.smooth r p
  let L : P.Modules := projectiveSpaceTwistingSheaf r W
  induction j generalizing d F i with
  | zero =>
    obtain rfl : d = r := by omega
    have hfree := isFiniteLocallyFree_of_le_sheafFibreDepth p d F hflat hdepth
    exact exists_isZero_Hgroup_twistPow_of_isFiniteLocallyFree d W i hi F
      ((Scheme.Modules.isFiniteLocallyFree_iff F).mp hfree)
  | succ j ih =>
    have hqc : F.IsQuasicoherent := _root_.isQuasicoherent_of_isCoherent F
    obtain ⟨a, ι, hfin, -, b, hb, g, hg⟩ :=
      (Stacks.AmpleLocalGeneration.quasiSeparatedSpace_and_exists_epi_biproduct_of_isAmple L
        (Stacks.ProjectiveSpace.isAmple_projectiveSpaceTwistingSheaf r W)).2 F hqc hF.isFiniteType
    let E : P.Modules := b.pt
    let T : ShortComplex P.Modules := ShortComplex.mk (kernel.ι g) g (kernel.condition g)
    have hT : T.ShortExact := { exact := ShortComplex.exact_kernel g }
    have hrank := Stacks.InvertibleRankOneScheme.isFiniteLocallyFreeOfRank_one_of_isInvertibleModule
      P (Stacks.Ample.tensorPowModule P L (-a))
    have hflf : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} (R := P.ringCatSheaf)
        (Stacks.Ample.tensorPowModule P L (-a)) :=
      AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.isFiniteLocallyFree
        (M := Stacks.Ample.tensorPowModule P L (-a)) (r := 1) (hM := hrank)
    have hE : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} (R := P.ringCatSheaf) E :=
      AlgebraicGeometry.SheafOfModules.isFiniteLocallyFree_of_isBilimit_const (hfin := hfin) _
        (hM := hflf) hb
    have hEcoh : SheafOfModules.IsCoherent E :=
      Stacks.AlgebraicGeometry.CoherentKernel.isCoherent_of_isFiniteLocallyFree _ E
    have hKcoh : SheafOfModules.IsCoherent T.X₁ :=
      Stacks.AlgebraicGeometry.RelativeSerreVanishing.isCoherent_X₁ hT hEcoh hF
    have hKflat : IsFlatOver p.toLRSHom.toShHom T.X₁ :=
      isFlatOver_of_shortExact p hT (isFlatOver_of_isFiniteLocallyFree p E hE) hflat
    obtain ⟨m₁, hm₁⟩ := ih (d + 1) (by omega) T.X₁ hKcoh hKflat
      (fun s z hz ↦ le_sheafFibreDepth_of_shortExact p r hT hE hflat s z hz (by omega)
        (hdepth s z hz)) (i + 1) (by omega)
    refine ⟨min m₁ (a - 1), fun m hm ↦ ?_⟩
    refine isZero_Hgroup_of_shortExact (shortExact_map_twistPowFunctor L m hT) i ?_
      (hm₁ m (hm.trans (min_le_left _ _)))
    refine isZero_Hgroup_twistPow_of_isBilimit_const L (-a) m hb i
      (isZero_Hgroup_projectiveSpace_of_neg r W (-a + m) ?_ i (by omega))
    have := hm.trans (min_le_right _ _)
    omega

end ProjectiveSpace

section Proper

variable {X W : Scheme.{u}} [IsAffine W] [IsLocallyNoetherian W] (f : X ⟶ W) [IsProper f]

/-- A coherent module whose fibre depth is greater than the dimension of the fibres of a smooth morphism is
zero. -/
theorem isZero_of_lt_sheafFibreDepth {P : Scheme.{u}} (p : P ⟶ W) [IsProper p] (r : ℕ)
    [SmoothOfRelativeDimension r p] (F : P.Modules) [SheafOfModules.IsCoherent F]
    (h : ∀ (s : W) (z : p.fiber s), IsClosed ({z} : Set (p.fiber s)) →
      (r : ℕ∞) < sheafFibreDepth p F (p.fiberι s z)) : IsZero F := by
  have : IsLocallyNoetherian P := LocallyOfFiniteType.isLocallyNoetherian p
  have : CompactSpace P := QuasiCompact.compactSpace_of_compactSpace p
  have : F.IsFiniteType := SheafOfModules.IsCoherent.isFiniteType (M := F)
  refine isZero_of_subsingleton_stalk_closedPoint F fun y hy ↦ ?_
  have hz : IsClosed ({p.asFiber y} : Set (p.fiber (p y))) := by
    have : ({p.asFiber y} : Set (p.fiber (p y))) = p.fiberι (p y) ⁻¹' {y} := by
      ext z
      simp only [Set.mem_singleton_iff, Set.mem_preimage]
      refine ⟨fun h ↦ by rw [h, Scheme.Hom.fiberι_asFiber], fun h ↦ ?_⟩
      refine (p.fiberι (p y)).isEmbedding.injective ?_
      rw [h, Scheme.Hom.fiberι_asFiber]
    rw [this]
    exact hy.preimage (p.fiberι (p y)).continuous
  have hd := h (p y) (p.asFiber y) hz
  obtain ⟨hreg, hdim⟩ := isRegularLocalRing_quotient_fibreIdeal p r (p y) (p.asFiber y) hz
  revert hd hreg hdim
  generalize hx : p.fiberι (p y) (p.asFiber y) = x
  intro hd hreg hdim
  obtain rfl : x = y := by rw [← hx, Scheme.Hom.fiberι_asFiber]
  let A := W.presheaf.stalk (p x)
  let B := P.presheaf.stalk x
  let : Algebra A B := (p.stalkMap x).hom.toAlgebra
  have : Module.Finite B (F.presheaf.stalk x) :=
    AlgebraicGeometry.Scheme.Modules.finite_stalk_of_isCoherent F x
  have : IsLocalHom (algebraMap A B) := inferInstanceAs (IsLocalHom (p.stalkMap x).hom)
  exact subsingleton_of_lt_fibreDepth (A := A) (B := B) hdim _ hd

/-- One residue class of exponents: let `i : X → P = ℙʳ_W` be a closed immersion with `L^d ≅ i^*𝒪(1)`. Then
`Hᵃ(X, F ⊗ L^(-b - dq)) = 0` for `q` large. -/
theorem exists_isZero_Hgroup_twistPow_residue {r : ℕ} (ι : X ⟶ projectiveSpaceOver r W)
    [IsClosedImmersion ι] (L : X.Modules) [Stacks.Ample.IsInvertibleModule X L] (d : ℕ)
    (e : Stacks.Ample.tensorPowModule X L (d : ℤ) ≅
      (Scheme.Modules.pullback ι).obj (projectiveSpaceTwistingSheaf r W))
    (F : X.Modules) [SheafOfModules.IsCoherent F]
    (hflat : IsFlatOver (ι ≫ (projectiveSpaceOver r W ↘ W)).toLRSHom.toShHom F) (n : ℕ)
    (hdepth : HasRelativeDepthGT (ι ≫ (projectiveSpaceOver r W ↘ W)) F n) (a : ℕ) (ha : a ≤ n)
    (b : ℕ) :
    ∃ q₀ : ℕ, ∀ q ≥ q₀, IsZero (Hgroup X.ringCatSheaf ⊤ a
      (twistPow L F (-(b : ℤ) + -((d : ℤ) * q)))) := by
  let P := projectiveSpaceOver r W
  let p : P ⟶ W := projectiveSpaceOver r W ↘ W
  have hP : IsLocallyNoetherian P := projectiveSpaceOver_isLocallyNoetherian r W
  have hp : IsProper p := isProper_projectiveSpaceOver r W
  have hX : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian ι
  have hsm : SmoothOfRelativeDimension r p := inferInstance
  let M : P.Modules := projectiveSpaceTwistingSheaf r W
  let G : X.Modules := twistPow L F (-(b : ℤ))
  have hG : SheafOfModules.IsCoherent G :=
    Stacks.Divisors.isCoherent_twistPow L F (-(b : ℤ))
  have hGqc : G.IsQuasicoherent := _root_.isQuasicoherent_of_isCoherent G
  let H : P.Modules := (Scheme.Modules.pushforward ι).obj G
  have hH : SheafOfModules.IsCoherent H :=
    AlgebraicGeometry.isCoherent_pushforward_of_isClosedImmersion ι G
  have hHflat : IsFlatOver p.toLRSHom.toShHom H :=
    (isFlatOver_pushforward_iff ι p G).mp (isFlatOver_twistPow _ L hflat _)
  have hdepth' : HasRelativeDepthGT (ι ≫ p) G n := fun s z hz ↦ by
    rw [sheafDepthAt_pullback_fiberι, sheafFibreDepth_twistPow, ← sheafDepthAt_pullback_fiberι]
    exact hdepth s z hz
  have hHdepth (s : W) (z : p.fiber s) (hz : IsClosed ({z} : Set (p.fiber s))) :
      ((n + 1 : ℕ) : ℕ∞) ≤ sheafFibreDepth p H (p.fiberι s z) :=
    hdepth'.le_sheafFibreDepth_pushforward ι G p s z hz
  -- the vanishing on projective space
  obtain ⟨m₀, hm₀⟩ : ∃ m₀ : ℤ, ∀ m ≤ m₀, IsZero (Hgroup P.ringCatSheaf ⊤ a (twistPow M H m)) := by
    rcases le_or_gt (n + 1) r with hnr | hnr
    · exact exists_isZero_Hgroup_twistPow_projectiveSpace r W (r - (n + 1)) (n + 1) (by omega) H hH
        hHflat hHdepth a (by omega)
    · have hz : IsZero H := isZero_of_lt_sheafFibreDepth p r H fun s z hz ↦
        lt_of_lt_of_le (by exact_mod_cast hnr) (hHdepth s z hz)
      refine ⟨0, fun m _ ↦ ?_⟩
      let Hf : P.Modules ⥤ AddCommGrpCat.{u} := Hfunctor P.ringCatSheaf ⊤ a
      have hHf : Hf.Additive :=
        Stacks.AlgebraicGeometry.RelativeSerreVanishing.additive_hfunctor_scheme (X := P) ⊤ a
      exact Hf.map_isZero ((twistPowFunctor M m).map_isZero hz)
  refine ⟨(-m₀).toNat, fun q hq ↦ ?_⟩
  let N : X.Modules := (Scheme.Modules.pullback ι).obj (tensorPowScheme P M (-(q : ℤ)))
  have hN : Stacks.Ample.IsInvertibleModule X N :=
    have := Stacks.Algebraization.isInvertibleModule_tensorPowScheme P M (-(q : ℤ))
    Stacks.InvertiblePullback.isInvertibleModule_pullback ι _
  have hqc : (Stacks.RelativeVeryAmple.tensorModules X G N).IsQuasicoherent :=
    have hNq : N.IsQuasicoherent := Stacks.AmpleGlobalGeneration.isQuasicoherent_of_isInvertibleModule N
    @AlgebraicGeometry.tensorSheaf_isQuasicoherent X.toRingedSpace _ _ hGqc hNq
  have key := Stacks.AlgebraicGeometry.AmpleTwistAcyclicity.isZero_Hgroup_tensorModules_pullback ι G
    (tensorPowScheme P M (-(q : ℤ))) a (hm₀ _ (by omega))
  exact key.of_iso ((Hfunctor X.ringCatSheaf ⊤ a).mapIso (twistPowSplitIso ι L M d e F b q))

/-- **XII.1.5** and 1.6: let `f : X → W` be proper, `W` affine and noetherian, `L` an ample invertible module on
`X`, and `F` coherent on `X` and flat over `W`. Suppose that for every `s ∈ W` the module `F_s` induced on the
fibre has depth `> n` at the closed points of the fibre. Then `Hⁱ(X, F ⊗ L^m) = 0` for `i ≤ n` and `m` small
enough.

Compared with SGA: the hypothesis is made on all fibres and is the one on the depth (this is the case that SGA
discusses in 1.6 and uses in §§2–4); SGA makes it for one integer `i` (`Hⁱ_x(F_{s,x}) = 0`), on one fibre, and
shows that it holds near this fibre. `f` is proper with an ample module (in SGA: projective), and the conclusion
is stated over an affine base. -/
theorem exists_isZero_Hgroup_twistPow_of_relativeDepth (L : X.Modules)
    [Stacks.Ample.IsInvertibleModule X L] (hL : Stacks.Ample.IsAmple X L) (F : X.Modules)
    [SheafOfModules.IsCoherent F] (hflat : IsFlatOver f.toLRSHom.toShHom F) (n : ℕ)
    (hdepth : HasRelativeDepthGT f F n) :
    ∃ m₀ : ℤ, ∀ m ≤ m₀, ∀ i ≤ n, IsZero (Hgroup X.ringCatSheaf ⊤ i (twistPow L F m)) := by
  classical
  obtain ⟨d, hd, hall⟩ :=
    Stacks.AlgebraicGeometry.RelativeSerreVanishing.exists_isClosedImmersion_projectiveSpaceOver_of_isAmple
      f L hL
  obtain ⟨r, ι, hι, rfl, ⟨e⟩⟩ := hall d le_rfl
  have key (b : Fin d) (i : Fin (n + 1)) := exists_isZero_Hgroup_twistPow_residue ι L d e F hflat n
    hdepth i (Nat.lt_succ_iff.mp i.isLt) b
  choose q hq using key
  let Q : ℕ := Finset.univ.sup fun x : Fin d × Fin (n + 1) ↦ q x.1 x.2
  refine ⟨-((d * (Q + 1) : ℕ) : ℤ), fun m hm i hi ↦ ?_⟩
  obtain ⟨N, rfl⟩ : ∃ N : ℕ, m = -(N : ℤ) := ⟨(-m).toNat, by omega⟩
  have hN : d * (Q + 1) ≤ N := by omega
  let b : Fin d := ⟨N % d, Nat.mod_lt _ hd⟩
  have hQ : Q ≤ N / d := (Nat.le_succ Q).trans ((Nat.le_div_iff_mul_le hd).mpr (by
    rw [mul_comm]
    exact hN))
  have hle : q b ⟨i, Nat.lt_succ_of_le hi⟩ ≤ N / d :=
    (Finset.le_sup (f := fun x : Fin d × Fin (n + 1) ↦ q x.1 x.2)
      (Finset.mem_univ (b, ⟨i, Nat.lt_succ_of_le hi⟩))).trans hQ
  have h := hq b ⟨i, Nat.lt_succ_of_le hi⟩ (N / d) hle
  have hNd : -((b : ℕ) : ℤ) + -((d : ℤ) * ((N / d : ℕ) : ℤ)) = -(N : ℤ) := by
    have := Nat.mod_add_div N d
    have h' : ((N % d : ℕ) : ℤ) + (d : ℤ) * ((N / d : ℕ) : ℤ) = (N : ℤ) := by exact_mod_cast this
    simp only [b]
    linarith
  rwa [hNd] at h

end Proper

end SGA.SGA2.ExposeXII
