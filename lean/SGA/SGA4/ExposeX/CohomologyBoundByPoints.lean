/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Etale.AbelianSheaves
import SGA.SGA4.ExposeX.BoundByPointFunction
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.CohomologicalDimension.Gabber.NoetherianSupportInduction

/-!
# SGA 4, Exposé X, 4.1: a bound for the cohomology by a function on the points

Let `X` be a noetherian scheme, `ℓ` a prime, and `φ` a function on the points of `X` with values in the natural numbers. Suppose that

* (i) `cd_ℓ k(x) ≤ φ(x)` for every point `x`;
* (ii) if `y ≠ x` is in the closure of `x`, then `cd_ℓ K < φ(x) - φ(y)`, where `K` is the ring of rational functions of a strict localization at `y`
  of the closure of `x`.

Let `F` be an `ℓ`-torsion sheaf. Then `H^q(X, F) = 0` if `q` is larger than `φ` at every point where `F` is not zero
(`subsingleton_sheafH_of_pointFunction`).

In (ii) we take the scheme `Spec k(x) ×_X Spec 𝒪^sh`, where `𝒪^sh` is the strict localization of `X` at `y`. This scheme is `Spec K`.

The proof is SGA's. There is one difference: SGA treats all maximal points of a closed subset at once, and we treat one at a time.
-/

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry AlgebraicGeometry.Scheme Stacks.EtaleCohomology IsLocalRing TopologicalSpace

namespace SGA.SGA4.ExposeX

variable {X : Scheme.{u}} {B : BigEtaleSite.{u}} {hX : B.Contains X} {n : ℕ} {φ : X → ℕ}

/-- A subsheaf of a sheaf killed by `n` is killed by `n`. -/
theorem nsmul_id_eq_zero_of_mono {C : Type*} [Category* C] [Preadditive C] {D F : C} (ι : D ⟶ F) [Mono ι] (hF : n • 𝟙 F = 0) :
    n • 𝟙 D = 0 := by
  rw [← cancel_mono ι, Preadditive.nsmul_comp, Category.id_comp, zero_comp]
  have h := congrArg (fun a => ι ≫ a) hF
  simpa [Preadditive.comp_nsmul] using h

/-- A quotient of a sheaf killed by `n` is killed by `n`. -/
theorem nsmul_id_eq_zero_of_epi {C : Type*} [Category* C] [Preadditive C] {D F : C} (π : F ⟶ D) [Epi π] (hF : n • 𝟙 F = 0) :
    n • 𝟙 D = 0 := by
  rw [← cancel_epi π, Preadditive.comp_nsmul, Category.comp_id, comp_zero]
  have h := congrArg (fun a => a ≫ π) hF
  simpa [Preadditive.nsmul_comp] using h

/-- The stalk of a subsheaf of a sheaf which is zero at `s` is zero. -/
theorem isZero_stalk_of_mono {D F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}} (ι : D ⟶ F) [Mono ι] (s : GeometricPoint X)
    (h : IsZero ((smallEtaleStalkAb s.hom).obj F)) : IsZero ((smallEtaleStalkAb s.hom).obj D) :=
  h.of_mono ((smallEtaleStalkAb s.hom).map ι)

/-- The stalk functors keep epimorphisms. -/
theorem epi_stalk_map {D F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}} (π : D ⟶ F) (hπ : Epi π) (s : GeometricPoint X) :
    Epi ((smallEtaleStalkAb s.hom).map π) :=
  (smallEtaleStalkAb s.hom).map_epi π

/-- If the stalk of `f` at `s` is an isomorphism, the stalk of its cokernel at `s` is zero. -/
theorem isZero_stalk_cokernel_of_isIso {M N : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}} (f : M ⟶ N) (s : GeometricPoint X)
    [IsIso ((smallEtaleStalkAb s.hom).map f)] : IsZero ((smallEtaleStalkAb s.hom).obj (cokernel f)) := by
  have h0 : (smallEtaleStalkAb s.hom).map (cokernel.π f) = 0 := by
    rw [← cancel_epi ((smallEtaleStalkAb s.hom).map f), ← Functor.map_comp, cokernel.condition, Functor.map_zero, comp_zero]
  have := epi_stalk_map (cokernel.π f) inferInstance s
  exact IsZero.of_epi_eq_zero _ h0

/-- If the stalk of `f` at `s` is an isomorphism, the stalk of its kernel at `s` is zero. -/
theorem isZero_stalk_kernel_of_isIso {M N : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}} (f : M ⟶ N) (s : GeometricPoint X)
    [IsIso ((smallEtaleStalkAb s.hom).map f)] : IsZero ((smallEtaleStalkAb s.hom).obj (kernel f)) := by
  have h0 : (smallEtaleStalkAb s.hom).map (kernel.ι f) = 0 := by
    rw [← cancel_mono ((smallEtaleStalkAb s.hom).map f), ← Functor.map_comp, kernel.condition, Functor.map_zero, zero_comp]
  exact IsZero.of_mono_eq_zero _ h0

/-- If the stalk of the cokernel of `f` at `s` is not zero, then the stalk of the target of `f` is not zero. -/
theorem not_isZero_stalk_of_cokernel {M N : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}} (f : M ⟶ N) (s : GeometricPoint X)
    (h : ¬ IsZero ((smallEtaleStalkAb s.hom).obj (cokernel f))) : ¬ IsZero ((smallEtaleStalkAb s.hom).obj N) := fun h0 => by
  have := epi_stalk_map (cokernel.π f) inferInstance s
  exact h (h0.of_epi ((smallEtaleStalkAb s.hom).map (cokernel.π f)))

/-- X.4.1 holds for the sheaves killed by `n` which are zero outside `W`. -/
def HoldsOn (n : ℕ) (φ : X → ℕ) (W : Set X) : Prop :=
  ∀ F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}, n • 𝟙 F = 0 →
    (∀ s : GeometricPoint X, underlyingPoint s ∉ W → IsZero ((smallEtaleStalkAb s.hom).obj F)) →
      ∀ r, IsSupportBound φ F r → ∀ q, r ≤ q → Subsingleton (Sheaf.H.{u + 1} F q)

/-- Let `η` be a maximal point of the closed set `W`. If X.4.1 holds on all smaller closed sets, it holds for the sheaves on `W` which are zero
at `η`. -/
theorem holdsOn_of_isZero_stalk [IsNoetherian X] {W : Closeds X} {η : X} (hη : η ∈ W)
    (hmax : ∀ x ∈ W, η ∈ closure ({x} : Set X) → x = η) (ih : ∀ Z : Closeds X, Z < W → HoldsOn n φ (Z : Set X)) :
    HoldsOn n φ ((W : Set X) \ {η}) := by
  intro F hF hW r hr q hq
  have hE : StableUnderSpecialization ((W : Set X) \ {η}) := by
    rintro x y hxy ⟨hxW, hxη⟩
    refine ⟨hxy.mem_closed W.isClosed hxW, ?_⟩
    rintro rfl
    exact hxη (hmax x hxW (specializes_iff_mem_closure.1 hxy))
  obtain ⟨I, _, _, D, ι, ⟨hcolim⟩, hmono, hD⟩ := exists_isFilteredColimit_isClosed_support_smallEtale _ hE F hW
  have : IsLocallyNoetherian X := IsNoetherian.toIsLocallyNoetherian
  have : QuasiSeparatedSpace X := IsLocallyNoetherian.quasiSeparatedSpace
  refine subsingleton_sheafH_of_isColimit D ι hcolim q fun i => ?_
  obtain ⟨Z, hZ, hZE, hZs⟩ := hD i
  have := hmono i
  refine ih ⟨Z, hZ⟩ (lt_of_le_of_ne (fun x hx => (hZE hx).1) ?_) (D.obj i) (nsmul_id_eq_zero_of_mono (ι.app i) hF) hZs r
    (fun s hs => hr s (mt (isZero_stalk_of_mono (ι.app i) s) hs)) q hq
  rintro rfl
  exact (hZE hη).2 rfl

/-- Let `i : Spec k(η) ⟶ X`, with `η` in the closed set `W`. If X.4.1 holds on `W` without `η`, then `H^q(X, i_* G) = 0` for `q > φ(η)` and every
sheaf `G` killed by `n`. -/
theorem subsingleton_sheafH_pushforward_of_holdsOn [IsLocallyNoetherian X]
    (h₁ : ∀ x : X, IsTorsionVanishingBound (Spec (X.residueField x)) n (φ x)) (h₂ : IsFibreBound B hX n φ) {W : Closeds X} {η : X} (hη : η ∈ W)
    (hA : HoldsOn n φ ((W : Set X) \ {η})) (G : Sheaf (Spec (X.residueField η)).smallEtaleTopology AddCommGrpCat.{u + 1}) (hG : n • 𝟙 G = 0)
    (q : ℕ) (hq : φ η < q) : Subsingleton (Sheaf.H.{u + 1} ((smallEtalePushforwardAb (X.fromSpecResidueField η)).obj G) q) := by
  refine subsingleton_sheafH_etaleAbelianDirectImage_obj_of_subsingleton (X.fromSpecResidueField η) G q
    (h₁ η G ((forall_nsmul_eq_zero_iff_nsmul_id_eq_zero G).2 hG) q (by exact_mod_cast hq)) fun p t hp hpt => ?_
  have hsupp := underlyingPoint_of_not_isZero_stalk_rightDerived h₂ η G hG p
  refine hA _ (nsmul_id_obj_eq_zero ((smallEtalePushforwardAb (X.fromSpecResidueField η)).rightDerived p) hG) (fun s hs => ?_) (φ η - p)
    (fun s hs => ?_) t (by omega)
  · by_contra hs'
    rcases hsupp s hs' with ⟨-, rfl⟩ | ⟨hsp, hne, -⟩
    · omega
    · exact hs ⟨hsp.mem_closed W.isClosed hη, fun h => hne h.symm⟩
  · rcases hsupp s hs with ⟨-, rfl⟩ | ⟨-, -, hlt⟩
    · omega
    · omega

section GenericPoint

variable {W : Closeds X} {η : X} (hη : η ∈ W) (hmax : ∀ x ∈ W, η ∈ closure ({x} : Set X) → x = η)
  (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1})
  (hW : ∀ s : GeometricPoint X, underlyingPoint s ∉ W → IsZero ((smallEtaleStalkAb s.hom).obj F))

include hmax hW in
/-- Let `η` be a maximal point of the closed set `W`, and `F` a sheaf which is zero outside `W`. The restriction of `F` to the local scheme at `η` is
zero outside the closed point. -/
theorem isZero_stalk_pullback_fromSpecStalk (s : GeometricPoint (Spec (X.presheaf.stalk η)))
    (hs : s.hom (closedPoint s.residueField) ∉ Set.range (Spec.map (X.residue η))) :
    IsZero ((smallEtaleStalkAb s.hom).obj ((smallEtalePullbackAb (X.fromSpecStalk η)).obj F)) := by
  let t : GeometricPoint X := ⟨s.residueField, s.hom ≫ X.fromSpecStalk η⟩
  have ht : underlyingPoint t = X.fromSpecStalk η (s.hom (closedPoint s.residueField)) := rfl
  have h0 : IsZero ((smallEtaleStalkAb t.hom).obj F) := by
    refine hW t fun htW => hs ?_
    have hgen : underlyingPoint t ⤳ η := by
      have h' : X.fromSpecStalk η (s.hom (closedPoint s.residueField)) ∈ Set.range (X.fromSpecStalk η) := ⟨_, rfl⟩
      rw [Scheme.range_fromSpecStalk] at h'
      exact h'
    have hte : underlyingPoint t = η := hmax _ htW (specializes_iff_mem_closure.1 hgen)
    have hcl : s.hom (closedPoint s.residueField) = closedPoint (X.presheaf.stalk η) := by
      refine (IsPreimmersion.isEmbedding (X.fromSpecStalk η)).injective ?_
      rw [← ht, hte]
      exact (Scheme.fromSpecStalk_closedPoint).symm
    rw [hcl]
    have : IsLocalHom (X.residue η).hom := inferInstanceAs (IsLocalHom (IsLocalRing.residue (X.presheaf.stalk η)))
    exact ⟨closedPoint (X.residueField η), IsLocalRing.comap_closedPoint (X.residue η).hom⟩
  exact h0.of_iso ((smallEtaleStalkPullbackAbIso (X.fromSpecStalk η) s.hom).app F)

include hmax hW in
/-- Let `η` be a maximal point of the closed set `W`, and `F` a sheaf which is zero outside `W`. Let `j` be the morphism from the local scheme at `η`,
and `i : Spec k(η) ⟶ X`. Then `j_* j^* F` is of the form `i_* G`. -/
theorem nonempty_iso_pushforward_residueField : Nonempty ((smallEtalePushforwardAb (X.fromSpecStalk η)).obj
    ((smallEtalePullbackAb (X.fromSpecStalk η)).obj F) ≅ (smallEtalePushforwardAb (X.fromSpecResidueField η)).obj
      ((smallEtalePullbackAb (Spec.map (X.residue η))).obj ((smallEtalePullbackAb (X.fromSpecStalk η)).obj F))) := by
  have hc := isClosedImmersion_residue η
  have hunit := isIso_smallEtaleAdjunctionAb_unit_app_of_isZero_stalk (Spec.map (X.residue η))
    ((smallEtalePullbackAb (X.fromSpecStalk η)).obj F) (isZero_stalk_pullback_fromSpecStalk hmax F hW)
  exact ⟨(smallEtalePushforwardAb (X.fromSpecStalk η)).mapIso (@asIso _ _ _ _ _ hunit) ≪≫
    (smallEtalePushforwardAbCompIso (Spec.map (X.residue η)) (X.fromSpecStalk η)).app _⟩

/-- Let `j` be the morphism from the local scheme at `η`. Then `F ⟶ j_* j^* F` is an isomorphism at `η`. -/
theorem isIso_stalk_map_unit_fromSpecStalk [IsLocallyNoetherian X] (s : GeometricPoint X) (hs : underlyingPoint s = η) :
    IsIso ((smallEtaleStalkAb s.hom).map ((smallEtaleAdjunctionAb (X.fromSpecStalk η)).unit.app F)) := by
  refine isIso_stalk_map_of_isIso_pullback_fromSpecStalk s η hs _ ?_
  have h := isIso_counit_fromSpecStalk η ((smallEtalePullbackAb (X.fromSpecStalk η)).obj F)
  have ht := (smallEtaleAdjunctionAb (X.fromSpecStalk η)).left_triangle_components F
  refine @IsIso.of_isIso_comp_right _ _ _ _ _ _ _ h ?_
  exact ht ▸ IsIso.id _

end GenericPoint

section ShortExact

variable {C : Type*} [Category* C] [Abelian C] {M N : C} (f : M ⟶ N)

/-- The short exact sequence of the kernel and the image of an arrow. -/
noncomputable abbrev kernelImageComplex : ShortComplex C :=
  ShortComplex.mk (kernel.ι f) (Abelian.factorThruImage f) (by
    rw [← cancel_mono (Abelian.image.ι f), Category.assoc, Abelian.image.fac, kernel.condition, zero_comp])

theorem shortExact_kernelImageComplex : (kernelImageComplex f).ShortExact := by
  refine { exact := ?_ }
  let ψ : kernelImageComplex f ⟶ ShortComplex.mk (kernel.ι f) f (kernel.condition f) :=
    { τ₁ := 𝟙 _
      τ₂ := 𝟙 _
      τ₃ := Abelian.image.ι f }
  have : Epi ψ.τ₁ := inferInstanceAs (Epi (𝟙 _))
  have : IsIso ψ.τ₂ := inferInstanceAs (IsIso (𝟙 _))
  have : Mono ψ.τ₃ := inferInstanceAs (Mono (Abelian.image.ι f))
  exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono ψ).2 (ShortComplex.exact_kernel f)

/-- The short exact sequence of the image and the cokernel of an arrow. -/
noncomputable abbrev imageCokernelComplex : ShortComplex C :=
  ShortComplex.mk (kernel.ι (cokernel.π f)) (cokernel.π f) (kernel.condition _)

theorem shortExact_imageCokernelComplex : (imageCokernelComplex f).ShortExact :=
  { exact := ShortComplex.exact_kernel _ }

end ShortExact

/-- Isomorphic sheaves have the same cohomology. -/
theorem subsingleton_sheafH_of_iso {M N : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}} (e : M ≅ N) (q : ℕ)
    (h : Subsingleton (Sheaf.H.{u + 1} N q)) : Subsingleton (Sheaf.H.{u + 1} M q) := by
  have h₁ := (Scheme.subsingleton_sheafH_iff_isZero_rightDerivedΓ N q).1 h
  exact (Scheme.subsingleton_sheafH_iff_isZero_rightDerivedΓ M q).2
    (h₁.of_iso (((Sheaf.Γ X.smallEtaleTopology AddCommGrpCat.{u + 1}).rightDerived q).mapIso e))

/-- The arrow `f : M ⟶ N` of sheaves on `X`. If `H^q` of the kernel and of `N` are zero, and `H^(q - 1)` of the cokernel is zero, then
`H^q(X, M) = 0`. Here `q ≥ 1`. -/
theorem subsingleton_sheafH_of_kernel_cokernel {M N : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}} (f : M ⟶ N) (q : ℕ)
    (hK : Subsingleton (Sheaf.H.{u + 1} (kernel f) (q + 1))) (hN : Subsingleton (Sheaf.H.{u + 1} N (q + 1)))
    (hC : Subsingleton (Sheaf.H.{u + 1} (cokernel f) q)) : Subsingleton (Sheaf.H.{u + 1} M (q + 1)) := by
  have hI : Subsingleton (Sheaf.H.{u + 1} (Abelian.image f) (q + 1)) :=
    subsingleton_sheafCohomology_X₁_of_shortExact (shortExact_imageCokernelComplex f) q (q + 1) rfl
  exact subsingleton_sheafCohomology_X₂_of_shortExact (shortExact_kernelImageComplex f) (q + 1)

/-- The step of the induction in X.4.1: `η` is a maximal point of the closed set `W`, and X.4.1 holds on `W` without `η`. Then it holds on `W`. -/
theorem holdsOn_of_holdsOn_diff [IsLocallyNoetherian X]
    (h₁ : ∀ x : X, IsTorsionVanishingBound (Spec (X.residueField x)) n (φ x)) (h₂ : IsFibreBound B hX n φ) {W : Closeds X} {η : X} (hη : η ∈ W)
    (hmax : ∀ x ∈ W, η ∈ closure ({x} : Set X) → x = η) (hA : HoldsOn n φ ((W : Set X) \ {η})) : HoldsOn n φ (W : Set X) := by
  intro F hF hW r hr q hq
  by_cases hFη : ∀ s : GeometricPoint X, underlyingPoint s = η → IsZero ((smallEtaleStalkAb s.hom).obj F)
  · refine hA F hF (fun s hs => ?_) r hr q hq
    by_cases hs' : underlyingPoint s ∈ W
    · exact hFη s (by_contra fun hne => hs ⟨hs', hne⟩)
    · exact hW s hs'
  push Not at hFη
  obtain ⟨s₀, hs₀, hFs₀⟩ := hFη
  have hφ : φ η < r := hs₀ ▸ hr s₀ hFs₀
  obtain ⟨q, rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
  let j := X.fromSpecStalk η
  let i := X.fromSpecResidueField η
  let FO : Sheaf (Spec (X.presheaf.stalk η)).smallEtaleTopology AddCommGrpCat.{u + 1} := (smallEtalePullbackAb j).obj F
  let G : Sheaf (Spec (X.residueField η)).smallEtaleTopology AddCommGrpCat.{u + 1} :=
    (smallEtalePullbackAb (Spec.map (X.residue η))).obj FO
  have hG : n • 𝟙 G = 0 := nsmul_id_obj_eq_zero _ (nsmul_id_obj_eq_zero _ hF)
  obtain ⟨e⟩ := nonempty_iso_pushforward_residueField hmax F hW
  let u : F ⟶ (smallEtalePushforwardAb j).obj FO := (smallEtaleAdjunctionAb j).unit.app F
  have hstalk : ∀ s : GeometricPoint X, underlyingPoint s = η → IsIso ((smallEtaleStalkAb s.hom).map u) :=
    fun s hs => isIso_stalk_map_unit_fromSpecStalk F s hs
  -- the cokernel is not zero only at points `y ≠ η` in the closure of `η`, where `φ(y) < φ(η)`
  have hCs : ∀ s : GeometricPoint X, ¬ IsZero ((smallEtaleStalkAb s.hom).obj (cokernel u)) →
      η ⤳ underlyingPoint s ∧ η ≠ underlyingPoint s ∧ φ (underlyingPoint s) < φ η := by
    intro s hs
    have hη' : underlyingPoint s ≠ η := fun hs' => hs (by
      have := hstalk s hs'
      exact isZero_stalk_cokernel_of_isIso u s)
    have hJ := not_isZero_stalk_of_cokernel u s hs
    have hJ' : ¬ IsZero ((smallEtaleStalkAb s.hom).obj (((smallEtalePushforwardAb i).rightDerived 0).obj G)) := fun h0 => hJ
      (h0.of_iso ((smallEtaleStalkAb s.hom).mapIso (e ≪≫ ((smallEtalePushforwardAb i).rightDerivedZeroIsoSelf.app G).symm)))
    rcases underlyingPoint_of_not_isZero_stalk_rightDerived h₂ η G hG 0 s hJ' with ⟨h, -⟩ | ⟨h, h', h''⟩
    · exact absurd h hη'
    · exact ⟨h, h', by omega⟩
  have hFO : n • 𝟙 ((smallEtalePushforwardAb j).obj FO) = 0 := nsmul_id_obj_eq_zero _ (nsmul_id_obj_eq_zero _ hF)
  refine subsingleton_sheafH_of_kernel_cokernel u q ?_ ?_ ?_
  · refine hA (kernel u) (nsmul_id_eq_zero_of_mono (kernel.ι u) hF) (fun s hs => ?_) r
      (fun s hs => hr s (mt (isZero_stalk_of_mono (kernel.ι u) s) hs)) (q + 1) hq
    by_cases hs' : underlyingPoint s ∈ W
    · have := hstalk s (by_contra fun hne => hs ⟨hs', hne⟩)
      exact isZero_stalk_kernel_of_isIso u s
    · exact isZero_stalk_of_mono (kernel.ι u) s (hW s hs')
  · have h := subsingleton_sheafH_pushforward_of_holdsOn h₁ h₂ hη hA G hG (q + 1) (by omega)
    exact subsingleton_sheafH_of_iso e (q + 1) h
  · refine hA (cokernel u) (nsmul_id_eq_zero_of_epi (cokernel.π u) hFO) (fun s hs => ?_) (φ η) (fun s hs => (hCs s hs).2.2) q (by omega)
    by_contra hs'
    obtain ⟨h, hne, -⟩ := hCs s hs'
    exact hs ⟨h.mem_closed W.isClosed hη, fun h => hne h.symm⟩

/-- X.4.1 for sheaves killed by `n`. The hypotheses are (i) and (ii) for sheaves killed by `n`. -/
theorem holdsOn_of_isFibreBound [IsNoetherian X]
    (h₁ : ∀ x : X, IsTorsionVanishingBound (Spec (X.residueField x)) n (φ x)) (h₂ : IsFibreBound B hX n φ) (W : Closeds X) :
    HoldsOn n φ (W : Set X) := by
  have hLN : IsLocallyNoetherian X := IsNoetherian.toIsLocallyNoetherian
  induction W using WellFoundedLT.induction with
  | ind W ih =>
    by_cases hne : (W : Set X).Nonempty
    · obtain ⟨η, hη, hmax⟩ := exists_mem_forall_mem_closure_eq W.isClosed hne
      exact holdsOn_of_holdsOn_diff h₁ h₂ hη hmax (holdsOn_of_isZero_stalk hη hmax ih)
    · intro F hF hW r hr q hq
      exact Sheaf.subsingleton_H_of_isZero (isZero_of_forall_isZero_smallEtaleStalkAb F fun s => hW s fun h => hne ⟨_, h⟩) q

/-- X.4.1 (i) and (ii) for the function `φ` and the prime `ℓ`. In (ii), `y` is the point below the geometric point `s`, and the scheme
`Spec k(x) ×_X Spec 𝒪^sh` is the spectrum of the ring that SGA calls `K`. -/
structure IsPointBound (B : BigEtaleSite.{u}) (hX : B.Contains X) (ℓ : ℕ) (φ : X → ℕ) : Prop where
  /-- (i): `cd_ℓ k(x) ≤ φ(x)`. -/
  residueField (x : X) : etaleCohomologicalDimensionAt ℓ (Spec (X.residueField x)) ≤ φ x
  /-- (ii): `cd_ℓ K < φ(x) - φ(y)` if `y ≠ x` is in the closure of `x`. -/
  fibre (x : X) (s : GeometricPoint X) (h : x ⤳ underlyingPoint s) (hne : x ≠ underlyingPoint s) :
    etaleCohomologicalDimensionAt ℓ (strictHenselizationBaseChange B hX (X.fromSpecResidueField x) s) + φ (underlyingPoint s) < φ x

/-- X.4.1: let `X` be a noetherian scheme, `ℓ` a prime, and `φ` a function on the points of `X` with values in the natural numbers which satisfies
(i) and (ii) (`IsPointBound`). Let `F` be an `ℓ`-torsion sheaf. If `q > φ(x)` for every `x` at which `F` is not zero, then `H^q(X, F) = 0`.
(In (ii) SGA has the ring of rational functions `K` of a strict localization of the closure of `x`. We have `Spec k(x) ×_X Spec 𝒪^sh`, where `𝒪^sh`
is the strict localization of `X`; this is `Spec K`, but Lean does not check it here.) -/
theorem subsingleton_sheafH_of_pointFunction [IsNoetherian X] {ℓ : ℕ} (hφ : IsPointBound B hX ℓ φ)
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}) (hF : ExposeIX.IsTorsionFor {ℓ} F) (q : ℕ)
    (hq : ∀ s : GeometricPoint X, ¬ IsZero ((smallEtaleStalkAb s.hom).obj F) → φ (underlyingPoint s) < q) :
    Subsingleton (Sheaf.H.{u + 1} F q) := by
  have hLN : IsLocallyNoetherian X := IsNoetherian.toIsLocallyNoetherian
  have : QuasiSeparatedSpace X := IsLocallyNoetherian.quasiSeparatedSpace
  obtain ⟨hc⟩ := ExposeIX.nonempty_isColimit_killedCocone_sheafH F hF q
  have hz : ∀ n : ExposeIX.NumberFor.{u + 1} {ℓ},
      IsZero ((ExposeIX.killedSubobjects.{u + 1} {ℓ} F ⋙ Sheaf.functorH.{u + 1, u + 1} X.smallEtaleTopology q).obj n) := by
    intro n
    obtain ⟨k, hk⟩ := exists_eq_pow_of_isNumberFor n.isNumberFor
    have h₁ : ∀ x : X, IsTorsionVanishingBound (Spec (X.residueField x)) n.val (φ x) := fun x => by
      rw [hk]
      exact_mod_cast (etaleCohomologicalDimensionAt_le_iff _).1 (hφ.residueField x) k
    have h₂ : IsFibreBound B hX n.val φ := by
      intro x s hs hne
      have h := hφ.fibre x s hs hne
      obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.1 (ne_top_of_lt (lt_of_le_of_lt le_self_add h))
      refine ⟨d, ?_, ?_⟩
      · rw [← hd] at h
        exact_mod_cast h
      · rw [hk]
        exact_mod_cast (etaleCohomologicalDimensionAt_le_iff _).1 hd.symm.le k
    have h := holdsOn_of_isFibreBound h₁ h₂ ⊤ ((ExposeIX.killedSubobjects.{u + 1} {ℓ} F).obj n)
      (ExposeIX.nsmul_id_killedSubobjects {ℓ} F n) (fun s hs => absurd trivial hs) q
      (fun s hs => hq s (mt (isZero_stalk_of_mono (kernel.ι (n.val • 𝟙 F)) s) hs)) q le_rfl
    exact AddCommGrpCat.isZero_of_subsingleton (AddCommGrpCat.of (Sheaf.H.{u + 1} ((ExposeIX.killedSubobjects.{u + 1} {ℓ} F).obj n) q))
  have hF' : IsZero ((Sheaf.functorH.{u + 1, u + 1} X.smallEtaleTopology q).obj F) :=
    (IsZero.iff_id_eq_zero _).2 (hc.hom_ext fun n => (hz n).eq_of_src _ _)
  exact AddCommGrpCat.subsingleton_of_isZero hF'

end SGA.SGA4.ExposeX
