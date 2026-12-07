/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeVIII.FiniteDescent
import SGA.SGA3.ExposeXI.HomScheme

/-!
# SGA 3, Exposé XI, 3.11 for schemes of homomorphisms

Let `D(M)` be a diagonalizable group of finite type, and `G = Spec C` an affine group of finite type over an affine base. Suppose that a scheme
`Y` represents `Hom(D(M), G)`.

* `exists_injective_to_torsionScheme`: a quasi-compact open subset of `Y` is mapped injectively to the scheme of homomorphisms from some
  `D(M / M ^ n)`.
* `isQuasiAffine_of_isCompact`: so the quasi-compact open subschemes of `Y` are quasi-affine.

The proof looks at the coefficients of the universal homomorphism. Only finitely many characters of `M` occur over a quasi-compact open subset,
and they are distinct in `M / M ^ n` for a suitable `n`.
-/

set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory IsLocalRing
open MonObj SGA.SGA3.ExposeVIII SGA.SGA3.ExposeIX SGA.SGA3.ExposeX GroupScheme GroupPoints

namespace SGA.SGA3.ExposeXI

variable {R : Type u} [CommRing R] {C : Type u} [CommRing C] [HopfAlgebra R C] {M N : Type u} [CommGroup M] [CommGroup N]
  {B B' : Type u} [CommRing B] [Algebra R B] [CommRing B'] [Algebra R B']

/-- Two homomorphisms with the same restriction to `D(N)` are equal, if `M → N` is injective on the characters which occur in both of them. -/
lemma eq_of_precomp_eq_of_injOn {φ ψ : DiagHom M C (specOver R B)} (q : M →* N) (s : Set C) (hs : Algebra.adjoin R s = ⊤) (Δ : Set M)
    (hq : Set.InjOn q Δ) (hφ : ∀ c ∈ s, ((coefHom φ c).coeff.support : Set M) ⊆ Δ) (hψ : ∀ c ∈ s, ((coefHom ψ c).coeff.support : Set M) ⊆ Δ)
    (h : precompSections (diagMap R q) φ = precompSections (diagMap R q) ψ) : φ = ψ := by
  classical
  refine coefHom_injective (AlgHom.ext_of_adjoin_eq_top hs fun c hc ↦ ?_)
  have h1 : (mapChar (R := R) B q) (coefHom φ c) = (mapChar (R := R) B q) (coefHom ψ c) := by
    have h2 := congrArg coefHom h
    rw [coefHom_precomp, coefHom_precomp] at h2
    exact congr($h2 c)
  refine MonoidAlgebra.ext (Finsupp.ext fun m ↦ ?_)
  by_cases hm : m ∈ Δ
  · have key (χ : DiagHom M C (specOver R B)) (hχ : ((coefHom χ c).coeff.support : Set M) ⊆ Δ) :
        (mapChar (R := R) B q (coefHom χ c)).coeff (q m) = (coefHom χ c).coeff m :=
      Finsupp.mapDomain_apply' (S := Δ) (f := q) (coefHom χ c).coeff hχ hq hm
    rw [← key φ (hφ c hc), ← key ψ (hψ c hc), h1]
  · rw [Finsupp.notMem_support_iff.mp fun h' ↦ hm (hφ c hc h'), Finsupp.notMem_support_iff.mp fun h' ↦ hm (hψ c hc h')]

variable [Group.FG M] [Algebra.FiniteType R C] {Y : Over (Spec (.of R))} (y : DiagHom M C Y)
  (hy : ∀ (T : Over (Spec (.of R))) (φ : DiagHom M C T), ∃! f : T ⟶ Y, y.res f = φ)

omit [Group.FG M] [Algebra.FiniteType R C] in
/-- Only finitely many characters occur in the universal homomorphism near a point. -/
lemma exists_support (s : Finset C) (x : Y.left) : ∃ (V : Y.left.Opens) (Δ : Finset M), x ∈ V ∧
    ∀ (K : Type u) [Field K] [Algebra R K] (f : specOver R K ⟶ Y), f.left (closedPoint K) ∈ V →
      ∀ c ∈ s, (coefHom (y.res f) c).coeff.support ⊆ Δ := by
  classical
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, -⟩ := Y.left.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  let D : CommRingCat.{u} := Γ(Y.left, V)
  let j : Spec D ⟶ Y.left := IsAffineOpen.fromSpec hV
  have hj : IsOpenImmersion j := inferInstanceAs (IsOpenImmersion (IsAffineOpen.fromSpec hV))
  have hjr : Set.range j = V := IsAffineOpen.range_fromSpec hV
  let ρ : CommRingCat.of R ⟶ D := Spec.preimage (j ≫ Y.hom)
  let _ : Algebra R D := ρ.hom.toAlgebra
  have hρ : Spec.map ρ = j ≫ Y.hom := Spec.map_preimage _
  let jo : specOver R D ⟶ Y := Over.homMk j hρ.symm
  refine ⟨V, s.biUnion fun c ↦ (coefHom (y.res jo) c).coeff.support, hxV, fun K _ _ f hf c hc ↦ ?_⟩
  -- the point factors through the chart
  have hr : Set.range f.left ⊆ Set.range j := by
    rintro _ ⟨z, rfl⟩
    rw [hjr, Subsingleton.elim (α := PrimeSpectrum K) z (closedPoint K)]
    exact hf
  let l : Spec (.of K) ⟶ Spec D := IsOpenImmersion.lift j f.left hr
  have hl : l ≫ j = f.left := IsOpenImmersion.lift_fac _ _ _
  let g : specOver R K ⟶ specOver R D := Over.homMk l (by
    change l ≫ Spec.map ρ = (specOver R K).hom
    rw [hρ, reassoc_of% hl]
    exact Over.w f)
  have hg : g ≫ jo = f := Over.OverMorphism.ext hl
  obtain ⟨b, hb⟩ := exists_specHom_eq g
  rw [← hg, res_comp, ← hb, coefHom_res]
  intro m hm
  refine Finset.mem_biUnion.mpr ⟨c, hc, ?_⟩
  rw [Finsupp.mem_support_iff] at hm ⊢
  intro h0
  refine hm ?_
  rw [AlgHom.comp_apply, coeff_mapCoef, h0, map_zero]

include hy in
/-- A quasi-compact open subset of `Hom(D(M), G)` is mapped injectively to the scheme of homomorphisms from some `D(M / M ^ n)`. -/
theorem exists_injective_to_torsionScheme (W : Y.left.Opens) (hW : IsCompact (W : Set Y.left)) :
    ∃ (n : ℕ) (_ : Finite (PowQuot M n)) (θ : Over.mk (W.ι ≫ Y.hom) ⟶ specOver R (HomAlg R C (PowQuot M n))), Function.Injective θ.left := by
  classical
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := R) (A := C)
  choose V Δ hV hΔ using exists_support (M := M) y s
  obtain ⟨t, ht⟩ := hW.elim_finite_subcover (fun x ↦ (V x : Set Y.left)) (fun x ↦ (V x).isOpen)
    fun x _ ↦ Set.mem_iUnion.mpr ⟨x, hV x⟩
  obtain ⟨n, hn, hinj⟩ := MonoidAlgebra.exists_injOn_quotient_pow (t.biUnion Δ)
  have hfin : Finite (PowQuot M n) := finite_powQuot hn
  obtain ⟨θ, hθ, -⟩ := existsUnique_univHom (R := R) (C := C) (N := PowQuot M n) (Over.mk (W.ι ≫ Y.hom))
    (precompSections (diagMap R (powProj M n)) (y.res (openIncl W)))
  refine ⟨n, hfin, θ, fun x₁ x₂ hx ↦ ?_⟩
  -- a field-valued point of both
  obtain ⟨p, hp₁, hp₂⟩ := AlgebraicGeometry.Scheme.Pullback.exists_preimage_pullback (f := θ.left) (g := θ.left) x₁ x₂ hx
  let P := pullback θ.left θ.left
  let K := P.residueField p
  let a₁ : Spec K ⟶ W := P.fromSpecResidueField p ≫ pullback.fst θ.left θ.left
  let a₂ : Spec K ⟶ W := P.fromSpecResidueField p ≫ pullback.snd θ.left θ.left
  have haθ : a₁ ≫ θ.left = a₂ ≫ θ.left := by
    rw [Category.assoc, Category.assoc, pullback.condition]
  have haY : a₁ ≫ W.ι ≫ Y.hom = a₂ ≫ W.ι ≫ Y.hom := by
    have h1 : θ.left ≫ (specOver R (HomAlg R C (PowQuot M n))).hom = W.ι ≫ Y.hom := Over.w θ
    rw [← h1, reassoc_of% haθ]
  let ρ : CommRingCat.of R ⟶ K := Spec.preimage (a₁ ≫ W.ι ≫ Y.hom)
  let _ : Algebra R K := ρ.hom.toAlgebra
  have hρ : Spec.map ρ = a₁ ≫ W.ι ≫ Y.hom := Spec.map_preimage _
  let f₁ : specOver R K ⟶ Over.mk (W.ι ≫ Y.hom) := Over.homMk a₁ hρ.symm
  let f₂ : specOver R K ⟶ Over.mk (W.ι ≫ Y.hom) := Over.homMk a₂ (haY.symm.trans hρ.symm)
  have hf : f₁ ≫ θ = f₂ ≫ θ := Over.OverMorphism.ext haθ
  have hpt₁ : f₁.left (closedPoint K) = x₁ := by
    change (P.fromSpecResidueField p ≫ pullback.fst θ.left θ.left) (closedPoint K) = x₁
    rw [Scheme.Hom.comp_apply, P.fromSpecResidueField_apply, hp₁]
  have hpt₂ : f₂.left (closedPoint K) = x₂ := by
    change (P.fromSpecResidueField p ≫ pullback.snd θ.left θ.left) (closedPoint K) = x₂
    rw [Scheme.Hom.comp_apply, P.fromSpecResidueField_apply, hp₂]
  have hsupp (f : specOver R K ⟶ Over.mk (W.ι ≫ Y.hom)) (c : C) (hc : c ∈ (s : Set C)) :
      ((coefHom (y.res (f ≫ openIncl W)) c).coeff.support : Set M) ⊆ t.biUnion Δ := by
    obtain ⟨x, hx, hxV⟩ := Set.mem_iUnion₂.mp (ht (f.left (closedPoint K)).2)
    refine (Finset.coe_subset.mpr (hΔ x K (f ≫ openIncl W) hxV c hc)).trans ?_
    exact Finset.coe_subset.mpr (Finset.subset_biUnion_of_mem Δ hx)
  have heq : y.res (f₁ ≫ openIncl W) = y.res (f₂ ≫ openIncl W) := by
    refine eq_of_precomp_eq_of_injOn (powProj M n) (s : Set C) hs (t.biUnion Δ : Finset M) hinj (hsupp f₁) (hsupp f₂) ?_
    have h1 (f : specOver R K ⟶ Over.mk (W.ι ≫ Y.hom)) :
        precompSections (diagMap R (powProj M n)) (y.res (f ≫ openIncl W)) = (univHom R C (PowQuot M n)).res (f ≫ θ) := by
      rw [res_comp (g := f) (f := θ), hθ, res_comp]
      rfl
    rw [h1, h1, hf]
  have h2 : f₁ ≫ openIncl W = f₂ ≫ openIncl W := (hy _ _).unique heq rfl
  have h3 : W.ι (f₁.left (closedPoint K)) = W.ι (f₂.left (closedPoint K)) :=
    congrArg (fun k : specOver R K ⟶ Y ↦ k.left (closedPoint K)) h2
  rw [hpt₁, hpt₂] at h3
  exact W.ι.isOpenEmbedding.injective h3

include hy in
/-- XI 3.11 for the scheme of homomorphisms `Hom(D(M), G)`, over an affine base, for an affine group `G` of finite type: its quasi-compact open
subschemes are quasi-affine. -/
theorem isQuasiAffine_of_isCompact [LocallyOfFiniteType Y.hom] [IsSeparated Y.hom] (W : Y.left.Opens) (hW : IsCompact (W : Set Y.left)) :
    W.toScheme.IsQuasiAffine := by
  obtain ⟨n, hfin, θ, hθ⟩ := exists_injective_to_torsionScheme y hy W hW
  have h1 : LocallyOfFiniteType (θ.left ≫ (specOver R (HomAlg R C (PowQuot M n))).hom) := by
    rw [Over.w θ]
    exact inferInstanceAs (LocallyOfFiniteType (W.ι ≫ Y.hom))
  have h2 : IsSeparated (θ.left ≫ (specOver R (HomAlg R C (PowQuot M n))).hom) := by
    rw [Over.w θ]
    exact inferInstanceAs (IsSeparated (W.ι ≫ Y.hom))
  have h3 : LocallyOfFiniteType θ.left := locallyOfFiniteType_of_comp θ.left (specOver R (HomAlg R C (PowQuot M n))).hom
  have h4 : IsSeparated θ.left := IsSeparated.of_comp θ.left (specOver R (HomAlg R C (PowQuot M n))).hom
  have h5 : LocallyQuasiFinite θ.left := LocallyQuasiFinite.of_injective hθ
  have h6 : CompactSpace (Over.mk (W.ι ≫ Y.hom)).left := isCompact_iff_compactSpace.mp hW
  have h7 : IsAffine (specOver R (HomAlg R C (PowQuot M n))).left := inferInstanceAs (IsAffine (Spec _))
  have h8 : QuasiCompact θ.left := (quasiCompact_iff_compactSpace θ.left).mpr h6
  exact SGA.SGA1.ExposeVIII.isQuasiAffine_of_quasiFinite θ.left

end SGA.SGA3.ExposeXI
