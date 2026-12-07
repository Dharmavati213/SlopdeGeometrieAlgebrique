/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeXI.CompleteLifting
import SGA.SGA3.ExposeXI.OpenImmersions
import StacksFrontier.RingTheory.AdicCompletion.LiftToComplete

/-!
# SGA 3, Exposé XI, §4: charts of `Hom(D(M), G)`

Let `R` be a noetherian ring, `G = Spec C` a smooth affine group over `Spec R`, and `M` a finitely generated commutative group. Let `X_n` be the
scheme of the homomorphisms `D(M / M ^ n) ⟶ G` (3.12 b)).

* `exists_centralizes_of_field`: over a field, the centralizer of a homomorphism from `D(M)` is the centralizer of its restriction to `D(M / M ^ n)`,
  for a suitable `n`.
* `eq_of_residueField`: two homomorphisms over a local ring are equal if they agree on a subgroup and over a field-valued point over the closed
  point, under this condition on centralizers.
* `exists_localChart`: near the point defined by a homomorphism `ξ : D(M) ⟶ G` over a field, the universal homomorphism over `X_n` extends to `D(M)`,
  for a suitable `n`, and the extension specializes to `ξ`.

This is the proof of 3.7 and 3.8 for the functor `Hom(D(M), G)`. SGA passes to the limit of the local rings of the schemes `X_n`. Here the limit is
not needed: the coefficients of a homomorphism over a complete local ring lie in the local ring of `X_n`, because they are coefficients of its
restriction to `D(M / M ^ n)`.
-/

set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory IsLocalRing
open MonObj SGA.SGA3.ExposeVIII SGA.SGA3.ExposeIX SGA.SGA3.ExposeX GroupScheme GroupPoints
open scoped TensorProduct

namespace SGA.SGA3.ExposeXI

variable {R : Type u} [CommRing R] {C : Type u} [CommRing C] [HopfAlgebra R C] {M N N' : Type u} [CommGroup M] [CommGroup N] [CommGroup N']

section Universal

variable (R C N) [Finite N]

/-- The universal homomorphism `D(N) ⟶ Spec C`. -/
noncomputable def univHom : DiagHom N C (specOver R (HomAlg R C N)) := (exists_torsionScheme R C N).choose

variable {R C N}

lemma existsUnique_univHom (T : Over (Spec (.of R))) (φ : DiagHom N C T) : ∃! f : T ⟶ specOver R (HomAlg R C N), (univHom R C N).res f = φ :=
  (exists_torsionScheme R C N).choose_spec T φ

lemma exists_algHom_univHom {B : Type u} [CommRing B] [Algebra R B] (φ : DiagHom N C (specOver R B)) :
    ∃ f : HomAlg R C N →ₐ[R] B, (univHom R C N).res (specHom f) = φ := by
  obtain ⟨f, hf, -⟩ := existsUnique_univHom _ φ
  obtain ⟨b, rfl⟩ := exists_specHom_eq f
  exact ⟨b, hf⟩

lemma algHom_eq_of_univHom {B : Type u} [CommRing B] [Algebra R B] {f g : HomAlg R C N →ₐ[R] B}
    (h : (univHom R C N).res (specHom f) = (univHom R C N).res (specHom g)) : f = g :=
  specHom_injective ((existsUnique_univHom _ _).unique h rfl)

end Universal

section Field

variable {k : Type u} [Field k] [Algebra R k]

/-- The statement of `exists_centralizes_of_field`, with a ring `A` in the place of `k ⊗ C`. -/
lemma exists_centralizes_of_noetherian [Group.FG M] (ξ : DiagHom M C (specOver R k)) (A : Type u) [CommRing A] [Algebra R A] [IsNoetherianRing A]
    (l : k →ₐ[R] A) (r : C →ₐ[R] A) (hA : ∀ (D : Type u) [CommRing D] [Algebra R D] (b : k →ₐ[R] D) (c : C →ₐ[R] D),
      ∃ b' : A →ₐ[R] D, b'.comp l = b ∧ b'.comp r = c) : ∃ n, 0 < n ∧ ∀ m, n ∣ m →
    ∀ ⦃Z : Over (Spec (.of R))⦄ (f : Z ⟶ specOver R k) (g : Z ⟶ (specGrp R C).X),
      Centralizes (precompSections (diagMap R (powProj M m)) ξ) f g → Centralizes ξ f g := by
  let g₀ : specOver R A ⟶ (specGrp R C).X := specPt r
  obtain ⟨n, hn, h⟩ := exists_forall_precomp_eq (conjSections g₀ (ξ.res (specHom l))) (ξ.res (specHom l))
  refine ⟨n, hn, fun m hm Z f g hg ↦ HomSections.ext_affine fun D _ _ a ↦ ?_⟩
  obtain ⟨b, hb⟩ := exists_specHom_eq (a ≫ f)
  obtain ⟨c, hc⟩ := exists_specPt_eq (A := C) (a ≫ g)
  obtain ⟨b', hl, hr⟩ := hA D b c
  have h1 : specHom b' ≫ specHom l = a ≫ f := by
    rw [specHom_comp_specHom, ← hb, hl]
  have h2 : specHom b' ≫ g₀ = a ≫ g := by
    refine (specHom_comp_specPt b' r).trans (Eq.trans ?_ hc)
    rw [hr]
  have h3 := h m hm D b'
  rw [res_conjSections, ← res_comp, h1, h2] at h3
  have h4 := congrArg (HomSections.res a) hg
  rw [res_conjSections] at h4 ⊢
  exact h3 h4

/-- Over a field, a point of `G` that commutes with the restriction of `ξ` to `D(M / M ^ m)` commutes with `ξ`, for all multiples `m` of a suitable
`n > 0`. -/
theorem exists_centralizes_of_field [Group.FG M] [Algebra.FiniteType R C] (ξ : DiagHom M C (specOver R k)) : ∃ n, 0 < n ∧ ∀ m, n ∣ m →
    ∀ ⦃Z : Over (Spec (.of R))⦄ (f : Z ⟶ specOver R k) (g : Z ⟶ (specGrp R C).X),
      Centralizes (precompSections (diagMap R (powProj M m)) ξ) f g → Centralizes ξ f g := by
  have : IsNoetherianRing (k ⊗[R] C) := Algebra.FiniteType.isNoetherianRing k (k ⊗[R] C)
  exact exists_centralizes_of_noetherian ξ (k ⊗[R] C) Algebra.TensorProduct.includeLeft Algebra.TensorProduct.includeRight fun D _ _ b c ↦
    ⟨Algebra.TensorProduct.lift b c fun _ _ ↦ Commute.all _ _, Algebra.TensorProduct.lift_comp_includeLeft _ _ fun _ _ ↦ Commute.all _ _,
      Algebra.TensorProduct.lift_comp_includeRight _ _ fun _ _ ↦ Commute.all _ _⟩

/-- The localization of `E` at the kernel of a map to a field. -/
lemma exists_localization_map {E : Type u} [CommRing E] [Algebra R E] (π : E →ₐ[R] k) (P : Ideal E) [P.IsPrime]
    (hP : P = RingHom.ker π.toRingHom) : ∃ σ : Localization.AtPrime P →ₐ[R] k,
      σ.comp (IsScalarTower.toAlgHom R E (Localization.AtPrime P)) = π ∧ RingHom.ker σ.toRingHom = maximalIdeal (Localization.AtPrime P) := by
  have hunit (y : P.primeCompl) : IsUnit (π y) := by
    exact IsUnit.mk0 _ fun h ↦ y.2 (hP.ge h)
  let σ : Localization.AtPrime P →ₐ[R] k := IsLocalization.liftAlgHom (M := P.primeCompl) (f := π) hunit
  have hσ : σ.comp (IsScalarTower.toAlgHom R E (Localization.AtPrime P)) = π := AlgHom.ext fun x ↦
    IsLocalization.lift_eq (M := P.primeCompl) (S := Localization.AtPrime P) (g := π.toRingHom) hunit x
  refine ⟨σ, hσ, ?_⟩
  have hpr : (RingHom.ker σ.toRingHom).IsPrime := RingHom.ker_isPrime _
  refine le_antisymm (le_maximalIdeal hpr.ne_top) ?_
  rw [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_le_iff_le_comap]
  intro x hx
  rw [hP] at hx
  exact (congr($hσ x)).trans hx

end Field

section LocalRing

variable {k : Type u} [Field k] [Algebra R k] {Q : Type u} [CommRing Q] [Algebra R Q] [IsLocalRing Q]

/-- Let `u, v` be two homomorphisms `D(N) ⟶ G` over the spectrum of a local ring `Q`. They are equal if they agree on `D(N')`, and over a field `k` with
a local map `Q → k`, and if the centralizers of `u` and of its restriction to `D(N')` agree over `k`. -/
theorem eq_of_residueField [Smooth (specGrp R C).X.hom] (c : Q →ₐ[R] k) (hc : RingHom.ker c.toRingHom = maximalIdeal Q) (q : N →* N')
    (u v : DiagHom N C (specOver R Q)) (hq : precompSections (diagMap R q) u = precompSections (diagMap R q) v)
    (hk : u.res (specHom c) = v.res (specHom c)) (hcen : ∀ ⦃Z : Over (Spec (.of R))⦄ (f : Z ⟶ specOver R k) (g : Z ⟶ (specGrp R C).X),
      Centralizes (precompSections (diagMap R q) (u.res (specHom c))) f g → Centralizes (u.res (specHom c)) f g) : u = v := by
  have hsep : IsSeparated (specGrp R C).X.hom := inferInstanceAs (IsSeparated (Spec.map _))
  let t : (specOver R Q).left := closedPoint Q
  have ht : (specHom c).left (closedPoint k) = t := by
    refine PrimeSpectrum.ext ?_
    have h1 : maximalIdeal k = ⊥ := maximalIdeal_eq_bot
    change (maximalIdeal k).comap c.toRingHom = maximalIdeal Q
    rw [h1, ← RingHom.ker_eq_comap_bot, hc]
  obtain ⟨W, htW, hW⟩ := exists_res_eq_of_centralizersAgreeAt (isMultiplicativeType_specGrp R N) (isMultiplicativeType_specGrp R N') (diagMap R q) u v t
    hq (res_residuePoint_eq_of_field _ (specHom c) t ht hk)
    (centralizersAgreeAt_of_field (isMultiplicativeType_specGrp R N) (isMultiplicativeType_specGrp R N') u _ (specHom c) t ht hcen)
  have htop : Set.range (𝟙 (specOver R Q).left) ⊆ Set.range W.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨y, rfl⟩
    exact (IsLocalRing.specializes_closedPoint (R := Q) y).mem_open W.2 htW
  let s : specOver R Q ⟶ Over.mk (W.ι ≫ (specOver R Q).hom) := Over.homMk (IsOpenImmersion.lift W.ι (𝟙 _) htop) (by
    refine (Category.assoc _ _ _).symm.trans ?_
    rw [IsOpenImmersion.lift_fac]
    exact Category.id_comp _)
  have hs : s ≫ openIncl W = 𝟙 _ := Over.OverMorphism.ext (IsOpenImmersion.lift_fac _ _ _)
  have h1 := congrArg (HomSections.res s) hW
  rw [← res_comp, ← res_comp, hs, res_id, res_id] at h1
  exact h1

end LocalRing

section Chart

variable {k : Type u} [Field k] [Algebra R k]

lemma res_specHom_injective {B B' : Type u} [CommRing B] [Algebra R B] [CommRing B'] [Algebra R B'] {b : B →ₐ[R] B'} (hb : Function.Injective b)
    {φ ψ : DiagHom M C (specOver R B)} (h : φ.res (specHom b) = ψ.res (specHom b)) : φ = ψ := by
  refine coefHom_injective (AlgHom.ext fun c ↦ mapCoef_injective (M := M) hb ?_)
  have h1 := congrArg coefHom h
  rw [coefHom_res, coefHom_res] at h1
  exact congr($h1 c)

/-- Let `ξ'` be a homomorphism `D(M) ⟶ G` over the spectrum of a ring `Â`, and `θ` the map from the ring `E` of the scheme of homomorphisms
`D(N) ⟶ G` to `Â` defined by the restriction of `ξ'`. Suppose that `θ` sends the elements outside a prime ideal `P` to units, and that the elements
of its kernel are zero in the local ring of `P`. Then `ξ'` comes from a homomorphism over an open subset `D(f)` of `Spec E` with `f ∉ P`, which extends
the universal one. -/
lemma exists_chart_of_injective [Finite N] [IsNoetherianRing (HomAlg R C N)] (q : M →* N) {Â : Type u} [CommRing Â] [Algebra R Â]
    (ξ' : DiagHom M C (specOver R Â)) (θ : HomAlg R C N →ₐ[R] Â) (hθ : (univHom R C N).res (specHom θ) = precompSections (diagMap R q) ξ')
    (s : Set C) (hs : Algebra.adjoin R s = ⊤) (hq : ∀ c ∈ s, Set.InjOn q (coefHom ξ' c).coeff.support)
    (P : Ideal (HomAlg R C N)) [P.IsPrime] (hP : ∀ x ∉ P, IsUnit (θ x)) (hker : ∀ x, θ x = 0 → ∃ y ∉ P, y * x = 0) :
    ∃ f ∉ P, ∃ (b : Localization.Away f →ₐ[R] Â) (v : DiagHom M C (specOver R (Localization.Away f))),
      b.comp (IsScalarTower.toAlgHom R (HomAlg R C N) (Localization.Away f)) = θ ∧ v.res (specHom b) = ξ' ∧
      precompSections (diagMap R q) v = (univHom R C N).res (specHom (IsScalarTower.toAlgHom R (HomAlg R C N) (Localization.Away f))) := by
  -- one `f` kills the kernel of `θ`
  obtain ⟨f, hfP, hf⟩ : ∃ f ∉ P, ∀ x, θ x = 0 → f * x = 0 := by
    let K : Ideal (HomAlg R C N) := RingHom.ker θ.toRingHom
    obtain ⟨t, ht⟩ : K.FG := (isNoetherianRing_iff_ideal_fg _).mp inferInstance K
    have hmem (x : HomAlg R C N) (hx : x ∈ t) : θ x = 0 := by
      have : x ∈ K := ht ▸ Ideal.subset_span hx
      exact this
    choose y hyP hy using fun x : t ↦ hker x (hmem x x.2)
    refine ⟨∏ x, y x, fun h ↦ ?_, fun x hx ↦ ?_⟩
    · obtain ⟨x, -, hx⟩ := (Ideal.IsPrime.prod_mem_iff (p := P)).mp h
      exact hyP x hx
    · have hx' : x ∈ Ideal.span (t : Set (HomAlg R C N)) := by
        rw [ht]
        exact hx
      induction hx' using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨d, hd⟩ := Finset.dvd_prod_of_mem y (Finset.mem_univ ⟨z, hz⟩)
        rw [hd, mul_right_comm, hy ⟨z, hz⟩, zero_mul]
      | zero => exact mul_zero _
      | add a b ha hb iha ihb =>
        have ha' : θ a = 0 := by
          have : a ∈ K := ht ▸ ha
          exact this
        have hb' : θ b = 0 := by
          have : b ∈ K := ht ▸ hb
          exact this
        rw [mul_add, iha ha', ihb hb', add_zero]
      | smul a b hb ih =>
        have hb' : θ b = 0 := by
          have : b ∈ K := ht ▸ hb
          exact this
        rw [smul_eq_mul, mul_left_comm, ih hb', mul_zero]
  have hunit (y : Submonoid.powers f) : IsUnit (θ y) := by
    obtain ⟨_, n, rfl⟩ := y
    rw [map_pow]
    exact (hP f hfP).pow n
  let loc : HomAlg R C N →ₐ[R] Localization.Away f := IsScalarTower.toAlgHom R (HomAlg R C N) (Localization.Away f)
  let b : Localization.Away f →ₐ[R] Â := IsLocalization.liftAlgHom (M := Submonoid.powers f) (f := θ) hunit
  have hb : b.comp loc = θ := AlgHom.ext fun x ↦
    IsLocalization.lift_eq (M := Submonoid.powers f) (S := Localization.Away f) (g := θ.toRingHom) hunit x
  have hinj : Function.Injective b := by
    refine (injective_iff_map_eq_zero b).mpr fun z hz ↦ ?_
    obtain ⟨⟨x, y⟩, hxy⟩ := IsLocalization.surj (Submonoid.powers f) z
    have hxy' : z * loc y = loc x := hxy
    have h1 : θ x = 0 := by
      rw [← hb, AlgHom.comp_apply, ← hxy', map_mul, hz, zero_mul]
    have h2 : loc f * loc x = 0 := by rw [← map_mul, hf x h1, map_zero]
    have hf' : IsUnit (loc f) := IsLocalization.Away.algebraMap_isUnit f
    have h3 : loc x = 0 := hf'.mul_right_eq_zero.mp h2
    have hy' : IsUnit (loc y) := IsLocalization.map_units (Localization.Away f) y
    rw [h3] at hxy'
    exact hy'.mul_left_eq_zero.mp hxy'
  obtain ⟨v, hv, hv'⟩ := exists_res_eq_of_injective hinj q ξ' ((univHom R C N).res (specHom loc)) (by
    rw [← res_comp, specHom_comp_specHom, hb, hθ]) s hs hq
  exact ⟨f, hfP, b, v, hb, hv, hv'⟩

/-- The local ring of `Spec E` at the kernel of a map `π` to a field, with its universal property. -/
lemma exists_localRing {E : Type u} [CommRing E] [Algebra R E] [IsNoetherianRing E] (π : E →ₐ[R] k) :
    ∃ (A : Type u) (_ : CommRing A) (_ : Algebra R A) (_ : IsLocalRing A) (_ : IsNoetherianRing A) (a : E →ₐ[R] A) (σ : A →ₐ[R] k),
      σ.comp a = π ∧ RingHom.ker σ.toRingHom = maximalIdeal A ∧ (∀ x, a x = 0 → ∃ y, π y ≠ 0 ∧ y * x = 0) ∧
      ∀ (D : Type u) [CommRing D] [Algebra R D] (g : E →ₐ[R] D), (∀ y, π y ≠ 0 → IsUnit (g y)) → ∃ g' : A →ₐ[R] D, g'.comp a = g ∧
        ∀ g'' : A →ₐ[R] D, g''.comp a = g → g'' = g' := by
  let P : Ideal E := RingHom.ker π.toRingHom
  have hPr : P.IsPrime := RingHom.ker_isPrime _
  obtain ⟨σ, hσ, hker⟩ := exists_localization_map π P rfl
  refine ⟨Localization.AtPrime P, inferInstance, inferInstance, inferInstance, inferInstance, IsScalarTower.toAlgHom R E _, σ, hσ, hker,
    fun x hx ↦ ?_, fun D _ _ g hg ↦ ?_⟩
  · obtain ⟨⟨y, hy⟩, hyx⟩ := (IsLocalization.map_eq_zero_iff P.primeCompl (Localization.AtPrime P) x).mp hx
    exact ⟨y, fun h ↦ hy h, hyx⟩
  · have hunit (y : P.primeCompl) : IsUnit (g y) := hg y fun h ↦ y.2 h
    have h1 : (IsLocalization.liftAlgHom (M := P.primeCompl) (f := g) hunit : Localization.AtPrime P →ₐ[R] D).comp
        (IsScalarTower.toAlgHom R E _) = g := AlgHom.ext fun x ↦
      IsLocalization.lift_eq (M := P.primeCompl) (S := Localization.AtPrime P) (g := g.toRingHom) hunit x
    refine ⟨IsLocalization.liftAlgHom (M := P.primeCompl) (f := g) hunit, h1, fun g'' hg'' ↦ AlgHom.ext fun z ↦ ?_⟩
    have h2 := IsLocalization.ringHom_ext P.primeCompl (S := Localization.AtPrime P) (j := g''.toRingHom)
      (k := (IsLocalization.liftAlgHom (M := P.primeCompl) (f := g) hunit : Localization.AtPrime P →ₐ[R] D).toRingHom)
      (RingHom.ext fun x ↦ (congr($hg'' x)).trans (congr($h1 x)).symm)
    exact congr($h2 z)

/-- The completion of a noetherian local ring. -/
lemma exists_completion (A : Type u) [CommRing A] [Algebra R A] [IsLocalRing A] [IsNoetherianRing A] :
    ∃ (B : Type u) (_ : CommRing B) (_ : Algebra R B) (_ : IsLocalRing B) (_ : IsNoetherianRing B) (_ : IsAdicComplete (maximalIdeal B) B)
      (i : A →ₐ[R] B) (ev : ∀ l, B →ₐ[R] A ⧸ maximalIdeal A ^ l), (∀ l a, ev l (i a) = Ideal.Quotient.mk _ a) ∧
      (∀ l, Function.Surjective (ev l)) ∧ ∀ l x a, ev (l + 1) x = Ideal.Quotient.mk _ a → ev 1 x = Ideal.Quotient.mk _ a := by
  let m := maximalIdeal A
  refine ⟨AdicCompletion m A, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, IsScalarTower.toAlgHom R A _,
    fun l ↦ (AdicCompletion.evalₐ m l).restrictScalars R, fun l a ↦ (AdicCompletion.evalₐ m l).commutes a, fun l ↦ AdicCompletion.surjective_evalₐ m l,
    fun l x a h ↦ ?_⟩
  have h1 := AdicCompletion.factorₐ_evalₐ (A := A) m (Nat.le_add_left 1 l) x
  have h' : AdicCompletion.evalₐ m (l + 1) x = Ideal.Quotient.mk _ a := h
  rw [h'] at h1
  exact h1.symm

/-- A surjective map from a local ring to a quotient `A / m` of another local ring: its kernel is the maximal ideal. -/
lemma ker_eq_maximalIdeal_of_surjective {A B : Type u} [CommRing A] [CommRing B] [IsLocalRing A] [IsLocalRing B]
    (e : B →+* A ⧸ maximalIdeal A ^ 1) (he : Function.Surjective e) : RingHom.ker e = maximalIdeal B := by
  have hK : IsField (A ⧸ maximalIdeal A ^ 1) := (Ideal.Quotient.maximal_ideal_iff_isField_quotient _).mp (by
    rw [pow_one]
    infer_instance)
  have : Nontrivial (A ⧸ maximalIdeal A ^ 1) := hK.nontrivial
  have hle : RingHom.ker e ≤ maximalIdeal B := le_maximalIdeal (RingHom.ker_ne_top e)
  refine le_antisymm hle fun x hx ↦ ?_
  by_contra h
  obtain ⟨y, hy⟩ := hK.mul_inv_cancel (a := e x) h
  obtain ⟨z, rfl⟩ := he y
  have h1 : x * z - 1 ∈ maximalIdeal B := hle (by rw [RingHom.mem_ker, map_sub, map_mul, hy, map_one, sub_self])
  exact (maximalIdeal.isMaximal B).ne_top ((Ideal.eq_top_iff_one _).mpr (by
    have h2 := (maximalIdeal B).sub_mem ((maximalIdeal B).mul_mem_right z hx) h1
    rwa [sub_sub_cancel] at h2))

/-- A map from the quotient by a power of the maximal ideal. -/
lemma exists_quotient_pow {A : Type u} [CommRing A] [Algebra R A] [IsLocalRing A] (σ : A →ₐ[R] k) (hσ : RingHom.ker σ.toRingHom = maximalIdeal A)
    (l : ℕ) : ∃ c : (A ⧸ maximalIdeal A ^ (l + 1)) →ₐ[R] k, c.comp (Ideal.Quotient.mkₐ R _) = σ ∧ IsLocalRing (A ⧸ maximalIdeal A ^ (l + 1)) ∧
      ∀ x, c x = 0 ↔ x ∈ (maximalIdeal A).map (Ideal.Quotient.mk (maximalIdeal A ^ (l + 1))) := by
  let c : (A ⧸ maximalIdeal A ^ (l + 1)) →ₐ[R] k := Ideal.Quotient.liftₐ _ σ fun x hx ↦ by
    have : x ∈ RingHom.ker σ.toRingHom := hσ ▸ Ideal.pow_le_self l.succ_ne_zero hx
    exact this
  have hc : c.comp (Ideal.Quotient.mkₐ R _) = σ := Ideal.Quotient.liftₐ_comp _ _ _
  have hnt : Nontrivial (A ⧸ maximalIdeal A ^ (l + 1)) := c.toRingHom.domain_nontrivial
  refine ⟨c, hc, IsLocalRing.of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective, fun x ↦ ?_⟩
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
  have h1 : c (Ideal.Quotient.mk _ y) = σ y := congr($hc y)
  rw [h1]
  constructor
  · intro h
    have : y ∈ RingHom.ker σ.toRingHom := h
    exact Ideal.mem_map_of_mem _ (hσ ▸ this)
  · intro h
    have h2 : (maximalIdeal A).map (Ideal.Quotient.mk (maximalIdeal A ^ (l + 1))) ≤ RingHom.ker c.toRingHom := by
      rw [Ideal.map_le_iff_le_comap]
      intro z hz
      have h3 : c (Ideal.Quotient.mk _ z) = σ z := congr($hc z)
      have : z ∈ RingHom.ker σ.toRingHom := hσ ▸ hz
      exact h3.trans this
    exact h1.symm.trans (h2 h)

/-- The main step of 4.2 for `H = D(M)`: let `R` be noetherian, `G = Spec C` smooth over `Spec R`, `M` finitely generated, and `ξ : D(M) ⟶ G` a
homomorphism over a field `k`. For a suitable `n > 0`, there is an open subset `D(f)` of the scheme `X_n` of homomorphisms `D(M / M ^ n) ⟶ G`, over which
the universal homomorphism extends to a homomorphism `v` from `D(M)`, such that `ξ` is the value of `v` at a point of `D(f)`. Moreover, the points of
`G` over `k` that commute with the restriction of `ξ` to `D(M / M ^ n)` commute with `ξ`. -/
theorem exists_localChart [IsNoetherianRing R] [Algebra.FiniteType R C] [Smooth (specGrp R C).X.hom] [Group.FG M] (ξ : DiagHom M C (specOver R k)) :
    ∃ (n : ℕ) (_ : 0 < n) (_ : Finite (PowQuot M n)) (f : HomAlg R C (PowQuot M n)) (p : Localization.Away f →ₐ[R] k)
      (v : DiagHom M C (specOver R (Localization.Away f))), v.res (specHom p) = ξ ∧ precompSections (diagMap R (powProj M n)) v =
        (univHom R C (PowQuot M n)).res (specHom (IsScalarTower.toAlgHom R (HomAlg R C (PowQuot M n)) (Localization.Away f))) ∧
      ∀ ⦃Z : Over (Spec (.of R))⦄ (f : Z ⟶ specOver R k) (g : Z ⟶ (specGrp R C).X),
        Centralizes (precompSections (diagMap R (powProj M n)) ξ) f g → Centralizes ξ f g := by
  obtain ⟨s₁, n₁, hs₁, hn₁, h₁⟩ := exists_injOn_powProj ξ
  obtain ⟨n₂, hn₂, h₂⟩ := exists_centralizes_of_field ξ
  -- the first `n`, and the local ring of `X_n` at the point defined by `ξ`
  let n := n₁ * n₂
  have hn : 0 < n := Nat.mul_pos hn₁ hn₂
  have hfin : Finite (PowQuot M n) := finite_powQuot hn
  have hnoeth : IsNoetherianRing (HomAlg R C (PowQuot M n)) := Algebra.FiniteType.isNoetherianRing R _
  obtain ⟨π, hπ⟩ := exists_algHom_univHom (precompSections (diagMap R (powProj M n)) ξ)
  obtain ⟨A, _, _, _, _, a, σ, hσ, hσker, -, hA⟩ := exists_localRing π
  obtain ⟨B, _, _, _, _, _, i, ev, hev, hevs, hev₁⟩ := exists_completion (R := R) A
  -- `ξ` is defined over the residue field
  let mk₁ : A →ₐ[R] A ⧸ maximalIdeal A ^ 1 := Ideal.Quotient.mkₐ R _
  obtain ⟨κ, hκ, hκ'⟩ : ∃ κ : (A ⧸ maximalIdeal A ^ 1) →ₐ[R] k, κ.comp mk₁ = σ ∧ Function.Injective κ := by
    obtain ⟨κ, hκ, -, hκ0⟩ := exists_quotient_pow σ hσker 0
    refine ⟨κ, hκ, (injective_iff_map_eq_zero κ).mpr fun x hx ↦ ?_⟩
    have h1 := (hκ0 x).mp hx
    have h2 : (maximalIdeal A).map (Ideal.Quotient.mk (maximalIdeal A ^ (0 + 1))) = ⊥ := by
      rw [Ideal.map_eq_bot_iff_le_ker, Ideal.mk_ker, zero_add, pow_one]
    rw [h2] at h1
    exact h1
  obtain ⟨ξ₀, hξ₀, hξ₀'⟩ := exists_res_eq_of_injective hκ' (powProj M n) ξ ((univHom R C (PowQuot M n)).res (specHom (mk₁.comp a))) (by
    rw [← res_comp, specHom_comp_specHom, ← AlgHom.comp_assoc, hκ, hσ, hπ]) s₁ hs₁ (h₁ n (Dvd.intro _ rfl))
  -- the lift to the completion
  have hevi : (ev 1).comp i = mk₁ := AlgHom.ext fun x ↦ hev 1 x
  obtain ⟨ξ', hξ', hξ'n⟩ := exists_lift_of_complete (maximalIdeal B) (ev 1) (hevs 1) (ker_eq_maximalIdeal_of_surjective (ev 1).toRingHom (hevs 1))
    (powProj M n) ξ₀ ((univHom R C (PowQuot M n)).res (specHom (i.comp a))) (by
      rw [hξ₀', ← res_comp, specHom_comp_specHom, ← AlgHom.comp_assoc, hevi])
  have hξ'k : ξ'.res (specHom (κ.comp (ev 1))) = ξ := by rw [← specHom_comp_specHom, res_comp, hξ', hξ₀]
  -- the second `n`
  obtain ⟨s₃, n₃, hs₃, hn₃, h₃⟩ := exists_injOn_powProj ξ'
  let n' := n * n₃
  have hnn' : n ∣ n' := Dvd.intro _ rfl
  have hn' : 0 < n' := Nat.mul_pos hn hn₃
  have hfin' : Finite (PowQuot M n') := finite_powQuot hn'
  have hnoeth' : IsNoetherianRing (HomAlg R C (PowQuot M n')) := Algebra.FiniteType.isNoetherianRing R _
  have hcomp {T : Over (Spec (.of R))} (φ : DiagHom M C T) : precompSections (diagMap R (powTrans M hnn')) (precompSections (diagMap R (powProj M n')) φ) =
      precompSections (diagMap R (powProj M n)) φ := by
    have e : diagMap R (powTrans M hnn') ≫ diagMap R (powProj M n') = diagMap R (powProj M n) := diagMap_comp _ _
    rw [← e]
    exact HomSections.ext_app fun Z f x ↦ congrArg (φ.app f) (Category.assoc _ _ _)
  obtain ⟨tr, htr⟩ := exists_algHom_univHom (precompSections (diagMap R (powTrans M hnn')) (univHom R C (PowQuot M n')))
  obtain ⟨θ, hθ⟩ := exists_algHom_univHom (precompSections (diagMap R (powProj M n')) ξ')
  let π' : HomAlg R C (PowQuot M n') →ₐ[R] k := (κ.comp (ev 1)).comp θ
  have hπ' : (univHom R C (PowQuot M n')).res (specHom π') = precompSections (diagMap R (powProj M n')) ξ := by
    rw [← specHom_comp_specHom, res_comp, hθ, res_precompSections, hξ'k]
  have hπtr : π'.comp tr = π := algHom_eq_of_univHom (by
    rw [← specHom_comp_specHom, res_comp, htr, res_precompSections, hπ', hcomp, hπ])
  obtain ⟨A', _, _, _, _, a', σ', hσ', hσ'ker, ha', -⟩ := exists_localRing π'
  -- the map between the local rings
  obtain ⟨j, hj, -⟩ := hA A' (a'.comp tr) fun y hy ↦ by
    by_contra hu
    have h1 : a' (tr y) ∈ RingHom.ker σ'.toRingHom := by
      rw [hσ'ker]
      exact (mem_maximalIdeal _).mpr hu
    have h2 : σ' (a' (tr y)) = π y := by
      rw [← AlgHom.comp_apply σ' a', hσ', ← AlgHom.comp_apply, hπtr]
    exact hy (h2.symm.trans h1)
  have hjσ : σ'.comp j = σ := by
    obtain ⟨g', -, hg'⟩ := hA k π fun y hy ↦ IsUnit.mk0 _ hy
    rw [hg' σ hσ]
    refine hg' _ ?_
    rw [AlgHom.comp_assoc, hj, ← AlgHom.comp_assoc, hσ', hπtr]
  have hjm (x : A) (hx : x ∈ maximalIdeal A) : j x ∈ maximalIdeal A' := by
    rw [← hσ'ker]
    have h1 : x ∈ RingHom.ker σ.toRingHom := hσker ▸ hx
    exact (congr($hjσ x)).trans h1
  -- an element that is zero in the completion is zero in the local ring
  have hzero (x : HomAlg R C (PowQuot M n')) (hx : θ x = 0) : a' x = 0 := by
    have hmem (l : ℕ) : a' x ∈ maximalIdeal A' ^ (l + 1) := by
      obtain ⟨c, hc, hloc, hcker⟩ := exists_quotient_pow σ' hσ'ker l
      let mkl : A' →ₐ[R] A' ⧸ maximalIdeal A' ^ (l + 1) := Ideal.Quotient.mkₐ R _
      let jl : (A ⧸ maximalIdeal A ^ (l + 1)) →ₐ[R] A' ⧸ maximalIdeal A' ^ (l + 1) := Ideal.Quotient.liftₐ _ (mkl.comp j) fun y hy ↦ by
        have h1 : maximalIdeal A ^ (l + 1) ≤ (maximalIdeal A' ^ (l + 1)).comap j.toRingHom := by
          refine le_trans ?_ (Ideal.le_comap_pow _ _)
          exact Ideal.pow_right_mono hjm _
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (h1 hy)
      let T : B →ₐ[R] A' ⧸ maximalIdeal A' ^ (l + 1) := jl.comp (ev (l + 1))
      have hTi : T.comp i = mkl.comp j := AlgHom.ext fun y ↦ by
        change jl (ev (l + 1) (i y)) = _
        rw [hev]
        rfl
      have hcT : c.comp T = κ.comp (ev 1) := AlgHom.ext fun z ↦ by
        obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (ev (l + 1) z)
        have h1 : ev 1 z = Ideal.Quotient.mk _ y := hev₁ l z y hy.symm
        have h2 : c (T z) = σ y := by
          change c (jl (ev (l + 1) z)) = σ y
          rw [← hy]
          change c (mkl (j y)) = σ y
          rw [← AlgHom.comp_apply c mkl, hc, ← AlgHom.comp_apply, hjσ]
        have h3 : κ (ev 1 z) = σ y := by
          rw [h1]
          exact congr($hκ y)
        exact h2.trans h3.symm
      have hcmax : RingHom.ker c.toRingHom = maximalIdeal (A' ⧸ maximalIdeal A' ^ (l + 1)) := by
        refine le_antisymm (le_maximalIdeal (RingHom.ker_ne_top _)) fun y hy ↦ (hcker y).mpr ?_
        obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective y
        refine Ideal.mem_map_of_mem _ ((mem_maximalIdeal _).mpr fun hz ↦ ?_)
        exact (mem_maximalIdeal _).mp hy (hz.map (Ideal.Quotient.mk (maximalIdeal A' ^ (l + 1))))
      have huv : (precompSections (diagMap R (powProj M n')) ξ').res (specHom T) = (univHom R C (PowQuot M n')).res (specHom (mkl.comp a')) := by
        refine eq_of_residueField c hcmax (powTrans M hnn') _ _ ?_ ?_ ?_
        · rw [← res_precompSections, ← res_precompSections, hcomp, hξ'n, ← htr, ← res_comp, ← res_comp, specHom_comp_specHom, specHom_comp_specHom,
            ← AlgHom.comp_assoc, hTi, AlgHom.comp_assoc, AlgHom.comp_assoc, hj]
        · rw [← res_comp, ← res_comp, specHom_comp_specHom, specHom_comp_specHom, hcT, ← AlgHom.comp_assoc, hc, hσ', hπ', res_precompSections, hξ'k]
        · intro Z f g hg
          rw [← res_comp, specHom_comp_specHom, hcT, res_precompSections, hξ'k] at hg ⊢
          rw [hcomp] at hg
          exact (h₂ n (Dvd.intro_left _ rfl) f g hg).precomp _
      have hTθ : T.comp θ = mkl.comp a' := algHom_eq_of_univHom (by
        rw [← specHom_comp_specHom, res_comp, hθ, huv])
      have h1 : mkl (a' x) = 0 := by
        rw [← AlgHom.comp_apply, ← hTθ, AlgHom.comp_apply, hx, map_zero]
      exact Ideal.Quotient.eq_zero_iff_mem.mp h1
    have h1 : a' x ∈ (⨅ l, maximalIdeal A' ^ l : Ideal A') := (Submodule.mem_iInf _).mpr fun l ↦ Ideal.pow_le_pow_right l.le_succ (hmem l)
    rw [Ideal.iInf_pow_eq_bot_of_isLocalRing _ (maximalIdeal.isMaximal A').ne_top] at h1
    exact h1
  -- the chart
  let P : Ideal (HomAlg R C (PowQuot M n')) := RingHom.ker π'.toRingHom
  have hPr : P.IsPrime := RingHom.ker_isPrime _
  have hP (x : HomAlg R C (PowQuot M n')) (hx : x ∉ P) : IsUnit (θ x) := by
    by_contra hu
    have h1 : θ x ∈ RingHom.ker (ev 1).toRingHom := by
      rw [ker_eq_maximalIdeal_of_surjective (ev 1).toRingHom (hevs 1)]
      exact (mem_maximalIdeal _).mpr hu
    have h2 : ev 1 (θ x) = 0 := h1
    refine hx ?_
    change κ (ev 1 (θ x)) = 0
    rw [h2, map_zero]
  obtain ⟨f, -, b, v, -, hv, hv'⟩ := exists_chart_of_injective (powProj M n') ξ' θ hθ s₃ hs₃ (h₃ n' (Dvd.intro_left _ rfl)) P hP fun x hx ↦ by
    obtain ⟨y, hy, hyx⟩ := ha' x (hzero x hx)
    exact ⟨y, fun h ↦ hy h, hyx⟩
  refine ⟨n', hn', hfin', f, (κ.comp (ev 1)).comp b, v, ?_, hv', h₂ n' ?_⟩
  · rw [← specHom_comp_specHom, res_comp, hv, hξ'k]
  · exact (Dvd.intro_left n₁ rfl : n₂ ∣ n).trans hnn'

end Chart

end SGA.SGA3.ExposeXI
