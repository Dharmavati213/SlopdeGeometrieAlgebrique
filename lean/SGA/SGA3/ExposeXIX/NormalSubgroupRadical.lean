/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeXIX.SemisimpleCentre

/-!
# SGA 3, Exposé XIX, 1.7.1: the radicals of a normal subgroup

Let `G` be a smooth connected affine group over an algebraically closed field, and `H` a smooth connected normal closed subgroup. SGA says:
`rad(H) = (rad(G) ∩ H)^0_red` and `rad^u(H) = (rad^u(G) ∩ H)^0_red`.

The group `(A ∩ H)^0_red` is the largest smooth connected subgroup of `A ∩ H`. So we state 1.7.1 in this form: a homomorphism from a smooth connected group `U` to `H` has values in
`rad(H)` iff it has values in `rad(G)`.

* `exists_fac_unipotentRadical_iff`: the unipotent radical.
* `exists_fac_radical_iff`: the radical.
-/

set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory TensorProduct
open MonObj SGA.SGA3.ExposeVIII SGA.SGA3.ExposeIX GroupScheme HopfNormal
open SGA.SGA3.ExposeVIA (grpHom exists_grpHom_eq ptEquiv ptEquiv_res exists_fac_of_ker_le surjective_of_isClosedImmersion isNormal_of_rangeFunctor rangeFunctor_isNormal_of_iso)
open SGA.SGA3.ExposeXVII (finiteType_of_iso isIso_left_of_grpIso)
open SGA.SGA3.ExposeXII (isDomain_of_specGrp_iso)

namespace SGA.SGA3.ExposeXIX

variable {k : Type u} [Field k] [IsAlgClosed k]

section Hopf

variable {C D E : Type u} [CommRing C] [HopfAlgebra k C] [CommRing D] [HopfAlgebra k D] [CommRing E] [HopfAlgebra k E]

/-- Let `H` be a normal closed subgroup of `G`, and `R` an integral normal subgroup of `H` that contains every normal subgroup of `H` which is isomorphic to it. Then `R` is normal
in `G`. -/
lemma isNormal_of_least_among [Algebra.FiniteType k C] [IsDomain C] {σ : C →ₐc[k] D} (hσ : Function.Surjective σ) (hσn : HopfNormal.IsNormal σ) {ρ : D →ₐc[k] E}
    (hρ : Function.Surjective ρ) (hρn : HopfNormal.IsNormal ρ)
    (hmin : ∀ f : D →ₐc[k] E, Function.Surjective f → HopfNormal.IsNormal f → RingHom.ker (ρ : D →+* E) ≤ RingHom.ker (f : D →+* E)) : HopfNormal.IsNormal (ρ.comp σ) := by
  have hπ : Function.Surjective (ρ.comp σ) := hρ.comp hσ
  refine HopfRadical.isNormal_of_points hπ fun p c hc ↦ ?_
  let a (A : Type u) [CommRing A] [Algebra k A] : Pt k C A := push (Algebra.ofId k A) p
  have ha {A B : Type u} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B] (φ : A →ₐ[k] B) : push φ (a A) = a B := pt_ext fun c ↦ φ.commutes (p c)
  obtain ⟨x, hx⟩ := hσn E (a E) (res ρ (gen k E))
  have hinj (A : Type u) [CommRing A] [Algebra k A] : Function.Injective (res σ : Pt k D A →* Pt k C A) := HopfRadical.res_injective hσ
  have hpush {A : Type u} [CommRing A] [Algebra k A] (φ : E →ₐ[k] A) : res σ (push φ x) = a A * res σ (res ρ (push φ (gen k E))) * (a A)⁻¹ := by
    rw [← push_res, ← hx, map_mul, map_mul, map_inv, ha, push_res, push_res]
  -- the conjugate subgroup
  obtain ⟨f, hf⟩ := exists_bialgHom_of_point x (hinj _ (by
    rw [hpush, push_comul_gen, map_mul, map_mul, map_mul, hpush, hpush]
    group)) (hinj _ (by
    rw [hpush]
    have h1 : push (Bialgebra.counitAlgHom k E) (gen k E) = 1 := rfl
    rw [h1, map_one, map_one, _root_.mul_one, mul_inv_cancel]))
  have hfx (d : D) : f d = x d := congr(($hf).ofConv d)
  have hfs : Function.Surjective f := by
    let S : Subalgebra k E := AlgHom.range (f : D →ₐ[k] E)
    let x' : Pt k D S := WithConv.toConv ((f : D →ₐ[k] E).rangeRestrict)
    have hx' : push S.val x' = x := pt_ext fun d ↦ hfx d
    let y : Pt k C S := (a S)⁻¹ * res σ x' * a S
    have hy : push S.val y = res σ (res ρ (gen k E)) := by
      rw [map_mul, map_mul, map_inv, ha, push_res, hx', ← hx]
      group
    intro e
    obtain ⟨c, rfl⟩ := hπ e
    have h1 : S.val (y c) = ρ (σ c) := congr(($hy).ofConv c)
    obtain ⟨d, hd⟩ := (y c).2
    exact ⟨d, hd.trans h1⟩
  have hfres {A : Type u} [CommRing A] [Algebra k A] (n : Pt k E A) : res σ (res f n) = a A * res σ (res ρ n) * (a A)⁻¹ := by
    have h1 : res f n = push n.ofConv x := by rw [← hf]; rfl
    rw [h1, hpush]
    rfl
  have hfn : HopfNormal.IsNormal f := fun A _ _ g n ↦ by
    obtain ⟨g', hg'⟩ := hσn.conj (a A) g
    obtain ⟨n', hn'⟩ := hρn A g' n
    refine ⟨n', hinj A ?_⟩
    rw [map_mul, map_mul, map_inv, hfres, hfres, ← hn', map_mul, map_mul, map_inv, ← hg']
    group
  have h1 : f (σ c) = 0 := hmin f hfs hfn (show σ c ∈ RingHom.ker (ρ : D →+* E) from hc)
  have h2 : (a E * res (ρ.comp σ) (gen k E) * (a E)⁻¹) c = x (σ c) := congr(($hx).ofConv c)
  change (a E * res (ρ.comp σ) (gen k E) * (a E)⁻¹) c = 0
  rw [h2, ← hfx, h1]

omit [IsAlgClosed k] in
/-- The quotient of a normal subgroup of `G` by the intersection with `H`: the intersection is normal in `H`. -/
lemma isNormal_quotient_map {σ : C →ₐc[k] D} {π : C →ₐc[k] E} (hπ : Function.Surjective π) (hπn : HopfNormal.IsNormal π)
    [((RingHom.ker (π : C →+* E)).map (σ : C →+* D)).IsHopfIdeal k] :
    HopfNormal.IsNormal (Bialgebra.Quotient.mkBialgHom (R := k) ((RingHom.ker (π : C →+* E)).map (σ : C →+* D))) := fun A _ _ g n ↦ by
  let I := (RingHom.ker (π : C →+* E)).map (σ : C →+* D)
  let τ : D →ₐc[k] D ⧸ I := Bialgebra.Quotient.mkBialgHom (R := k) I
  have hτ : Function.Surjective τ := Ideal.Quotient.mk_surjective
  -- the point of the intersection as a point of the normal subgroup
  have hfac (x : Pt k C A) (hx : ∀ c, π c = 0 → x c = 0) : ∃ y : Pt k E A, res π y = x :=
    ⟨WithConv.toConv (AlgHom.liftOfSurjective (π : C →ₐ[k] E) hπ x.ofConv hx), pt_ext fun c ↦ AlgHom.liftOfSurjective_apply (π : C →ₐ[k] E) hπ x.ofConv hx c⟩
  obtain ⟨y, hy⟩ := hfac (res σ (res τ n)) fun c hc ↦ by
    have h1 : τ (σ c) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem (σ : C →+* D) hc)
    rw [res_apply, res_apply, h1]
    exact map_zero n.ofConv
  obtain ⟨y', hy'⟩ := hπn A (res σ g) y
  let x : Pt k D A := g * res τ n * g⁻¹
  have hx : res σ x = res π y' := by
    rw [← hy', hy, map_mul, map_mul, map_inv]
  have hxI (d : D) (hd : d ∈ RingHom.ker (τ : D →+* D ⧸ I)) : x.ofConv d = 0 := by
    have hd' : d ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp hd
    have hle : I ≤ RingHom.ker (x.ofConv : D →+* A) := Ideal.map_le_iff_le_comap.mpr fun c hc ↦ by
      have h1 : (res σ x) c = (res π y') c := by rw [hx]
      rw [res_apply, res_apply, show π c = 0 from hc] at h1
      exact h1.trans (map_zero y'.ofConv)
    exact hle hd'
  exact ⟨WithConv.toConv (AlgHom.liftOfSurjective (τ : D →ₐ[k] D ⧸ I) hτ x.ofConv hxI), pt_ext fun d ↦
    (AlgHom.liftOfSurjective_apply (τ : D →ₐ[k] D ⧸ I) hτ x.ofConv hxI d).symm⟩

omit [IsAlgClosed k] in
/-- Let `I` be a closed subgroup, and `J` a larger ideal, which is contained in the ideal of the reduced identity component of `I`. A homomorphism from an integral group has values in the
first subgroup iff it has values in the second one. -/
lemma le_ker_iff_of_identityPrime [Algebra.FiniteType k D] {I J : Ideal D} [I.IsHopfIdeal k] (hIJ : I ≤ J)
    (hJ : ∀ P : Ideal (D ⧸ I), HopfRadical.IsIdentityPrime (k := k) P → J ≤ P.comap (Ideal.Quotient.mk I)) {F : Type u} [CommRing F] [HopfAlgebra k F] [IsDomain F] (f : D →ₐc[k] F) :
    J ≤ RingHom.ker (f : D →+* F) ↔ I ≤ RingHom.ker (f : D →+* F) := by
  refine ⟨fun h ↦ hIJ.trans h, fun h ↦ ?_⟩
  let g : D ⧸ I →ₐ[k] F := Ideal.Quotient.liftₐ I (f : D →ₐ[k] F) fun x hx ↦ h hx
  have hgp : (RingHom.ker (g : D ⧸ I →+* F)).IsPrime := RingHom.ker_isPrime _
  have hle : RingHom.ker (g : D ⧸ I →+* F) ≤ RingHom.ker (Bialgebra.counitAlgHom k (D ⧸ I)) := fun x hx ↦ by
    obtain ⟨d, rfl⟩ := Ideal.Quotient.mk_surjective x
    have h1 : f d = 0 := hx
    change Coalgebra.counit (R := k) (Bialgebra.Quotient.mkBialgHom (R := k) I d) = 0
    rw [CoalgHomClass.counit_comp_apply, ← CoalgHomClass.counit_comp_apply f, h1, map_zero]
  obtain ⟨P, hP, hPle⟩ := Ideal.exists_minimalPrimes_le (I := ⊥) (J := RingHom.ker (g : D ⧸ I →+* F)) bot_le
  intro d hd
  have h1 : Ideal.Quotient.mk I d ∈ P := hJ P ⟨hP, hPle.trans hle⟩ hd
  exact hPle h1

end Hopf

section Scheme

variable {G H : Grp (Over (Spec (.of k)))} [IsAffineHom G.X.hom] [Smooth G.X.hom] [ConnectedSpace G.X.left] [Smooth H.X.hom] [ConnectedSpace H.X.left]

omit [IsAlgClosed k] in
/-- A homomorphism of affine groups factors through a closed subgroup iff the functions that are zero on the subgroup are mapped to zero. -/
lemma exists_fac_iff {G U R : Grp (Over (Spec (.of k)))} {C F E : Type u} [CommRing C] [HopfAlgebra k C] [CommRing F] [HopfAlgebra k F] [CommRing E] [HopfAlgebra k E]
    {eG : G ≅ specGrp k C} {eU : U ≅ specGrp k F} {eR : R ≅ specGrp k E} {u : U ⟶ G} {j : R ⟶ G} {f : C →ₐc[k] F} {π : C →ₐc[k] E} (hf : grpHom f = eU.inv ≫ u ≫ eG.hom)
    (hπ : grpHom π = eR.inv ≫ j ≫ eG.hom) (hπs : Function.Surjective π) : (∃ v : U ⟶ R, v ≫ j = u) ↔ RingHom.ker (π : C →+* E) ≤ RingHom.ker (f : C →+* F) := by
  constructor
  · rintro ⟨v, hv⟩ c hc
    obtain ⟨w, hw⟩ := exists_grpHom_eq (eU.inv ≫ v ≫ eR.hom)
    have h1 : grpHom f = grpHom w ≫ grpHom π := by
      rw [hw, hπ, hf, ← hv]
      simp only [Category.assoc, Iso.hom_inv_id_assoc]
    have h2 : res f (gen k F) = res π (res w (gen k F)) := by
      refine (ptEquiv (k := k) (C := C) F).injective ?_
      rw [← ptEquiv_res, ← ptEquiv_res, ← ptEquiv_res, h1, Category.assoc]
      rfl
    have h3 : f c = w (π c) := congr(($h2).ofConv c)
    change f c = 0
    rw [h3, show π c = 0 from hc, map_zero]
  · intro h
    obtain ⟨v, hv⟩ := exists_fac_of_ker_le π hπs f fun c hc ↦ h hc
    refine ⟨eU.hom ≫ v ≫ eR.inv, ?_⟩
    have h1 : eR.inv ≫ j = grpHom π ≫ eG.inv := by rw [hπ, Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rw [Category.assoc, Category.assoc, h1, reassoc_of% hv, hf]
    simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id]

/-- XIX 1.7.1: let `i : H ⟶ G` be a smooth connected normal closed subgroup of a smooth connected affine group over an algebraically closed field, and `j : R ⟶ G`, `j' : R' ⟶ H` the
unipotent radicals. A homomorphism from a smooth connected affine group to `H` has values in the unipotent radical of `H` iff it has values in the unipotent radical of `G`.
(SGA: `rad^u(H) = (rad^u(G) ∩ H)^0_red`.) -/
theorem exists_fac_unipotentRadical_iff (i : H ⟶ G) [IsClosedImmersion i.hom.hom.left] (hi : (rangeFunctor i.hom.hom).IsNormal) {R R' : Grp (Over (Spec (.of k)))} {j : R ⟶ G}
    {j' : R' ⟶ H} (hj : IsConnectedUnipotentNormal j) (hmax : ∀ (U : Grp (Over (Spec (.of k)))) (c : U ⟶ G), IsConnectedUnipotentNormal c → ∃ v : U ⟶ R, v ≫ j = c)
    (hj' : IsConnectedUnipotentNormal j') (hmax' : ∀ (U : Grp (Over (Spec (.of k)))) (c : U ⟶ H), IsConnectedUnipotentNormal c → ∃ v : U ⟶ R', v ≫ j' = c)
    {U : Grp (Over (Spec (.of k)))} [IsAffineHom U.X.hom] [Smooth U.X.hom] [ConnectedSpace U.X.left] (u : U ⟶ H) : (∃ v : U ⟶ R', v ≫ j' = u) ↔ ∃ v : U ⟶ R, v ≫ j = u ≫ i := by
  have haH : IsAffineHom H.X.hom := by
    rw [← Over.w i.hom.hom]
    infer_instance
  obtain ⟨C, _, _, ⟨eG⟩⟩ := exists_specGrp_iso (R := CommRingCat.of k) G
  obtain ⟨D, _, _, ⟨eH⟩⟩ := exists_specGrp_iso (R := CommRingCat.of k) H
  obtain ⟨F, _, _, ⟨eU⟩⟩ := exists_specGrp_iso (R := CommRingCat.of k) U
  have hftC : Algebra.FiniteType k C := finiteType_of_iso eG
  have hdomC : IsDomain C := isDomain_of_specGrp_iso eG
  have hftD : Algebra.FiniteType k D := finiteType_of_iso eH
  have hdomD : IsDomain D := isDomain_of_specGrp_iso eH
  have hdomF : IsDomain F := isDomain_of_specGrp_iso eU
  obtain ⟨σ, hσ⟩ := exists_grpHom_eq (eH.inv ≫ i ≫ eG.hom)
  obtain ⟨f, hf⟩ := exists_grpHom_eq (eU.inv ≫ u ≫ eH.hom)
  have i1 := isIso_left_of_grpIso eG
  have i2 : IsIso eH.inv.hom.hom.left := isIso_left_of_grpIso eH.symm
  have hσs : Function.Surjective σ := by
    have h4 : IsClosedImmersion (grpHom σ).hom.hom.left := by
      rw [hσ]
      change IsClosedImmersion (eH.inv.hom.hom.left ≫ i.hom.hom.left ≫ eG.hom.hom.hom.left)
      infer_instance
    have h5 : IsClosedImmersion (Spec.map (CommRingCat.ofHom (σ : C →+* D))) := h4
    exact surjective_of_isClosedImmersion (CommRingCat.ofHom (σ : C →+* D))
  have hσn : HopfNormal.IsNormal σ := isNormal_of_rangeFunctor (rangeFunctor_isNormal_of_iso i (grpHom σ) eG eH hσ.symm hi)
  obtain ⟨E, _, _, eR, π, hπ, hπs, hEU⟩ := exists_isUnipotentNormal eG hj
  obtain ⟨E', _, _, eR', ρ, hρ, hρs, hEU'⟩ := exists_isUnipotentNormal eH hj'
  -- the ideals of the radicals are the smallest ones
  have hmin (J : Ideal C) (hJ : HopfRadical.IsUnipotentNormal (k := k) J) : RingHom.ker (π : C →+* E) ≤ J := by
    obtain ⟨E₁, _, _, κ, hκ, hκk, hU⟩ := exists_isConnectedUnipotentNormal eG hJ
    rw [← hκk]
    refine (exists_fac_iff (eG := eG) (eU := Iso.refl (specGrp k E₁)) (eR := eR) ?_ hπ hπs).mp (hmax _ _ hU)
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    exact (Category.id_comp _).symm
  have hmin' (J : Ideal D) (hJ : HopfRadical.IsUnipotentNormal (k := k) J) : RingHom.ker (ρ : D →+* E') ≤ J := by
    obtain ⟨E₁, _, _, κ, hκ, hκk, hU⟩ := exists_isConnectedUnipotentNormal eH hJ
    rw [← hκk]
    refine (exists_fac_iff (eG := eH) (eU := Iso.refl (specGrp k E₁)) (eR := eR') ?_ hρ hρs).mp (hmax' _ _ hU)
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    exact (Category.id_comp _).symm
  let I : Ideal D := (RingHom.ker (π : C →+* E)).map (σ : C →+* D)
  have hI : I.IsHopfIdeal k := isHopfIdeal_map σ π
  have key : RingHom.ker (ρ : D →+* E') ≤ RingHom.ker (f : D →+* F) ↔ I ≤ RingHom.ker (f : D →+* F) := by
    refine le_ker_iff_of_identityPrime ?_ (fun P hP ↦ ?_) f
    · -- the unipotent radical of `H` is normal in `G`
      obtain ⟨E₂, _, _, ρ₂, hρ₂s, hρ₂k, hE₂, hE₂u, hρ₂n⟩ := hEU'
      have h1 : HopfNormal.IsNormal (ρ₂.comp σ) := isNormal_of_least_among hσs hσn hρ₂s hρ₂n fun g hg hgn ↦ by
        rw [hρ₂k]
        exact hmin' _ ⟨E₂, inferInstance, inferInstance, g, hg, rfl, hE₂, hE₂u, hgn⟩
      have h2 := hmin _ ⟨E₂, inferInstance, inferInstance, ρ₂.comp σ, hρ₂s.comp hσs, rfl, hE₂, hE₂u, h1⟩
      refine Ideal.map_le_iff_le_comap.mpr fun c hc ↦ ?_
      have h3 : σ c ∈ RingHom.ker (ρ₂ : D →+* E₂) := h2 hc
      rw [hρ₂k] at h3
      exact h3
    · -- the reduced identity component of the intersection is a unipotent normal subgroup of `H`
      obtain ⟨E₁, _, _, π₁, hπ₁s, hπ₁k, hE₁, hE₁u, hπ₁n⟩ := hEU
      have hIk : I = (RingHom.ker (π₁ : C →+* E₁)).map (σ : C →+* D) := by rw [hπ₁k]
      have hftW : Algebra.FiniteType k (D ⧸ I) := Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k I) Ideal.Quotient.mk_surjective
      obtain ⟨P', hP', hP'h⟩ := HopfRadical.exists_identityPrime k (D ⧸ I)
      obtain rfl : P' = P := hP'.eq hP
      let τ₀ : D →ₐc[k] D ⧸ I := Bialgebra.Quotient.mkBialgHom (R := k) I
      have hτ₀ : Function.Surjective τ₀ := Ideal.Quotient.mk_surjective
      let τ : D ⧸ I →ₐc[k] (D ⧸ I) ⧸ P' := Bialgebra.Quotient.mkBialgHom P'
      have hτ : Function.Surjective τ := Ideal.Quotient.mk_surjective
      have hPp : P'.IsPrime := hP'.1.1.1
      have hτ₀n : HopfNormal.IsNormal τ₀ := by
        refine isNormal_quotient_map hπs ?_
        have h1 : ∀ c, π c = 0 ↔ π₁ c = 0 := fun c ↦ by
          have h2 : c ∈ RingHom.ker (π : C →+* E) ↔ c ∈ RingHom.ker (π₁ : C →+* E₁) := by rw [hπ₁k]
          exact h2
        obtain ⟨w, hw⟩ := HopfRadical.exists_bialgHom_factor π₁ hπ₁s π fun c hc ↦ (h1 c).mpr hc
        obtain ⟨w', hw'⟩ := HopfRadical.exists_bialgHom_factor π hπs π₁ fun c hc ↦ (h1 c).mp hc
        intro A _ _ g n
        obtain ⟨n', hn'⟩ := hπ₁n A g (res w n)
        refine ⟨res w' n', ?_⟩
        have e1 : res π n = res π₁ (res w n) := by rw [← hw]; rfl
        have e2 : res π (res w' n') = res π₁ n' := by rw [← hw']; rfl
        rw [e1, e2, hn']
      have hWu : HopfUnipotent.IsCounipotent k (D ⧸ I) := by
        have hftE₁ : Algebra.FiniteType k E₁ := Algebra.FiniteType.of_surjective (π₁ : C →ₐ[k] E₁) hπ₁s
        obtain ⟨w, hw⟩ := HopfRadical.exists_bialgHom_factor π₁ hπ₁s (τ₀.comp σ) fun c hc ↦ by
          refine Ideal.Quotient.eq_zero_iff_mem.mpr ?_
          rw [hIk]
          exact Ideal.mem_map_of_mem (σ : C →+* D) hc
        refine ExposeXVII.isCounipotent_of_surjective hE₁u w fun x ↦ ?_
        obtain ⟨d, rfl⟩ := hτ₀ x
        obtain ⟨c, rfl⟩ := hσs d
        exact ⟨π₁ c, congr($hw c)⟩
      have h1 := hmin' _ ⟨(D ⧸ I) ⧸ P', inferInstance, inferInstance, τ.comp τ₀, hτ.comp hτ₀, rfl, Ideal.Quotient.isDomain P',
        ExposeXVII.isCounipotent_of_surjective hWu τ hτ, HopfRadical.isNormal_identityPrime hτ₀ hτ₀n hP'⟩
      intro d hd
      have h2 : Ideal.Quotient.mk P' (Ideal.Quotient.mk I d) = 0 := h1 hd
      have h3 : Ideal.Quotient.mk I d ∈ P' := Ideal.Quotient.eq_zero_iff_mem.mp h2
      exact h3
  have hfσ : grpHom (f.comp σ) = eU.inv ≫ (u ≫ i) ≫ eG.hom := by
    have h7 : grpHom (f.comp σ) = grpHom f ≫ grpHom σ := by
      refine Grp.hom_ext _ _ (Over.OverMorphism.ext ?_)
      change Spec.map _ = Spec.map _ ≫ Spec.map _
      rw [← Spec.map_comp]
      rfl
    rw [h7, hf, hσ]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [exists_fac_iff hf hρ hρs, exists_fac_iff hfσ hπ hπs, key]
  exact Ideal.map_le_iff_le_comap

/-- XIX 1.7.1: let `i : H ⟶ G` be a smooth connected normal closed subgroup of a smooth connected affine group over an algebraically closed field, and `j : R ⟶ G`, `j' : R' ⟶ H` the
radicals. A homomorphism from a smooth connected affine group to `H` has values in the radical of `H` iff it has values in the radical of `G`. (SGA: `rad(H) = (rad(G) ∩ H)^0_red`.) -/
theorem exists_fac_radical_iff (i : H ⟶ G) [IsClosedImmersion i.hom.hom.left] (hi : (rangeFunctor i.hom.hom).IsNormal) {R R' : Grp (Over (Spec (.of k)))} {j : R ⟶ G}
    {j' : R' ⟶ H} (hj : IsConnectedSolvableNormal j) (hmax : ∀ (U : Grp (Over (Spec (.of k)))) (c : U ⟶ G), IsConnectedSolvableNormal c → ∃ v : U ⟶ R, v ≫ j = c)
    (hj' : IsConnectedSolvableNormal j') (hmax' : ∀ (U : Grp (Over (Spec (.of k)))) (c : U ⟶ H), IsConnectedSolvableNormal c → ∃ v : U ⟶ R', v ≫ j' = c)
    {U : Grp (Over (Spec (.of k)))} [IsAffineHom U.X.hom] [Smooth U.X.hom] [ConnectedSpace U.X.left] (u : U ⟶ H) : (∃ v : U ⟶ R', v ≫ j' = u) ↔ ∃ v : U ⟶ R, v ≫ j = u ≫ i := by
  have haH : IsAffineHom H.X.hom := by
    rw [← Over.w i.hom.hom]
    infer_instance
  obtain ⟨C, _, _, ⟨eG⟩⟩ := exists_specGrp_iso (R := CommRingCat.of k) G
  obtain ⟨D, _, _, ⟨eH⟩⟩ := exists_specGrp_iso (R := CommRingCat.of k) H
  obtain ⟨F, _, _, ⟨eU⟩⟩ := exists_specGrp_iso (R := CommRingCat.of k) U
  have hftC : Algebra.FiniteType k C := finiteType_of_iso eG
  have hdomC : IsDomain C := isDomain_of_specGrp_iso eG
  have hftD : Algebra.FiniteType k D := finiteType_of_iso eH
  have hdomD : IsDomain D := isDomain_of_specGrp_iso eH
  have hdomF : IsDomain F := isDomain_of_specGrp_iso eU
  obtain ⟨σ, hσ⟩ := exists_grpHom_eq (eH.inv ≫ i ≫ eG.hom)
  obtain ⟨f, hf⟩ := exists_grpHom_eq (eU.inv ≫ u ≫ eH.hom)
  have i1 := isIso_left_of_grpIso eG
  have i2 : IsIso eH.inv.hom.hom.left := isIso_left_of_grpIso eH.symm
  have hσs : Function.Surjective σ := by
    have h4 : IsClosedImmersion (grpHom σ).hom.hom.left := by
      rw [hσ]
      change IsClosedImmersion (eH.inv.hom.hom.left ≫ i.hom.hom.left ≫ eG.hom.hom.hom.left)
      infer_instance
    have h5 : IsClosedImmersion (Spec.map (CommRingCat.ofHom (σ : C →+* D))) := h4
    exact surjective_of_isClosedImmersion (CommRingCat.ofHom (σ : C →+* D))
  have hσn : HopfNormal.IsNormal σ := isNormal_of_rangeFunctor (rangeFunctor_isNormal_of_iso i (grpHom σ) eG eH hσ.symm hi)
  obtain ⟨E, _, _, eR, π, hπ, hπs, hEU⟩ := exists_isSolvableNormal eG hj
  obtain ⟨E', _, _, eR', ρ, hρ, hρs, hEU'⟩ := exists_isSolvableNormal eH hj'
  have hmin (J : Ideal C) (hJ : HopfRadical.IsSolvableNormal (k := k) J) : RingHom.ker (π : C →+* E) ≤ J := by
    obtain ⟨E₁, _, _, κ, hκ, hκk, hU⟩ := exists_isConnectedSolvableNormal eG hJ
    rw [← hκk]
    refine (exists_fac_iff (eG := eG) (eU := Iso.refl (specGrp k E₁)) (eR := eR) ?_ hπ hπs).mp (hmax _ _ hU)
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    exact (Category.id_comp _).symm
  have hmin' (J : Ideal D) (hJ : HopfRadical.IsSolvableNormal (k := k) J) : RingHom.ker (ρ : D →+* E') ≤ J := by
    obtain ⟨E₁, _, _, κ, hκ, hκk, hU⟩ := exists_isConnectedSolvableNormal eH hJ
    rw [← hκk]
    refine (exists_fac_iff (eG := eH) (eU := Iso.refl (specGrp k E₁)) (eR := eR') ?_ hρ hρs).mp (hmax' _ _ hU)
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    exact (Category.id_comp _).symm
  let I : Ideal D := (RingHom.ker (π : C →+* E)).map (σ : C →+* D)
  have hI : I.IsHopfIdeal k := isHopfIdeal_map σ π
  have key : RingHom.ker (ρ : D →+* E') ≤ RingHom.ker (f : D →+* F) ↔ I ≤ RingHom.ker (f : D →+* F) := by
    refine le_ker_iff_of_identityPrime ?_ (fun P hP ↦ ?_) f
    · obtain ⟨E₂, _, _, ρ₂, hρ₂s, hρ₂k, hE₂, hE₂u, hρ₂n⟩ := hEU'
      have h1 : HopfNormal.IsNormal (ρ₂.comp σ) := isNormal_of_least_among hσs hσn hρ₂s hρ₂n fun g hg hgn ↦ by
        rw [hρ₂k]
        exact hmin' _ ⟨E₂, inferInstance, inferInstance, g, hg, rfl, hE₂, hE₂u, hgn⟩
      have h2 := hmin _ ⟨E₂, inferInstance, inferInstance, ρ₂.comp σ, hρ₂s.comp hσs, rfl, hE₂, hE₂u, h1⟩
      refine Ideal.map_le_iff_le_comap.mpr fun c hc ↦ ?_
      have h3 : σ c ∈ RingHom.ker (ρ₂ : D →+* E₂) := h2 hc
      rw [hρ₂k] at h3
      exact h3
    · obtain ⟨E₁, _, _, π₁, hπ₁s, hπ₁k, hE₁, hE₁s, hπ₁n⟩ := hEU
      have hIk : I = (RingHom.ker (π₁ : C →+* E₁)).map (σ : C →+* D) := by rw [hπ₁k]
      have hftW : Algebra.FiniteType k (D ⧸ I) := Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k I) Ideal.Quotient.mk_surjective
      obtain ⟨P', hP', hP'h⟩ := HopfRadical.exists_identityPrime k (D ⧸ I)
      obtain rfl : P' = P := hP'.eq hP
      let τ₀ : D →ₐc[k] D ⧸ I := Bialgebra.Quotient.mkBialgHom (R := k) I
      have hτ₀ : Function.Surjective τ₀ := Ideal.Quotient.mk_surjective
      let τ : D ⧸ I →ₐc[k] (D ⧸ I) ⧸ P' := Bialgebra.Quotient.mkBialgHom P'
      have hτ : Function.Surjective τ := Ideal.Quotient.mk_surjective
      have hPp : P'.IsPrime := hP'.1.1.1
      have hτ₀n : HopfNormal.IsNormal τ₀ := by
        refine isNormal_quotient_map hπs ?_
        have h1 : ∀ c, π c = 0 ↔ π₁ c = 0 := fun c ↦ by
          have h2 : c ∈ RingHom.ker (π : C →+* E) ↔ c ∈ RingHom.ker (π₁ : C →+* E₁) := by rw [hπ₁k]
          exact h2
        obtain ⟨w, hw⟩ := HopfRadical.exists_bialgHom_factor π₁ hπ₁s π fun c hc ↦ (h1 c).mpr hc
        obtain ⟨w', hw'⟩ := HopfRadical.exists_bialgHom_factor π hπs π₁ fun c hc ↦ (h1 c).mp hc
        intro A _ _ g n
        obtain ⟨n', hn'⟩ := hπ₁n A g (res w n)
        refine ⟨res w' n', ?_⟩
        have e1 : res π n = res π₁ (res w n) := by rw [← hw]; rfl
        have e2 : res π (res w' n') = res π₁ n' := by rw [← hw']; rfl
        rw [e1, e2, hn']
      have hWs : Group.IsSolvable (Pt k (D ⧸ I) k) := by
        obtain ⟨w, hw⟩ := HopfRadical.exists_bialgHom_factor π₁ hπ₁s (τ₀.comp σ) fun c hc ↦ by
          refine Ideal.Quotient.eq_zero_iff_mem.mpr ?_
          rw [hIk]
          exact Ideal.mem_map_of_mem (σ : C →+* D) hc
        refine Group.isSolvable_of_isSolvable_injective (f := (res w : Pt k (D ⧸ I) k →* Pt k E₁ k)) (HopfRadical.res_injective fun x ↦ ?_)
        obtain ⟨d, rfl⟩ := hτ₀ x
        obtain ⟨c, rfl⟩ := hσs d
        exact ⟨π₁ c, congr($hw c)⟩
      have h1 := hmin' _ ⟨(D ⧸ I) ⧸ P', inferInstance, inferInstance, τ.comp τ₀, hτ.comp hτ₀, rfl, Ideal.Quotient.isDomain P',
        Group.isSolvable_of_isSolvable_injective (f := (res τ : Pt k ((D ⧸ I) ⧸ P') k →* Pt k (D ⧸ I) k)) (HopfRadical.res_injective hτ),
        HopfRadical.isNormal_identityPrime hτ₀ hτ₀n hP'⟩
      intro d hd
      have h2 : Ideal.Quotient.mk P' (Ideal.Quotient.mk I d) = 0 := h1 hd
      have h3 : Ideal.Quotient.mk I d ∈ P' := Ideal.Quotient.eq_zero_iff_mem.mp h2
      exact h3
  have hfσ : grpHom (f.comp σ) = eU.inv ≫ (u ≫ i) ≫ eG.hom := by
    have h7 : grpHom (f.comp σ) = grpHom f ≫ grpHom σ := by
      refine Grp.hom_ext _ _ (Over.OverMorphism.ext ?_)
      change Spec.map _ = Spec.map _ ≫ Spec.map _
      rw [← Spec.map_comp]
      rfl
    rw [h7, hf, hσ]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [exists_fac_iff hf hρ hρs, exists_fac_iff hfσ hπ hπs, key]
  exact Ideal.map_le_iff_le_comap

/-- XIX 1.7.1, 1.8: a smooth connected normal closed subgroup of a semisimple group over an algebraically closed field is semisimple. -/
theorem IsSemisimpleGroup.normal {G H : Grp (Over (Spec (.of k)))} (hG : IsSemisimpleGroup G) (i : H ⟶ G) [IsClosedImmersion i.hom.hom.left] [Smooth H.X.hom] [ConnectedSpace H.X.left]
    (hi : (rangeFunctor i.hom.hom).IsNormal) : IsSemisimpleGroup H := by
  have h1 := hG.isAffineHom
  have h2 := hG.smooth
  have h3 := hG.connectedSpace
  have haH : IsAffineHom H.X.hom := by
    rw [← Over.w i.hom.hom]
    infer_instance
  obtain ⟨R, j, hj, hmax⟩ := exists_radical (G := G)
  obtain ⟨R', j', hj', hmax'⟩ := exists_radical (G := H)
  have hcl := hj'.isClosedImmersion
  have hsm := hj'.smooth
  have hcon := hj'.connectedSpace
  have haR : IsAffineHom R'.X.hom := by
    rw [← Over.w j'.hom.hom]
    infer_instance
  obtain ⟨v, hv⟩ := (exists_fac_radical_iff i hi hj hmax hj' hmax' j').mp ⟨𝟙 _, Category.id_comp _⟩
  rw [isSemisimpleGroup_iff_radical hj' hmax']
  have hm : Mono i.hom.hom := (Over.forget _).mono_of_mono_map (inferInstanceAs (Mono i.hom.hom.left))
  have h4 : v.hom.hom ≫ j.hom.hom = j'.hom.hom ≫ i.hom.hom := congr(($hv).hom.hom)
  rw [hG.eq_one R j hj, MonObj.comp_one] at h4
  rw [← cancel_mono i.hom.hom, ← h4, MonObj.one_comp]

end Scheme

end SGA.SGA3.ExposeXIX
