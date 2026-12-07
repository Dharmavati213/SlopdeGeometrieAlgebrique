/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.CommAlg.PowerSeriesStrictlyHenselian
import SGA.Foundations.Etale.WeaklyEtaleFibres
import SGA.SGA1.ExposeXIII.ArtinSchreierTorsor
import SGA.SGA1.ExposeXIII.CohomologicalPropernessGroups
import SGA.SGA1.ExposeXIII.CurveFundamentalGroupProjectiveLine
import SGA.SGA1.ExposeXIII.CurveTameLiftSections

/-!
# SGA 1, Exposé XIII, 2.5: the first claim is false

Let `D` be a divisor with normal crossings in `X`, relative to `S`, and `i : U ⟶ X` the inclusion of its complement. Let `Φ` be a stack on `U` which comes from `S`.
XIII 2.5 says that the functor `k^* i_* Φ → i'_* Φ'` is fully faithful, for every change of base `S' ⟶ S`. This is false if `Φ` is the stack of the torsors under `ℤ/p`, in
characteristic `p`.

The counterexample: `S` is the spectrum of a discrete valuation ring `A` of characteristic `p`, with a uniformizer `t`; `X` is the affine line over `S`, with coordinate `x`; `D` is the
zero section; `S'` is the closed point of `S`. The torsor `rᵖ - r + t/x = 0` is trivial over `S'`, because `t = 0` there. But it is not trivial near the origin:
the coefficient of `1/x` is not zero at the generic point of `D`.

* `not_isCohomologicallyProperLEZeroGroup_complement`: the counterexample.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite IsLocalRing
open AlgebraicGeometry.Scheme (locConstGroup isSheaf_locConstGroup locConstConstantGroup etaleRestrictTorsor etalePullbackTorsor)

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA1.ExposeXIII

section General

/-- Two torsors with a global section are isomorphic, also after a restriction. -/
lemma isLocallyIsoOverAt_of_sections {X₁ Y₁ : Scheme.{u}} (π : X₁ ⟶ Y₁) {H : X₁.Etaleᵒᵖ ⥤ GrpCat.{u}}
    (hH : Presieve.IsSheaf X₁.smallEtaleTopology (H ⋙ forget GrpCat)) {P Q : Torsor X₁.smallEtaleTopology H}
    (hP : Nonempty (P.obj.obj (op (Scheme.Etale.top X₁)))) (hQ : Nonempty (Q.obj.obj (op (Scheme.Etale.top X₁)))) (y : Y₁) : IsLocallyIsoOverAt π P Q y := by
  obtain ⟨σ⟩ := hP
  obtain ⟨τ⟩ := hQ
  refine ⟨Y₁, 𝟙 Y₁, inferInstance, ⟨y, rfl⟩, ?_⟩
  let q := pullback.fst π (𝟙 Y₁)
  let l : (Scheme.Etale.map q).obj (Scheme.Etale.top _) ⟶ Scheme.Etale.top X₁ := MorphismProperty.Over.homMk q (by
    change q ≫ 𝟙 _ = 𝟙 _ ≫ q
    rw [Category.comp_id, Category.id_comp])
  have hH' := isSheaf_restrictGroup hH q
  obtain ⟨i⟩ := (Torsor.nonempty_iso_trivial_iff_of_isTerminal (Scheme.Etale.isTerminalTop _) hH' (etaleRestrictTorsor q P)).2 ⟨P.obj.map l.op σ⟩
  obtain ⟨j⟩ := (Torsor.nonempty_iso_trivial_iff_of_isTerminal (Scheme.Etale.isTerminalTop _) hH' (etaleRestrictTorsor q Q)).2 ⟨Q.obj.map l.op τ⟩
  exact ⟨i ≪≫ j.symm⟩

/-- The functions given by elements of `A`, after a map of schemes. -/
lemma functionMap_comp {A : CommRingCat.{u}} {W W' : Scheme.{u}} (h : W' ⟶ W) (c : W ⟶ Spec A) : functionMap (h ≫ c) = functionMap c ≫ h.appTop := by
  rw [functionMap, functionMap, Scheme.Hom.comp_appTop, Category.assoc]

/-- The functions given by elements of `A`, after a map of rings. -/
lemma functionMap_comp_map {A B : CommRingCat.{u}} {W : Scheme.{u}} (c : W ⟶ Spec B) (φ : A ⟶ B) : functionMap (c ≫ Spec.map φ) = φ ≫ functionMap c := by
  rw [functionMap, functionMap, Scheme.Hom.comp_appTop, Scheme.ΓSpecIso_inv_naturality_assoc]

lemma functionMap_comp_toSpecΓ {W W' : Scheme.{u}} (h : W' ⟶ W) : functionMap (h ≫ W.toSpecΓ) = h.appTop := by
  have h₁ := functionMap_toSpecΓ h.appTop
  rwa [← Scheme.toSpecΓ_naturality] at h₁

end General

section Example

variable (A : Type u) [CommRing A]

/-- The affine line over `A`. -/
noncomputable abbrev affineLineScheme : Scheme.{u} := Spec (.of (Polynomial A))

/-- The projection of the affine line. -/
noncomputable abbrev affineLineProj : affineLineScheme A ⟶ Spec (.of A) := Spec.map (CommRingCat.ofHom (algebraMap A (Polynomial A)))

/-- The zero section of the affine line. -/
noncomputable abbrev affineLineZero : Spec (.of A) ⟶ affineLineScheme A := Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (0 : A)))

/-- The complement of the zero section. -/
noncomputable def affineLineCompl : (affineLineScheme A).Opens :=
  (affineLineScheme A).basicOpen ((Scheme.ΓSpecIso (.of (Polynomial A))).inv (Polynomial.X : Polynomial A))

lemma affineLineCompl_eq_basicOpen : affineLineCompl A = PrimeSpectrum.basicOpen (Polynomial.X : Polynomial A) :=
  basicOpen_eq_of_affine (R := .of (Polynomial A)) (Polynomial.X : Polynomial A)

lemma affineLineZero_proj : affineLineZero A ≫ affineLineProj A = 𝟙 _ := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← Spec.map_id]
  congr 2
  refine RingHom.ext fun c ↦ ?_
  simp

lemma affineLineCompl_eq : (affineLineCompl A : Set (affineLineScheme A)) = (⋃ _ : Fin 1, Set.range (affineLineZero A))ᶜ := by
  have h₁ : Set.range (affineLineZero A) = PrimeSpectrum.zeroLocus {(Polynomial.X : Polynomial A)} := by
    have h₂ := range_comap_of_surjective (R := Polynomial A) A (Polynomial.evalRingHom (0 : A)) (fun c ↦ ⟨Polynomial.C c, by simp⟩)
    have h₃ : (RingHom.ker (Polynomial.evalRingHom (0 : A)) : Ideal (Polynomial A)) = Ideal.span {Polynomial.X} := by
      rw [Polynomial.ker_evalRingHom, map_zero, sub_zero]
    rw [h₃, PrimeSpectrum.zeroLocus_span] at h₂
    exact h₂
  rw [Set.iUnion_const, h₁, affineLineCompl_eq_basicOpen]
  exact PrimeSpectrum.basicOpen_eq_zeroLocus_compl _

/-- The zero section of the affine line over a discrete valuation ring is a divisor with normal crossings, relative to the base. -/
theorem isNormalCrossingsSupport_affineLineCompl [IsDomain A] [IsDiscreteValuationRing A] :
    IsNormalCrossingsSupport (affineLineProj A) (affineLineCompl A : Set (affineLineScheme A))ᶜ := by
  have hsm : SmoothOfRelativeDimension 1 (affineLineProj A) := by
    rw [HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension 1)]
    refine RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso _ ?_
    exact (RingHom.isStandardSmoothOfRelativeDimension_algebraMap (n := 1)).2 inferInstance
  exact isNormalCrossingsSupport_sections (affineLineProj A) (s := fun _ : Fin 1 ↦ affineLineZero A) (fun _ ↦ affineLineZero_proj A)
    (fun i j _ ↦ Subsingleton.elim i j) (affineLineCompl_eq A)

variable {A}

/-- The coordinate is invertible outside the zero section. -/
lemma isUnit_coordinate : IsUnit (functionMap (affineLineCompl A).ι (Polynomial.X : Polynomial A)) := by
  have h₁ : IsUnit ((affineLineCompl A).topIso.hom (functionMap (affineLineCompl A).ι (Polynomial.X : Polynomial A))) := by
    have h₂ := RingedSpace.isUnit_res_basicOpen _ ((Scheme.ΓSpecIso (.of (Polynomial A))).inv (Polynomial.X : Polynomial A))
    have h₃ : functionMap (affineLineCompl A).ι ≫ (affineLineCompl A).topIso.hom = (Scheme.ΓSpecIso (.of (Polynomial A))).inv ≫
        (affineLineScheme A).presheaf.map (homOfLE (Scheme.basicOpen_le _ _)).op := by
      rw [functionMap, Category.assoc, Scheme.Opens.ι_appTop, Scheme.Opens.topIso_hom, ← Functor.map_comp]
      rfl
    exact (DFunLike.congr_fun (congrArg CommRingCat.Hom.hom h₃) (Polynomial.X : Polynomial A)) ▸ h₂
  have h₂ := h₁.map (affineLineCompl A).topIso.inv.hom
  have h₃ : (affineLineCompl A).topIso.inv ((affineLineCompl A).topIso.hom (functionMap (affineLineCompl A).ι (Polynomial.X : Polynomial A))) =
      functionMap (affineLineCompl A).ι (Polynomial.X : Polynomial A) := CategoryTheory.Iso.hom_inv_id_apply (affineLineCompl A).topIso _
  exact h₃ ▸ h₂

section Main

variable [IsDomain A] [IsDiscreteValuationRing A] {p : ℕ} [hp : Fact p.Prime] [CharP A p] (t : A)

/-- The function `t / x` outside the zero section. -/
noncomputable def quotientFunction : Γ((affineLineCompl A : Scheme.{u}), ⊤) :=
  functionMap (affineLineCompl A).ι (Polynomial.C t : Polynomial A) * (isUnit_coordinate (A := A)).unit⁻¹.1

omit [IsDomain A] [IsDiscreteValuationRing A] in
lemma quotientFunction_mul : quotientFunction t * functionMap (affineLineCompl A).ι (Polynomial.X : Polynomial A) =
    functionMap (affineLineCompl A).ι (Polynomial.C t : Polynomial A) := by
  rw [quotientFunction, mul_assoc]
  have h₁ : (isUnit_coordinate (A := A)).unit⁻¹.1 * functionMap (affineLineCompl A).ι (Polynomial.X : Polynomial A) = 1 :=
    (isUnit_coordinate (A := A)).val_inv_mul
  rw [h₁, mul_one]

omit [IsDiscreteValuationRing A] in
instance nontrivial_functions_affineLineCompl : Nontrivial Γ((affineLineCompl A : Scheme.{u}), ⊤) := by
  have hne : Nonempty (affineLineCompl A : Scheme.{u}) := by
    refine ⟨⟨(⊥ : PrimeSpectrum (Polynomial A)), ?_⟩⟩
    change (⊥ : PrimeSpectrum (Polynomial A)) ∈ affineLineCompl A
    rw [affineLineCompl_eq_basicOpen]
    exact fun h ↦ Polynomial.X_ne_zero ((Submodule.mem_bot _).1 h)
  infer_instance

omit [IsDiscreteValuationRing A] in
instance charP_functions_affineLineCompl : CharP Γ((affineLineCompl A : Scheme.{u}), ⊤) p := by
  refine (CharP.charP_iff_prime_eq_zero hp.out).2 ?_
  have h₁ : (p : Polynomial A) = 0 := by rw [← map_natCast (Polynomial.C : A →+* Polynomial A), CharP.cast_eq_zero A p, map_zero]
  rw [← map_natCast (functionMap (affineLineCompl A).ι).hom, h₁, map_zero]

variable (p) in
/-- The torsor `rᵖ - r + t/x = 0`. -/
noncomputable def wildTorsor : Torsor (affineLineCompl A : Scheme.{u}).smallEtaleTopology (locConstGroup (affineLineCompl A : Scheme.{u}) (PrimeOrderGroup.{u} p)) :=
  (locConstConstantGroup (affineLineCompl A : Scheme.{u}) (PrimeOrderGroup.{u} p)).torsor
    (isTorsorAction_artinSchreier (A := Γ((affineLineCompl A : Scheme.{u}), ⊤)) p (quotientFunction t) (affineLineCompl A : Scheme.{u}).toSpecΓ)
    (isSheaf_locConstGroup _ _)

/-- A section of the torsor over a scheme étale over `U`, as a function. -/
lemma exists_root_of_section {W : (affineLineCompl A : Scheme.{u}).Etale} (σ : (wildTorsor p t).obj.obj (op W)) (e : W.left ⟶ (affineLineCompl A : Scheme.{u}))
    (he : e = W.hom) : ∃ r : Γ(W.left, ⊤), r ^ p - r + e.appTop (quotientFunction t) = 0 := by
  let σ' : W ⟶ artinSchreierEtale p (quotientFunction t) (affineLineCompl A : Scheme.{u}).toSpecΓ := σ
  obtain ⟨r, hr⟩ := (exists_artinSchreierEtale_section_iff (p := p) (a := quotientFunction t) (affineLineCompl A : Scheme.{u}).toSpecΓ e).1
    ⟨σ'.left, (MorphismProperty.Over.w σ').trans he.symm⟩
  refine ⟨r, ?_⟩
  rw [functionMap_comp_toSpecΓ] at hr
  exact hr

/-- If `t = 0` on a scheme over `U`, the covering has a section over this scheme. -/
lemma exists_section_of_functionMap_eq_zero {W : Scheme.{u}} (e : W ⟶ (affineLineCompl A : Scheme.{u}))
    (h : functionMap (e ≫ (affineLineCompl A).ι) (Polynomial.C t : Polynomial A) = 0) :
    ∃ σ : W ⟶ (artinSchreierEtale p (quotientFunction t) (affineLineCompl A : Scheme.{u}).toSpecΓ).left,
      σ ≫ (artinSchreierEtale p (quotientFunction t) (affineLineCompl A : Scheme.{u}).toSpecΓ).hom = e := by
  refine (exists_artinSchreierEtale_section_iff (p := p) (a := quotientFunction t) (affineLineCompl A : Scheme.{u}).toSpecΓ e).2 ⟨0, ?_⟩
  rw [functionMap_comp_toSpecΓ, zero_pow hp.out.ne_zero, sub_zero, zero_add, quotientFunction, map_mul]
  have h₁ : e.appTop (functionMap (affineLineCompl A).ι (Polynomial.C t : Polynomial A)) = 0 := by
    rw [functionMap_comp] at h
    exact h
  rw [h₁, zero_mul]

/-- The map from the functions on the affine line to power series over a field. -/
noncomputable def toPowerSeries {K : Type u} [Field K] (φ : A →+* K) : CommRingCat.of (Polynomial A) ⟶ CommRingCat.of (PowerSeries K) :=
  CommRingCat.ofHom (Polynomial.eval₂RingHom ((PowerSeries.C (R := K)).comp φ) PowerSeries.X)

/-- The inclusion of power series in Laurent series. -/
noncomputable def toLaurentSeries (K : Type u) [Field K] : CommRingCat.of (PowerSeries K) ⟶ CommRingCat.of (LaurentSeries K) :=
  CommRingCat.ofHom (HahnSeries.ofPowerSeries ℤ K)

omit [IsDomain A] [IsDiscreteValuationRing A] in
lemma toLaurentSeries_X {K : Type u} [Field K] (φ : A →+* K) :
    (toPowerSeries φ ≫ toLaurentSeries K) (Polynomial.X : Polynomial A) = HahnSeries.single (1 : ℤ) (1 : K) := by
  change HahnSeries.ofPowerSeries ℤ K (Polynomial.eval₂RingHom _ _ Polynomial.X) = _
  rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X, HahnSeries.ofPowerSeries_X]

omit [IsDomain A] [IsDiscreteValuationRing A] in
lemma toLaurentSeries_C {K : Type u} [Field K] (φ : A →+* K) :
    (toPowerSeries φ ≫ toLaurentSeries K) (Polynomial.C t : Polynomial A) = HahnSeries.C (φ t) := by
  change HahnSeries.ofPowerSeries ℤ K (Polynomial.eval₂RingHom _ _ (Polynomial.C t)) = _
  rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, RingHom.comp_apply, HahnSeries.ofPowerSeries_C]

omit [IsDomain A] [IsDiscreteValuationRing A] [CharP A p] in
/-- The equation has no solution in Laurent series. -/
lemma not_exists_root_laurentSeries {K : Type u} [Field K] (φ : A →+* K) (ht : φ t ≠ 0) (l : Spec (.of (LaurentSeries K)) ⟶ (affineLineCompl A : Scheme.{u}))
    (hl : l ≫ (affineLineCompl A).ι = Spec.map (toPowerSeries φ ≫ toLaurentSeries K)) (r : Γ(Spec (.of (LaurentSeries K)), ⊤)) :
    r ^ p - r + l.appTop (quotientFunction t) ≠ 0 := by
  intro hr
  let L := LaurentSeries K
  let θ := (Scheme.ΓSpecIso (.of L)).hom
  let a : L := θ (l.appTop (quotientFunction t))
  have hval (c : Polynomial A) : θ (l.appTop (functionMap (affineLineCompl A).ι c)) = (toPowerSeries φ ≫ toLaurentSeries K) c := by
    have h₁ : functionMap (affineLineCompl A).ι ≫ l.appTop ≫ θ = toPowerSeries φ ≫ toLaurentSeries K := by
      rw [← Category.assoc, ← functionMap_comp, hl]
      have h₂ : functionMap (Spec.map (toPowerSeries φ ≫ toLaurentSeries K)) = (toPowerSeries φ ≫ toLaurentSeries K) ≫ (Scheme.ΓSpecIso (.of L)).inv := by
        rw [functionMap, ← Scheme.ΓSpecIso_inv_naturality]
      rw [h₂, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom h₁) c
  have ha : a * HahnSeries.single (1 : ℤ) (1 : K) = HahnSeries.C (φ t) := by
    have h₁ := congrArg (fun s ↦ θ (l.appTop s)) (quotientFunction_mul (A := A) t)
    simp only [map_mul] at h₁
    rwa [hval, hval, toLaurentSeries_X, toLaurentSeries_C] at h₁
  have ha' : a = HahnSeries.single (-1 : ℤ) (φ t) := by
    have h₁ : a * HahnSeries.single (1 : ℤ) (1 : K) * HahnSeries.single (-1 : ℤ) (1 : K) = a := by
      rw [mul_assoc, HahnSeries.single_mul_single]
      norm_num
    rw [← h₁, ha, HahnSeries.C_apply, HahnSeries.single_mul_single]
    norm_num
  refine LaurentSeries.pow_sub_add_single_ne_zero hp.out.two_le ht (θ r) ?_
  have h₁ := congrArg θ hr
  rw [map_add, map_sub, map_pow, map_zero] at h₁
  rw [← ha']
  exact h₁

/-- **XIII 2.5, the first claim is false.** Let `A` be a discrete valuation ring of characteristic `p`. Let `S = Spec A`, let `X` be the affine line over `S`, `D` the zero section, and
`i : U ⟶ X` the inclusion of the complement of `D`. Then `D` is a divisor with normal crossings relative to `S` (`isNormalCrossingsSupport_affineLineCompl`). The stack `Φ` of the
torsors under the constant group `ℤ/p` on `U` comes from `S`. But the functor `k^* i_* Φ → i'_* Φ'` is not fully faithful for every `S' ⟶ S`. Here this is written: the sheaf of
groups `ℤ/p` on `U` is not cohomologically proper for `i` in dimension `≤ 0`, relative to `S` (XIII 1.3). Even more is proved: there are two torsors which are not locally isomorphic
near the origin, but which become isomorphic over the closed point of `S`. -/
theorem not_isCohomologicallyProperLEZeroGroup_complement :
    ¬ IsCohomologicallyProperLEZeroGroup (affineLineProj A) (affineLineCompl A).ι (locConstGroup (affineLineCompl A : Scheme.{u}) (PrimeOrderGroup.{u} p))
      (isSheaf_locConstGroup _ _) := by
  intro H
  obtain ⟨t, ht⟩ := IsDiscreteValuationRing.exists_irreducible A
  let U : Scheme.{u} := affineLineCompl A
  let X := affineLineScheme A
  let i : U ⟶ X := (affineLineCompl A).ι
  let C := PrimeOrderGroup.{u} p
  have hG := isSheaf_locConstGroup U C
  have hG₁ := isSheaf_restrictGroup hG (𝟙 U)
  let P : Torsor U.smallEtaleTopology (restrictGroup (locConstGroup U C) (𝟙 U)) := etaleRestrictTorsor (𝟙 U) (wildTorsor p t)
  let Q : Torsor U.smallEtaleTopology (restrictGroup (locConstGroup U C) (𝟙 U)) := Torsor.trivial _ _ hG₁
  -- the closed point of `S`, and the origin
  let ρ : CommRingCat.of A ⟶ .of (ResidueField A) := CommRingCat.ofHom (residue A)
  let s := Spec.map ρ
  have hs : s (closedPoint (ResidueField A)) = closedPoint A := by
    have : IsLocalHom ρ.hom := inferInstanceAs (IsLocalHom (residue A))
    exact Spec_closedPoint (f := ρ)
  let o : X := affineLineZero A (closedPoint A)
  have ho : affineLineProj A o = closedPoint A := by
    have h₁ := affineLineZero_proj A
    exact (Scheme.Hom.comp_apply _ _ _).symm.trans congr($h₁ (closedPoint A))
  let g := pullback.fst (affineLineProj A) s
  obtain ⟨y', hy', -⟩ := Scheme.Pullback.exists_preimage_pullback (f := affineLineProj A) (g := s) o (closedPoint (ResidueField A)) (ho.trans hs.symm)
  let h₁ := pullback.fst i g
  let i' := pullback.snd i g
  -- the torsors become trivial over the closed point of `S`
  have hzero : functionMap (h₁ ≫ i) (Polynomial.C t : Polynomial A) = 0 := by
    have e₁ : (h₁ ≫ i) ≫ affineLineProj A = (i' ≫ pullback.snd (affineLineProj A) s) ≫ s := by
      rw [pullback.condition, Category.assoc, Category.assoc, pullback.condition]
    have e₂ := congrArg (fun c ↦ functionMap c t) e₁
    simp only [s, affineLineProj] at e₂
    rw [functionMap_comp_map, functionMap_comp_map] at e₂
    have e₃ : ρ t = 0 := (residue_eq_zero_iff t).2 ht.1
    rw [CommRingCat.comp_apply, CommRingCat.comp_apply, e₃, map_zero] at e₂
    exact e₂
  obtain ⟨σ, hσ⟩ := exists_section_of_functionMap_eq_zero (p := p) t h₁ hzero
  let E := artinSchreierEtale p (quotientFunction t) U.toSpecΓ
  let l₀ : (Scheme.Etale.map (𝟙 U)).obj E ⟶ E := MorphismProperty.Over.homMk (𝟙 _)
    ((Category.id_comp _).trans (Category.comp_id _).symm)
  have hP : Nonempty ((etalePullbackTorsor h₁ hG₁ P).obj.obj (op (Scheme.Etale.top (pullback i g)))) :=
    ⟨(Scheme.SectionMap.unitTorsor hG₁ P).app (W := E) (V := Scheme.Etale.top (pullback i g)) σ (hσ.trans (Category.id_comp _).symm) l₀⟩
  have hQ : Nonempty ((etalePullbackTorsor h₁ hG₁ Q).obj.obj (op (Scheme.Etale.top (pullback i g)))) :=
    ⟨(Scheme.SectionMap.unitTorsor hG₁ Q).app (W := Scheme.Etale.top U) (V := Scheme.Etale.top (pullback i g)) h₁
      ((Category.comp_id _).trans (Category.id_comp _).symm)
      (show (restrictGroup (locConstGroup U C) (𝟙 U)).obj (op (Scheme.Etale.top U)) from 1)⟩
  have hloc := H.2 s (pullback.snd (affineLineProj A) s) g (IsPullback.of_hasPullback _ _) (𝟙 X) (𝟙 U) i
    (IsPullback.of_horiz_isIso ⟨(Category.id_comp _).trans (Category.comp_id _).symm⟩) (𝟙 _) g
    (IsPullback.of_vert_isIso ⟨(Category.comp_id _).trans (Category.id_comp _).symm⟩) h₁ i' (IsPullback.of_hasPullback _ _) P Q y'
    (isLocallyIsoOverAt_of_sections i' (Scheme.isSheaf_etalePullbackGroup h₁ hG₁) hP hQ y')
  obtain ⟨V, v, hv, ⟨v₀, hv₀⟩, ⟨iso⟩⟩ := hloc
  -- so the torsor has a section near the origin
  let q := pullback.fst i v
  let W : U.Etale := (Scheme.Etale.map (𝟙 U)).obj ((Scheme.Etale.map q).obj (Scheme.Etale.top _))
  let σ₁ : (wildTorsor p t).obj.obj (op W) := iso.inv.hom.app (op (Scheme.Etale.top _)) (show (restrictGroup (locConstGroup U C) (𝟙 U)).obj
    (op ((Scheme.Etale.map q).obj (Scheme.Etale.top _))) from 1)
  obtain ⟨r, hr⟩ := exists_root_of_section t σ₁ q (by
    change q = (𝟙 _ ≫ q) ≫ 𝟙 U
    rw [Category.id_comp, Category.comp_id])
  -- the generic point of the zero section
  let K := AlgebraicClosure (FractionRing A)
  let φ : A →+* K := algebraMap A K
  have hφ : Function.Injective φ := by
    change Function.Injective (algebraMap A K)
    rw [IsScalarTower.algebraMap_eq A (FractionRing A) K]
    exact (algebraMap (FractionRing A) K).injective.comp (IsFractionRing.injective A (FractionRing A))
  have := PowerSeries.isStrictlyHenselian K
  let d : Spec (.of (PowerSeries K)) ⟶ X := Spec.map (toPowerSeries φ)
  have hspec : d (closedPoint (PowerSeries K)) ⤳ o := by
    let c : CommRingCat.of (PowerSeries K) ⟶ .of K := CommRingCat.ofHom (PowerSeries.constantCoeff (R := K))
    have hc : Spec.map c (closedPoint K) = closedPoint (PowerSeries K) := by
      have : IsLocalHom c.hom := ⟨fun _ h ↦ PowerSeries.isUnit_iff_constantCoeff.2 h⟩
      exact Spec_closedPoint (f := c)
    have hcd : Spec.map c ≫ d = Spec.map (CommRingCat.ofHom φ) ≫ affineLineZero A := by
      rw [← Spec.map_comp, ← Spec.map_comp]
      congr 1
      refine CommRingCat.hom_ext (Polynomial.ringHom_ext (fun b ↦ ?_) ?_)
      · change PowerSeries.constantCoeff (Polynomial.eval₂RingHom _ _ (Polynomial.C b)) = φ (Polynomial.evalRingHom 0 (Polynomial.C b))
        simp
      · change PowerSeries.constantCoeff (Polynomial.eval₂RingHom _ _ Polynomial.X) = φ (Polynomial.evalRingHom 0 Polynomial.X)
        simp
    have e₁ : d (closedPoint (PowerSeries K)) = affineLineZero A (Spec.map (CommRingCat.ofHom φ) (closedPoint K)) := by
      rw [← hc, ← Scheme.Hom.comp_apply, hcd, Scheme.Hom.comp_apply]
    rw [e₁]
    exact (specializes_closedPoint _).map (affineLineZero A).continuous
  have hvo : v v₀ = o := hv₀.trans hy'
  obtain ⟨w, -, hw⟩ := ExposeI.exists_specializes_of_flat_stalkMap v (x := v₀) (Flat.stalkMap v _) (y := d (closedPoint (PowerSeries K))) (hvo.symm ▸ hspec)
  obtain ⟨k, hk, -⟩ := Scheme.exists_lift_of_closedPoint d v w hw
  -- a point of the torsor with values in Laurent series
  let j := Spec.map (toLaurentSeries K)
  have hj : j ≫ d = Spec.map (toPowerSeries φ ≫ toLaurentSeries K) := (Spec.map_comp _ _).symm
  have hrange : Set.range (j ≫ d) ⊆ Set.range i := by
    rintro _ ⟨z, rfl⟩
    rw [Scheme.Opens.range_ι]
    change (j ≫ d) z ∈ affineLineCompl A
    rw [affineLineCompl_eq_basicOpen, hj]
    intro hz
    have h₂ : (toPowerSeries φ ≫ toLaurentSeries K) (Polynomial.X : Polynomial A) ∈ z.asIdeal := hz
    rw [toLaurentSeries_X] at h₂
    have h₃ : IsUnit (HahnSeries.single (1 : ℤ) (1 : K)) := by
      refine IsUnit.of_mul_eq_one (HahnSeries.single (-1 : ℤ) (1 : K)) ?_
      rw [HahnSeries.single_mul_single]
      norm_num
    exact z.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h₂ h₃)
  let l : Spec (.of (LaurentSeries K)) ⟶ U := IsOpenImmersion.lift i (j ≫ d) hrange
  have hl : l ≫ i = j ≫ d := IsOpenImmersion.lift_fac i (j ≫ d) hrange
  let m : Spec (.of (LaurentSeries K)) ⟶ pullback i v := pullback.lift l (j ≫ k) (by rw [hl, Category.assoc, hk])
  have hm : m ≫ q = l := pullback.lift_fst _ _ _
  refine not_exists_root_laurentSeries (p := p) t φ (fun h ↦ ht.ne_zero (hφ (h.trans (map_zero φ).symm))) l (hl.trans hj) (m.appTop r) ?_
  have h₂ := congrArg m.appTop hr
  rw [map_add, map_sub, map_pow, map_zero] at h₂
  have h₃ : m.appTop (q.appTop (quotientFunction t)) = l.appTop (quotientFunction t) := by
    rw [← hm, Scheme.Hom.comp_appTop]
    rfl
  exact (congrArg (fun z ↦ m.appTop r ^ p - m.appTop r + z) h₃).symm.trans h₂

end Main

end Example

end SGA.SGA1.ExposeXIII
