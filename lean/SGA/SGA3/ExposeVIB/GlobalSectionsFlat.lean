/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

/-!
# SGA 3, Exposé VI_B, 12.8: global sections over a base of dimension one

Let `R` be a domain and `X` a scheme flat over `Spec R`.

* `eq_zero_of_mul_eq_zero`: a nonzero element of `R` is not a zero divisor on `Γ(X, 𝒪_X)`: on
  every affine open `U`, `Γ(U)` is flat over `R`, and the affine opens cover `X`.
* `flat_globalSections`: **12.8**, if `R` is a Bezout domain (a discrete valuation ring, the local
  case of SGA's regular base of dimension `1`), `Γ(X, 𝒪_X)` is a flat `R`-module.

* `exists_mul_eq_of_appTop_eq_zero`: **12.8**, last sentence: a global section that vanishes on
  the closed subscheme `V(t)` of `X`, `t ≠ 0` in `R`, is a multiple of `t`, so
  `Γ(X) / t Γ(X) → Γ(V(t))` is injective. For `t` a uniformizer of a discrete valuation ring,
  `V(t)` is SGA's closed fibre `X_s`: the closed subscheme of `X` defined by the ideal sheaf
  `t 𝒪_X` (`zeroLocusIdeal`) is the fibre product `X ×_S V(t)` (`isPullback_zeroLocus`, by the
  universal property of closed immersions). The proof: on each affine open the section is
  `t a_U`, with `a_U` unique since `t` is not a zero divisor on any `Γ(X, W)`
  (`eq_zero_of_mul_eq_zero_of_opens`); the `a_U` glue.
-/

universe u

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace

namespace SGA.SGA3.ExposeVIB

variable {R : Type u} [CommRing R] {X : Scheme.{u}} (f : X ⟶ Spec (.of R))

/-- The structure map `R → Γ(X, 𝒪_X)` of a scheme over `Spec R`. -/
noncomputable abbrev globalStructureMap : CommRingCat.of R ⟶ Γ(X, ⊤) :=
  (Scheme.ΓSpecIso (.of R)).inv ≫ f.appTop

/-- If `X` is flat over a domain `R`, the nonzero elements of `R` are not zero divisors on
`Γ(X, 𝒪_X)`. -/
theorem eq_zero_of_mul_eq_zero [IsDomain R] [Flat f] {r : R} (hr : r ∈ nonZeroDivisors R)
    {m : Γ(X, ⊤)} (hm : (globalStructureMap f).hom r * m = 0) : m = 0 := by
  have hU : ∀ U : X.affineOpens,
      X.presheaf.map (homOfLE le_top : (U : X.Opens) ⟶ ⊤).op m = 0 := by
    intro U
    let ψ : CommRingCat.of R ⟶ Γ(X, U) :=
      (Scheme.ΓSpecIso (.of R)).inv ≫ f.appLE ⊤ U (by simp)
    have hψ : ψ.hom.Flat := by
      refine RingHom.Flat.comp ?_ ?_
      · exact RingHom.Flat.of_bijective
          (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of R)).inv)
      · exact HasRingHomProperty.appLE @Flat f inferInstance ⟨⊤, isAffineOpen_top _⟩ U _
    let _ := ψ.hom.toAlgebra
    have : Module.Flat R Γ(X, U) := hψ
    refine Module.Flat.isSMulRegular_of_nonZeroDivisors hr ?_
    change ψ.hom r * _ = ψ.hom r * 0
    rw [mul_zero]
    have e : ψ =
        globalStructureMap f ≫ X.presheaf.map (homOfLE le_top : (U : X.Opens) ⟶ ⊤).op := by
      simp [ψ, globalStructureMap, Scheme.Hom.appLE]
    rw [e, CommRingCat.comp_apply, ← map_mul, hm, map_zero]
  refine TopCat.Presheaf.section_ext X.sheaf ⊤ m 0 fun x _ ↦ ?_
  obtain ⟨_, ⟨U, hU', rfl⟩, hxU, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  change X.presheaf.germ ⊤ x _ m = X.presheaf.germ ⊤ x _ 0
  rw [← X.presheaf.germ_res_apply (homOfLE le_top : U ⟶ ⊤) x hxU m,
    ← X.presheaf.germ_res_apply (homOfLE le_top : U ⟶ ⊤) x hxU 0, hU ⟨U, hU'⟩, map_zero, map_zero,
    map_zero]

/-- **VI_B 12.8**: let `R` be a Bezout domain (for instance a discrete valuation ring, the local
case of SGA's regular base of dimension `1`), and `X` a scheme flat over `Spec R`. Then
`Γ(X, 𝒪_X)` is a flat `R`-module: it has no torsion. (SGA asks `X` quasi-compact and
quasi-separated; this is not needed here.) -/
theorem flat_globalSections [IsDomain R] [IsBezout R] [Flat f] :
    letI := (globalStructureMap f).hom.toAlgebra
    Module.Flat R Γ(X, ⊤) := by
  letI := (globalStructureMap f).hom.toAlgebra
  rw [Module.Flat.flat_iff_torsion_eq_bot_of_isBezout, eq_bot_iff]
  rintro m ⟨⟨r, hr⟩, h⟩
  exact eq_zero_of_mul_eq_zero f hr h

/-- The restriction of a global section to an open `W`. -/
noncomputable abbrev restrictTop (W : X.Opens) : Γ(X, ⊤) ⟶ Γ(X, W) :=
  X.presheaf.map (homOfLE le_top : W ⟶ ⊤).op

/-- If `X` is flat over a domain `R`, a nonzero `r ∈ R` is not a zero divisor on `Γ(X, W)` for
every open `W`. -/
theorem eq_zero_of_mul_eq_zero_of_opens [IsDomain R] [Flat f] {r : R} (hr : r ∈ nonZeroDivisors R)
    (W : X.Opens) {m : Γ(X, W)} (hm : restrictTop W ((globalStructureMap f).hom r) * m = 0) :
    m = 0 := by
  have hU : ∀ (U : X.affineOpens) (hUW : (U : X.Opens) ≤ W),
      X.presheaf.map (homOfLE hUW).op m = 0 := by
    intro U hUW
    let ψ : CommRingCat.of R ⟶ Γ(X, U) :=
      (Scheme.ΓSpecIso (.of R)).inv ≫ f.appLE ⊤ U (by simp)
    have hψ : ψ.hom.Flat := by
      refine RingHom.Flat.comp ?_ ?_
      · exact RingHom.Flat.of_bijective
          (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of R)).inv)
      · exact HasRingHomProperty.appLE @Flat f inferInstance ⟨⊤, isAffineOpen_top _⟩ U _
    let _ := ψ.hom.toAlgebra
    have : Module.Flat R Γ(X, U) := hψ
    refine Module.Flat.isSMulRegular_of_nonZeroDivisors hr ?_
    change ψ.hom r * _ = ψ.hom r * 0
    rw [mul_zero]
    have e : ψ = globalStructureMap f ≫ restrictTop W ≫ X.presheaf.map (homOfLE hUW).op := by
      simp only [ψ, globalStructureMap, Scheme.Hom.appLE, restrictTop, Category.assoc,
        ← Functor.map_comp]
      rfl
    rw [e, CommRingCat.comp_apply, CommRingCat.comp_apply, ← map_mul, hm, map_zero]
  refine TopCat.Presheaf.section_ext X.sheaf W m 0 fun x hx ↦ ?_
  obtain ⟨_, ⟨U, hU', rfl⟩, hxU, hUW⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open hx W.isOpen
  change X.presheaf.germ W x _ m = X.presheaf.germ W x _ 0
  rw [← X.presheaf.germ_res_apply (homOfLE hUW : U ⟶ W) x hxU m,
    ← X.presheaf.germ_res_apply (homOfLE hUW : U ⟶ W) x hxU 0, hU ⟨U, hU'⟩ hUW, map_zero,
    map_zero]
  exact (map_zero _).symm

/-- The closed subscheme `V(t)` of `X` cut out by the image of `t ∈ R`. For `t` a uniformizer of
a discrete valuation ring `R`, it is the closed fibre `X_s`. -/
noncomputable abbrev zeroLocusIdeal (t : R) : X.IdealSheafData :=
  Scheme.IdealSheafData.ofIdealTop (Ideal.span {(globalStructureMap f).hom t})

lemma restrictTop_res {U W : X.Opens} (i : W ⟶ U) (x : Γ(X, ⊤)) :
    X.presheaf.map i.op (restrictTop U x) = restrictTop W x := by
  rw [restrictTop, restrictTop, ← CommRingCat.comp_apply, ← Functor.map_comp]
  rfl

/-- **VI_B 12.8**, the last sentence: let `X` be flat over a domain `R` and `t ≠ 0` in `R` (for SGA,
a uniformizer of a discrete valuation ring). A global section of `𝒪_X` that vanishes on the closed
subscheme `V(t)` of `X` is a multiple of `t`: the map `Γ(X) / t Γ(X) → Γ(V(t))` is injective. -/
theorem exists_mul_eq_of_appTop_eq_zero [IsDomain R] [Flat f] {t : R} (ht : t ≠ 0) (m : Γ(X, ⊤))
    (hm : (zeroLocusIdeal f t).subschemeι.appTop m = 0) :
    ∃ g : Γ(X, ⊤), (globalStructureMap f).hom t * g = m := by
  have htr : t ∈ nonZeroDivisors R := mem_nonZeroDivisors_of_ne_zero ht
  set I := zeroLocusIdeal f t
  -- on each affine open, `m` is a multiple of `t`
  have hU : ∀ U : X.affineOpens, ∃ a : Γ(X, U), restrictTop U ((globalStructureMap f).hom t) * a =
      restrictTop U m := by
    intro U
    have h0 : (I.subschemeι.app U) (restrictTop U m) = 0 := by
      rw [restrictTop, ← CommRingCat.comp_apply, Scheme.Hom.naturality, CommRingCat.comp_apply]
      have hm' : (I.subschemeι.app ⊤) m = 0 := hm
      rw [hm', map_zero]
    have hmem : restrictTop U m ∈ RingHom.ker (I.subschemeι.app U).hom := h0
    rw [Scheme.IdealSheafData.ker_subschemeι_app, Scheme.IdealSheafData.ofIdealTop_ideal,
      Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton'] at hmem
    obtain ⟨a, ha⟩ := hmem
    exact ⟨a, by rw [mul_comm]; exact ha⟩
  choose a ha using hU
  -- the local quotients glue
  have hcomp :
      TopCat.Presheaf.IsCompatible X.sheaf.1 (fun U : X.affineOpens ↦ (U : X.Opens)) a := by
    intro U V
    change X.presheaf.map (Opens.infLELeft (U : X.Opens) V).op (a U) =
      X.presheaf.map (Opens.infLERight (U : X.Opens) V).op (a V)
    rw [← sub_eq_zero]
    refine eq_zero_of_mul_eq_zero_of_opens f htr _ ?_
    have h1 : ∀ (W : X.affineOpens) (i : (U : X.Opens) ⊓ V ⟶ W),
        restrictTop ((U : X.Opens) ⊓ V) ((globalStructureMap f).hom t) * X.presheaf.map i.op (a W) =
          restrictTop ((U : X.Opens) ⊓ V) m := fun W i ↦ by
      rw [← restrictTop_res i, ← map_mul, ha W, restrictTop_res]
    rw [mul_sub, h1, h1, sub_self]
  obtain ⟨g, hg, -⟩ : ∃! g : Γ(X, ⊤),
      ∀ U : X.affineOpens, X.presheaf.map (homOfLE le_top : (U : X.Opens) ⟶ ⊤).op g = a U :=
    X.sheaf.existsUnique_gluing' (fun U : X.affineOpens ↦ (U : X.Opens)) ⊤
      (fun U ↦ homOfLE le_top) (by rw [iSup_affineOpens_eq_top X]) a hcomp
  refine ⟨g, ?_⟩
  have key : ∀ U : X.affineOpens,
      X.presheaf.map (homOfLE le_top : (U : X.Opens) ⟶ ⊤).op ((globalStructureMap f).hom t * g) =
        X.presheaf.map (homOfLE le_top : (U : X.Opens) ⟶ ⊤).op m := fun U ↦ by
    rw [map_mul, hg U]
    exact ha U
  exact X.sheaf.eq_of_locally_eq' (fun U : X.affineOpens ↦ (U : X.Opens)) ⊤
    (fun U ↦ homOfLE le_top) (by rw [iSup_affineOpens_eq_top X]) _ _ key

section Fibre

open Limits

/-- If `a : T ⟶ X` kills a global section `x`, the ideal sheaf generated by `x` is contained in the
kernel of `a`. -/
lemma ofIdealTop_span_le_ker {T : Scheme.{u}} (a : T ⟶ X) {x : Γ(X, ⊤)} (h : a.appTop x = 0) :
    Scheme.IdealSheafData.ofIdealTop (Ideal.span {x}) ≤ a.ker := by
  rw [Scheme.Hom.ker, Scheme.IdealSheafData.le_ofIdeals_iff]
  intro U
  rw [Scheme.IdealSheafData.ofIdealTop_ideal, Ideal.map_span, Set.image_singleton, Ideal.span_le,
    Set.singleton_subset_iff]
  change a.app U (X.presheaf.map _ x) = 0
  rw [← CommRingCat.comp_apply, Scheme.Hom.naturality, CommRingCat.comp_apply]
  have h' : a.app ⊤ x = 0 := h
  rw [h', map_zero]

/-- A global section is killed by `g : Y ⟶ X` if its restrictions to the affine opens are. -/
lemma appTop_eq_zero_of_forall_affine {Y : Scheme.{u}} (g : Y ⟶ X) {x : Γ(X, ⊤)}
    (h : ∀ U : X.affineOpens, g.app U (X.presheaf.map (homOfLE le_top : (U : X.Opens) ⟶ ⊤).op x)
      = 0) : g.appTop x = 0 := by
  have hcov : (⊤ : Y.Opens) ≤ ⨆ U : X.affineOpens, g ⁻¹ᵁ (U : X.Opens) := by
    rw [← Scheme.Hom.preimage_iSup, iSup_affineOpens_eq_top X]
    exact le_rfl
  refine Y.sheaf.eq_of_locally_eq' (fun U : X.affineOpens ↦ g ⁻¹ᵁ (U : X.Opens)) ⊤
    (fun U ↦ homOfLE le_top) hcov (g.appTop x) 0 fun U ↦ ?_
  change Y.presheaf.map _ (g.app ⊤ x) = Y.presheaf.map _ 0
  have e := congrArg (fun φ ↦ φ x)
    (Scheme.Hom.naturality g (homOfLE le_top : (U : X.Opens) ⟶ ⊤).op)
  simp only [CommRingCat.comp_apply] at e
  rw [map_zero]
  convert e.symm.trans (h U) using 2
  rfl

/-- A generator of an ideal sheaf `ofIdealTop (span {x})` vanishes on its closed subscheme. -/
lemma appTop_subschemeι_ofIdealTop_span (x : Γ(X, ⊤)) :
    (Scheme.IdealSheafData.ofIdealTop (Ideal.span {x})).subschemeι.appTop x = 0 := by
  refine appTop_eq_zero_of_forall_affine _ fun U ↦ ?_
  have hmem : X.presheaf.map (homOfLE le_top : (U : X.Opens) ⟶ ⊤).op x ∈ RingHom.ker
      ((Scheme.IdealSheafData.ofIdealTop (Ideal.span {x})).subschemeι.app U).hom := by
    rw [Scheme.IdealSheafData.ker_subschemeι_app, Scheme.IdealSheafData.ofIdealTop_ideal]
    exact Ideal.mem_map_of_mem _ (Ideal.mem_span_singleton_self _)
  exact hmem

/-- The closed subscheme `V(t)` of `Spec R`. -/
noncomputable abbrev zeroLocusBase (t : R) : (Spec (.of R)).IdealSheafData :=
  Scheme.IdealSheafData.ofIdealTop (Ideal.span {(Scheme.ΓSpecIso (.of R)).inv.hom t})

lemma appTop_eq_zero_of_comp {t : R} {T : Scheme.{u}} (a : T ⟶ X)
    (b : T ⟶ (zeroLocusBase t).subscheme) (h : a ≫ f = b ≫ (zeroLocusBase t).subschemeι) :
    a.appTop ((globalStructureMap f).hom t) = 0 := by
  have e : (globalStructureMap f).hom t = f.appTop ((Scheme.ΓSpecIso (.of R)).inv.hom t) := rfl
  rw [e, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, h, Scheme.Hom.comp_appTop,
    CommRingCat.comp_apply, appTop_subschemeι_ofIdealTop_span, map_zero]

/-- The map from the closed subscheme `V(t)` of `X` to the closed subscheme `V(t)` of `Spec R`. -/
noncomputable def zeroLocusFibreMap (t : R) :
    (zeroLocusIdeal f t).subscheme ⟶ (zeroLocusBase t).subscheme :=
  IsClosedImmersion.lift (zeroLocusBase t).subschemeι ((zeroLocusIdeal f t).subschemeι ≫ f) (by
    rw [Scheme.IdealSheafData.ker_subschemeι]
    apply ofIdealTop_span_le_ker
    rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
    exact appTop_subschemeι_ofIdealTop_span _)

/-- The closed subscheme `V(t)` of `X` is the fibre product `X ×_{Spec R} V(t)`: for `t` a
uniformizer of a discrete valuation ring, it is the closed fibre `X_s`. -/
theorem isPullback_zeroLocus (t : R) :
    IsPullback (zeroLocusIdeal f t).subschemeι (zeroLocusFibreMap f t) f
      (zeroLocusBase t).subschemeι := by
  have hsq : (zeroLocusIdeal f t).subschemeι ≫ f =
      zeroLocusFibreMap f t ≫ (zeroLocusBase t).subschemeι :=
    (IsClosedImmersion.lift_fac _ _ _).symm
  have H : ∀ s : PullbackCone f (zeroLocusBase t).subschemeι,
      (zeroLocusIdeal f t).subschemeι.ker ≤ s.fst.ker := fun s ↦ by
    rw [Scheme.IdealSheafData.ker_subschemeι]
    exact ofIdealTop_span_le_ker _ (appTop_eq_zero_of_comp f s.fst s.snd s.condition)
  refine IsPullback.of_isLimit (c := PullbackCone.mk _ _ hsq) (PullbackCone.IsLimit.mk hsq
    (fun s ↦ IsClosedImmersion.lift _ s.fst (H s)) (fun s ↦ IsClosedImmersion.lift_fac _ _ _)
    (fun s ↦ ?_) (fun s m hm _ ↦ ?_))
  · rw [← cancel_mono (zeroLocusBase t).subschemeι, Category.assoc, ← hsq,
      IsClosedImmersion.lift_fac_assoc, s.condition]
  · rw [← cancel_mono (zeroLocusIdeal f t).subschemeι, IsClosedImmersion.lift_fac, hm]

end Fibre

end SGA.SGA3.ExposeVIB
