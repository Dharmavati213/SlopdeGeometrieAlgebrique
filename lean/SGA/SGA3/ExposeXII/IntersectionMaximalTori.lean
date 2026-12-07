/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.CommAlg.HopfCommutativeField
import SGA.SGA3.ExposeIX.OverField
import SGA.SGA3.ExposeVIB.AffineQuotients
import SGA.SGA3.ExposeXI.KernelAnyBase
import SGA.SGA3.ExposeXII.ReductiveCentreField
import SGA.SGA3.ExposeXVII.CommutativeGroupsProduct

/-!
# SGA 3, Exposé XII, 4.10: the reductive centre is the intersection of the maximal tori

Let `G` be a smooth connected affine group scheme over an algebraically closed field `Ω`.

* `mem_reductiveCentre_iff`: 4.10. A point of `G`, with values in any scheme over `Ω`, is in the reductive centre iff it is in every maximal torus of `G`.
* `isNormal_of_fieldPoints`: a closed subgroup which is stable under conjugation by the rational points of `G` is normal.
-/

set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory TensorProduct
open MonObj SGA.SGA3.ExposeVIII SGA.SGA3.ExposeIX SGA.SGA3.ExposeX SGA.SGA3.ExposeXI GroupScheme HopfNormal
open SGA.SGA3.ExposeVIA (grpHom exists_grpHom_eq surjective_of_isClosedImmersion ptEquiv ptEquiv_res)

namespace SGA.SGA3.ExposeXII

section Hopf

variable {k : Type*} [Field k] {C : Type*} [CommRing C] [HopfAlgebra k C]

/-- The sum of the ideals of a family of subgroups is a Hopf ideal. -/
lemma isHopfIdeal_iSup {J : Type*} {B : J → Type*} [∀ j, CommRing (B j)] [∀ j, HopfAlgebra k (B j)] (ρ : ∀ j, C →ₐc[k] B j) :
    (⨆ j, RingHom.ker (ρ j : C →+* B j)).IsHopfIdeal k := by
  let I : Ideal C := ⨆ j, RingHom.ker (ρ j : C →+* B j)
  refine { counit_eq_zero := fun x hx ↦ ?_, map_mkQ_comul_eq_zero := fun x hx ↦ ?_, antipode_mem := fun x hx ↦ ?_ }
  · have hle : I ≤ RingHom.ker (Bialgebra.counitAlgHom k C) := iSup_le fun j c hc ↦ by
      change Coalgebra.counit (R := k) c = 0
      rw [← CoalgHomClass.counit_comp_apply (ρ j), show ρ j c = 0 from hc, map_zero]
    exact hle hx
  · let φ : C ⊗[k] C →ₐ[k] (C ⧸ I) ⊗[k] (C ⧸ I) := Algebra.TensorProduct.map (Ideal.Quotient.mkₐ k I) (Ideal.Quotient.mkₐ k I)
    have hle : I ≤ RingHom.ker (φ.comp (Bialgebra.comulAlgHom k C)) := iSup_le fun j c hc ↦ by
      change φ (Coalgebra.comul (R := k) c) = 0
      -- `φ` factors through `C / ker (ρ j)`
      let Ij : Ideal C := RingHom.ker (ρ j : C →+* B j)
      have hj : Ij ≤ I := le_iSup (fun j ↦ RingHom.ker (ρ j : C →+* B j)) j
      let a : C ⧸ Ij →ₐ[k] C ⧸ I := Ideal.Quotient.factorₐ k hj
      let b : C ⧸ Ij →ₐ[k] B j := Ideal.Quotient.liftₐ Ij (ρ j : C →ₐ[k] B j) fun x hx ↦ hx
      have hb : Function.Injective b := by
        rw [injective_iff_map_eq_zero]
        intro x hx
        obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
        exact Ideal.Quotient.eq_zero_iff_mem.mpr hx
      have hbb : Function.Injective (Algebra.TensorProduct.map b b) :=
        TensorProduct.map_injective_of_flat_flat b.toLinearMap b.toLinearMap hb hb
      let m : C ⊗[k] C →ₐ[k] (C ⧸ Ij) ⊗[k] (C ⧸ Ij) := Algebra.TensorProduct.map (Ideal.Quotient.mkₐ k Ij) (Ideal.Quotient.mkₐ k Ij)
      have h1 : m (Coalgebra.comul (R := k) c) = 0 := by
        refine hbb ?_
        have h2 : (Algebra.TensorProduct.map b b).comp m = Algebra.TensorProduct.map (ρ j : C →ₐ[k] B j) (ρ j : C →ₐ[k] B j) := Algebra.TensorProduct.ext' fun _ _ ↦ rfl
        have h3 : (Algebra.TensorProduct.map b b) (m (Coalgebra.comul (R := k) c)) = Coalgebra.comul (R := k) (ρ j c) :=
          (congr($h2 (Coalgebra.comul (R := k) c))).trans (CoalgHomClass.map_comp_comul_apply (ρ j) c)
        rw [h3, show ρ j c = 0 from hc, map_zero, map_zero]
      have h4 : φ = (Algebra.TensorProduct.map a a).comp m := Algebra.TensorProduct.ext' fun _ _ ↦ rfl
      rw [h4, AlgHom.comp_apply, h1, map_zero]
    exact hle hx
  · have hle : I ≤ I.comap (HopfAlgebra.antipodeAlgHom k C) := iSup_le fun j c hc ↦ by
      refine le_iSup (fun j ↦ RingHom.ker (ρ j : C →+* B j)) j ?_
      change ρ j (HopfAlgebra.antipode k c) = 0
      have h2 : (HopfNormal.res (ρ j) (HopfNormal.gen k (B j)))⁻¹ c = HopfNormal.res (ρ j) ((HopfNormal.gen k (B j))⁻¹) c := by rw [map_inv]
      have h3 : ρ j (HopfAlgebra.antipode k c) = HopfAlgebra.antipode k (ρ j c) := h2
      rw [h3, show ρ j c = 0 from hc, map_zero]
    exact hle hx

end Hopf

variable {Ω : Type u} [Field Ω] [IsAlgClosed Ω]

/-- Let `G` be an integral affine group of finite type over an algebraically closed field. A closed subgroup which is stable under conjugation by the rational points of `G` is
normal. (Here "conjugation by a rational point `p`" is applied to the points of the subgroup with values in any algebra `A`.) -/
lemma isNormal_of_fieldPoints {C D : Type u} [CommRing C] [HopfAlgebra Ω C] [Algebra.FiniteType Ω C] [IsDomain C] [CommRing D] [HopfAlgebra Ω D] {π : C →ₐc[Ω] D}
    (hπ : Function.Surjective π)
    (h : ∀ (p : Pt Ω C Ω) (A : Type u) [CommRing A] [Algebra Ω A] (n : Pt Ω D A) (c : C), π c = 0 →
      (push (Algebra.ofId Ω A) p * res π n * (push (Algebra.ofId Ω A) p)⁻¹) c = 0) : HopfNormal.IsNormal π := by
  classical
  -- the universal case
  let g₀ : Pt Ω C (C ⊗[Ω] D) := inl
  let n₀ : Pt Ω D (C ⊗[Ω] D) := inr C (gen Ω D)
  have huniv (c : C) (hc : π c = 0) : (g₀ * res π n₀ * g₀⁻¹) c = 0 := by
    let b := Module.Basis.ofVectorSpace Ω D
    obtain ⟨f, hf⟩ := TensorProduct.eq_repr_basis_right b ((g₀ * res π n₀ * g₀⁻¹) c)
    have hf0 (i) : f i = 0 := by
      by_contra hne
      obtain ⟨p, hp⟩ := exists_algHom_ne_zero (Ω := Ω) hne
      refine hp ?_
      let φ : C ⊗[Ω] D →ₐ[Ω] D := Algebra.TensorProduct.lift ((Algebra.ofId Ω D).comp p) (AlgHom.id Ω D) fun _ _ ↦ Commute.all _ _
      have e1 : push φ g₀ = push (Algebra.ofId Ω D) (WithConv.toConv p) := pt_ext fun c ↦ by
        change φ (c ⊗ₜ[Ω] 1) = _
        rw [Algebra.TensorProduct.lift_tmul, map_one, _root_.mul_one]
        rfl
      have e2 : push φ n₀ = gen Ω D := pt_ext fun d ↦ by
        change φ (1 ⊗ₜ[Ω] d) = _
        rw [Algebra.TensorProduct.lift_tmul, map_one, _root_.one_mul]
        rfl
      have h1 : φ ((g₀ * res π n₀ * g₀⁻¹) c) = 0 := by
        rw [← push_apply φ, map_mul, map_mul, map_inv, push_res, e1, e2]
        exact h (WithConv.toConv p) D (gen Ω D) c hc
      rw [← hf, map_finsuppSum, Finsupp.sum] at h1
      have h2 (j) : φ (f j ⊗ₜ[Ω] b j) = p (f j) • b j := by
        rw [Algebra.TensorProduct.lift_tmul, Algebra.smul_def]
        rfl
      simp only [h2] at h1
      by_cases hi : i ∈ f.support
      · exact linearIndependent_iff'.mp b.linearIndependent f.support (fun j ↦ p (f j)) h1 i hi
      · rw [Finsupp.notMem_support_iff.mp hi, map_zero]
    rw [← hf, Finsupp.sum]
    exact Finset.sum_eq_zero fun i _ ↦ by rw [hf0, TensorProduct.zero_tmul]
  intro A _ _ g n
  let φ : C ⊗[Ω] D →ₐ[Ω] A := Algebra.TensorProduct.lift g.ofConv n.ofConv fun _ _ ↦ Commute.all _ _
  have e1 : push φ g₀ = g := pt_ext fun c ↦ by
    change φ (c ⊗ₜ[Ω] 1) = _
    rw [Algebra.TensorProduct.lift_tmul, map_one, _root_.mul_one]
  have e2 : push φ n₀ = n := pt_ext fun d ↦ by
    change φ (1 ⊗ₜ[Ω] d) = _
    rw [Algebra.TensorProduct.lift_tmul, map_one, _root_.one_mul]
  let x : Pt Ω C A := g * res π n * g⁻¹
  have hx (c : C) (hc : c ∈ RingHom.ker (π : C →+* D)) : x c = 0 := by
    have h1 : x = push φ (g₀ * res π n₀ * g₀⁻¹) := by rw [map_mul, map_mul, map_inv, push_res, e1, e2]
    rw [h1, push_apply, huniv c hc, map_zero]
  refine ⟨WithConv.toConv (AlgHom.liftOfSurjective (π : C →ₐ[Ω] D) hπ x.ofConv hx), pt_ext fun c ↦ ?_⟩
  exact (AlgHom.liftOfSurjective_apply (π : C →ₐ[Ω] D) hπ x.ofConv hx c).symm

/-- The scheme over the base, as a final object. -/
noncomputable abbrev baseObj (Ω : Type u) [Field Ω] : Over (Spec (.of Ω)) := Over.mk (𝟙 (Spec (.of Ω)))

omit [IsAlgClosed Ω] in
lemma hom_baseObj_ext {Z : Over (Spec (.of Ω))} (f g : Z ⟶ baseObj Ω) : f = g := by
  refine Over.OverMorphism.ext ?_
  have hf : f.left ≫ 𝟙 _ = Z.hom := Over.w f
  have hg : g.left ≫ 𝟙 _ = Z.hom := Over.w g
  rw [Category.comp_id] at hf hg
  rw [hf, hg]

variable {G : Grp (Over (Spec (.of Ω)))} [IsAffineHom G.X.hom]

omit [IsAlgClosed Ω] in
/-- The function on a scheme which is defined by a point of an affine scheme, and a function on the affine scheme. -/
lemma appTop_comp {B C : Type u} [CommRing B] [HopfAlgebra Ω B] [CommRing C] [HopfAlgebra Ω C] (ρ : C →ₐc[Ω] B) {T : Over (Spec (.of Ω))} (y : T ⟶ (specGrp Ω B).X) (c : C) :
    (y ≫ (grpHom ρ).hom.hom).left.appTop.hom ((Scheme.ΓSpecIso (.of C)).inv.hom c) = y.left.appTop.hom ((Scheme.ΓSpecIso (.of B)).inv.hom (ρ c)) := by
  let mk : CommRingCat.of C ⟶ .of B := CommRingCat.ofHom (ρ : C →+* B)
  have e : (Scheme.ΓSpecIso (.of C)).inv ≫ (Spec.map mk).appTop = mk ≫ (Scheme.ΓSpecIso (.of B)).inv := (Scheme.ΓSpecIso_inv_naturality _).symm
  have e1 : (Spec.map mk).appTop.hom ((Scheme.ΓSpecIso (.of C)).inv.hom c) = (Scheme.ΓSpecIso (.of B)).inv.hom (mk.hom c) := congr($(e).hom c)
  change y.left.appTop.hom ((Spec.map mk).appTop.hom _) = _
  rw [e1]
  rfl

omit [IsAlgClosed Ω] in
/-- A point of an affine group factors through the closed subgroup of a Hopf ideal if the functions of the ideal are zero at the point. -/
lemma exists_fac_quotient {C : Type u} [CommRing C] [HopfAlgebra Ω C] (I : Ideal C) [I.IsHopfIdeal Ω] {T : Over (Spec (.of Ω))} (x : T ⟶ (specGrp Ω C).X)
    (h : ∀ c ∈ I, x.left.appTop.hom ((Scheme.ΓSpecIso (.of C)).inv.hom c) = 0) :
    ∃ y : T ⟶ (specGrp Ω (C ⧸ I)).X, y ≫ (grpHom (Bialgebra.Quotient.mkBialgHom (R := Ω) I)).hom.hom = x := by
  let xl : T.left ⟶ Spec (.of C) := x.left
  let mk : CommRingCat.of C ⟶ .of (C ⧸ I) := CommRingCat.ofHom (Ideal.Quotient.mk _)
  let φ : CommRingCat.of C ⟶ Γ(T.left, ⊤) := (Scheme.ΓSpecIso (.of C)).inv ≫ xl.appTop
  let ψ : CommRingCat.of (C ⧸ I) ⟶ Γ(T.left, ⊤) := CommRingCat.ofHom (Ideal.Quotient.lift I φ.hom fun c hc ↦ h c hc)
  have hψ : mk ≫ ψ = φ := by
    ext c
    rfl
  have h1 : (T.left.toSpecΓ ≫ Spec.map ψ) ≫ Spec.map mk = xl := by
    rw [Category.assoc, ← Spec.map_comp, hψ]
    exact (ExposeXVII.eq_toSpecΓ_comp xl).symm
  refine ⟨Over.homMk (T.left.toSpecΓ ≫ Spec.map ψ) ?_, Over.OverMorphism.ext h1⟩
  refine Eq.trans ?_ (Over.w x)
  change _ = xl ≫ Spec.map (CommRingCat.ofHom (algebraMap Ω C))
  rw [← h1, Category.assoc _ (Spec.map mk), ← Spec.map_comp]
  rfl

omit [IsAffineHom G.X.hom] in
/-- A subgroup of multiplicative type over an algebraically closed field is defined by a Hopf ideal of the functions, and the quotient is a group algebra. -/
lemma exists_hopfAlgebra_of_isMultSubgroup {C : Type u} [CommRing C] [HopfAlgebra Ω C] (eG : G ≅ specGrp Ω C) {K : SubgroupSections G (baseObj Ω)} (hK : IsMultSubgroup K) :
    ∃ (M : Type u) (_ : CommGroup M) (ρ : C →ₐc[Ω] MonoidAlgebra Ω M), Function.Surjective ρ ∧ Group.FG M ∧
      (∀ (A : Type u) [CommRing A] [Algebra Ω A] (p : Pt Ω C A) (f : (Spec (.of A)).asOver (Spec (.of Ω)) ⟶ baseObj Ω),
        ptEquiv A p ≫ eG.inv.hom.hom ∈ K.carrier f ↔ ∀ c, ρ c = 0 → p c = 0) ∧
      ∀ (T : Over (Spec (.of Ω))) (f : T ⟶ baseObj Ω) (x : T ⟶ G.X), x ∈ K.carrier f →
        ∃ y : T ⟶ (specGrp Ω (MonoidAlgebra Ω M)).X, y ≫ (grpHom ρ).hom.hom = x ≫ eG.hom.hom.hom := by
  obtain ⟨M, _, hfg, φ, hφ, rfl⟩ := exists_imageSections_of_isAlgClosed hK
  let D : Grp (Over (Spec (.of Ω))) := Grp.mk (diagonalizableGroup (Spec (.of Ω)) M)
  let t : D.X ⟶ baseObj Ω := Over.homMk D.X.hom (Category.comp_id _)
  let j₀ : D.X ⟶ G.X := φ.app t (𝟙 D.X)
  have hj₀ {Z : Over (Spec (.of Ω))} (f : Z ⟶ baseObj Ω) (y : Z ⟶ D.X) : y ≫ j₀ = φ.app f y := by
    have h1 := φ.app_comp t y (𝟙 D.X)
    rw [Category.comp_id, hom_baseObj_ext (y ≫ t) f] at h1
    exact h1.symm
  have hj₀m : IsMonHom j₀ := ExposeXVII.isMonHom_of_points (H := D) (G := G) j₀ fun T x y ↦ by
    let f : T ⟶ baseObj Ω := Over.homMk T.hom (Category.comp_id _)
    rw [hj₀ f, hj₀ f, hj₀ f, φ.app_mul]
  have hj₀mono : Mono j₀ := ⟨fun {Z} x y hxy ↦ by
    let f : Z ⟶ baseObj Ω := Over.homMk Z.hom (Category.comp_id _)
    rw [hj₀ f, hj₀ f] at hxy
    exact hφ f hxy⟩
  let j : D ⟶ G := Grp.ofHom (A := D.X) (B := G.X) j₀
  let dI : D ≅ specGrp Ω (MonoidAlgebra Ω M) := diagonalizableGroupSpecIso (M := M) Ω
  obtain ⟨ρ, hρ⟩ := exists_grpHom_eq (dI.inv ≫ j ≫ eG.hom)
  have hρ' : (grpHom ρ).hom.hom = dI.inv.hom.hom ≫ j₀ ≫ eG.hom.hom.hom := congr(($hρ).hom.hom)
  have hcompG : eG.inv.hom.hom ≫ eG.hom.hom.hom = 𝟙 _ := congr(($(eG.inv_hom_id)).hom.hom)
  have hcompG' : eG.hom.hom.hom ≫ eG.inv.hom.hom = 𝟙 _ := congr(($(eG.hom_inv_id)).hom.hom)
  have hcompD : dI.hom.hom.hom ≫ dI.inv.hom.hom = 𝟙 _ := congr(($(dI.hom_inv_id)).hom.hom)
  have i1 : IsIso dI.inv.hom.hom := inferInstanceAs (IsIso ((Grp.forget _).mapIso dI).inv)
  have i2 : IsIso eG.hom.hom.hom := inferInstanceAs (IsIso ((Grp.forget _).mapIso eG).hom)
  have hρm : Mono (grpHom ρ).hom.hom := by
    rw [hρ']
    infer_instance
  have aff (A : Type u) [CommRing A] [HopfAlgebra Ω A] : IsAffineHom (specGrp Ω A).X.hom := inferInstanceAs (IsAffineHom (Spec.map _))
  have hcl : IsClosedImmersion (grpHom ρ).hom.hom.left := by
    have := aff C
    have := aff (MonoidAlgebra Ω M)
    exact ExposeVIB.isClosedImmersion_of_mono (grpHom ρ)
  have hsurj : Function.Surjective ρ := by
    have h1 : IsClosedImmersion (Spec.map (CommRingCat.ofHom (ρ : C →+* MonoidAlgebra Ω M))) := hcl
    exact surjective_of_isClosedImmersion (CommRingCat.ofHom (ρ : C →+* MonoidAlgebra Ω M))
  refine ⟨M, inferInstance, ρ, hsurj, hfg, fun A _ _ p f ↦ ⟨?_, fun h ↦ ?_⟩, fun T f x ⟨y, hy⟩ ↦ ⟨y ≫ dI.hom.hom.hom, ?_⟩⟩
  rotate_left 2
  · rw [hρ', Category.assoc, reassoc_of% hcompD, ← hy, ← hj₀, Category.assoc]
  · rintro ⟨y, hy⟩ c hc
    rw [← hj₀] at hy
    obtain ⟨ψ, hψ⟩ := (ptEquiv (k := Ω) (C := MonoidAlgebra Ω M) A).surjective (y ≫ dI.hom.hom.hom)
    have h1 : ptEquiv A (res ρ ψ) = ptEquiv A p := by
      rw [← ptEquiv_res, hψ, hρ', Category.assoc, reassoc_of% hcompD, reassoc_of% hy, hcompG, Category.comp_id]
    rw [← (ptEquiv (k := Ω) (C := C) A).injective h1, res_apply, hc, map_zero]
  · let ψ : Pt Ω (MonoidAlgebra Ω M) A := WithConv.toConv (AlgHom.liftOfSurjective (ρ : C →ₐ[Ω] MonoidAlgebra Ω M) hsurj p.ofConv fun c hc ↦ h c hc)
    have hψ : res ρ ψ = p := pt_ext fun c ↦ AlgHom.liftOfSurjective_apply (ρ : C →ₐ[Ω] MonoidAlgebra Ω M) hsurj p.ofConv (fun c hc ↦ h c hc) c
    refine ⟨ptEquiv A ψ ≫ dI.inv.hom.hom, ?_⟩
    rw [← hj₀, ← hψ, ← ptEquiv_res, hρ', Category.assoc, Category.assoc, Category.assoc, Category.assoc, hcompG', Category.comp_id]

section Main

variable [Smooth G.X.hom] [ConnectedSpace G.X.left]

/-- XII 4.10: let `G` be a smooth connected affine group scheme over an algebraically closed field, and `Z` its reductive centre. A point of `G`, with values in any scheme over
the field, is in `Z` iff it is in every maximal torus of `G`. (So `Z` is the intersection of the maximal tori, as schemes.) -/
theorem mem_reductiveCentre_iff {Z : SubgroupSections G (baseObj Ω)} (hZ : IsReductiveCentre Z) {T : Over (Spec (.of Ω))} (f : T ⟶ baseObj Ω) (x : T ⟶ G.X) :
    x ∈ Z.carrier f ↔ ∀ K : SubgroupSections G (baseObj Ω), IsMaximalTorus K → x ∈ K.carrier f := by
  refine ⟨fun hx K hK ↦ hZ.le_maximalTorus hasConnectedGeometricFibres_of_isAlgClosed hK f hx, fun hx ↦ ?_⟩
  obtain ⟨C, _, _, ⟨eG⟩⟩ := exists_specGrp_iso (R := CommRingCat.of Ω) G
  have hft : Algebra.FiniteType Ω C := finiteType_of_specGrp_iso eG
  have hdom : IsDomain C := isDomain_of_specGrp_iso eG
  have hcompG : eG.inv.hom.hom ≫ eG.hom.hom.hom = 𝟙 _ := congr(($(eG.inv_hom_id)).hom.hom)
  have hcompG' : eG.hom.hom.hom ≫ eG.inv.hom.hom = 𝟙 _ := congr(($(eG.hom_inv_id)).hom.hom)
  -- the maximal tori and their ideals
  let J := {K : SubgroupSections G (baseObj Ω) // IsMaximalTorus K}
  choose M hMg ρ hρs hMfg hρ hρ₂ using fun K : J ↦ exists_hopfAlgebra_of_isMultSubgroup eG K.2.1.1
  obtain ⟨K₀⟩ : Nonempty J := by
    obtain ⟨L, hL, -⟩ := exists_subtorus_of_isAlgClosed (G := G) _ (𝟙 (Spec (.of Ω))) rfl
    obtain ⟨K, -, hK⟩ := exists_maximal_subtorus_ge hL
    exact ⟨⟨K, isMaximalTorus_of_maximal hK⟩⟩
  let I : Ideal C := ⨆ K : J, RingHom.ker (ρ K : C →+* MonoidAlgebra Ω (M K))
  have hI : I.IsHopfIdeal Ω := isHopfIdeal_iSup ρ
  let π : C →ₐc[Ω] C ⧸ I := Bialgebra.Quotient.mkBialgHom I
  have hπ : Function.Surjective π := Ideal.Quotient.mk_surjective
  have hπ0 (c : C) : π c = 0 ↔ c ∈ I := Ideal.Quotient.eq_zero_iff_mem
  have hkill {A : Type u} [CommRing A] [Algebra Ω A] (p : Pt Ω C A) : (∀ c, π c = 0 → p c = 0) ↔ ∀ (K : J) (c : C), ρ K c = 0 → p c = 0 := by
    refine ⟨fun h K c hc ↦ h c ((hπ0 c).mpr (le_iSup (fun K : J ↦ RingHom.ker (ρ K : C →+* MonoidAlgebra Ω (M K))) K hc)), fun h c hc ↦ ?_⟩
    have hle : I ≤ RingHom.ker (p.ofConv : C →+* A) := iSup_le fun K c hc ↦ h K c hc
    exact hle ((hπ0 c).mp hc)
  -- the intersection is normal
  have hnorm : HopfNormal.IsNormal π := isNormal_of_fieldPoints hπ fun p A _ _ n c hc ↦ by
    refine (hkill _).mpr (fun K c hc ↦ ?_) c hc
    let a : Pt Ω C A := push (Algebra.ofId Ω A) p
    let s : baseObj Ω ⟶ (Spec (.of Ω)).asOver (Spec (.of Ω)) := Over.homMk (𝟙 _) ((Category.id_comp _).trans (Spec.map_id _))
    let g : baseObj Ω ⟶ G.X := (s ≫ ptEquiv Ω p) ≫ eG.inv.hom.hom
    let t : (Spec (.of A)).asOver (Spec (.of Ω)) ⟶ baseObj Ω := Over.homMk (Spec.map (CommRingCat.ofHom (algebraMap Ω A))) (Category.comp_id _)
    have hg : t ≫ g = ptEquiv A a ≫ eG.inv.hom.hom := by
      have e : t ≫ s ≫ ptEquiv Ω p = ptEquiv A a := by
        ext1
        change Spec.map _ ≫ 𝟙 _ ≫ Spec.map _ = Spec.map _
        rw [Category.id_comp, ← Spec.map_comp]
        rfl
      rw [← e]
      simp only [g, Category.assoc]
    have h1 : ptEquiv A (a * res π n * a⁻¹) ≫ eG.inv.hom.hom ∈ K.1.carrier t := by
      -- the point of the subgroup is in the conjugate torus
      have h2 : IsMaximalTorus (conjSubgroup g⁻¹ K.1) := K.2.conj g⁻¹
      have h3 : ptEquiv A (res π n) ≫ eG.inv.hom.hom ∈ (conjSubgroup g⁻¹ K.1).carrier t :=
        (hρ ⟨_, h2⟩ A (res π n) t).mpr ((hkill (res π n)).mp (fun c hc ↦ by rw [res_apply, hc, map_zero]) ⟨_, h2⟩)
      rw [mem_conjSubgroup, GrpObj.comp_inv, inv_inv, hg] at h3
      have h4 : ptEquiv A (a * res π n * a⁻¹) ≫ eG.inv.hom.hom =
          (ptEquiv A a ≫ eG.inv.hom.hom) * (ptEquiv A (res π n) ≫ eG.inv.hom.hom) * (ptEquiv A a ≫ eG.inv.hom.hom)⁻¹ := by
        rw [map_mul, map_mul, map_inv, MonObj.mul_comp, MonObj.mul_comp, GrpObj.inv_comp]
      rw [h4]
      exact h3
    exact (hρ K A (a * res π n * a⁻¹) t).mp h1 c hc
  -- as a group scheme
  let N : Grp (Over (Spec (.of Ω))) := specGrp Ω (C ⧸ I)
  let i : N ⟶ G := grpHom π ≫ eG.inv
  have hi2 : IsIso eG.inv.hom.hom.left := by
    have : IsIso eG.inv.hom.hom := inferInstanceAs (IsIso ((Grp.forget _).mapIso eG).inv)
    exact inferInstanceAs (IsIso ((Over.forget _).map eG.inv.hom.hom))
  have hicl₀ : IsClosedImmersion (grpHom π).hom.hom.left := IsClosedImmersion.spec_of_surjective _ hπ
  have hicl : IsClosedImmersion i.hom.hom.left := inferInstanceAs (IsClosedImmersion ((grpHom π).hom.hom.left ≫ eG.inv.hom.hom.left))
  have him : Mono i.hom.hom := (Over.forget _).mono_of_mono_map (inferInstanceAs (Mono i.hom.hom.left))
  have hm₀ : Mono (grpHom π).hom.hom := (Over.forget _).mono_of_mono_map (inferInstanceAs (Mono (grpHom π).hom.hom.left))
  -- it is of multiplicative type
  have hNm : IsMultiplicativeType N := by
    let T₁ := specGrp Ω (MonoidAlgebra Ω (M K₀))
    have hker (b : C) (hb : ρ K₀ b = 0) : π b = 0 := (hπ0 b).mpr (le_iSup (fun K : J ↦ RingHom.ker (ρ K : C →+* MonoidAlgebra Ω (M K))) K₀ hb)
    let q : MonoidAlgebra Ω (M K₀) →ₐ[Ω] C ⧸ I := AlgHom.liftOfSurjective (ρ K₀ : C →ₐ[Ω] MonoidAlgebra Ω (M K₀)) (hρs K₀) (π : C →ₐ[Ω] C ⧸ I) fun c hc ↦ hker c hc
    have hq : res (ρ K₀) (WithConv.toConv q) = res π (gen Ω (C ⧸ I)) := pt_ext fun c ↦
      AlgHom.liftOfSurjective_apply (ρ K₀ : C →ₐ[Ω] MonoidAlgebra Ω (M K₀)) (hρs K₀) (π : C →ₐ[Ω] C ⧸ I) (fun c hc ↦ hker c hc) c
    let v : N.X ⟶ T₁.X := ptEquiv (C ⧸ I) (WithConv.toConv q)
    have hv : v ≫ (grpHom (ρ K₀)).hom.hom = (grpHom π).hom.hom := by
      refine (ptEquiv_res _ _).trans ((congrArg _ hq).trans ?_)
      ext1
      rfl
    have hcl₁ : IsClosedImmersion (grpHom (ρ K₀)).hom.hom.left := IsClosedImmersion.spec_of_surjective _ (hρs K₀)
    have hm₁ : Mono (grpHom (ρ K₀)).hom.hom := (Over.forget _).mono_of_mono_map (inferInstanceAs (Mono (grpHom (ρ K₀)).hom.hom.left))
    have hvm : IsMonHom v := ExposeXVII.isMonHom_of_comp_mono (grpHom (ρ K₀)) (grpHom π) v hv
    let v' : N ⟶ T₁ := Grp.ofHom (A := N.X) (B := T₁.X) v
    have hvcl : IsClosedImmersion v'.hom.hom.left := by
      have h1 : IsClosedImmersion (v.left ≫ (grpHom (ρ K₀)).hom.hom.left) := by
        have h2 : v.left ≫ (grpHom (ρ K₀)).hom.hom.left = (grpHom π).hom.hom.left := congr(($hv).left)
        rw [h2]
        exact hicl₀
      exact IsClosedImmersion.of_comp v.left (grpHom (ρ K₀)).hom.hom.left
    obtain ⟨N', _, hN'⟩ := exists_isSplitBy_of_isClosedImmersion v'
    exact isMultiplicativeType_of_isDiagonalizable ⟨N', inferInstance, hN'⟩
  have hNft : LocallyOfFiniteType N.X.hom := by
    have h1 : Algebra.FiniteType Ω (C ⧸ I) := Algebra.FiniteType.of_surjective (π : C →ₐ[Ω] C ⧸ I) hπ
    have h6 : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap Ω (C ⧸ I)))) := by
      rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
      exact (RingHom.finiteType_algebraMap (A := Ω) (B := C ⧸ I)).mpr h1
    exact h6
  -- it is invariant, so it is central
  have hinv : IsInvariantSubgroup i := by
    let A := C ⊗[Ω] (C ⧸ I)
    let X : Over (Spec (.of Ω)) := (Spec (.of A)).asOver (Spec (.of Ω))
    obtain ⟨n', hn'⟩ := hnorm A inl (inr C (gen Ω (C ⧸ I)))
    -- the universal pair of points
    let a : X ⟶ (specGrp Ω C).X := ptEquiv A inl
    let b : X ⟶ N.X := ptEquiv A (inr C (gen Ω (C ⧸ I)))
    have hab : ptEquiv A n' ≫ (grpHom π).hom.hom = a * (b ≫ (grpHom π).hom.hom) * a⁻¹ := by
      rw [ptEquiv_res, ptEquiv_res, ← hn', map_mul, map_mul, map_inv]
    let c₁ : CommRingCat.of Ω ⟶ .of C := CommRingCat.ofHom (algebraMap Ω C)
    let c₂ : CommRingCat.of Ω ⟶ .of (C ⧸ I) := CommRingCat.ofHom (algebraMap Ω (C ⧸ I))
    let c₃ : CommRingCat.of C ⟶ .of A := CommRingCat.ofHom (Algebra.TensorProduct.includeLeft : C →ₐ[Ω] A).toRingHom
    let c₄ : CommRingCat.of (C ⧸ I) ⟶ .of A := CommRingCat.ofHom (Algebra.TensorProduct.includeRight : C ⧸ I →ₐ[Ω] A).toRingHom
    have hpo : IsPushout c₁ c₂ c₃ c₄ := CommRingCat.isPushout_tensorProduct Ω C (C ⧸ I)
    have hpb : IsPullback (Spec.map c₃) (Spec.map c₄) (Spec.map c₁) (Spec.map c₂) := isPullback_SpecMap_of_isPushout _ _ _ _ hpo
    intro T g y
    let g' : T ⟶ (specGrp Ω C).X := g ≫ eG.hom.hom.hom
    let gl : T.left ⟶ Spec (.of C) := g'.left
    let yl : T.left ⟶ Spec (.of (C ⧸ I)) := y.left
    have hgl : gl ≫ Spec.map c₁ = T.hom := Over.w g'
    have hyl : yl ≫ Spec.map c₂ = T.hom := Over.w y
    let u : T ⟶ X := Over.homMk (hpb.lift gl yl (hgl.trans hyl.symm)) (by
      have e : (X.hom : Spec (.of A) ⟶ Spec (.of Ω)) = Spec.map c₃ ≫ Spec.map c₁ := by
        rw [← Spec.map_comp]
        rfl
      refine (congrArg (hpb.lift gl yl (hgl.trans hyl.symm) ≫ ·) e).trans ?_
      rw [← Category.assoc, hpb.lift_fst, hgl])
    have hua : u ≫ a = g' := Over.OverMorphism.ext (hpb.lift_fst _ _ _)
    have hub : u ≫ b = y := Over.OverMorphism.ext (hpb.lift_snd _ _ _)
    refine ⟨u ≫ ptEquiv A n', ?_⟩
    have h1 : (u ≫ ptEquiv A n') ≫ (grpHom π).hom.hom = g' * (y ≫ (grpHom π).hom.hom) * g'⁻¹ := by
      rw [Category.assoc, hab, MonObj.comp_mul, MonObj.comp_mul, GrpObj.comp_inv, ← Category.assoc, hua, hub]
    have h2 : g' ≫ eG.inv.hom.hom = g := by rw [Category.assoc, hcompG', Category.comp_id]
    change (u ≫ ptEquiv A n') ≫ (grpHom π).hom.hom ≫ eG.inv.hom.hom = g * (y ≫ (grpHom π).hom.hom ≫ eG.inv.hom.hom) * g⁻¹
    rw [← Category.assoc, h1, MonObj.mul_comp, MonObj.mul_comp, GrpObj.inv_comp, h2, Category.assoc]
  have hconn : ∀ s : ↥(Spec (.of Ω)), ConnectedSpace ↑(pullback G.X.hom ((Spec (.of Ω)).fromSpecResidueField s)) := fun s ↦ by
    have hcl' : IsClosed ({s} : Set ↥(Spec (.of Ω))) := by
      rw [show ({s} : Set ↥(Spec (.of Ω))) = Set.univ from Set.eq_univ_of_forall fun t ↦ Subsingleton.elim (α := PrimeSpectrum Ω) t s]
      exact isClosed_univ
    rw [isClosed_singleton_iff_isClosedImmersion] at hcl'
    have hs : Surjective ((Spec (.of Ω)).fromSpecResidueField s) :=
      ⟨fun t ↦ ⟨(⊥ : PrimeSpectrum ((Spec (.of Ω)).residueField s)), Subsingleton.elim (α := PrimeSpectrum Ω) _ _⟩⟩
    have hiso : IsIso ((Spec (.of Ω)).fromSpecResidueField s) := isIso_of_isClosedImmersion_of_surjective _
    have hiso' : IsIso (pullback.fst G.X.hom ((Spec (.of Ω)).fromSpecResidueField s)) := inferInstance
    exact (asIso (pullback.fst G.X.hom ((Spec (.of Ω)).fromSpecResidueField s))).symm.hom.homeomorph.surjective.connectedSpace (Scheme.Hom.continuous _)
  have hcent : IsCentralHom i := isCentralHom_of_isInvariantSubgroup_of_connected hconn hNm i hinv
  -- so it is in the reductive centre
  let φ := constSections i (baseObj Ω)
  have hφ : IsMonoSections φ := fun Z' f x y hxy ↦ (cancel_mono i.hom.hom).mp hxy
  have hle : imageSections φ ≤ Z := by
    have h1 := hZ.2.2 (𝟙 _) (imageSections φ) (isMultSubgroup_imageSections hNm hφ) (by
      rintro Z' f x _ ⟨y, rfl⟩
      exact hcent y x)
    rwa [SubgroupSections.res_id] at h1
  -- the point `x` is in the intersection
  refine hle f ?_
  let x' : T ⟶ (specGrp Ω C).X := x ≫ eG.hom.hom.hom
  obtain ⟨y, hy⟩ := exists_fac_quotient I x' (by
    let φ' : CommRingCat.of C ⟶ Γ(T.left, ⊤) := (Scheme.ΓSpecIso (.of C)).inv ≫ x'.left.appTop
    have hle' : I ≤ RingHom.ker φ'.hom := iSup_le fun K c hc ↦ by
      obtain ⟨z, hz⟩ := hρ₂ K T f x (hx K.1 K.2)
      change x'.left.appTop.hom ((Scheme.ΓSpecIso (.of C)).inv.hom c) = 0
      have h1 := appTop_comp (ρ K) z c
      rw [hz, show ρ K c = 0 from hc, map_zero] at h1
      exact h1.trans (map_zero z.left.appTop.hom)
    exact fun c hc ↦ hle' hc)
  refine ⟨y, ?_⟩
  change y ≫ (grpHom π).hom.hom ≫ eG.inv.hom.hom = x
  rw [← Category.assoc, hy, Category.assoc, hcompG', Category.comp_id]

end Main

end SGA.SGA3.ExposeXII
