/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.Topology.Separation.DisjointCover
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ZariskiRefinement
import StacksFrontier.AlgebraicGeometry.ProEtale.WLocal.ProfiniteSpectrum
import StacksFrontier.RingTheory.Henselian.Criteria
import StacksFrontier.RingTheory.WeaklyEtale.ResidueField
import SGA.Foundations.Etale.TorsorHomLift

/-!
# Affine schemes over which every étale covering splits

* `IsPointwiseSepClosed R`: every prime ideal of `R` is maximal and has a separably closed residue field.
* `IsPointwiseSepClosed.pi`: a product of algebraically closed fields has this property.
* `IsPointwiseSepClosed.of_etale`: the property passes to étale algebras.
* `IsPointwiseSepClosed.nonempty_top`: over such an affine scheme, an étale sheaf of sets which has sections locally has a global section.
* `exists_surjective_isPointwiseSepClosed`: every quasi-compact scheme is the image of such an affine scheme.

The last scheme is the spectrum of a product of algebraically closed fields, one for each point. It plays the part of "all the geometric points", but it is
quasi-compact.
-/

universe u

open CategoryTheory Limits Opposite TopologicalSpace

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace AlgebraicGeometry.Scheme

/-- Every prime ideal is maximal and has a separably closed residue field. -/
structure IsPointwiseSepClosed (R : Type u) [CommRing R] : Prop where
  isMaximal (p : Ideal R) [hp : p.IsPrime] : p.IsMaximal
  isSepClosed (p : Ideal R) [p.IsPrime] : IsSepClosed p.ResidueField

lemma _root_.IsSepClosed.of_bijective_ringHom {K L : Type*} [Field K] [Field L] [IsSepClosed K] (f : K →+* L) (hf : Function.Bijective f) :
    IsSepClosed L := by
  refine IsSepClosed.of_exists_root L fun p hp hirr hsep ↦ ?_
  let e := RingEquiv.ofBijective f hf
  obtain ⟨x, hx⟩ := IsSepClosed.exists_root (p.map e.symm.toRingHom) (by
    rw [Polynomial.degree_map]
    exact (Polynomial.degree_pos_of_irreducible hirr).ne') (hsep.map)
  refine ⟨e x, ?_⟩
  have h₁ : p = (p.map e.symm.toRingHom).map e.toRingHom := by
    rw [Polynomial.map_map]
    have : e.toRingHom.comp e.symm.toRingHom = RingHom.id L := RingHom.ext fun y ↦ e.apply_symm_apply y
    rw [this, Polynomial.map_id]
  rw [h₁, Polynomial.eval_map]
  change Polynomial.eval₂ e.toRingHom (e.toRingHom x) _ = 0
  rw [Polynomial.eval₂_hom, hx, map_zero]

theorem IsPointwiseSepClosed.pi {I : Type u} (K : I → Type u) [∀ i, Field (K i)] [∀ i, IsAlgClosed (K i)] :
    IsPointwiseSepClosed (∀ i, K i) := by
  have hmax (p : Ideal (∀ i, K i)) [p.IsPrime] : p.IsMaximal := by
    refine Ideal.isMaximal_iff.2 ⟨p.ne_top_iff_one.1 (Ideal.IsPrime.ne_top inferInstance), fun J x hJ hx hxJ ↦ ?_⟩
    have h₁ : x * (1 - x * x⁻¹) ∈ p := by
      have : x * (1 - x * x⁻¹) = 0 := by
        funext i
        by_cases h : x i = 0
        · simp [h]
        · simp [h]
      rw [this]
      exact p.zero_mem
    have h₂ := (Ideal.IsPrime.mem_or_mem inferInstance h₁).resolve_left hx
    have h₃ := J.add_mem (hJ h₂) (J.mul_mem_right x⁻¹ hxJ)
    simpa using h₃
  refine ⟨hmax, fun p _ ↦ ?_⟩
  have := hmax p
  let q : (∀ i, K i) →+* p.ResidueField := algebraMap _ _
  have hq : Function.Surjective q := by
    have h₁ := (Ideal.bijective_algebraMap_quotient_residueField p).2
    intro y
    obtain ⟨z, rfl⟩ := h₁ y
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective z
    exact ⟨z, IsScalarTower.algebraMap_apply _ ((∀ i, K i) ⧸ p) _ _⟩
  have : IsAlgClosed p.ResidueField := by
    refine IsAlgClosed.of_exists_root _ fun P hP hirr ↦ ?_
    obtain ⟨Q, hQ, hdeg, hQm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic (f := q) (p := P)
      ((Polynomial.mem_lifts P).2 ⟨_, (Polynomial.map_surjective q hq P).choose_spec⟩) hP
    have : Nontrivial (∀ i, K i) := q.domain_nontrivial
    have hroot (i : I) : ∃ x : K i, (Q.map (Pi.evalRingHom K i)).eval x = 0 := by
      refine IsAlgClosed.exists_root _ ?_
      rw [hQm.degree_map]
      have h₁ : 0 < P.natDegree := Irreducible.natDegree_pos hirr
      rw [Polynomial.degree_eq_natDegree hQm.ne_zero, hdeg]
      exact_mod_cast h₁.ne'
    choose x hx using hroot
    refine ⟨q x, ?_⟩
    have h₁ : Q.eval x = 0 := by
      funext i
      have := hx i
      rw [Polynomial.eval_map] at this
      rw [Pi.zero_apply, ← this]
      exact (Polynomial.hom_eval₂ Q (RingHom.id _) (Pi.evalRingHom K i) x)
    rw [← hQ, Polynomial.eval_map, Polynomial.eval₂_hom, h₁, map_zero]
  infer_instance

/-- The property passes to étale algebras. -/
theorem IsPointwiseSepClosed.of_etale {A B : Type u} [CommRing A] [CommRing B] [Algebra A B] [Algebra.Etale A B] (h : IsPointwiseSepClosed A) :
    IsPointwiseSepClosed B := by
  have hw : Algebra.WeaklyEtale A B := inferInstance
  refine ⟨fun p hp ↦ ?_, fun p _ ↦ ?_⟩
  · exact ((spec_profinite_tfae B).out 1 6 rfl rfl).1 (ProEtale.primeSpectrum_isProfinite_of_weaklyEtale A B
      (((spec_profinite_tfae A).out 6 1 rfl rfl).1 fun p hp ↦ h.isMaximal (hp := hp) p)) p hp
  · have h₁ := isSeparable_and_isAlgebraic_residueField_of_weaklyEtale A B hw (p.comap (algebraMap A B)) p rfl
    let f := Ideal.ResidueField.map (p.comap (algebraMap A B)) p (algebraMap A B) rfl
    let _ : Algebra (p.comap (algebraMap A B)).ResidueField p.ResidueField := f.toAlgebra
    have := h.isSepClosed (p.comap (algebraMap A B))
    have := h₁.1
    have h₂ : Function.Surjective f := IsSepClosed.algebraMap_surjective _ _
    exact IsSepClosed.of_bijective_ringHom f ⟨f.injective, h₂⟩

lemma IsPointwiseSepClosed.of_ringEquiv {A B : Type u} [CommRing A] [CommRing B] (e : A ≃+* B) (h : IsPointwiseSepClosed A) :
    IsPointwiseSepClosed B := by
  let _ : Algebra A B := e.toRingHom.toAlgebra
  have : Algebra.Etale A B := Algebra.Etale.of_equiv (AlgEquiv.ofRingEquiv (f := e) fun _ ↦ rfl : A ≃ₐ[A] B)
  exact h.of_etale

lemma IsPointwiseSepClosed.strictlyHenselianLocalRing {R : Type u} [CommRing R] (h : IsPointwiseSepClosed R) (p : Ideal R) [p.IsPrime] :
    StrictlyHenselianLocalRing (Localization.AtPrime p) := by
  let L := Localization.AtPrime p
  have hprime (q : PrimeSpectrum L) : q.asIdeal = IsLocalRing.maximalIdeal L := by
    let qR := IsLocalization.AtPrime.orderIsoOfPrime L p ⟨q.asIdeal, q.2⟩
    have hqeq : qR.1 = p := by
      have : qR.1.IsPrime := qR.2.1
      exact (h.isMaximal qR.1).eq_of_le (Ideal.IsPrime.ne_top inferInstance) qR.2.2
    exact (Localization.AtPrime.eq_maximalIdeal_iff_under_eq (I := p)).1 hqeq
  have : Ring.KrullDimLE 0 L := Ring.krullDimLE_zero_iff.mpr fun I hI ↦ by
    rw [show I = IsLocalRing.maximalIdeal L from hprime ⟨I, hI⟩]
    infer_instance
  have := henselianLocalRing_of_krullDimLE_zero L
  have : IsSepClosed (IsLocalRing.ResidueField L) := h.isSepClosed p
  exact StrictlyHenselianLocalRing.mk

section Sections

variable {M : Scheme.{u}} [IsAffine M] (hM : IsPointwiseSepClosed Γ(M, ⊤))

include hM

lemma IsPointwiseSepClosed.strictlyHenselianLocalRing_stalk (x : M) : StrictlyHenselianLocalRing ↥(M.presheaf.stalk x) := by
  let p : PrimeSpectrum Γ(M, ⊤) := M.isoSpec.hom x
  let e := ((asIso (M.isoSpec.hom.stalkMap x)).symm.trans
    (AlgebraicGeometry.Spec.stalkIso (CommRingCat.of Γ(M, ⊤)) p)).commRingCatIsoToRingEquiv
  have := hM.strictlyHenselianLocalRing p.asIdeal
  have : HenselianLocalRing (Localization.AtPrime p.asIdeal) := inferInstance
  have : HenselianLocalRing ↥(M.presheaf.stalk x) := HenselianLocalRing.of_ringEquiv e.symm
  have : IsSepClosed (IsLocalRing.ResidueField ↥(M.presheaf.stalk x)) := by
    have h₀ : IsSepClosed (IsLocalRing.ResidueField (Localization.AtPrime p.asIdeal)) := inferInstance
    exact IsSepClosed.of_bijective_ringHom (IsLocalRing.ResidueField.mapEquiv e.symm).toRingHom (IsLocalRing.ResidueField.mapEquiv e.symm).bijective
  exact StrictlyHenselianLocalRing.mk

/-- The open part of a scheme, as an étale scheme. -/
noncomputable abbrev Etale.openPart {X : Scheme.{u}} (O : X.Opens) : X.Etale := Etale.mk O.ι

/-- A sheaf of sets which has sections locally has a global section, on an affine scheme such that every prime ideal is maximal and has a
separably closed residue field. -/
theorem IsPointwiseSepClosed.nonempty_top (P : Sheaf M.smallEtaleTopology (Type u))
    (hP : ∀ x : M, ∃ (V : M.Etale) (v : V.left), V.hom v = x ∧ Nonempty (P.obj.obj (op V))) : Nonempty (P.obj.obj (op (Etale.top M))) := by
  have h₁ (x : M) : ∃ O : M.Opens, x ∈ O ∧ Nonempty (P.obj.obj (op (Etale.openPart O))) := by
    obtain ⟨V, v, rfl, ⟨s⟩⟩ := hP x
    have hV : Etale V.hom := V.prop
    obtain ⟨O, hO, g, hg⟩ := exists_opens_section_of_etale V.hom v (hM.strictlyHenselianLocalRing_stalk _)
    exact ⟨O, hO, ⟨P.obj.map (show Etale.openPart O ⟶ V from MorphismProperty.Over.homMk g hg).op s⟩⟩
  choose O hO s using h₁
  obtain ⟨hc, ht, hd⟩ := ((spec_profinite_tfae Γ(M, ⊤)).out 6 1 rfl rfl).1 fun p hp ↦ hM.isMaximal (hp := hp) p
  let e : PrimeSpectrum Γ(M, ⊤) ≃ₜ M := M.isoSpec.hom.homeomorph.symm
  have hc' : CompactSpace M := e.compactSpace
  have ht' : T2Space M := e.t2Space
  have hd' : TotallyDisconnectedSpace M := e.totallyDisconnectedSpace
  have hcov : IsOpenCover O := IsOpenCover.mk (eq_top_iff.2 fun x _ ↦ Opens.mem_iSup.2 ⟨x, hO x⟩)
  obtain ⟨n, W, hW, hWcov, hWd⟩ := IsOpenCover.exists_finite_nonempty_disjoint_clopen_cover hcov
  let W' (j : Fin n) : M.Opens := ⟨W j, (W j).isClopen'.2⟩
  have hle (j : Fin n) : ∃ x, W' j ≤ O x := (hW j).2
  choose x hx using hle
  let l (j : Fin n) : Etale.openPart (W' j) ⟶ Etale.openPart (O (x j)) :=
    MorphismProperty.Over.homMk (M.homOfLE (hx j)) (M.homOfLE_ι (hx j))
  let t (j : Fin n) : P.obj.obj (op (Etale.openPart (W' j))) := P.obj.map (l j).op (s (x j)).some
  let a (j : Fin n) : Etale.openPart (W' j) ⟶ Etale.top M := MorphismProperty.Over.homMk (W' j).ι (Category.comp_id _)
  obtain ⟨y, -⟩ := (existsUnique_section_of_cover P (Etale.top M) (fun j ↦ Etale.openPart (W' j)) a (fun v ↦ by
    obtain ⟨j, hj⟩ := Set.mem_iUnion.1 (hWcov (Set.mem_univ (show M from v)))
    exact ⟨j, ⟨v, hj⟩, rfl⟩) t fun i j Z p q hpq ↦ by
      obtain rfl | hij := eq_or_ne i j
      · have : p = q := by
          refine MorphismProperty.Over.Hom.ext ?_
          have h₂ : p.left ≫ (W' i).ι = q.left ≫ (W' i).ι := congrArg (fun r ↦ r.left) hpq
          exact (cancel_mono (W' i).ι).1 h₂
        rw [this]
      · refine eq_of_etaleAgreementLocus_eq_univ (F := P) fun z ↦ ?_
        exfalso
        have h₂ : p.left ≫ (W' i).ι = q.left ≫ (W' j).ι := congrArg (fun r ↦ r.left) hpq
        have h₃ : ((p.left ≫ (W' i).ι) z : M) ∈ (W i : Set M) := (p.left z).2
        have h₄ : ((q.left ≫ (W' j).ι) z : M) ∈ (W j : Set M) := (q.left z).2
        rw [h₂] at h₃
        exact Set.disjoint_left.1 (Clopens.coe_disjoint.2 (hWd hij)) h₃ h₄).exists
  exact ⟨y⟩

end Sections

section Cover

/-- Every quasi-compact scheme is the image of an affine scheme, such that the rings of all its affine étale schemes have maximal prime ideals with
separably closed residue fields. -/
theorem exists_surjective_isPointwiseSepClosed (X : Scheme.{u}) [CompactSpace X] :
    ∃ (Λ : Scheme.{u}) (_ : IsAffine Λ) (u : Λ ⟶ X) (_ : Surjective u), ∀ (M : Λ.Etale), IsAffine M.left → IsPointwiseSepClosed Γ(M.left, ⊤) := by
  let 𝒰 := X.affineCover.finiteSubcover
  let X₀ : Scheme.{u} := ∐ 𝒰.X
  let π : X₀ ⟶ X := Sigma.desc 𝒰.f
  have : IsAffine X₀ := inferInstance
  have hπ : Surjective π := inferInstance
  let R := Γ(X₀, ⊤)
  let K (p : PrimeSpectrum R) : Type u := AlgebraicClosure p.asIdeal.ResidueField
  let ψ : R →+* (∀ p, K p) := RingHom.pi fun p ↦ (algebraMap p.asIdeal.ResidueField (K p)).comp (algebraMap R p.asIdeal.ResidueField)
  let Λ : Scheme.{u} := Spec (.of (∀ p, K p))
  let v : Λ ⟶ Spec R := Spec.map (CommRingCat.ofHom ψ)
  have hv : Surjective v := ⟨fun p ↦ by
    refine ⟨PrimeSpectrum.comap (Pi.evalRingHom K p) ⊥, PrimeSpectrum.ext (Ideal.ext fun x ↦ ?_)⟩
    have h₁ : x ∈ (v (PrimeSpectrum.comap (Pi.evalRingHom K p) ⊥)).asIdeal ↔
        algebraMap p.asIdeal.ResidueField (K p) (algebraMap R p.asIdeal.ResidueField x) = 0 := Iff.rfl
    rw [h₁, map_eq_zero, Ideal.algebraMap_residueField_eq_zero]⟩
  refine ⟨Λ, inferInstance, v ≫ X₀.isoSpec.inv ≫ π, inferInstance, fun M hM ↦ ?_⟩
  have hΛ : IsPointwiseSepClosed Γ(Λ, ⊤) :=
    (IsPointwiseSepClosed.pi K).of_ringEquiv (Scheme.ΓSpecIso (.of (∀ p, K p))).symm.commRingCatIsoToRingEquiv
  have hMe : Etale M.hom := M.prop
  let q : M.left ⟶ Λ := M.hom
  have hq : Etale q := hMe
  have h₁ : (q.appTop).hom.Etale := (HasRingHomProperty.iff_of_isAffine (P := @Etale)).1 hq
  let _ : Algebra Γ(Λ, ⊤) Γ(M.left, ⊤) := (q.appTop).hom.toAlgebra
  have : Algebra.Etale Γ(Λ, ⊤) Γ(M.left, ⊤) := h₁
  exact hΛ.of_etale

end Cover

end AlgebraicGeometry.Scheme
