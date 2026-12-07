/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeXII.NilpotentGroups

/-!
# SGA 3, Exposé XII: centralizers of tori are connected, Cartan subgroups are connected and nilpotent

Let `G` be a smooth connected affine group over an algebraically closed field `Ω`.

* `connectedSpace_of_isIrreducibleFor`: a group `Spec C` is connected if its group of points is irreducible with respect to the functions of `C`.
* `connectedSpace_centralizer`: the centralizer of a subtorus of `G` is connected.
* `isNilpotent_fieldPoints_cartan`: the group of points of a Cartan subgroup of `G` is nilpotent.

SGA 3 quotes the last two from the Chevalley seminar ("BIBLE", exposé 6, theorem 6 a) and c)), in No. 1.0.
-/

set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory TensorProduct Matrix IsLocalRing
open MonObj SGA.SGA3.ExposeVIII SGA.SGA3.ExposeIX SGA.SGA3.ExposeX SGA.SGA3.ExposeXI GroupScheme

namespace SGA.SGA3.ExposeXII

/-- A regular function for a representation `σ ∘ π` comes from a regular function for `σ`. -/
lemma exists_regularFunction_comp {k : Type*} [Field k] {n : Type} [Fintype n] [DecidableEq n] {Γ Γ' : Type*} [Group Γ] [Group Γ'] (σ : Γ →* GL n k)
    (π : Γ' →* Γ) {f : Γ' → k} (hf : f ∈ regularFunctions (σ.comp π)) : ∃ f₀ ∈ regularFunctions σ, ∀ g, f g = f₀ (π g) := by
  induction hf using Algebra.adjoin_induction with
  | mem f hf =>
    rcases hf with ⟨p, rfl⟩ | ⟨p, rfl⟩
    · exact ⟨_, entry_mem_regularFunctions p.1 p.2, fun g ↦ rfl⟩
    · refine ⟨_, entry_inv_mem_regularFunctions p.1 p.2, fun g ↦ ?_⟩
      change (σ (π g⁻¹) : Matrix n n k) p.1 p.2 = _
      rw [map_inv]
  | algebraMap c => exact ⟨_, Subalgebra.algebraMap_mem _ c, fun g ↦ rfl⟩
  | add f h _ _ hf hh =>
    obtain ⟨F, hF, hfF⟩ := hf
    obtain ⟨F', hF', hfF'⟩ := hh
    exact ⟨F + F', add_mem hF hF', fun x ↦ by rw [Pi.add_apply, Pi.add_apply, hfF, hfF']⟩
  | mul f h _ _ hf hh =>
    obtain ⟨F, hF, hfF⟩ := hf
    obtain ⟨F', hF', hfF'⟩ := hh
    exact ⟨F * F', mul_mem hF hF', fun x ↦ by rw [Pi.mul_apply, Pi.mul_apply, hfF, hfF']⟩

variable {Ω : Type u} [Field Ω] [IsAlgClosed Ω]

/-- An idempotent element of an algebra of finite type, which is zero at all points, is zero. -/
lemma eq_zero_of_isIdempotentElem {C : Type u} [CommRing C] [Algebra Ω C] [Algebra.FiniteType Ω C] {e : C} (he : IsIdempotentElem e)
    (h : ∀ x : C →ₐ[Ω] Ω, x e = 0) : e = 0 := by
  by_contra hne
  let I : Ideal C := Ideal.span {1 - e}
  have hI : I ≠ ⊤ := fun htop ↦ hne (by
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp ((Ideal.eq_top_iff_one I).mp htop)
    have h1 : e * (c * (1 - e)) = 0 := by
      have h2 : e * (1 - e) = 0 := by rw [mul_sub, _root_.mul_one, he.eq, sub_self]
      rw [mul_left_comm, h2, mul_zero]
    rwa [hc, _root_.mul_one] at h1)
  obtain ⟨m, hm, hIm⟩ := Ideal.exists_le_maximal I hI
  let := Ideal.Quotient.field m
  have hfin : Module.Finite Ω (C ⧸ m) := finite_of_finite_type_of_isJacobsonRing Ω (C ⧸ m)
  have hb : Function.Bijective (algebraMap Ω (C ⧸ m)) := IsAlgClosed.algebraMap_bijective_of_isIntegral
  let ε : Ω ≃ₐ[Ω] C ⧸ m := AlgEquiv.ofBijective (Algebra.ofId Ω (C ⧸ m)) hb
  let x : C →ₐ[Ω] Ω := ε.symm.toAlgHom.comp (Ideal.Quotient.mkₐ Ω m)
  have h1 : x (1 - e) = 0 := by
    change ε.symm (Ideal.Quotient.mk m (1 - e)) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr (hIm (Ideal.mem_span_singleton_self _)), map_zero]
  rw [map_sub, map_one, h x, sub_zero] at h1
  exact one_ne_zero h1

/-- A group `Spec C` of finite type over an algebraically closed field is connected, if its group of points is irreducible for a representation such that all
elements of `C` give regular functions. -/
theorem connectedSpace_of_isIrreducibleFor {C : Type u} [CommRing C] [HopfAlgebra Ω C] [Algebra.FiniteType Ω C] {n : Type} [Fintype n] [DecidableEq n]
    {ρ : FieldPoints Ω C →* GL n Ω} (hirr : IsIrreducibleFor ρ (Set.univ : Set (FieldPoints Ω C)))
    (hreg : ∀ c : C, ∃ f ∈ regularFunctions ρ, ∀ x : C →ₐ[Ω] Ω, f (algPoint x) = x c) : ConnectedSpace (PrimeSpectrum C) := by
  have h1 : PreconnectedSpace (PrimeSpectrum C) := preconnectedSpace_iff_clopen.mpr fun s hs ↦ by
    obtain ⟨e, he, rfl⟩ := PrimeSpectrum.isClopen_iff.mp hs
    obtain ⟨f, hf, hfx⟩ := hreg e
    have hval (x : C →ₐ[Ω] Ω) : x e = 0 ∨ x e = 1 := by
      have h2 : x e * x e = x e := by rw [← map_mul, he.eq]
      have h3 : x e * (x e - 1) = 0 := by rw [mul_sub, h2, _root_.mul_one, sub_self]
      exact (mul_eq_zero.mp h3).imp id sub_eq_zero.mp
    have hconst (x y : C →ₐ[Ω] Ω) : x e = y e := by
      rw [← hfx, ← hfx]
      refine hirr.eq_of_finite hf ((Set.toFinite {0, 1}).subset ?_) trivial trivial
      rintro _ ⟨p, -, rfl⟩
      obtain ⟨x, rfl⟩ := exists_algPoint_eq p
      rw [hfx]
      exact hval x
    let x₀ : C →ₐ[Ω] Ω := Bialgebra.counitAlgHom Ω C
    rcases hval x₀ with h0 | h0
    · left
      have h2 : e = 0 := eq_zero_of_isIdempotentElem he fun x ↦ (hconst x x₀).trans h0
      rw [h2]
      exact congrArg _ PrimeSpectrum.basicOpen_zero
    · right
      have h2 : 1 - e = 0 := eq_zero_of_isIdempotentElem (Ω := Ω) he.one_sub fun x ↦ by
        rw [map_sub, map_one, hconst x x₀, h0, sub_self]
      rw [← sub_eq_zero.mp h2]
      exact congrArg _ PrimeSpectrum.basicOpen_one
  have h2 : Nontrivial C := (Bialgebra.counitAlgHom Ω C).toRingHom.domain_nontrivial
  exact { h1 with toNonempty := inferInstance }

section Group

variable {G : Grp (Over (Spec (.of Ω)))} [IsAffineHom G.X.hom] [Smooth G.X.hom]

/-- A point of a smooth affine group commutes with a torus, if it commutes with the points of the torus. -/
lemma mem_centralizerSections_of_fieldPoints {r : ℕ} (φ : HomSections (Grp.mk (diagonalizableGroup (Spec (.of Ω)) (TorusChar.{u} r))) G (Over.mk (𝟙 (Spec (.of Ω)))))
    (g : Over.mk (𝟙 (Spec (.of Ω))) ⟶ G.X) (h : ∀ y, g * φ.app (𝟙 _) y = φ.app (𝟙 _) y * g) :
    g ∈ (centralizerSections (imageSections φ)).carrier (𝟙 _) := by
  have i1 : Smooth (Grp.mk (diagonalizableGroup (Spec (.of Ω)) (TorusChar.{u} r))).X.hom := smooth_torusChar _ r
  let W := (Grp.mk (diagonalizableGroup (Spec (.of Ω)) (TorusChar.{u} r))).X
  have i2 : IsReduced W.left := isReduced_of_smooth W.hom
  let w : W ⟶ Over.mk (𝟙 (Spec (.of Ω))) := Over.homMk W.hom (Category.comp_id _)
  have huniv : (w ≫ g) * φ.app w (𝟙 W) = φ.app w (𝟙 W) * (w ≫ g) := hom_ext_of_fieldPoints fun p ↦ by
    rw [MonObj.comp_mul, MonObj.comp_mul, ← φ.app_comp, Category.comp_id, ← Category.assoc, fieldPoint_hom_ext (p ≫ w) (𝟙 _), Category.id_comp]
    exact h p
  rintro Z k _ ⟨y, rfl⟩
  have h1 := congrArg (y ≫ ·) huniv
  simp only [MonObj.comp_mul, ← φ.app_comp, ← Category.assoc] at h1
  rw [fieldPoint_hom_ext (y ≫ w) k] at h1
  rw [Category.comp_id]
  exact h1

/-- XII 1.0, quoted there from BIBLE: let `G` be a smooth connected affine group over an algebraically closed field, and `K` a subtorus. The centralizer of `K`
(a closed subgroup scheme `c : D ⟶ G`) is connected. -/
theorem connectedSpace_centralizer [ConnectedSpace G.X.left] {K : SubgroupSections G (Over.mk (𝟙 (Spec (.of Ω))))} (hK : IsTorusSubgroup K)
    {D : Grp (Over (Spec (.of Ω)))} (c : D ⟶ G) [IsClosedImmersion c.hom.hom.left]
    (hc : rangeSections c (Over.mk (𝟙 (Spec (.of Ω)))) = centralizerSections K) : ConnectedSpace D.X.left := by
  obtain ⟨r, φ, rfl⟩ := exists_torusSections hK
  have i0 : IsAffineHom D.X.hom := by
    rw [← Over.w c.hom.hom]
    infer_instance
  obtain ⟨C, _, _, ⟨eG⟩⟩ := exists_specGrp_iso (R := CommRingCat.of Ω) G
  obtain ⟨C', _, _, ⟨eD⟩⟩ := exists_specGrp_iso (R := CommRingCat.of Ω) D
  have i1 := finiteType_of_specGrp_iso eG
  have i2 := isDomain_of_specGrp_iso eG
  obtain ⟨N, a, ha, hco, hgen⟩ := Bialgebra.exists_comul_matrix (k := Ω) (C := C)
  obtain ⟨ρ, hρ, hρinj, hρcl⟩ := exists_matrixHom ha hco hgen
  obtain ⟨τ, hτ, hτρ⟩ := exists_torusHom ha ρ hρ _ (isGroupAlgHom_coefHom (toDiagHom eG (torusIso Ω r) φ))
  have hτΓ (t : Fin r → Ωˣ) : τ t ∈ ρ.range := ⟨_, (hτρ t).symm⟩
  obtain ⟨-, hΛ⟩ := Subgroup.isIrreducibleGroup_centralizer_torus hρcl (isIrreducibleGroup_range (isIrreducibleFor_fieldPoints hρ)) hτ hτΓ
  let Λ : Subgroup (GL (Fin N) Ω) := ρ.range ⊓ Subgroup.centralizer (Set.range τ)
  -- the map of algebras of `c`
  obtain ⟨κ, hκ⟩ := exists_specHom_eq (R := Ω) (B := C) (B' := C') (eD.inv ≫ c ≫ eG.hom).hom.hom
  have hκs : Function.Surjective κ := by
    have hiso : IsIso eD.inv.hom.hom.left := by
      have : IsIso eD.inv.hom.hom := inferInstanceAs (IsIso ((Grp.forget _).mapIso eD).inv)
      exact inferInstanceAs (IsIso ((Over.forget _).map eD.inv.hom.hom))
    have hiso' : IsIso eG.hom.hom.hom.left := by
      have : IsIso eG.hom.hom.hom := inferInstanceAs (IsIso ((Grp.forget _).mapIso eG).hom)
      exact inferInstanceAs (IsIso ((Over.forget _).map eG.hom.hom.hom))
    have h1 : (specHom κ).left = eD.inv.hom.hom.left ≫ c.hom.hom.left ≫ eG.hom.hom.hom.left := congrArg CommaMorphism.left hκ
    have h2 : IsClosedImmersion (Spec.map (CommRingCat.ofHom κ.toRingHom)) := by
      have h3 : IsClosedImmersion (eD.inv.hom.hom.left ≫ c.hom.hom.left ≫ eG.hom.hom.hom.left) := inferInstance
      rw [← h1] at h3
      exact h3
    have h3 := (IsClosedImmersion.isAffine_surjective_of_isAffine (Spec.map (CommRingCat.ofHom κ.toRingHom))).2
    intro z
    obtain ⟨y, hy⟩ := h3 ((Scheme.ΓSpecIso (.of C')).inv z)
    refine ⟨(Scheme.ΓSpecIso (.of C)).hom y, ?_⟩
    have h4 := congr($(Scheme.ΓSpecIso_naturality (CommRingCat.ofHom κ.toRingHom)) y)
    have h5 : (Scheme.ΓSpecIso (.of C')).hom ((Spec.map (CommRingCat.ofHom κ.toRingHom)).appTop y) = κ ((Scheme.ΓSpecIso (.of C)).hom y) := h4
    rw [← h5, hy]
    exact congr($((Scheme.ΓSpecIso (.of C')).inv_hom_id) z)
  -- the homomorphism on the points
  let θ : FieldPoints Ω C' →* FieldPoints Ω C := MonoidHom.mk' (fun p ↦ p ≫ (eD.inv ≫ c ≫ eG.hom).hom.hom) fun p q ↦ MonObj.mul_comp _ _ _
  have hθ (x : C' →ₐ[Ω] Ω) : θ (algPoint x) = algPoint (x.comp κ) := by
    change algPoint x ≫ (eD.inv ≫ c ≫ eG.hom).hom.hom = _
    rw [← hκ]
    refine Over.OverMorphism.ext ?_
    change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp]
    rfl
  have heG : eG.hom.hom.hom ≫ eG.inv.hom.hom = 𝟙 _ := congr(($(eG.hom_inv_id)).hom.hom)
  have hθc (p : FieldPoints Ω C') : fieldPointsHom eG (θ p) = fieldPointsHom eD p ≫ c.hom.hom := by
    rw [fieldPointsHom_apply, fieldPointsHom_apply]
    change fieldOverIso.inv ≫ (p ≫ eD.inv.hom.hom ≫ c.hom.hom ≫ eG.hom.hom.hom) ≫ eG.inv.hom.hom = _
    simp only [Category.assoc, heG, Category.comp_id]
  let q (t : Fin r → Ωˣ) : FieldPoints Ω C := algPoint ((torusEval t).comp (coefHom (toDiagHom eG (torusIso Ω r) φ)))
  -- the image of the points
  have hmem (p : FieldPoints Ω C') : ρ (θ p) ∈ Λ := by
    refine ⟨⟨_, rfl⟩, Subgroup.mem_centralizer_iff.mpr ?_⟩
    rintro _ ⟨t, rfl⟩
    have h1 : fieldPointsHom eG (θ p) ∈ (centralizerSections (imageSections φ)).carrier (𝟙 _) := by
      rw [← hc, hθc]
      exact ⟨_, rfl⟩
    have h2 := h1 (𝟙 _) (φ.app (𝟙 _) (torusPoint t)) ⟨torusPoint t, by rw [Category.id_comp]⟩
    rw [Category.id_comp, app_torusPoint eG] at h2
    have h3 : Commute (θ p) (q t) := (fieldPointsHom_bijective eG).1 (by
      rw [map_mul, map_mul]
      exact h2.eq)
    rw [hτρ]
    exact (h3.map ρ).eq.symm
  let π : FieldPoints Ω C' →* Λ := (ρ.comp θ).codRestrict Λ hmem
  have hπ : Function.Surjective π := by
    rintro ⟨_, ⟨p, rfl⟩, hp⟩
    have h1 : fieldPointsHom eG p ∈ (centralizerSections (imageSections φ)).carrier (𝟙 _) := mem_centralizerSections_of_fieldPoints φ _ fun y ↦ by
      obtain ⟨t, ht⟩ := exists_app_eq eG (torusIso Ω r) φ y
      have h2 := Subgroup.mem_centralizer_iff.mp hp _ ⟨t, rfl⟩
      rw [hτρ, ← map_mul, ← map_mul] at h2
      rw [ht, ← map_mul, ← map_mul]
      exact congrArg _ (hρinj h2).symm
    rw [← hc] at h1
    obtain ⟨y, hy⟩ := h1
    obtain ⟨p', rfl⟩ := (fieldPointsHom_bijective eD).2 y
    refine ⟨p', Subtype.ext ?_⟩
    change ρ (θ p') = ρ p
    congr 1
    refine (fieldPointsHom_bijective eG).1 ?_
    rw [hθc]
    exact hy
  have hirr : IsIrreducibleFor (Λ.subtype.comp π) (Set.univ : Set (FieldPoints Ω C')) := fun f hf f' hf' x _ y _ hx hy ↦ by
    obtain ⟨F, hF, hfF⟩ := exists_regularFunction_comp Λ.subtype π hf
    obtain ⟨F', hF', hfF'⟩ := exists_regularFunction_comp Λ.subtype π hf'
    rw [hfF] at hx
    rw [hfF'] at hy
    obtain ⟨z, -, hz, hz'⟩ := hΛ F hF F' hF' (π x) trivial (π y) trivial hx hy
    obtain ⟨z, rfl⟩ := hπ z
    exact ⟨z, trivial, by rwa [hfF], by rwa [hfF']⟩
  have hft : Algebra.FiniteType Ω C' := Algebra.FiniteType.of_surjective κ hκs
  have hreg (c₁ : C) : ∃ f ∈ regularFunctions (Λ.subtype.comp π), ∀ x : C' →ₐ[Ω] Ω, f (algPoint x) = x (κ c₁) := by
    have h1 : c₁ ∈ Algebra.adjoin Ω (Set.range fun p : Fin N × Fin N ↦ a p.1 p.2) := hgen ▸ Algebra.mem_top
    induction h1 using Algebra.adjoin_induction with
    | mem c₁ h =>
      obtain ⟨p, rfl⟩ := h
      refine ⟨_, entry_mem_regularFunctions p.1 p.2, fun x ↦ ?_⟩
      change (ρ (θ (algPoint x)) : Matrix (Fin N) (Fin N) Ω) p.1 p.2 = _
      rw [hθ, hρ]
      rfl
    | algebraMap c₁ => exact ⟨_, Subalgebra.algebraMap_mem _ c₁, fun x ↦ by rw [AlgHom.commutes, AlgHom.commutes]; rfl⟩
    | add f h _ _ hf hh =>
      obtain ⟨F, hF, hfF⟩ := hf
      obtain ⟨F', hF', hfF'⟩ := hh
      exact ⟨F + F', add_mem hF hF', fun x ↦ by rw [Pi.add_apply, hfF, hfF', map_add, map_add]⟩
    | mul f h _ _ hf hh =>
      obtain ⟨F, hF, hfF⟩ := hf
      obtain ⟨F', hF', hfF'⟩ := hh
      exact ⟨F * F', mul_mem hF hF', fun x ↦ by rw [Pi.mul_apply, hfF, hfF', map_mul, map_mul]⟩
  have hconn : ConnectedSpace (PrimeSpectrum C') := connectedSpace_of_isIrreducibleFor hirr fun c' ↦ by
    obtain ⟨c₁, rfl⟩ := hκs c'
    exact hreg c₁
  have hiso : IsIso eD.inv.hom.hom.left := by
    have : IsIso eD.inv.hom.hom := inferInstanceAs (IsIso ((Grp.forget _).mapIso eD).inv)
    exact inferInstanceAs (IsIso ((Over.forget _).map eD.inv.hom.hom))
  have h1 : ConnectedSpace (specGrp Ω C').X.left := hconn
  exact eD.inv.hom.hom.left.homeomorph.surjective.connectedSpace eD.inv.hom.hom.left.homeomorph.continuous

/-- XII 1.0, quoted there from BIBLE: a Cartan subgroup of a smooth connected affine group over an algebraically closed field (the centralizer of a maximal
torus, a closed subgroup scheme `c : D ⟶ G`) is connected, and its group of points is nilpotent. -/
theorem isNilpotent_fieldPoints_cartan [ConnectedSpace G.X.left] {K : SubgroupSections G (Over.mk (𝟙 (Spec (.of Ω))))}
    (hK : Maximal IsTorusSubgroup K) {D : Grp (Over (Spec (.of Ω)))} (c : D ⟶ G) [IsClosedImmersion c.hom.hom.left] [Smooth D.X.hom]
    (hc : rangeSections c (Over.mk (𝟙 (Spec (.of Ω)))) = centralizerSections K) :
    ConnectedSpace D.X.left ∧ Group.IsNilpotent (Over.mk (𝟙 (Spec (.of Ω))) ⟶ D.X) := by
  have i0 : Mono c.hom.hom := mono_of_isClosedImmersion c.hom.hom
  have i1 : IsAffineHom D.X.hom := by
    rw [← Over.w c.hom.hom]
    infer_instance
  have hconn := connectedSpace_centralizer hK.1 c hc
  have hle : K ≤ rangeSections c _ := by
    rw [hc]
    exact le_centralizerSections hK.1.1
  have hmax : IsMaximalTorus (comapSections c K) := IsMaximalTorus.comapSections c (isMaximalTorus_of_maximal hK) hle
  have hm : Maximal IsTorusSubgroup (comapSections c K) := by
    have h1 := hmax.2 Ω (𝟙 _) (𝟙 _)
    rwa [SubgroupSections.res_id] at h1
  have hcen : IsCentralSubgroup (comapSections c K) := fun Z f x y hy ↦ by
    have h1 : x ≫ c.hom.hom ∈ (rangeSections c (Over.mk (𝟙 (Spec (.of Ω))))).carrier f := ⟨x, rfl⟩
    rw [hc] at h1
    have h2 := h1 (𝟙 Z) (y ≫ c.hom.hom) (by
      rw [Category.id_comp]
      exact hy)
    rw [Category.id_comp] at h2
    change x * y = y * x
    rw [← cancel_mono c.hom.hom, MonObj.mul_comp, MonObj.mul_comp]
    exact h2
  exact ⟨hconn, isNilpotent_fieldPoints_of_isCentralSubgroup hm hcen⟩

end Group

end SGA.SGA3.ExposeXII
