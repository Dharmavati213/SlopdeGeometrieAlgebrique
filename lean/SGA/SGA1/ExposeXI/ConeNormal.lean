/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Cohomology.SteinFactorization
import SGA.Foundations.Projective.PlaneModelFamily
import SGA.SGA1.ExposeXI.ConeVertexFibre

/-!
# The blow-up of a normal cone (XI.3)

* `isIso_app_of_isProper_of_isIso_restrict`: if `f : X ⟶ Y` is proper, `X` is integral, `Y` is affine
  with `Γ(Y)` a noetherian integrally closed domain, and `f` is an isomorphism over a non-empty basic open
  set, then `𝒪_Y = f_* 𝒪_X`.
* For the blow-up `f : X ⟶ Spec S` of the vertex of an affine cone, with `S` an integrally closed domain:
  `𝒪 = f_* 𝒪_X` (`isIso_app_coneBlowupToSpec`).
* The étale covering of the blow-up given by a connected covering of `V` is connected
  (`connectedSpace_pullback_coneRetraction`).
* `coneBlowup_counterexample` collects the results on the blow-up of a cone.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry HomogeneousLocalization Stacks.Blowup

namespace SGA.SGA1.ExposeXI.Cone

/-- An element of a localization of an integrally closed domain `A` that is integral over `A` is in
`A`. -/
lemma mem_range_of_isIntegral {A B : Type*} [CommRing A] [IsDomain A] [IsIntegrallyClosed A]
    [CommRing B] [Algebra A B] {g : A} (hg : g ≠ 0) [IsLocalization.Away g B] {t : B}
    (ht : IsIntegral A t) : ∃ a, algebraMap A B a = t := by
  have hM : Submonoid.powers g ≤ nonZeroDivisors A := powers_le_nonZeroDivisors_of_noZeroDivisors hg
  let K := FractionRing A
  let φ : B →+* K := IsLocalization.lift (M := Submonoid.powers g) (g := algebraMap A K) fun y ↦
    IsLocalization.map_units K ⟨y.1, hM y.2⟩
  have hφ (a : A) : φ (algebraMap A B a) = algebraMap A K a := IsLocalization.lift_eq _ _
  have hinj : Function.Injective φ := by
    rw [IsLocalization.lift_injective_iff]
    intro a b
    rw [(IsLocalization.injective B hM).eq_iff, (IsFractionRing.injective A K).eq_iff]
  let φA : B →ₐ[A] K := { φ with commutes' := hφ }
  obtain ⟨a, ha⟩ := IsIntegrallyClosed.isIntegral_iff.mp (ht.map φA)
  exact ⟨a, hinj ((hφ a).trans ha)⟩

/-- Let `f : X ⟶ Y` be proper, `X` integral, `Y` affine and noetherian with `Γ(Y)` an integrally closed
domain. If `f` is an isomorphism over a non-empty basic open set, then `𝒪_Y = f_* 𝒪_X`. -/
theorem isIso_app_of_isProper_of_isIso_restrict {X Y : Scheme.{u}} [IsAffine Y] [IsLocallyNoetherian Y]
    (f : X ⟶ Y) [IsProper f] [IsIntegral X] [IsDomain Γ(Y, ⊤)] [IsIntegrallyClosed Γ(Y, ⊤)]
    (g : Γ(Y, ⊤)) (hg : g ≠ 0) [IsIso (f ∣_ Y.basicOpen g)] (U : Y.Opens) : IsIso (f.app U) := by
  have hY : IsAffineOpen (⊤ : Y.Opens) := isAffineOpen_top Y
  let V := Y.basicOpen g
  have hloc : IsLocalization.Away g Γ(Y, V) := hY.isLocalization_basicOpen g
  -- `f` is an isomorphism over `V`
  have hV : IsIso (f.app V) := by
    have h₁ : IsIso ((f ∣_ V).app ⊤) := inferInstance
    rw [morphismRestrict_app] at h₁
    have h₂ : IsIso (f.app (V.ι ''ᵁ ⊤)) := @IsIso.of_isIso_comp_right _ _ _ _ _ _
      (X.presheaf.map (eqToHom (image_morphismRestrict_preimage f V ⊤)).op) inferInstance h₁
    rwa [Scheme.Opens.ι_image_top] at h₂
  have hVb : Function.Bijective (f.app V) := ConcreteCategory.bijective_of_isIso _
  -- the global sections
  have hinjY : Function.Injective (algebraMap Γ(Y, ⊤) Γ(Y, V)) :=
    IsLocalization.injective _ (powers_le_nonZeroDivisors_of_noZeroDivisors hg)
  have hnat (a : Γ(Y, ⊤)) : f.app V (algebraMap Γ(Y, ⊤) Γ(Y, V) a) =
      X.presheaf.map (homOfLE (f.preimage_mono le_top)).op (f.app ⊤ a) :=
    ConcreteCategory.congr_hom (f.naturality (homOfLE (le_top : V ≤ ⊤)).op) a
  have hne : Nonempty ↥(f ⁻¹ᵁ V) := by
    by_contra hemp
    rw [not_nonempty_iff] at hemp
    have : Subsingleton Γ(X, f ⁻¹ᵁ V) := by
      have he : f ⁻¹ᵁ V = ⊥ := by
        ext z
        exact ⟨fun hz ↦ (hemp.false ⟨z, hz⟩).elim, fun hz ↦ hz.elim⟩
      rw [he]
      infer_instance
    have h01 : algebraMap Γ(Y, ⊤) Γ(Y, V) 0 = algebraMap Γ(Y, ⊤) Γ(Y, V) 1 :=
      hVb.1 (Subsingleton.elim _ _)
    exact zero_ne_one (hinjY h01)
  have hne' : Nonempty ((f ⁻¹ᵁ V : X.Opens) : Set X) := hne
  have hinjX : Function.Injective
      (X.presheaf.map (homOfLE (f.preimage_mono (le_top : V ≤ ⊤))).op) :=
    @map_injective_of_isIntegral X _ _ _ (homOfLE (f.preimage_mono (le_top : V ≤ ⊤))) hne'
  have hbij : Function.Bijective (f.app ⊤) := by
    refine ⟨fun a b hab ↦ hinjY (hVb.1 ?_), fun s ↦ ?_⟩
    · rw [hnat, hnat, hab]
    · obtain ⟨t, ht⟩ := hVb.2 (X.presheaf.map (homOfLE (f.preimage_mono (le_top : V ≤ ⊤))).op s)
      let _ := (f.app ⊤).hom.toAlgebra
      have hs : IsIntegral Γ(Y, ⊤) s :=
        (CohomologyAux.isIntegral_app_of_isProper f hY).isIntegral s
      have hti : IsIntegral Γ(Y, ⊤) t := by
        obtain ⟨p, hp, hps⟩ := hs
        refine ⟨p, hp, hVb.1 ?_⟩
        have h₁ : f.app V (p.eval₂ (algebraMap Γ(Y, ⊤) Γ(Y, V)) t) =
            p.eval₂ ((f.app V).hom.comp (algebraMap Γ(Y, ⊤) Γ(Y, V))) (f.app V t) :=
          Polynomial.hom_eval₂ _ _ (f.app V).hom _
        have h₂ : (f.app V).hom.comp (algebraMap Γ(Y, ⊤) Γ(Y, V)) =
            (X.presheaf.map (homOfLE (f.preimage_mono (le_top : V ≤ ⊤))).op).hom.comp
              (f.app ⊤).hom := RingHom.ext hnat
        have h₃ : X.presheaf.map (homOfLE (f.preimage_mono (le_top : V ≤ ⊤))).op
            (p.eval₂ (f.app ⊤).hom s) = p.eval₂
              ((X.presheaf.map (homOfLE (f.preimage_mono (le_top : V ≤ ⊤))).op).hom.comp
                (f.app ⊤).hom)
              (X.presheaf.map (homOfLE (f.preimage_mono (le_top : V ≤ ⊤))).op s) :=
          Polynomial.hom_eval₂ _ _ (X.presheaf.map _).hom _
        have h₄ : p.eval₂ (f.app ⊤).hom s = 0 := hps
        rw [h₁, h₂, ht, ← h₃, h₄, map_zero]
        exact (map_zero (f.app V).hom).symm
      obtain ⟨a, ha⟩ := mem_range_of_isIntegral hg hti
      refine ⟨a, hinjX ?_⟩
      rw [← hnat, ha, ht]
  have htop : IsIso (f.app ⊤) := (ConcreteCategory.isIso_iff_bijective _).mpr hbij
  refine CohomologyAux.isIso_app_of_basis f (fun W y hy ↦ ?_) U
  obtain ⟨s, hsW, hys⟩ := hY.exists_basicOpen_le ⟨y, hy⟩ (TopologicalSpace.Opens.mem_top y)
  exact ⟨_, hys, hsW, CohomologyAux.isIso_app_basicOpen f hY (f.isCompact_preimage hY.isCompact)
    (f.isQuasiSeparated_preimage hY.isQuasiSeparated) htop s⟩

variable {k S : Type u} [Field k] [CommRing S] [Algebra k S] (𝒜 : ℕ → Submodule k S)
  [GradedAlgebra 𝒜] {ι : Type u} {x : ι → S} (hx : ∀ i, x i ∈ 𝒜 1)
  (hgen : Algebra.adjoin k (Set.range x) = ⊤)

/-- The blow-up of the vertex of the cone is integral if `S` is a domain. -/
theorem isIntegral_coneBlowup {S : Type u} [CommRing S] [IsDomain S] {ι : Type u} {x : ι → S}
    (h : ∃ i, x i ≠ 0) : IsIntegral (coneBlowup x) := by
  obtain ⟨i, hi⟩ := h
  let a : reesAlgebra (vertexIdeal x) :=
    ⟨Polynomial.monomial 1 (x i), reesAlgebra.monomial_mem.mpr
      (by rw [pow_one]; exact Ideal.subset_span ⟨i, rfl⟩)⟩
  have ha : a ∈ reesGrading (vertexIdeal x) 1 :=
    (reesMonomial (vertexIdeal x) 1 ⟨x i, by rw [pow_one]; exact Ideal.subset_span ⟨i, rfl⟩⟩).2
  refine AlgebraicGeometry.Proj.isIntegral_of_isDomain ha one_pos
    fun h0 ↦ hi ?_
  have := congrArg (fun q : reesAlgebra (vertexIdeal x) ↦ (q : Polynomial S).coeff 1) h0
  simpa [a] using this

variable (x) in
/-- XI.3: the blow-up of the vertex is proper. -/
theorem isProper_coneBlowupToSpec [IsNoetherianRing S] : IsProper (coneBlowupToSpec x) :=
  inferInstanceAs (IsProper (toSpec (vertexIdeal x)))

include hgen in
/-- XI.3: if `S` is an integrally closed domain and `f : X ⟶ Spec S` is the blow-up of the vertex, then
`𝒪 = f_* 𝒪_X`. -/
theorem isIso_app_coneBlowupToSpec [Finite ι] [IsDomain S] [IsIntegrallyClosed S]
    (h : ∃ i, x i ≠ 0) (U : (Spec (.of S)).Opens) : IsIso ((coneBlowupToSpec x).app U) := by
  have : Algebra.FiniteType k S := ⟨⟨(Set.finite_range x).toFinset, by simpa using hgen⟩⟩
  have : IsNoetherianRing S := Algebra.FiniteType.isNoetherianRing k S
  have := isProper_coneBlowupToSpec x
  have := isIntegral_coneBlowup (x := x) h
  obtain ⟨i, hi⟩ := h
  let e := (Scheme.ΓSpecIso (.of S)).commRingCatIsoToRingEquiv
  have : IsDomain Γ(Spec (.of S), ⊤) := e.toMulEquiv.isDomain S
  have : IsIntegrallyClosed Γ(Spec (.of S), ⊤) := IsIntegrallyClosed.of_equiv e.symm
  let g := e.symm (x i)
  have hg : g ≠ 0 := (map_ne_zero_iff _ e.symm.injective).mpr hi
  have hle : (Spec (.of S)).basicOpen g ≤ vertexCompl x := by
    have hb : (Spec (.of S)).basicOpen g = PrimeSpectrum.basicOpen (x i) :=
      basicOpen_eq_of_affine (R := .of S) (x i)
    rw [hb]
    intro p hp hp'
    exact hp (hp' (Ideal.subset_span ⟨i, rfl⟩))
  have hiso : IsIso (coneBlowupToSpec x ∣_ (Spec (.of S)).basicOpen g) :=
    isIso_coneBlowupToSpec_restrict_of_le x hle
  exact isIso_app_of_isProper_of_isIso_restrict (coneBlowupToSpec x) g hg U

/-- XI.3: the étale covering of the blow-up given by a connected étale covering of `V` is connected, if
`S` is a domain. -/
theorem connectedSpace_pullback_coneRetraction [IsDomain S] (h : ∃ i, x i ≠ 0) {V' : Scheme.{u}}
    (q : V' ⟶ AlgebraicGeometry.Proj 𝒜) [IsFinite q] [Etale q] [ConnectedSpace V'] :
    ConnectedSpace ↥(pullback q (coneRetraction 𝒜 hx hgen)) := by
  have := isIntegral_coneBlowup (x := x) h
  let p := coneRetraction 𝒜 hx hgen
  let i := coneZero 𝒜 hx hgen
  let r := pullback.snd q p
  let j : V' ⟶ pullback q p := pullback.lift (𝟙 _) (q ≫ i)
    (by rw [Category.assoc, coneZero_coneRetraction, Category.comp_id, Category.id_comp])
  have hjr : j ≫ r = q ≫ i := pullback.lift_snd _ _ _
  -- the points over the zero section are in the image of `j`
  have hrange (z : ↥(pullback q p)) (v : AlgebraicGeometry.Proj 𝒜) (hz : r z = i v) :
      z ∈ Set.range j := by
    have H : IsPullback j q r i := by
      refine IsPullback.of_right (h₁₂ := pullback.fst q p) (v₁₃ := q) (h₂₂ := p) ?_ hjr
        (IsPullback.of_hasPullback q p)
      have h₁ : j ≫ pullback.fst q p = 𝟙 _ := pullback.lift_fst _ _ _
      rw [h₁, coneZero_coneRetraction]
      exact IsPullback.id_horiz q
    obtain ⟨y, hy, -⟩ := Scheme.Pullback.exists_preimage_pullback z v hz
    exact ⟨H.isoPullback.inv y, by rw [← Scheme.Hom.comp_apply, IsPullback.isoPullback_inv_fst, hy]⟩
  -- every non-empty open and closed set contains the image of `j`
  have key (Z : Set ↥(pullback q p)) (hZ : IsClopen Z) (hne : Z.Nonempty) : Set.range j ⊆ Z := by
    have himg : IsClopen (r '' Z) :=
      ⟨r.isClosedMap _ hZ.isClosed, r.isOpenMap _ hZ.isOpen⟩
    have huniv : r '' Z = Set.univ := himg.eq_univ (hne.image r)
    obtain ⟨y⟩ : Nonempty V' := inferInstance
    obtain ⟨z, hzZ, hz⟩ : i (q y) ∈ r '' Z := huniv ▸ Set.mem_univ _
    obtain ⟨y', hy'⟩ := hrange z _ hz
    have hpre : IsClopen (j ⁻¹' Z) := hZ.preimage j.continuous
    have : j ⁻¹' Z = Set.univ := hpre.eq_univ ⟨y', by change j y' ∈ Z; rwa [hy']⟩
    rintro _ ⟨w, rfl⟩
    exact this.ge (Set.mem_univ w)
  obtain ⟨y⟩ : Nonempty V' := inferInstance
  rw [connectedSpace_iff_clopen]
  refine ⟨⟨j y⟩, fun Z hZ ↦ ?_⟩
  by_contra hne
  rw [not_or] at hne
  have h₁ := key Z hZ (Set.nonempty_iff_ne_empty.mpr hne.1) ⟨y, rfl⟩
  have h₂ := key Zᶜ hZ.compl (Set.nonempty_compl.mpr hne.2) ⟨y, rfl⟩
  exact h₂ h₁

/-- XI.3: X.1.3, X.1.4 and X.2.4 fail for morphisms that are proper, with `𝒪 = f_* 𝒪_X` and separable
geometric fibres, but not flat.

Let `k` be algebraically closed and `S` a graded `k`-algebra that is an integrally closed domain, generated by
finitely many elements of degree `1`. Let `f : X ⟶ Spec S` be the blow-up of the vertex of the affine cone of
`V = Proj S`, and let `q : V' ⟶ V` be a connected étale covering that is not an isomorphism. It defines an
étale covering `X'` of `X`. Then:
* `f` is proper, and `𝒪 = f_* 𝒪_X`;
* the fibre of `f` over the vertex is `V`, and the geometric fibres outside the vertex are points;
* `X'` is connected and trivial on the geometric fibres outside the vertex;
* `X'` does not come from an étale covering of `Spec S`.

Difference from SGA: SGA takes the projecting cone in projective space; we take its affine part. -/
theorem coneBlowup_counterexample [IsAlgClosed k] [Finite ι] [IsDomain S] [IsIntegrallyClosed S]
    (h : ∃ i, x i ≠ 0) [ConnectedSpace (AlgebraicGeometry.Proj 𝒜)] {V' : Scheme.{u}}
    (q : V' ⟶ AlgebraicGeometry.Proj 𝒜) [IsFinite q] [Etale q] [ConnectedSpace V'] (hq : ¬ IsIso q) :
    IsProper (coneBlowupToSpec x) ∧ (∀ U, IsIso ((coneBlowupToSpec x).app U)) ∧
      IsPullback (coneZero 𝒜 hx hgen) (Proj.toSpecBase 𝒜) (coneBlowupToSpec x)
        (affineVertex 𝒜 hx hgen) ∧
      (∀ (K : Type u) [Field K] (t : Spec (.of K) ⟶ Spec (.of S)), Set.range t ⊆ vertexCompl x →
        IsIso (pullback.snd (coneBlowupToSpec x) t)) ∧
      ConnectedSpace ↥(pullback q (coneRetraction 𝒜 hx hgen)) ∧
      (∀ (K : Type u) [Field K] [IsAlgClosed K] (t : Spec (.of K) ⟶ Spec (.of S)),
        Set.range t ⊆ vertexCompl x → ∃ s : pullback (coneBlowupToSpec x) t ⟶
          pullback (pullback.snd q (coneRetraction 𝒜 hx hgen)) (pullback.fst (coneBlowupToSpec x) t),
        s ≫ pullback.snd _ _ = 𝟙 _) ∧
      ¬ ∃ (Y' : Scheme.{u}) (q' : Y' ⟶ Spec (.of S)) (_ : IsFinite q') (_ : Etale q')
        (φ : pullback q (coneRetraction 𝒜 hx hgen) ≅ pullback q' (coneBlowupToSpec x)),
          φ.hom ≫ pullback.snd q' (coneBlowupToSpec x) =
            pullback.snd q (coneRetraction 𝒜 hx hgen) := by
  have : Algebra.FiniteType k S := ⟨⟨(Set.finite_range x).toFinset, by simpa using hgen⟩⟩
  have : IsNoetherianRing S := Algebra.FiniteType.isNoetherianRing k S
  exact ⟨isProper_coneBlowupToSpec x, isIso_app_coneBlowupToSpec hgen h,
    isPullback_coneZero 𝒜 hx hgen, fun K _ t ht ↦ isIso_snd_geometricFibre x K t ht,
    connectedSpace_pullback_coneRetraction 𝒜 hx hgen h q,
    fun K _ _ t ht ↦ exists_section_geometricFibre 𝒜 hx hgen q K t ht,
    not_exists_iso_pullback 𝒜 hx hgen q hq⟩

end SGA.SGA1.ExposeXI.Cone
