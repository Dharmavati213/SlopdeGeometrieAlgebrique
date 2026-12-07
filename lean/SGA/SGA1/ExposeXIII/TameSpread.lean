/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.SectionsSpread
import SGA.SGA1.ExposeXIII.TameKummerStratum
import SGA.SGA1.ExposeXIII.TamePrimeToPProper

/-!
# SGA 1, Exposé XIII, 2.1.2.1: tameness near a point comes from a neighbourhood

Let `D` be a divisor of `X` with strictly normal crossings relative to `S`, `U` its complement, and `A` a locally constant sheaf of
finite sets on `U`.

* `exists_isTamelyRamifiedSheaf_nbhd`: if the inverse image of `A` on `Ū` is tame, at a point of the divisor, then `A` is tame on an
  étale neighbourhood of this point.

So the stalk of `R¹_tame i_* F` is `H¹_tame(Ū, F)`, and not only a subset of it. The proof: `A` becomes trivial over a Kummer covering
of `Ū` (XIII 5.6), hence over a Kummer covering of a neighbourhood.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite TopologicalSpace IsLocalRing
open AlgebraicGeometry.Scheme (etalePullback etaleYoneda)

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA1.ExposeXIII

open SGA.SGA1.ExposeV

section Affine

lemma isAffineHom_specMap {R R' : CommRingCat.{u}} (φ : R ⟶ R') : IsAffineHom (Spec.map φ) := inferInstance

lemma quasiCompact_comp_of_isAffineHom {T T' Z : Scheme.{u}} (a : T ⟶ T') (b : T' ⟶ Z) (ha : IsAffineHom a) (hb : QuasiCompact b) :
    QuasiCompact (a ≫ b) := inferInstance

lemma quasiSeparated_comp_of_isAffineHom {T T' Z : Scheme.{u}} (a : T ⟶ T') (b : T' ⟶ Z) (ha : IsAffineHom a)
    (hb : QuasiSeparated b) : QuasiSeparated (a ≫ b) := inferInstance

end Affine

section Kummer

variable {X U : Scheme.{u}} {ι : Type} [Finite ι] {f : ι → Γ(X, ⊤)} {i : U ⟶ X} [IsOpenImmersion i]
  (hi : Set.range i = (⨅ j, X.basicOpen (f j) : X.Opens)) (I : Set ι) (n : I → ℕ)

/-- The Kummer covering of `U`, for exponents `n`. -/
noncomputable abbrev kummerOver (i : U ⟶ X) (f : ι → Γ(X, ⊤)) (I : Set ι) (n : I → ℕ) : Scheme.{u} :=
  pullback (globalKummerMap f I n) i

omit [Finite ι] [IsOpenImmersion i] in
/-- A point of `U` with values in a field in which the `fᵢ` have `nᵢ`-th roots lifts to the Kummer covering. -/
lemma exists_comp_kummerOver (M : Type u) [Field M] (b : Spec (.of M) ⟶ U) (α : I → M)
    (hα : ∀ j, α j ^ n j = (Scheme.ΓSpecIso (.of M)).hom ((b ≫ i).appTop (f j))) :
    ∃ b' : Spec (.of M) ⟶ kummerOver i f I n, b' ≫ pullback.snd (globalKummerMap f I n) i = b := by
  let θ : Γ(X, ⊤) ⟶ CommRingCat.of M := (b ≫ i).appTop ≫ (Scheme.ΓSpecIso (.of M)).hom
  have hθ : Spec.map θ = (b ≫ i) ≫ X.toSpecΓ := by
    rw [Spec.map_comp, SpecMap_ΓSpecIso_hom, Scheme.toSpecΓ_naturality]
  let _ : Algebra Γ(X, ⊤) M := θ.hom.toAlgebra
  let φ : KummerAlgebra n (fun j : I ↦ f j) →ₐ[Γ(X, ⊤)] M := KummerAlgebra.lift α hα
  let μ : Spec (.of M) ⟶ Spec (.of (KummerAlgebra n fun j : I ↦ f j)) := Spec.map (CommRingCat.ofHom φ.toRingHom)
  have hμ : μ ≫ Spec.map (CommRingCat.ofHom (algebraMap Γ(X, ⊤) (KummerAlgebra n fun j : I ↦ f j))) = (b ≫ i) ≫ X.toSpecΓ := by
    rw [← hθ]
    refine (Spec.map_comp _ _).symm.trans (congrArg Spec.map (CommRingCat.hom_ext ?_))
    exact RingHom.ext fun x ↦ φ.commutes x
  let β : Spec (.of M) ⟶ globalKummer f I n := pullback.lift (b ≫ i) μ hμ.symm
  have hβ : β ≫ globalKummerMap f I n = b ≫ i := pullback.lift_fst _ _ _
  exact ⟨pullback.lift β b hβ, pullback.lift_snd _ _ _⟩

end Kummer

section Unit

/-- A natural number which is invertible at all points of the image of `Spec A` is invertible in `A`. -/
lemma isUnit_natCast_of_range_subset {X : Scheme.{u}} {A : CommRingCat.{u}} (e : Spec A ⟶ X) (n : ℕ)
    (h : ∀ z, e z ∈ X.basicOpen (n : Γ(X, ⊤))) : IsUnit (n : A) := by
  by_contra hn
  obtain ⟨m, hm, hnm⟩ := exists_max_ideal_of_mem_nonunits hn
  have hz := h (⟨m, hm.isPrime⟩ : PrimeSpectrum A)
  have h₁ : (⟨m, hm.isPrime⟩ : PrimeSpectrum A) ∈ e ⁻¹ᵁ X.basicOpen (n : Γ(X, ⊤)) := hz
  rw [Scheme.preimage_basicOpen_top, map_natCast, basicOpen_eq_of_affine'] at h₁
  refine h₁ ?_
  change (Scheme.ΓSpecIso A).hom (n : Γ(Spec A, ⊤)) ∈ m
  rw [map_natCast]
  exact hnm

end Unit

section Spread

variable {X S U : Scheme.{u}} {p : X ⟶ S} {ι : Type} [Finite ι] {f : ι → Γ(X, ⊤)} (hf : IsStrictNormalCrossings p f)
  {i : U ⟶ X} [IsOpenImmersion i] (hi : Set.range i = (⨅ j, X.basicOpen (f j) : X.Opens)) {Ω : Type u} [Field Ω] [IsSepClosed Ω]
  (ξ : Spec (.of Ω) ⟶ X) (hξ : ξ.imagePoint ∈ ⋃ j, X.zeroLocus {f j})

omit [Finite ι] [IsOpenImmersion i] in
/-- A neighbourhood on which an étale covering `E` of `U` becomes trivial over a Kummer covering is one on which `E` is tame. -/
theorem isTamelyRamifiedCovering_of_hasSections_kummerOver [Finite ι] (hf : IsStrictNormalCrossings p f) (E : FEt U) {I : Set ι} (n : I → ℕ)
    {A : CommRingCat.{u}} (e : Spec A ⟶ X) [Etale e] {U₁ : (Spec A).Opens} (c : (U₁ : Scheme.{u}) ⟶ U) (hc : c ≫ i = U₁.ι ≫ e)
    (hU₁ : ∀ z ∈ U₁, ∀ j, e z ∈ X.basicOpen (f j)) (hn : ∀ j, IsUnit (n j : A))
    (hsec : ∀ (M : Type u) [Field M] (b : Spec (.of M) ⟶ (U₁ : Scheme.{u}))
      (b' : Spec (.of M) ⟶ kummerOver i f I n), b' ≫ pullback.snd (globalKummerMap f I n) i = b ≫ c →
        HasSections (pullback.snd E.hom (b ≫ c))) :
    haveI : Etale ((FEt.pullback c).obj E).hom := ((FEt.pullback c).obj E).prop.2
    IsTamelyRamifiedCovering (e ≫ p) (e ⁻¹' ⋃ j, X.zeroLocus {f j}) U₁ (Scheme.Etale.mk ((FEt.pullback c).obj E).hom) := by
  classical
  let V₁ := (FEt.pullback c).obj E
  have hVet : Etale V₁.hom := V₁.prop.2
  have hY := (isNormalCrossingsSupport_iUnion_zeroLocus hf).comp_etale e
  intro Ω' _ _ s y hy K _ _ _ κ hκ
  let _ : Fintype I := Fintype.ofFinite _
  let ψ : Γ(X, ⊤) ⟶ A := e.appTop ≫ (Scheme.ΓSpecIso A).hom
  have hU (j : I) (z : Spec A) (hz : z ∈ U₁) : ψ.hom (f j) ∉ z.asIdeal := by
    have h₁ : z ∈ e ⁻¹ᵁ X.basicOpen (f j) := hU₁ z hz j
    rw [Scheme.preimage_basicOpen_top, basicOpen_eq_of_affine'] at h₁
    exact h₁
  have key (z : ↥(pullback (e ≫ p) s)) (η : Spec (.of (AlgebraicClosure ((pullback (e ≫ p) s).residueField z))) ⟶ pullback (e ≫ p) s)
      (w) (hw : η.imagePoint = w)
      (hdvr : ∃ _ : IsDomain ((pullback (e ≫ p) s).presheaf.stalk w), IsDiscreteValuationRing ((pullback (e ≫ p) s).presheaf.stalk w))
      (K : Type u) [Field K] [Algebra ((pullback (e ≫ p) s).presheaf.stalk w) K]
      [IsFractionRing ((pullback (e ≫ p) s).presheaf.stalk w) K] (κ : Spec (.of K) ⟶ (U₁ : Scheme.{u}))
      (hκ : κ ≫ U₁.ι = Spec.map (CommRingCat.ofHom (algebraMap ((pullback (e ≫ p) s).presheaf.stalk w) K)) ≫
        (pullback (e ≫ p) s).fromSpecStalk w ≫ pullback.fst (e ≫ p) s) :
      ∃ (L : Type u) (_ : CommRing L) (_ : Algebra K L) (_ : Algebra.Etale K L)
        (_ : Algebra ((pullback (e ≫ p) s).presheaf.stalk w) L) (_ : IsScalarTower ((pullback (e ≫ p) s).presheaf.stalk w) K L),
        IsTameAlgebra ((pullback (e ≫ p) s).presheaf.stalk w) (K := K) L ∧
        ∃ g : Spec (.of L) ⟶ V₁.left, IsPullback g (Spec.map (CommRingCat.ofHom (algebraMap K L))) V₁.hom κ := by
    subst hw
    refine exists_isTameAlgebra_of_hasSections_kummer (A := A) (q := e ≫ p) V₁ (fun j : I ↦ ψ.hom (f j)) hU n hn
      (fun M _ θ α hα b hb ↦ ?_) s η hdvr K κ hκ
    have h₁ : HasSections (pullback.snd E.hom (b ≫ c)) := by
      obtain ⟨b', hb'⟩ := exists_comp_kummerOver (i := i) (f := f) I n M (b ≫ c) α fun j ↦ by
        rw [hα j]
        have h₂ : (b ≫ c) ≫ i = Spec.map (CommRingCat.ofHom θ) ≫ e := by rw [Category.assoc, hc, reassoc_of% hb]
        rw [h₂]
        change θ ((Scheme.ΓSpecIso A).hom (e.appTop (f j))) = _
        rw [Scheme.Hom.comp_appTop]
        have h₃ := congr($(Scheme.ΓSpecIso_naturality (CommRingCat.ofHom θ)) (e.appTop (f j)))
        exact h₃.symm
      exact hsec M b b' hb'
    exact (hasSections_pullback_snd_iff E.hom c b).mpr h₁
  have hdvr := normalCrossingsLocalRingStatement (e ≫ p) _ hY Ω' s y hy.1 hy.2
  obtain ⟨L, i₁, i₂, i₃, i₄, i₅, hL, hg⟩ := key y (geometricPointAt _ y) y (imagePoint_geometricPointAt y) hdvr K κ hκ
  exact ⟨L, i₁, i₂, i₃, i₄, i₅, hL, (nonempty_iso_yoneda_etaleSpec_iff (Scheme.Etale.mk V₁.hom) K L κ).mpr hg⟩

omit [Finite ι] in
/-- Tameness for equal data. -/
lemma IsTamelyRamifiedSheaf.congr {X S : Scheme.{u}} {p p' : X ⟶ S} {Y Y' : Set X} {U : X.Opens} (hp : p = p') (hY : Y = Y')
    {A : Sheaf (U : Scheme.{u}).smallEtaleTopology (Type u)} (h : IsTamelyRamifiedSheaf p Y U A) : IsTamelyRamifiedSheaf p' Y' U A := by
  subst hp hY
  exact h

omit [IsSepClosed Ω] in
/-- A number prime to the characteristic of a geometric point is invertible near the point. -/
lemma imagePoint_mem_basicOpen_natCast (n : ℕ) (hn : ¬ ringChar Ω ∣ n) : ξ.imagePoint ∈ X.basicOpen (n : Γ(X, ⊤)) := by
  have h₁ : (closedPoint Ω) ∈ ξ ⁻¹ᵁ X.basicOpen (n : Γ(X, ⊤)) := by
    rw [Scheme.preimage_basicOpen_top, map_natCast, basicOpen_eq_of_affine']
    change (Scheme.ΓSpecIso (.of Ω)).hom (n : Γ(Spec (.of Ω), ⊤)) ∉ (closedPoint Ω).asIdeal
    rw [map_natCast]
    change (n : Ω) ∉ maximalIdeal Ω
    rw [maximalIdeal_eq_bot, Ideal.mem_bot]
    exact fun h ↦ hn ((ringChar.spec Ω n).mp h)
  have h₂ : ξ (closedPoint Ω) = ξ.imagePoint := ξ.apply_eq_imagePoint _
  rw [← h₂]
  exact h₁

include hf hi hξ in
/-- **XIII 2.1.2.1, tameness**: let `A` be a locally constant sheaf of finite sets on `U`, and `ξ` a geometric point of the divisor. If
the inverse image of `A` on `Ū` is tame, then `A` is tame on an étale neighbourhood `V` of `ξ`. -/
theorem exists_isTamelyRamifiedSheaf_nbhd {A : Sheaf U.smallEtaleTopology (Type u)} (hA : IsLocallyConstantConstructible A)
    (hAt : IsTameNear ξ p hi A) :
    ∃ l : ξ.AffineEtaleNbhd, ∀ c : ((l.nbhd.hom ⁻¹ᵁ ⨅ j, X.basicOpen (f j) : l.nbhd.left.Opens) : Scheme.{u}) ⟶ U,
      c ≫ i = (l.nbhd.hom ⁻¹ᵁ ⨅ j, X.basicOpen (f j)).ι ≫ l.nbhd.hom →
        IsTamelyRamifiedSheaf (l.nbhd.hom ≫ p) (l.nbhd.hom ⁻¹' ⋃ j, X.zeroLocus {f j}) (l.nbhd.hom ⁻¹ᵁ ⨅ j, X.basicOpen (f j))
          ((etalePullback c).obj A) := by
  classical
  obtain ⟨E, ⟨eE⟩⟩ := exists_fEt_iso_of_isLocallyConstantFiniteSheaf hA
  have hEfin : IsFinite E.hom := E.prop.1
  have hEet : Etale E.hom := E.prop.2
  let q := complementToOpen ξ hi
  let V₁ := (FEt.pullback q).obj E
  let eV₁ : (etaleYoneda _).obj (fEtToEtale V₁) ≅ (etalePullback q).obj A :=
    (Scheme.etalePullbackYonedaIso q (fEtToEtale E)).symm ≪≫ (etalePullback q).mapIso eE
  have hV₁ := (isTamelyRamifiedSheaf_iff_isTamelyRamifiedCovering eV₁).mp hAt
  -- a Kummer covering
  let I : Set ι := {j | ξ.imagePoint ∈ X.zeroLocus {f j}}
  have hI : I.Nonempty := by
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hξ
    exact ⟨j, hj⟩
  obtain ⟨n, hn, hsec⟩ := (isTamelyRamifiedCovering_iff_globalKummer hf ξ hI (fun _ ↦ Iff.rfl) V₁).mp hV₁
  let gk := globalKummerMap f I n
  let κ : kummerOver i f I n ⟶ U := pullback.snd gk i
  have hi_qc := quasiCompact_of_range_eq hi
  let j := κ ≫ i
  let v : pullback E.hom κ ⟶ kummerOver i f I n := pullback.snd E.hom κ
  have hgk : IsAffineHom gk := MorphismProperty.pullback_fst (P := @IsAffineHom) X.toSpecΓ _ (isAffineHom_specMap _)
  have hκa : IsAffineHom κ := MorphismProperty.pullback_snd (P := @IsAffineHom) gk i hgk
  have hjqc : QuasiCompact j := quasiCompact_comp_of_isAffineHom κ i hκa hi_qc
  have hjqs : QuasiSeparated j := quasiSeparated_comp_of_isAffineHom κ i hκa inferInstance
  have hvfin : IsFinite v := MorphismProperty.pullback_snd (P := @IsFinite) E.hom κ hEfin
  have hvet : Etale v := MorphismProperty.pullback_snd (P := @Etale) E.hom κ hEet
  -- sections over the limit
  have hlim : HasSections (pullback.snd v (pullback.snd ξ.fromSpecStrictLocalization j)) := by
    rw [hasSections_pullback_snd_iff]
    let b := pullback.snd gk ((complementOpens ξ f).ι ≫ ξ.fromSpecStrictLocalization)
    have h₁ : HasSections (pullback.snd E.hom (b ≫ q)) := (hasSections_pullback_snd_iff E.hom q b).mp hsec
    let d₀ : pullback ξ.fromSpecStrictLocalization j ⟶ pullback ξ.fromSpecStrictLocalization i :=
      pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ κ) (by rw [pullback.condition, Category.assoc])
    have hd₀₁ : d₀ ≫ pullback.fst _ _ = pullback.fst _ _ := pullback.lift_fst _ _ _
    have hd₀₂ : d₀ ≫ pullback.snd _ _ = pullback.snd _ _ ≫ κ := pullback.lift_snd _ _ _
    let d := d₀ ≫ (complementIso ξ hi).inv
    have hd₁ : d ≫ (complementOpens ξ f).ι = pullback.fst _ _ := by
      rw [← complementIso_hom_fst ξ hi, Category.assoc, Iso.inv_hom_id_assoc, hd₀₁]
    have hd₂ : d ≫ q = pullback.snd _ _ ≫ κ := by
      change (d₀ ≫ _) ≫ (complementIso ξ hi).hom ≫ pullback.snd _ _ = _
      rw [Category.assoc, Iso.inv_hom_id_assoc, hd₀₂]
    let e₁ : pullback ξ.fromSpecStrictLocalization j ⟶ pullback gk ((complementOpens ξ f).ι ≫ ξ.fromSpecStrictLocalization) :=
      pullback.lift (pullback.snd _ _ ≫ pullback.fst gk i) d (by
        rw [reassoc_of% hd₁, pullback.condition, Category.assoc, pullback.condition])
    refine h₁.pullback_snd_of_comp e₁ ?_
    rw [← Category.assoc]
    exact (congrArg (· ≫ q) (pullback.lift_snd _ _ _)).trans hd₂
  obtain ⟨l₁, hl₁⟩ := exists_hasSections_of_strictLocalization j v ξ hlim
  -- the exponents are invertible near the point
  have hfinI : Finite I := inferInstance
  let O : X.Opens := ⨅ a : I, X.basicOpen (n a : Γ(X, ⊤))
  have hO : ξ.imagePoint ∈ O := by
    rw [← SetLike.mem_coe, Opens.coe_iInf, Set.mem_iInter]
    exact fun a ↦ imagePoint_mem_basicOpen_natCast ξ (n a) (hn a)
  have hOr : Set.range ξ ⊆ Set.range O.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨z, rfl⟩
    have h₂ : ξ z = ξ.imagePoint := ξ.apply_eq_imagePoint _
    rw [h₂]
    exact hO
  let ξO : (Scheme.pointSmallEtale ξ).fiber.obj (Scheme.Etale.mk O.ι) :=
    Over.homMk (IsOpenImmersion.lift O.ι ξ hOr) (IsOpenImmersion.lift_fac _ _ _)
  obtain ⟨l₂, ⟨φ₂⟩⟩ := ξ.exists_affineEtaleNbhdFunctor_hom ⟨Scheme.Etale.mk O.ι, ξO⟩
  let l := IsCofiltered.min l₁ l₂
  have hl : HasSections (pullback.snd v (nbhdSnd j l)) :=
    hl₁.pullback_snd_of_comp ((ξ.affineEtaleNbhdPullbackDiagram j).map (IsCofiltered.minToLeft l₁ l₂))
      (((Scheme.Hom.affineEtaleNbhdPullbackDiagramSnd j ξ).naturality _).trans (Category.comp_id _))
  have hlO (z : l.nbhd.left) : l.nbhd.hom z ∈ O := by
    let ψ : l.nbhd ⟶ Scheme.Etale.mk O.ι := (ξ.affineEtaleNbhdFunctor.map (IsCofiltered.minToRight l₁ l₂)).1 ≫ φ₂.1
    have h₁ : ψ.left ≫ O.ι = l.nbhd.hom := MorphismProperty.Over.w ψ
    rw [← h₁]
    exact (ψ.left z).2
  refine ⟨l, fun c hc ↦ ?_⟩
  let V : Scheme.{u} := l.nbhd.left
  let hV : V ⟶ X := l.nbhd.hom
  have hVet : Etale hV := l.nbhd.prop
  have hVa : IsAffine V := inferInstanceAs (IsAffine l.nbhd.left)
  let e : Spec Γ(V, ⊤) ⟶ X := V.isoSpec.inv ≫ hV
  let Uₑ : (Spec Γ(V, ⊤)).Opens := e ⁻¹ᵁ ⨅ a, X.basicOpen (f a)
  have hUr : Set.range (Uₑ.ι ≫ e) ⊆ Set.range i := by
    rintro _ ⟨z, rfl⟩
    rw [hi]
    exact z.2
  let cₑ : (Uₑ : Scheme.{u}) ⟶ U := IsOpenImmersion.lift i (Uₑ.ι ≫ e) hUr
  have hcₑ : cₑ ≫ i = Uₑ.ι ≫ e := IsOpenImmersion.lift_fac _ _ _
  have ht := isTamelyRamifiedCovering_of_hasSections_kummerOver (p := p) hf E (I := I) n e cₑ hcₑ
    (fun z hz a ↦ by
      have h₁ : e z ∈ (⨅ a, X.basicOpen (f a) : X.Opens) := hz
      rw [← SetLike.mem_coe, Opens.coe_iInf, Set.mem_iInter] at h₁
      exact h₁ a)
    (fun a ↦ isUnit_natCast_of_range_subset e (n a) fun z ↦ by
      have h₁ : e z ∈ O := by
        have h₂ : e z = hV (V.isoSpec.inv z) := Scheme.Hom.comp_apply _ _ _
        rw [h₂]
        exact hlO _
      rw [← SetLike.mem_coe, Opens.coe_iInf, Set.mem_iInter] at h₁
      exact h₁ a)
    (fun M _ b b' hb' ↦ by
      have h₁ : HasSections (pullback.snd E.hom (nbhdSnd j l ≫ κ)) := (hasSections_pullback_snd_iff E.hom κ (nbhdSnd j l)).mp hl
      have h₂ : (b ≫ Uₑ.ι ≫ V.isoSpec.inv) ≫ hV = b' ≫ j := by
        have h₃ : b' ≫ κ ≫ i = b ≫ cₑ ≫ i := by rw [← Category.assoc, hb', Category.assoc]
        rw [h₃, hcₑ]
        simp only [Category.assoc, e]
      refine h₁.pullback_snd_of_comp (pullback.lift (b ≫ Uₑ.ι ≫ V.isoSpec.inv) b' h₂) ?_
      rw [← hb', ← Category.assoc]
      exact congrArg (· ≫ κ) (pullback.lift_snd _ _ _))
  -- back to the neighbourhood itself
  have hY := (isNormalCrossingsSupport_iUnion_zeroLocus hf).comp_etale e
  let W := (FEt.pullback cₑ).obj E
  let eW : (etaleYoneda _).obj (fEtToEtale W) ≅ (etalePullback cₑ).obj A :=
    (Scheme.etalePullbackYonedaIso cₑ (fEtToEtale E)).symm ≪≫ (etalePullback cₑ).mapIso eE
  have ht' : IsTamelyRamifiedSheaf (e ≫ p) (e ⁻¹' ⋃ a, X.zeroLocus {f a}) Uₑ ((etalePullback cₑ).obj A) :=
    (isTamelyRamifiedSheaf_iff_isTamelyRamifiedCovering eW).mpr ht
  let Uₗ : V.Opens := hV ⁻¹ᵁ ⨅ a, X.basicOpen (f a)
  have hVe : V.isoSpec.hom ≫ e = hV := Iso.hom_inv_id_assoc _ _
  have hr : Set.range (Uₗ.ι ≫ V.isoSpec.hom) ⊆ Set.range Uₑ.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨z, rfl⟩
    change e ((Uₗ.ι ≫ V.isoSpec.hom) z) ∈ (⨅ a, X.basicOpen (f a) : X.Opens)
    rw [← Scheme.Hom.comp_apply, Category.assoc, hVe]
    exact z.2
  let c' : (Uₗ : Scheme.{u}) ⟶ (Uₑ : Scheme.{u}) := IsOpenImmersion.lift Uₑ.ι (Uₗ.ι ≫ V.isoSpec.hom) hr
  have hc' : c' ≫ Uₑ.ι = Uₗ.ι ≫ V.isoSpec.hom := IsOpenImmersion.lift_fac _ _ _
  have hcc : c' ≫ cₑ = c := by
    rw [← cancel_mono i, Category.assoc, hcₑ, reassoc_of% hc', hVe]
    exact hc.symm
  have hfin' : IsLocallyConstantConstructible ((etalePullback cₑ).obj A) := hA.etalePullback cₑ
  have h₁ := ht'.of_weaklyEtale hY hfin' V.isoSpec.hom c' hc'
  have h₂ : (etalePullback c').obj ((etalePullback cₑ).obj A) ≅ (etalePullback c).obj A :=
    (Scheme.etalePullbackComp c' cₑ).app A ≪≫ eqToIso (by rw [hcc])
  refine (h₁.congr ?_ ?_).of_iso h₂
  · rw [← Category.assoc, hVe]
  · rw [← Set.preimage_comp]
    change (fun z ↦ e (V.isoSpec.hom z)) ⁻¹' _ = _
    have h₃ : (fun z ↦ e (V.isoSpec.hom z)) = hV := funext fun z ↦ by rw [← Scheme.Hom.comp_apply, hVe]
    rw [h₃]
    rfl

end Spread

end SGA.SGA1.ExposeXIII
