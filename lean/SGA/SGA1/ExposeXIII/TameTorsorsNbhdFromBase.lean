/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.TameNearSheaf
import SGA.SGA1.ExposeXIII.TameTorsorsFromBase
import SGA.SGA1.ExposeXIII.TameBaseChangeFromBase

/-!
# SGA 1, Exposé XIII, 2.1.2.1, case a): a torsor which is tame at a point is tame near the point

Let `D` be a divisor of `X` with strictly normal crossings relative to `S`, `U` its complement, `S₁` an étale scheme over `S` such that
`X ⟶ S` factors through `S₁`, `G` a constructible sheaf of groups on `S₁`, and `F` its inverse image on `U`.

* `isConstructibleSheaf_etalePullback`: the inverse image of a constructible sheaf of sets is constructible.
* `exists_isTameOn_nbhd_fromBase`: if a torsor under `F` is tame on `Ū`, at a point of the divisor, then it is tame on an étale
  neighbourhood of this point.

The proof. By XIII 5.7 the torsor has a section over a Kummer covering of `Ū`. This covering comes from a covering of a neighbourhood,
and the section too. The covering is tame on a neighbourhood, so the torsor is tame there.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite TopologicalSpace
open AlgebraicGeometry.Scheme (SectionMap etalePullback etaleYoneda etaleUnitApp etalePullbackTorsor etaleRestrictTorsor
  IsConstructibleSheaf)

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA1.ExposeXIII

open SGA.SGA1.ExposeV

section Kummer

variable {X U : Scheme.{u}} {ι : Type} [Finite ι] {f : ι → Γ(X, ⊤)} {I : Set ι} {n : I → ℕ}

omit [Finite ι] in
/-- The Kummer covering of `U` comes from the algebra over `Γ(U, 𝒪)`. -/
lemma exists_isPullback_kummerOver (i : U ⟶ X) : ∃ l : kummerOver i f I n ⟶ Spec (.of (KummerAlgebra n fun j : I ↦ i.appTop.hom (f j))),
    IsPullback l (pullback.snd (globalKummerMap f I n) i)
      (Spec.map (CommRingCat.ofHom (algebraMap Γ(U, ⊤) (KummerAlgebra n fun j : I ↦ i.appTop.hom (f j))))) U.toSpecΓ := by
  obtain ⟨l, hl⟩ := isPullback_specMap_kummerAlgebra i.appTop n fun j : I ↦ f j
  let aX := Spec.map (CommRingCat.ofHom (algebraMap Γ(X, ⊤) (KummerAlgebra n fun j : I ↦ f j)))
  have h₁ : IsPullback (pullback.fst (globalKummerMap f I n) i ≫ pullback.snd X.toSpecΓ aX) (pullback.snd (globalKummerMap f I n) i) aX
      (i ≫ X.toSpecΓ) :=
    (IsPullback.of_hasPullback (globalKummerMap f I n) i).paste_horiz (IsPullback.of_hasPullback X.toSpecΓ aX).flip
  have h₂ : i ≫ X.toSpecΓ = U.toSpecΓ ≫ Spec.map i.appTop := Scheme.toSpecΓ_naturality i
  rw [h₂] at h₁
  let m := hl.lift (pullback.fst (globalKummerMap f I n) i ≫ pullback.snd X.toSpecΓ aX) (pullback.snd (globalKummerMap f I n) i ≫ U.toSpecΓ)
    (by rw [h₁.w, Category.assoc])
  have hm₁ : m ≫ l = _ := hl.lift_fst _ _ _
  have hm₂ : m ≫ _ = pullback.snd (globalKummerMap f I n) i ≫ U.toSpecΓ := hl.lift_snd _ _ _
  refine ⟨m, IsPullback.of_right (h₁₂ := l) (h₂₂ := Spec.map i.appTop) (v₁₃ := aX) ?_ hm₂ hl⟩
  rw [hm₁]
  exact h₁

variable {i : U ⟶ X}

lemma etale_kummerOver (hn : ∀ j, IsUnit (n j : Γ(U, ⊤))) (hf : ∀ j : I, IsUnit (i.appTop.hom (f j))) :
    Etale (pullback.snd (globalKummerMap f I n) i) := by
  obtain ⟨l, hl⟩ := exists_isPullback_kummerOver (f := f) (I := I) (n := n) i
  have h₁ : Algebra.Etale Γ(U, ⊤) (KummerAlgebra n fun j : I ↦ i.appTop.hom (f j)) := KummerAlgebra.etale hn hf
  have h₂ : Etale (Spec.map (CommRingCat.ofHom (algebraMap Γ(U, ⊤) (KummerAlgebra n fun j : I ↦ i.appTop.hom (f j))))) :=
    HasRingHomProperty.Spec_iff.mpr (RingHom.etale_algebraMap.mpr h₁)
  exact MorphismProperty.of_isPullback hl h₂

omit [Finite ι] in
lemma isFinite_kummerOver [Finite I] (hn : ∀ j, 0 < n j) : IsFinite (pullback.snd (globalKummerMap f I n) i) := by
  obtain ⟨l, hl⟩ := exists_isPullback_kummerOver (f := f) (I := I) (n := n) i
  have h₁ : Algebra.IsIntegral Γ(U, ⊤) (KummerAlgebra n fun j : I ↦ i.appTop.hom (f j)) := KummerAlgebra.isIntegral _ hn
  have h₂ : Module.Finite Γ(U, ⊤) (KummerAlgebra n fun j : I ↦ i.appTop.hom (f j)) := Algebra.IsIntegral.finite
  have h₃ : IsFinite (Spec.map (CommRingCat.ofHom (algebraMap Γ(U, ⊤) (KummerAlgebra n fun j : I ↦ i.appTop.hom (f j))))) :=
    (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr h₂)
  exact MorphismProperty.of_isPullback hl h₃

omit [Finite ι] in
lemma surjective_kummerOver (hn : ∀ j, 0 < n j) : Surjective (pullback.snd (globalKummerMap f I n) i) := by
  obtain ⟨l, hl⟩ := exists_isPullback_kummerOver (f := f) (I := I) (n := n) i
  have h₃ : Surjective (Spec.map (CommRingCat.ofHom (algebraMap Γ(U, ⊤) (KummerAlgebra n fun j : I ↦ i.appTop.hom (f j))))) :=
    surjective_specMap_kummerAlgebra hn
  exact MorphismProperty.of_isPullback hl h₃

omit [Finite ι] in
/-- The functions `fᵢ` are invertible on the complement of the divisor. -/
lemma isUnit_appTop_of_range_subset {f : Γ(X, ⊤)} (h : Set.range i ⊆ X.basicOpen f) : IsUnit (i.appTop.hom f) := by
  refine U.toRingedSpace.isUnit_of_isUnit_germ ⊤ _ fun x hx ↦ ?_
  have h₂ : x ∈ i ⁻¹ᵁ X.basicOpen f := h ⟨x, rfl⟩
  rw [Scheme.preimage_basicOpen_top] at h₂
  exact (U.mem_basicOpen _ x hx).1 h₂

variable {Ω : Type u} [Field Ω] (ξ : Spec (.of Ω) ⟶ X)

omit [Finite ι] in
/-- The Kummer covering of `Ū` is the inverse image of the Kummer covering of `X`. -/
lemma exists_isPullback_kummerRestrict (n : {j | ξ.imagePoint ∈ X.zeroLocus {f j}} → ℕ) :
    ∃ l : kummerOpen ξ n ⟶ globalKummer f _ n, IsPullback l (kummerRestrict ξ n) (globalKummerMap f _ n)
      ((complementOpens ξ f).ι ≫ ξ.fromSpecStrictLocalization) := by
  obtain ⟨l, hl⟩ := isPullback_globalKummer f _ n ξ
  exact ⟨_, (isPullback_morphismRestrict (kummerMap ξ n) (complementOpens ξ f)).flip.paste_horiz hl⟩

end Kummer

section Sections

/-- A section of an inverse image over an étale scheme `N` gives a section over every scheme that maps to `N`. -/
lemma nonempty_section_top {T T' Z : Scheme.{u}} {q : T ⟶ Z} {A : Sheaf Z.smallEtaleTopology (Type u)} {N : T.Etale} (b : T' ⟶ N.left)
    (x : ((etalePullback q).obj A).obj.obj (op N)) {m : T' ⟶ Z} (hm : (b ≫ N.hom) ≫ q = m) :
    Nonempty (((etalePullback m).obj A).obj.obj (op (Scheme.Etale.top T'))) := by
  subst hm
  let a := b ≫ N.hom
  let s : Scheme.Etale.top T' ⟶ (Scheme.Etale.pullback a).obj N :=
    MorphismProperty.Over.homMk (pullback.lift b (𝟙 _) (Category.id_comp _).symm) (pullback.lift_snd _ _ _)
  let x₁ := ((etalePullback a).obj ((etalePullback q).obj A)).obj.map s.op (etaleUnitApp a ((etalePullback q).obj A) N x)
  exact ⟨((Scheme.etalePullbackComp a q).hom.app A).hom.app _ x₁⟩

/-- Let `N` be étale over `U`, with a map `j` to `W`. A section of a sheaf on `U` over `N ×_W Spec 𝒪^{sh}` comes from a section over
`N ×_W V`, for an étale neighbourhood `V` of the point. -/
lemma nonempty_section_nbhd {W N U : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω] (ξ₀ : Spec (.of Ω) ⟶ W) (j : N ⟶ W) [QuasiCompact j]
    [QuasiSeparated j] (e : N ⟶ U) [hκc : Etale e] {A : Sheaf U.smallEtaleTopology (Type u)}
    (σ : ((etalePullback (pullback.snd ξ₀.fromSpecStrictLocalization j ≫ e)).obj A).obj.obj (op (Scheme.Etale.top _))) :
    ∃ k : ξ₀.AffineEtaleNbhd, Nonempty (A.obj.obj (op (Scheme.Etale.mk (nbhdSnd j k ≫ e)))) := by
  let E := ξ₀.affineEtaleNbhdPullbackDiagram j
  let c := ξ₀.affineEtaleNbhdPullbackCone j
  let t : E ⟶ (Functor.const _).obj U := Scheme.Hom.affineEtaleNbhdPullbackDiagramSnd j ξ₀ ≫ (Functor.const _).map e
  have ht (k) : Etale (t.app k) := inferInstanceAs (Etale ((Scheme.Hom.affineEtaleNbhdPullbackDiagramSnd j ξ₀).app k ≫ e))
  have hp (k) : c.π.app k ≫ t.app k = pullback.snd ξ₀.fromSpecStrictLocalization j ≫ e := by
    have h₁ := Scheme.Hom.affineEtaleNbhdPullbackCone_π_app_snd j ξ₀ k
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ e) h₁)
  have hc : IsLimit c := ξ₀.isLimitAffineEtaleNbhdPullbackCone j
  obtain ⟨k, s, -⟩ := Scheme.exists_toLimitSections_eq A (t := t) (c := c) hp hc σ
  exact ⟨k, ⟨s⟩⟩

end Sections

section Base

/-- The inverse image of a constructible sheaf of sets is constructible. -/
lemma isConstructibleSheaf_etalePullback {T T' : Scheme.{u}} (g : T' ⟶ T) {A : Sheaf T.smallEtaleTopology (Type u)}
    (hA : IsConstructibleSheaf A) : IsConstructibleSheaf ((etalePullback g).obj A) := by
  obtain ⟨n, Z, i, hi, hc, hd, hcov, hlc⟩ := hA
  have hr (j) : Set.range (pullback.snd (i j) g) = g ⁻¹' Set.range (i j) := Scheme.Pullback.range_snd (f := i j) (g := g)
  refine ⟨n, fun j ↦ pullback (i j) g, fun j ↦ pullback.snd (i j) g, fun j ↦ ?_, fun j ↦ ?_, fun j k hjk ↦ ?_, ?_, fun j ↦ ?_⟩
  · have := hi j
    infer_instance
  · rw [hr]
    exact g.isConstructible_preimage (hc j)
  · have h₁ := (hd hjk).preimage g
    rw [← hr, ← hr] at h₁
    exact h₁
  · simp only [hr]
    rw [← Set.preimage_iUnion, hcov, Set.preimage_univ]
  · exact ((hlc j).etalePullback (pullback.fst (i j) g)).of_iso (etalePullbackSquareIso pullback.condition A)

end Base

section Main

variable {X S : Scheme.{u}} {p : X ⟶ S} {ι : Type} [Finite ι] {f : ι → Γ(X, ⊤)} (hf : IsStrictNormalCrossings p f)
  {U : Scheme.{u}} {i : U ⟶ X} [IsOpenImmersion i] (hi : Set.range i = (⨅ j, X.basicOpen (f j) : X.Opens))
  {Ω : Type u} [Field Ω] (ξ : Spec (.of Ω) ⟶ X) (hξ : ξ.imagePoint ∈ ⋃ j, X.zeroLocus {f j})

include hf hξ in
/-- Let `W` be étale over `X`, on which `n` is invertible. The Kummer covering of `U ×_X W` is tame near the point. -/
lemma isTameNear_kummerOver [IsSepClosed Ω] {W : Scheme.{u}} (w : W ⟶ X) [Etale w] (ξ₀ : Spec (.of Ω) ⟶ W) (hw : ξ₀ ≫ w = ξ) {U₁ : Scheme.{u}}
    {i₁ : U₁ ⟶ W} [IsOpenImmersion i₁] (hi₁ : Set.range i₁ = (⨅ j, W.basicOpen (pullbackFunctions w f j) : W.Opens))
    {n : {j | ξ.imagePoint ∈ X.zeroLocus {f j}} → ℕ} (hn : ∀ j, IsUnit (n j : ξ.strictLocalization))
    (het : Etale (pullback.snd (globalKummerMap f _ n) (i₁ ≫ w))) :
    IsTameNear ξ₀ (w ≫ p) hi₁ ((etaleYoneda _).obj (Scheme.Etale.mk (pullback.snd (globalKummerMap f _ n) (i₁ ≫ w)))) := by
  subst hw
  have hiso : IsIso (w.strictLocalizationMap ξ₀) := Scheme.Hom.isIso_strictLocalizationMap_of_weaklyEtale w ξ₀
  have h₁ := IsTamelyRamifiedSheaf.of_weaklyEtale_map
    (fun Ω' _ _ s y hy ↦ exists_isDiscreteValuationRing_strictLocalization (ξ₀ ≫ w) hf Ω' s y hy)
    (isTamelyRamifiedSheaf_kummerEtale (ξ₀ ≫ w) hf hξ hn) (w.strictLocalizationMap ξ₀) (complementMap w ξ₀ f) (complementMap_ι w ξ₀ f)
  -- the two models of the covering
  let K := kummerEtale (ξ₀ ≫ w) f n hn
  let N : U₁.Etale := Scheme.Etale.mk (pullback.snd (globalKummerMap f _ n) (i₁ ≫ w))
  obtain ⟨l, hl⟩ := exists_isPullback_kummerRestrict (f := f) (ξ₀ ≫ w) n
  have hK : IsPullback (pullback.fst K.hom (complementMap w ξ₀ f) ≫ l) (pullback.snd K.hom (complementMap w ξ₀ f)) (globalKummerMap f _ n)
      (complementMap w ξ₀ f ≫ (complementOpens (ξ₀ ≫ w) f).ι ≫ (ξ₀ ≫ w).fromSpecStrictLocalization) :=
    (IsPullback.of_hasPullback K.hom (complementMap w ξ₀ f)).paste_horiz hl
  have hN : IsPullback (pullback.fst N.hom (complementToOpen ξ₀ hi₁) ≫ pullback.fst (globalKummerMap f _ n) (i₁ ≫ w))
      (pullback.snd N.hom (complementToOpen ξ₀ hi₁)) (globalKummerMap f _ n) (complementToOpen ξ₀ hi₁ ≫ i₁ ≫ w) :=
    (IsPullback.of_hasPullback N.hom (complementToOpen ξ₀ hi₁)).paste_horiz (IsPullback.of_hasPullback _ _)
  have he : complementMap w ξ₀ f ≫ (complementOpens (ξ₀ ≫ w) f).ι ≫ (ξ₀ ≫ w).fromSpecStrictLocalization =
      complementToOpen ξ₀ hi₁ ≫ i₁ ≫ w := by
    rw [← Category.assoc, complementMap_ι, Category.assoc, Scheme.Hom.strictLocalizationMap_fromSpecStrictLocalization,
      ← Category.assoc (complementToOpen ξ₀ hi₁), complementToOpen_comp, Category.assoc]
  rw [he] at hK
  let e : (Scheme.Etale.pullback (complementMap w ξ₀ f)).obj K ≅ (Scheme.Etale.pullback (complementToOpen ξ₀ hi₁)).obj N :=
    MorphismProperty.Over.isoMk (hK.isoIsPullback _ _ hN) (hK.isoIsPullback_hom_snd _ _ hN)
  refine (h₁.congr ?_ ?_).of_iso (Scheme.etalePullbackYonedaIso _ K ≪≫ (etaleYoneda _).mapIso e ≪≫
    (Scheme.etalePullbackYonedaIso _ N).symm)
  · rw [← Category.assoc, Scheme.Hom.strictLocalizationMap_fromSpecStrictLocalization, Category.assoc]
  · ext z
    have h₃ : (ξ₀ ≫ w).fromSpecStrictLocalization (w.strictLocalizationMap ξ₀ z) = w (ξ₀.fromSpecStrictLocalization z) := by
      rw [← Scheme.Hom.comp_apply, Scheme.Hom.strictLocalizationMap_fromSpecStrictLocalization, Scheme.Hom.comp_apply]
    change (ξ₀ ≫ w).fromSpecStrictLocalization (w.strictLocalizationMap ξ₀ z) ∈ ⋃ j, X.zeroLocus {f j} ↔
      ξ₀.fromSpecStrictLocalization z ∈ ⋃ j, W.zeroLocus {pullbackFunctions w f j}
    rw [h₃, Set.mem_iUnion, Set.mem_iUnion]
    exact exists_congr fun j ↦ (mem_zeroLocus_appTop_iff (f j) _).symm

include hi in
/-- Let `W` be étale over `X`. A section of a sheaf `A` over a Kummer covering of `Ū` comes from a section over the Kummer covering of
`U ×_X V`, for an étale neighbourhood `V` of the point in `W`. -/
lemma exists_section_kummer_nbhd [IsSepClosed Ω] {W : Scheme.{u}} (w : W ⟶ X) [Etale w] (ξ₀ : Spec (.of Ω) ⟶ W) (hw : ξ₀ ≫ w = ξ) {U₁ : Scheme.{u}}
    {i₁ : U₁ ⟶ W} [IsOpenImmersion i₁] (hi₁ : Set.range i₁ = (⨅ j, W.basicOpen (pullbackFunctions w f j) : W.Opens))
    {c₁ : U₁ ⟶ U} [Etale c₁] (hc₁ : c₁ ≫ i = i₁ ≫ w)
    {n : {j | ξ.imagePoint ∈ X.zeroLocus {f j}} → ℕ} (hn : ∀ j, IsUnit (n j : ξ.strictLocalization))
    (het : Etale (pullback.snd (globalKummerMap f _ n) (i₁ ≫ w))) {A : Sheaf U.smallEtaleTopology (Type u)}
    (x : ((etalePullback (complementToOpen ξ hi)).obj A).obj.obj (op (kummerEtale ξ f n hn))) :
    ∃ l : ξ₀.AffineEtaleNbhd, Nonempty (A.obj.obj (op (Scheme.Etale.mk (nbhdSnd (pullback.snd (globalKummerMap f _ n) (i₁ ≫ w) ≫ i₁) l ≫
      pullback.snd (globalKummerMap f _ n) (i₁ ≫ w) ≫ c₁)))) := by
  subst hw
  let N := kummerOver (i₁ ≫ w) f _ n
  let κ : N ⟶ U₁ := pullback.snd (globalKummerMap f _ n) (i₁ ≫ w)
  let j : N ⟶ W := κ ≫ i₁
  have hi₁qc := quasiCompact_of_range_eq hi₁
  have hgk : IsAffineHom (globalKummerMap f _ n) := MorphismProperty.pullback_fst (P := @IsAffineHom) X.toSpecΓ _ (isAffineHom_specMap _)
  have hκa : IsAffineHom κ := MorphismProperty.pullback_snd (P := @IsAffineHom) (globalKummerMap f _ n) (i₁ ≫ w) hgk
  have hjqc : QuasiCompact j := quasiCompact_comp_of_isAffineHom κ i₁ hκa hi₁qc
  have hjqs : QuasiSeparated j := quasiSeparated_comp_of_isAffineHom κ i₁ hκa inferInstance
  -- the limit maps to the Kummer covering of `Ū`
  obtain ⟨l, hl⟩ := exists_isPullback_kummerRestrict (f := f) (ξ₀ ≫ w) n
  let L := pullback ξ₀.fromSpecStrictLocalization j
  let d₀ : L ⟶ pullback ξ₀.fromSpecStrictLocalization i₁ := pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ κ) (by
    rw [pullback.condition, Category.assoc])
  have hd₀₂ : d₀ ≫ pullback.snd _ _ = pullback.snd _ _ ≫ κ := pullback.lift_snd _ _ _
  let d : L ⟶ (complementOpens ξ₀ (pullbackFunctions w f) : Scheme.{u}) := d₀ ≫ (complementIso ξ₀ hi₁).inv
  have hd : d ≫ complementToOpen ξ₀ hi₁ = pullback.snd _ _ ≫ κ := by
    change (d₀ ≫ _) ≫ (complementIso ξ₀ hi₁).hom ≫ pullback.snd _ _ = _
    rw [Category.assoc, Iso.inv_hom_id_assoc, hd₀₂]
  have hcm := complementMap_comp_complementToOpen w ξ₀ hi hi₁ hc₁
  let b : L ⟶ kummerOpen (ξ₀ ≫ w) n := hl.lift (pullback.snd ξ₀.fromSpecStrictLocalization j ≫ pullback.fst (globalKummerMap f _ n) (i₁ ≫ w))
    (d ≫ complementMap w ξ₀ f) (by
      rw [Category.assoc, pullback.condition, Category.assoc, ← complementToOpen_comp (hi := hi), reassoc_of% hcm, hc₁, reassoc_of% hd])
  have hb : b ≫ kummerRestrict (ξ₀ ≫ w) n = d ≫ complementMap w ξ₀ f := hl.lift_snd _ _ _
  obtain ⟨σ⟩ := nonempty_section_top (N := kummerEtale (ξ₀ ≫ w) f n hn) b x (m := pullback.snd ξ₀.fromSpecStrictLocalization j ≫ κ ≫ c₁) (by
    change (b ≫ kummerRestrict (ξ₀ ≫ w) n) ≫ complementToOpen (ξ₀ ≫ w) hi = _
    rw [hb, Category.assoc, hcm, reassoc_of% hd])
  have hκ : Etale κ := het
  exact nonempty_section_nbhd ξ₀ j (κ ≫ c₁) σ

variable {S₁ : Scheme.{u}} {t : S₁ ⟶ S} [Etale t] {p₁ : X ⟶ S₁} (hp₁ : p₁ ≫ t = p)
  {G : S₁.Etaleᵒᵖ ⥤ GrpCat.{u}} (hG : Presieve.IsSheaf S₁.smallEtaleTopology (G ⋙ forget GrpCat))
  {F : U.Etaleᵒᵖ ⥤ GrpCat.{u}} (hF : Presieve.IsSheaf U.smallEtaleTopology (F ⋙ forget GrpCat))
  {Φ₀ : SectionMap (i ≫ p₁) (G ⋙ forget GrpCat) (F ⋙ forget GrpCat)} (H₀ : Φ₀.IsInverseImage) (hΦ₀ : Φ₀.IsGroupMap)
  (hGc : IsConstructibleSheaf (groupSheaf hG))

include hf hp₁ hG hF H₀ hΦ₀ hGc hξ in
/-- XIII 5.7, for a torsor on `U`: if it is tame on `Ū`, relative to `S₁`, it has a section over a Kummer covering of `Ū`. -/
lemma exists_nonempty_kummer_of_isTameNear [IsAlgClosed Ω] (P : Torsor U.smallEtaleTopology F) (hP : IsTameNear ξ p₁ hi P.toSheaf) :
    ∃ (k : ℕ) (hk : IsUnit (k : ξ.strictLocalization)),
      Nonempty (((etalePullback (complementToOpen ξ hi)).obj P.toSheaf).obj.obj (op (kummerEtale ξ f (fun _ ↦ k) fun _ ↦ hk))) := by
  have hf₁ : IsStrictNormalCrossings p₁ f := IsStrictNormalCrossings.of_comp_etale t (by rwa [hp₁])
  have hG₁ := Scheme.isSheaf_etalePullbackGroup (ξ ≫ p₁).fromSpecStrictLocalization hG
  have hF₁ := Scheme.isSheaf_etalePullbackGroup (complementToOpen ξ hi) hF
  have e : complementToStrict ξ f p₁ ≫ (ξ ≫ p₁).fromSpecStrictLocalization = complementToOpen ξ hi ≫ i ≫ p₁ := by
    rw [Category.assoc, Scheme.Hom.strictLocalizationMap_fromSpecStrictLocalization, ← Category.assoc (complementToOpen ξ hi),
      complementToOpen_comp, Category.assoc]
  obtain ⟨Φ₁, h₁, h₂, -⟩ := exists_sectionMap_comp_eq hG hG₁ hF₁ (SectionMap.isInverseImage_unitGroup hG)
    (SectionMap.isGroupMap_unitGroup hG) _ e (H₀.comp (SectionMap.isInverseImage_unitGroup hF) _ rfl)
    (hΦ₀.comp (SectionMap.isGroupMap_unitGroup hF) _ rfl)
  have hGc' : IsConstructibleSheaf (groupSheaf hG₁) := isConstructibleSheaf_etalePullback _ hGc
  exact (isTamelyRamifiedSheaf_torsor_iff_kummer_of_isConstructibleSheaf ξ hf₁ hξ hG₁ hF₁ h₁ h₂ hGc'
    (etalePullbackTorsor (complementToOpen ξ hi) hF P)).1 hP

include hf hi hξ hp₁ hG hF H₀ hΦ₀ hGc in
/-- **XIII 2.1.2.1, case a) of 2.4**: let `P` be a torsor under `F` on `U`, where `F` is the inverse image of a constructible sheaf of groups
`G` on `S₁`. If `P` is tame on `Ū`, relative to `S₁`, at a point of the divisor, then `P` is tame on an étale neighbourhood `V` of the
point, relative to `S`. -/
theorem exists_isTameOn_nbhd_fromBase [IsAlgClosed Ω] (P : Torsor U.smallEtaleTopology F) (hP : IsTameNear ξ p₁ hi P.toSheaf) :
    ∃ (V : Scheme.{u}) (v : V ⟶ X) (_ : Etale v) (z : Spec (.of Ω) ⟶ V), z ≫ v = ξ ∧
      IsTameOn (v ≫ p) (v ⁻¹' ⋃ j, X.zeroLocus {f j}) (pullback.snd i v) ((etalePullback (pullback.fst i v)).obj P.toSheaf) := by
  obtain ⟨k, hk, ⟨x⟩⟩ := exists_nonempty_kummer_of_isTameNear hf hi ξ hξ hp₁ hG hF H₀ hΦ₀ hGc P hP
  let n : {j | ξ.imagePoint ∈ X.zeroLocus {f j}} → ℕ := fun _ ↦ k
  have hk0 : 0 < k := Nat.pos_of_ne_zero (IsStrictlyHenselian.natCast_ne_zero hk)
  -- the open subset on which `k` is invertible
  let O : X.Opens := X.basicOpen (k : Γ(X, ⊤))
  have hO : ξ.imagePoint ∈ O := imagePoint_mem_basicOpen_natCast ξ k ((isUnit_natCast_strictLocalization_iff ξ k).1 hk)
  let W : Scheme.{u} := O
  let w : W ⟶ X := O.ι
  have hOr : Set.range ξ ⊆ Set.range w := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨z, rfl⟩
    have h₂ : ξ z = ξ.imagePoint := ξ.apply_eq_imagePoint _
    rw [h₂]
    exact hO
  let ξ₀ : Spec (.of Ω) ⟶ W := IsOpenImmersion.lift w ξ hOr
  have hw : ξ₀ ≫ w = ξ := IsOpenImmersion.lift_fac _ _ _
  let i₁ : pullback w i ⟶ W := pullback.fst w i
  let c₁ : pullback w i ⟶ U := pullback.snd w i
  have hc₁ : c₁ ≫ i = i₁ ≫ w := pullback.condition.symm
  have hi₁ : Set.range i₁ = (⨅ j, W.basicOpen (pullbackFunctions w f j) : W.Opens) := range_nbhd hi w
  -- the Kummer covering
  have hkU : IsUnit (k : Γ(pullback w i, ⊤)) := by
    have h₁ := isUnit_appTop_of_range_subset (i := i₁ ≫ w) (f := (k : Γ(X, ⊤))) (by
      rintro _ ⟨z, rfl⟩
      rw [Scheme.Hom.comp_apply]
      exact (i₁ z).2)
    rwa [map_natCast] at h₁
  have hfU (j : {j | ξ.imagePoint ∈ X.zeroLocus {f j}}) : IsUnit ((i₁ ≫ w).appTop.hom (f j)) :=
    isUnit_appTop_of_range_subset (by
      rintro _ ⟨z, rfl⟩
      rw [← hc₁, Scheme.Hom.comp_apply]
      have h₁ : i (c₁ z) ∈ (⨅ j, X.basicOpen (f j) : X.Opens) := by
        rw [← SetLike.mem_coe, ← hi]
        exact ⟨_, rfl⟩
      exact (iInf_le (fun j ↦ X.basicOpen (f j)) j.1) h₁)
  have het : Etale (pullback.snd (globalKummerMap f _ n) (i₁ ≫ w)) := etale_kummerOver (fun _ ↦ hkU) hfU
  have hfin : IsFinite (pullback.snd (globalKummerMap f _ n) (i₁ ≫ w)) := isFinite_kummerOver fun _ ↦ hk0
  have hsurj : Surjective (pullback.snd (globalKummerMap f _ n) (i₁ ≫ w)) := surjective_kummerOver fun _ ↦ hk0
  have ht := isTameNear_kummerOver hf ξ hξ w ξ₀ hw hi₁ (n := n) (fun _ ↦ hk) het
  obtain ⟨l₁, ⟨s⟩⟩ := exists_section_kummer_nbhd hi ξ w ξ₀ hw hi₁ hc₁ (fun _ ↦ hk) het x
  have hξ₀ : ξ₀.imagePoint ∈ ⋃ j, W.zeroLocus {pullbackFunctions w f j} := by
    rw [Set.mem_iUnion] at hξ ⊢
    refine hξ.imp fun j hj ↦ (mem_zeroLocus_appTop_iff (f j) _).2 ?_
    rw [← Scheme.Hom.imagePoint_comp, hw]
    exact hj
  let κ := pullback.snd (globalKummerMap f _ n) (i₁ ≫ w)
  let N : (pullback w i).Etale := Scheme.Etale.mk κ
  have hNfin : IsFinite N.hom := hfin
  have hNlc : IsLocallyConstantConstructible ((etaleYoneda _).obj N) := Scheme.isLocallyConstantFiniteSheaf_etaleYoneda N
  have hfW : IsStrictNormalCrossings (w ≫ p) (pullbackFunctions w f) := hf.comp_etale w
  obtain ⟨l₂, hl₂⟩ := exists_isTamelyRamifiedSheaf_nbhd hfW hi₁ ξ₀ hξ₀ hNlc ht
  -- a common neighbourhood
  let l := IsCofiltered.min l₁ l₂
  let V : Scheme.{u} := l.nbhd.left
  let hV : V ⟶ W := l.nbhd.hom
  have hVe : Etale hV := l.nbhd.prop
  let V₂ : Scheme.{u} := l₂.nbhd.left
  let hV₂ : V₂ ⟶ W := l₂.nbhd.hom
  have hV₂e : Etale hV₂ := l₂.nbhd.prop
  let r₁ : V ⟶ l₁.nbhd.left := ξ₀.affineEtaleNbhdDiagram.map (IsCofiltered.minToLeft l₁ l₂)
  let r₂ : V ⟶ V₂ := ξ₀.affineEtaleNbhdDiagram.map (IsCofiltered.minToRight l₁ l₂)
  have hr₁ : r₁ ≫ l₁.nbhd.hom = hV := Over.w ((Scheme.Etale.forget W).map (ξ₀.affineEtaleNbhdFunctor.map (IsCofiltered.minToLeft l₁ l₂)).1)
  have hr₂ : r₂ ≫ hV₂ = hV := Over.w ((Scheme.Etale.forget W).map (ξ₀.affineEtaleNbhdFunctor.map (IsCofiltered.minToRight l₁ l₂)).1)
  have hr₂e : Etale r₂ := by
    have h₁ : Etale (r₂ ≫ hV₂) := by rw [hr₂]; infer_instance
    exact Etale.of_comp r₂ hV₂
  let T : W.Opens := ⨅ j, W.basicOpen (pullbackFunctions w f j)
  have hlift {Z : Scheme.{u}} (a : Z ⟶ W) : Set.range ((a ⁻¹ᵁ T).ι ≫ a) ⊆ Set.range i₁ := by
    rintro _ ⟨z, rfl⟩
    rw [hi₁]
    exact z.2
  let cW : ((hV ⁻¹ᵁ T : V.Opens) : Scheme.{u}) ⟶ pullback w i := IsOpenImmersion.lift i₁ _ (hlift hV)
  have hcW : cW ≫ i₁ = (hV ⁻¹ᵁ T).ι ≫ hV := IsOpenImmersion.lift_fac _ _ _
  let c₂ : ((hV₂ ⁻¹ᵁ T : V₂.Opens) : Scheme.{u}) ⟶ pullback w i := IsOpenImmersion.lift i₁ _ (hlift hV₂)
  have hc₂ : c₂ ≫ i₁ = (hV₂ ⁻¹ᵁ T).ι ≫ hV₂ := IsOpenImmersion.lift_fac _ _ _
  have hrT : Set.range ((hV ⁻¹ᵁ T).ι ≫ r₂) ⊆ Set.range (hV₂ ⁻¹ᵁ T).ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨z, rfl⟩
    change hV₂ (((hV ⁻¹ᵁ T).ι ≫ r₂) z) ∈ T
    rw [← Scheme.Hom.comp_apply, Category.assoc, hr₂]
    exact z.2
  let c' : ((hV ⁻¹ᵁ T : V.Opens) : Scheme.{u}) ⟶ (hV₂ ⁻¹ᵁ T : V₂.Opens) := IsOpenImmersion.lift (hV₂ ⁻¹ᵁ T).ι _ hrT
  have hc' : c' ≫ (hV₂ ⁻¹ᵁ T).ι = (hV ⁻¹ᵁ T).ι ≫ r₂ := IsOpenImmersion.lift_fac _ _ _
  have hcc : c' ≫ c₂ = cW := by rw [← cancel_mono i₁, Category.assoc, hc₂, reassoc_of% hc', hr₂, hcW]
  have hY₂ := (isNormalCrossingsSupport_iUnion_zeroLocus hfW).comp_etale hV₂
  have hY := (isNormalCrossingsSupport_iUnion_zeroLocus hfW).comp_etale hV
  -- the covering is tame
  let N₁ := (Scheme.Etale.pullback cW).obj N
  have hN₁ : Surjective N₁.hom := MorphismProperty.pullback_snd (P := @Surjective) N.hom cW hsurj
  have hN₁t : IsTamelyRamifiedSheaf (hV ≫ w ≫ p) (hV ⁻¹' ⋃ j, W.zeroLocus {pullbackFunctions w f j}) (hV ⁻¹ᵁ T) ((etaleYoneda _).obj N₁) := by
    have h₁ := IsTamelyRamifiedSheaf.of_weaklyEtale_map
      (fun Ω' _ _ s y hy ↦ normalCrossingsLocalRingStatement _ _ hY₂ Ω' s y hy.1 hy.2) (hl₂ c₂ hc₂) r₂ c' hc'
    refine (h₁.congr ?_ ?_).of_iso ((Scheme.etalePullbackComp c' c₂).app _ ≪≫ eqToIso (by rw [hcc]) ≪≫ Scheme.etalePullbackYonedaIso cW N)
    · rw [← Category.assoc, hr₂]
    · rw [← hr₂]
      rfl
  -- the torsor
  let c : ((hV ⁻¹ᵁ T : V.Opens) : Scheme.{u}) ⟶ U := cW ≫ c₁
  have hce : Etale c := by
    have h₁ : Etale (cW ≫ i₁) := by rw [hcW]; infer_instance
    have h₂ : Etale cW := Etale.of_comp cW i₁
    infer_instance
  have hc : c ≫ i = (hV ⁻¹ᵁ T).ι ≫ hV ≫ w := by rw [Category.assoc, hc₁, reassoc_of% hcW]
  have hF₁ := isSheaf_restrictGroup hF c
  have h₁ : pullback.snd κ cW ≫ (hV ⁻¹ᵁ T).ι ≫ r₁ ≫ l₁.nbhd.hom = pullback.fst κ cW ≫ κ ≫ i₁ := by
    rw [hr₁, ← hcW, ← Category.assoc, ← pullback.condition, Category.assoc]
  let m : (Scheme.Etale.map c).obj N₁ ⟶ Scheme.Etale.mk (nbhdSnd (κ ≫ i₁) l₁ ≫ κ ≫ c₁) :=
    MorphismProperty.Over.homMk (pullback.lift (pullback.snd κ cW ≫ (hV ⁻¹ᵁ T).ι ≫ r₁) (pullback.fst κ cW) (by
      simp only [Category.assoc]
      exact h₁)) (by
        change pullback.lift _ _ _ ≫ pullback.snd _ _ ≫ κ ≫ c₁ = pullback.snd κ cW ≫ cW ≫ c₁
        rw [pullback.lift_snd_assoc, pullback.condition_assoc])
  let x₁ : (etaleRestrictTorsor c P).obj.obj (op N₁) := P.obj.map m.op s
  have key := isTamelyRamifiedSheaf_of_nonempty (p := hV ≫ w ≫ p) (fun Ω' _ _ s y hy ↦ normalCrossingsLocalRingStatement _ _ hY Ω' s y hy.1 hy.2)
    (q := c ≫ i ≫ p₁) (fun K _ κ Ω' _ _ s c₀ h ↦ by
      obtain ⟨s', hs'⟩ := exists_factor_point_of_weaklyEtale t (κ ≫ c ≫ i ≫ p₁) c₀ s (by
        have h₂ : c ≫ i ≫ p = (hV ⁻¹ᵁ T).ι ≫ hV ≫ w ≫ p := by rw [← Category.assoc, hc]; simp only [Category.assoc]
        rw [← h, ← h₂]
        simp only [Category.assoc, hp₁])
      exact ⟨c₀, s', hs'⟩) hG
    (fun Ω' _ _ s' ↦ isLocallyConstantFiniteSheaf_etalePullback_of_isConstructibleSheaf hGc Ω' s') hF₁
    (H₀.restrictTarget c (c ≫ i ≫ p₁) rfl) (hΦ₀.restrictTarget c (c ≫ i ≫ p₁) rfl) (P := etaleRestrictTorsor c P) (N := N₁) hN₁ hN₁t x₁
  refine ⟨V, hV ≫ w, inferInstance, l.point.left, ?_, ?_⟩
  · have h₂ : l.point.left ≫ hV = ξ₀ := Over.w l.point
    rw [reassoc_of% h₂, hw]
  · have h₂ : hV ⁻¹' ⋃ j, W.zeroLocus {pullbackFunctions w f j} = (hV ≫ w) ⁻¹' ⋃ j, X.zeroLocus {f j} := by
      ext z
      change hV z ∈ ⋃ j, W.zeroLocus {pullbackFunctions w f j} ↔ (hV ≫ w) z ∈ ⋃ j, X.zeroLocus {f j}
      rw [Scheme.Hom.comp_apply, Set.mem_iUnion, Set.mem_iUnion]
      exact exists_congr fun j ↦ mem_zeroLocus_appTop_iff (f j) _
    have h₃ : IsTamelyRamifiedSheaf ((hV ≫ w) ≫ p) ((hV ≫ w) ⁻¹' ⋃ j, X.zeroLocus {f j}) (hV ⁻¹ᵁ T) ((etalePullback c).obj P.toSheaf) :=
      (key.congr (Category.assoc _ _ _).symm h₂).of_iso ((Scheme.etalePullbackIsoRestrict c).symm.app P.toSheaf)
    refine IsTamelyRamifiedSheaf.isTameOn_of_etale hf (hV ≫ w) (by rw [hc]) h₃ pullback.condition ?_
    rw [Scheme.Pullback.range_snd, hi]
    intro z hz
    change (hV z) ∈ T
    rw [← SetLike.mem_coe, ← hi₁, Scheme.Pullback.range_fst, hi, Set.mem_preimage, ← Scheme.Hom.comp_apply]
    exact hz

end Main

end SGA.SGA1.ExposeXIII
