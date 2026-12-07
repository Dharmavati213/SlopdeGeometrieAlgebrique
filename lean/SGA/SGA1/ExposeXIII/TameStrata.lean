/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.KummerLevel
import SGA.SGA1.ExposeXIII.TameBaseChangeR1

/-!
# SGA 1, Exposé XIII, 2.4 2): the Kummer covering of a stratum

Let `f_j`, for `j ∈ ι`, be functions on `X` that define a divisor with strictly normal crossings relative to `S`, with complement `U`. Let `I` be a nonempty
set of indices, and `e > 0` an integer that is invertible on `X`.

* `stratum f I`: the points where exactly the functions `f_j` with `j ∈ I` vanish.
* `kummerCover`: the covering `U[T_j] / (T_j ^ e = f_j, j ∈ I)` of `U`.
* `isConnectedAlong_kummerCover`: it is connected along the stratum.
* `hasSections_kummerCover`: a tame covering whose fibres have at most `N` elements becomes trivial over the Kummer covering near a point of the stratum,
  if `e` is divisible by all the `d ≤ N` that are invertible at the point.
* `exists_hasSections_nbhd`: the same over a neighbourhood of the point.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite IsLocalRing TopologicalSpace
open AlgebraicGeometry.Scheme (SectionMap section_eq_of_local etalePullback etaleYoneda)

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA1.ExposeXIII

open SGA.SGA1.ExposeV

section Def

variable {X U : Scheme.{u}} {ι : Type} (f : ι → Γ(X, ⊤)) (I : Set ι)

/-- The points where exactly the functions `f_j` with `j ∈ I` vanish. -/
def stratum : Set X := {x | ∀ j, x ∈ X.zeroLocus {f j} ↔ j ∈ I}

variable {f} {i : U ⟶ X} [IsOpenImmersion i] (hi : Set.range i = (⨅ j, X.basicOpen (f j) : X.Opens)) {e : ℕ} (he : IsUnit (e : Γ(X, ⊤)))

omit [IsOpenImmersion i] in
include hi he in
lemma etale_kummerCover [Finite ι] : Etale (pullback.snd (globalKummerMap f I fun _ ↦ e) i) := by
  refine etale_kummerOver (fun _ ↦ ?_) fun j ↦ isUnit_appTop_of_range_subset ?_
  · have h := he.map i.appTop.hom
    rwa [map_natCast] at h
  · rw [hi]
    intro x hx
    rw [SetLike.mem_coe, ← SetLike.mem_coe, Opens.coe_iInf, Set.mem_iInter] at hx
    exact hx j

/-- The covering `U[T_j] / (T_j ^ e = f_j, j ∈ I)` of `U`. -/
noncomputable def kummerCover [Finite ι] : U.Etale :=
  haveI := etale_kummerCover I hi he
  Scheme.Etale.mk (pullback.snd (globalKummerMap f I fun _ ↦ e) i)

variable [Finite ι] (he0 : 0 < e)

include he0

omit [IsOpenImmersion i] in
lemma isFinite_kummerCover : IsFinite (kummerCover I hi he).hom := isFinite_kummerOver fun _ ↦ he0

omit [IsOpenImmersion i] in
lemma surjective_kummerCover : Surjective (kummerCover I hi he).hom := surjective_kummerOver fun _ ↦ he0

lemma quasiCompact_kummerCover : QuasiCompact ((kummerCover I hi he).hom ≫ i) := by
  have := isFinite_kummerCover I hi he he0
  have := quasiCompact_of_range_eq hi
  infer_instance

lemma quasiSeparated_kummerCover : QuasiSeparated ((kummerCover I hi he).hom ≫ i) := by
  have := isFinite_kummerCover I hi he he0
  infer_instance

end Def

section Connected

variable {X S U : Scheme.{u}} {p : X ⟶ S} {ι : Type} [Finite ι] {f : ι → Γ(X, ⊤)} (hf : IsStrictNormalCrossings p f) {I : Set ι} (hI : I.Nonempty)
  {i : U ⟶ X} [IsOpenImmersion i] (hi : Set.range i = (⨅ j, X.basicOpen (f j) : X.Opens)) {e : ℕ} (he : IsUnit (e : Γ(X, ⊤)))

include hf hI in
/-- The Kummer covering is connected along the stratum. -/
theorem isConnectedAlong_kummerCover (he0 : 0 < e) : IsConnectedAlong ((kummerCover I hi he).hom ≫ i) (stratum f I) := fun Ω _ _ ξ hξ ↦ by
  obtain rfl : {j | ξ.imagePoint ∈ X.zeroLocus {f j}} = I := Set.ext hξ
  obtain ⟨j₀, hj₀⟩ := hI
  have hD : ξ.imagePoint ∈ ⋃ i, X.zeroLocus {f i} := Set.mem_iUnion.2 ⟨j₀, hj₀⟩
  have hen : IsUnit (e : ξ.strictLocalization) := by
    have h := he.map (ξ.fromSpecStrictLocalization.appTop ≫ (Scheme.ΓSpecIso ξ.strictLocalization).hom).hom
    rwa [map_natCast] at h
  have hc : ConnectedSpace (kummerOpen ξ (f := f) fun _ ↦ e) := connectedSpace_kummer_complement ξ _ hf hD (fun _ ↦ he0) fun _ ↦ hen
  let n : {j | ξ.imagePoint ∈ X.zeroLocus {f j}} → ℕ := fun _ ↦ e
  obtain ⟨l, hl⟩ := exists_isPullback_kummerRestrict (f := f) ξ n
  let c := complementToOpen ξ hi
  have hc' : c ≫ i = (complementOpens ξ f).ι ≫ ξ.fromSpecStrictLocalization := complementToOpen_comp ξ hi
  let m : kummerOpen ξ n ⟶ pullback (globalKummerMap f _ n) i := pullback.lift l (kummerRestrict ξ n ≫ c) (by
    rw [hl.w, Category.assoc, hc'])
  have hm : IsPullback m (kummerRestrict ξ n) (pullback.snd (globalKummerMap f _ n) i) c := by
    refine IsPullback.of_right (h₁₂ := pullback.fst _ _) (h₂₂ := i) (v₁₃ := globalKummerMap f _ n) ?_ (pullback.lift_snd _ _ _)
      (IsPullback.of_hasPullback _ _)
    rw [pullback.lift_fst, hc']
    exact hl
  have hcp : IsPullback c (complementOpens ξ f).ι i ξ.fromSpecStrictLocalization := by
    have h₁ : IsPullback (complementIso ξ hi).hom (complementOpens ξ f).ι (pullback.fst ξ.fromSpecStrictLocalization i) (𝟙 _) :=
      IsPullback.of_horiz_isIso ⟨by rw [complementIso_hom_fst, Category.comp_id]⟩
    have h₂ := h₁.paste_horiz (IsPullback.of_hasPullback ξ.fromSpecStrictLocalization i).flip
    rwa [Category.id_comp] at h₂
  have h₃ := hm.paste_vert hcp
  have e₁ := h₃.flip.isoPullback
  exact e₁.hom.homeomorph.surjective.connectedSpace e₁.hom.homeomorph.continuous

end Connected

section KummerMap

variable {X W : Scheme.{u}} (v : W ⟶ X) {ι : Type} {f : ι → Γ(X, ⊤)} {Ω : Type u} [Field Ω] (ξ : Spec (.of Ω) ⟶ W)

/-- A map to the Kummer covering of the strict localization of `W` is given by a map to the Kummer covering of `X`. -/
lemma exists_comp_kummerRestrict (n : {j | ξ.imagePoint ∈ W.zeroLocus {pullbackFunctions v f j}} → ℕ) {K : Scheme.{u}}
    (b : K ⟶ (complementOpens ξ (pullbackFunctions v f) : Scheme.{u})) (g : K ⟶ globalKummer f _ n)
    (h : g ≫ globalKummerMap f _ n = b ≫ (complementOpens ξ (pullbackFunctions v f)).ι ≫ ξ.fromSpecStrictLocalization ≫ v) :
    ∃ κ : K ⟶ kummerOpen ξ n, κ ≫ kummerRestrict ξ n = b := by
  obtain ⟨wK, hwK⟩ : ∃ wK : K ⟶ W, wK = b ≫ (complementOpens ξ (pullbackFunctions v f)).ι ≫ ξ.fromSpecStrictLocalization := ⟨_, rfl⟩
  have hg : g ≫ globalKummerMap f _ n = wK ≫ v := by rw [h, hwK, Category.assoc, Category.assoc]
  obtain ⟨l, hl⟩ := isPullback_specMap_kummerAlgebra v.appTop n fun j : {j | ξ.imagePoint ∈ W.zeroLocus {pullbackFunctions v f j}} ↦ f j
  have hKl : (g ≫ pullback.snd X.toSpecΓ _) ≫ Spec.map (CommRingCat.ofHom (algebraMap Γ(X, ⊤) (KummerAlgebra n fun j ↦ f j))) =
      (wK ≫ W.toSpecΓ) ≫ Spec.map v.appTop := by
    rw [Category.assoc, ← pullback.condition, ← Category.assoc, hg, Category.assoc, Category.assoc, Scheme.toSpecΓ_naturality]
  let a : K ⟶ Spec (.of (KummerAlgebra n fun j ↦ v.appTop.hom (f j))) := hl.lift _ _ hKl
  have ha : a ≫ Spec.map (CommRingCat.ofHom (algebraMap Γ(W, ⊤) (KummerAlgebra n fun j ↦ v.appTop.hom (f j)))) = wK ≫ W.toSpecΓ :=
    hl.lift_snd _ _ _
  let g' : K ⟶ globalKummer (pullbackFunctions v f) _ n := pullback.lift wK a ha.symm
  have hg' : g' ≫ globalKummerMap (pullbackFunctions v f) _ n = wK := pullback.lift_fst _ _ _
  obtain ⟨l', hl'⟩ := exists_isPullback_kummerRestrict (f := pullbackFunctions v f) ξ n
  exact ⟨hl'.lift g' b (by rw [hg', hwK]), hl'.lift_snd _ _ _⟩

/-- The index set of a point over the stratum. -/
lemma mem_zeroLocus_iff_of_mem_stratum {I : Set ι} {w : W} (hw : v w ∈ stratum f I) (j : ι) :
    w ∈ W.zeroLocus {pullbackFunctions v f j} ↔ j ∈ I := by
  rw [pullbackFunctions, mem_zeroLocus_appTop_iff]
  exact hw j

variable [IsSepClosed Ω] [Finite ι] {S U : Scheme.{u}} {p : X ⟶ S} (hf : IsStrictNormalCrossings p f) {I : Set ι} (hI : I.Nonempty)
  {i : U ⟶ W} [IsOpenImmersion i] (hi : Set.range i = (⨅ j, W.basicOpen (pullbackFunctions v f j) : W.Opens)) {e : ℕ} [Etale v]

include hf hI in
/-- A tame covering `G` of `U` whose fibres have at most `N` elements has a section through each point over a scheme `K` which maps to `Ū` and to the Kummer
covering of `X`. -/
lemma hasSections_of_map_globalKummer (hen : IsUnit (e : ξ.strictLocalization)) (hξ : v ξ.imagePoint ∈ stratum f I) {G : U.Etale} [IsFinite G.hom]
    (hG : IsTameNear ξ (v ≫ p) hi ((etaleYoneda U).obj G)) {N : ℕ}
    (hN : HasFibresLE ((etaleYoneda U).obj G) N) (heN : ∀ d : ℕ, d ≠ 0 → d ≤ N → IsUnit (d : ξ.strictLocalization) → d ∣ e)
    {K : Scheme.{u}} (a : K ⟶ Spec ξ.strictLocalization) (c : K ⟶ U) (hac : a ≫ ξ.fromSpecStrictLocalization = c ≫ i)
    (g : K ⟶ globalKummer f I fun _ ↦ e) (hg : g ≫ globalKummerMap f I (fun _ ↦ e) = c ≫ i ≫ v) : HasSections (pullback.snd G.hom c) := by
  obtain rfl : {j | ξ.imagePoint ∈ W.zeroLocus {pullbackFunctions v f j}} = I := Set.ext (mem_zeroLocus_iff_of_mem_stratum v hξ)
  obtain ⟨j₀, hj₀⟩ := hI
  have hD : ξ.imagePoint ∈ ⋃ j, W.zeroLocus {pullbackFunctions v f j} := Set.mem_iUnion.2 ⟨j₀, hj₀⟩
  let c₁ := complementToOpen ξ hi
  let Gc := (Scheme.Etale.pullback c₁).obj G
  have hGcf : IsFinite Gc.hom := inferInstanceAs (IsFinite (pullback.snd G.hom c₁))
  let i₀ : (etalePullback c₁).obj ((etaleYoneda _).obj G) ≅ (etaleYoneda _).obj Gc := Scheme.etalePullbackYonedaIso c₁ G
  have hsec : HasSections (pullback.snd Gc.hom (kummerRestrict ξ (f := pullbackFunctions v f) fun _ ↦ e)) :=
    hasSections_kummer_of_hasFibresLE ξ (hf.comp_etale v) hD (IsTamelyRamifiedSheaf.of_iso i₀ hG) ((hN.etalePullback c₁).of_iso i₀) heN hen
  have hsec' : HasSections (pullback.snd G.hom (kummerRestrict ξ (f := pullbackFunctions v f) (fun _ ↦ e) ≫ c₁)) :=
    (hasSections_pullback_snd_iff _ _ _).1 hsec
  let b : K ⟶ (complementOpens ξ (pullbackFunctions v f) : Scheme.{u}) := pullback.lift a c hac ≫ (complementIso ξ hi).inv
  have hb₁ : b ≫ (complementOpens ξ (pullbackFunctions v f)).ι = a := by
    rw [← complementIso_hom_fst ξ hi, Category.assoc, Iso.inv_hom_id_assoc, pullback.lift_fst]
  have hb₂ : b ≫ c₁ = c := by
    change (_ ≫ (complementIso ξ hi).inv) ≫ (complementIso ξ hi).hom ≫ pullback.snd _ _ = _
    rw [Category.assoc, Iso.inv_hom_id_assoc, pullback.lift_snd]
  obtain ⟨κ, hκ⟩ := exists_comp_kummerRestrict v ξ (fun _ ↦ e) b g (by rw [hg, reassoc_of% hb₁, reassoc_of% hac])
  exact hsec'.pullback_snd_of_comp κ (by rw [reassoc_of% hκ, hb₂])

end KummerMap

section Splitting

variable {X S U : Scheme.{u}} {p : X ⟶ S} {ι : Type} [Finite ι] {f : ι → Γ(X, ⊤)} (hf : IsStrictNormalCrossings p f) {I : Set ι} (hI : I.Nonempty)
  {i : U ⟶ X} [IsOpenImmersion i] (hi : Set.range i = (⨅ j, X.basicOpen (f j) : X.Opens)) {e : ℕ} (he : IsUnit (e : Γ(X, ⊤)))
  {W : X.Etale}

/-- A tame covering `G` of `U ×_X W` near a geometric point of `W`. -/
def IsTameCoveringNear (p : X ⟶ S) {Ω : Type u} [Field Ω] [IsSepClosed Ω] (ξ : Spec (.of Ω) ⟶ W.left) (G : (overEtale i W).Etale) : Prop :=
  haveI : Etale W.hom := W.prop
  IsTameNear ξ (W.hom ≫ p) (range_nbhd hi W.hom) ((etaleYoneda (overEtale i W)).obj G)

/-- The map from `V ×_X Spec 𝒪^{sh}` to `V ×_X W`. -/
noncomputable abbrev strictCover (V : U.Etale) {Ω : Type u} [Field Ω] [IsSepClosed Ω] (ξ : Spec (.of Ω) ⟶ W.left) :
    pullback ξ.fromSpecStrictLocalization (pullback.fst W.hom (V.hom ≫ i)) ⟶ (coverObj i V W).left := pullback.snd _ _

include hf hI in
/-- A tame covering whose fibres have at most `N` elements becomes trivial over the Kummer covering, near a point of the stratum. -/
theorem hasSections_kummerCover {Ω : Type u} [Field Ω] [IsSepClosed Ω] (ξ : Spec (.of Ω) ⟶ W.left)
    (hξ : W.hom ξ.imagePoint ∈ stratum f I) {G : (overEtale i W).Etale} [IsFinite G.hom] (hG : IsTameCoveringNear hi p ξ G) {N : ℕ}
    (hN : HasFibresLE ((etaleYoneda _).obj G) N) (heN : ∀ d : ℕ, d ≠ 0 → d ≤ N → IsUnit (d : ξ.strictLocalization) → d ∣ e) :
    HasSections (pullback.snd G.hom (strictCover (i := i) (kummerCover I hi he) ξ ≫ (coverObj i (kummerCover I hi he) W).hom)) := by
  have hW : Etale W.hom := W.prop
  have hen : IsUnit (e : ξ.strictLocalization) := by
    have h := he.map (W.hom.appTop ≫ ξ.fromSpecStrictLocalization.appTop ≫ (Scheme.ΓSpecIso ξ.strictLocalization).hom).hom
    rwa [map_natCast] at h
  let V := kummerCover I hi he
  have h₁ : (coverObj i V W).hom ≫ overBase i W = pullback.fst W.hom (V.hom ≫ i) := pullback.lift_fst _ _ _
  refine hasSections_of_map_globalKummer W.hom ξ hf hI (range_nbhd hi W.hom) hen hξ hG hN heN
    (pullback.fst ξ.fromSpecStrictLocalization (pullback.fst W.hom (V.hom ≫ i))) _ ?_
    (strictCover V ξ ≫ pullback.snd W.hom (V.hom ≫ i) ≫ pullback.fst (globalKummerMap f I fun _ ↦ e) i) ?_
  · rw [Category.assoc]
    refine pullback.condition.trans ?_
    exact congrArg (strictCover V ξ ≫ ·) h₁.symm
  · have h₂ : pullback.snd W.hom (V.hom ≫ i) ≫ pullback.fst (globalKummerMap f I fun _ ↦ e) i ≫ globalKummerMap f I (fun _ ↦ e) =
        pullback.fst W.hom (V.hom ≫ i) ≫ W.hom := by
      rw [pullback.condition, pullback.condition]
      rfl
    have h₃ : (coverObj i V W).hom ≫ overBase i W ≫ W.hom = pullback.fst W.hom (V.hom ≫ i) ≫ W.hom := by rw [← h₁, Category.assoc]
    refine (Category.assoc _ _ _).trans ((congrArg (strictCover V ξ ≫ ·) ((Category.assoc _ _ _).trans (h₂.trans h₃.symm))).trans ?_)
    exact (Category.assoc _ _ _).symm

end Splitting

section Spread

variable {X U : Scheme.{u}} {i : U ⟶ X} {V : U.Etale} [QuasiCompact (V.hom ≫ i)] [QuasiSeparated (V.hom ≫ i)] {W : X.Etale}

/-- A covering with sections over `V ×_X Spec 𝒪^{sh}` has sections over `V ×_X W'`, for an étale neighbourhood `W'` of the point. -/
theorem exists_hasSections_nbhd {Ω : Type u} [Field Ω] [IsSepClosed Ω] (ξ : Spec (.of Ω) ⟶ W.left) {G : (overEtale i W).Etale} [IsFinite G.hom]
    (h : HasSections (pullback.snd G.hom (strictCover V ξ ≫ (coverObj i V W).hom))) :
    ∃ (W' : X.Etale) (a : W' ⟶ W), ξ.imagePoint ∈ Set.range a.left ∧ HasSections (pullback.snd G.hom (((overCover i V).map a).left ≫ (coverObj i V W).hom)) := by
  have hW : Etale W.hom := W.prop
  have hG : Etale G.hom := G.prop
  let q : (coverObj i V W).left ⟶ W.left := pullback.fst W.hom (V.hom ≫ i)
  have hq₁ : QuasiCompact q := inferInstanceAs (QuasiCompact (pullback.fst W.hom (V.hom ≫ i)))
  have hq₂ : QuasiSeparated q := inferInstanceAs (QuasiSeparated (pullback.fst W.hom (V.hom ≫ i)))
  obtain ⟨l, hl⟩ := exists_hasSections_of_strictLocalization q (pullback.snd G.hom (coverObj i V W).hom) ξ
    ((hasSections_pullback_snd_iff G.hom (coverObj i V W).hom (strictCover V ξ)).2 h)
  have hl' := (hasSections_pullback_snd_iff G.hom (coverObj i V W).hom (nbhdSnd q l)).1 hl
  let a : (Scheme.Etale.map W.hom).obj l.nbhd ⟶ W := MorphismProperty.Over.homMk l.nbhd.hom rfl
  refine ⟨_, a, ⟨l.point.left (closedPoint _), ?_⟩, ?_⟩
  · have h₁ : l.point.left ≫ l.nbhd.hom = ξ := Over.w l.point
    refine (Scheme.Hom.comp_apply l.point.left l.nbhd.hom _).symm.trans ?_
    rw [h₁]
    exact ξ.apply_eq_imagePoint _
  · let r : ((overCover i V).obj ((Scheme.Etale.map W.hom).obj l.nbhd)).left ⟶ pullback l.nbhd.hom q :=
      pullback.lift (pullback.fst _ _) ((overCover i V).map a).left (by
        have h₁ : ((overCover i V).map a).left ≫ pullback.fst W.hom (V.hom ≫ i) = pullback.fst _ _ ≫ a.left := pullback.lift_fst _ _ _
        exact h₁.symm)
    have h₁ : r ≫ nbhdSnd q l = ((overCover i V).map a).left := pullback.lift_snd _ _ _
    exact hl'.pullback_snd_of_comp r (by rw [← h₁, Category.assoc])

end Spread

end SGA.SGA1.ExposeXIII
