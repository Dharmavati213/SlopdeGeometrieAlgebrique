/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeX.LiftGroups
import SGA.SGA3.ExposeX.ObjectDescent

/-!
# Descent of quotients

Let `P ⟶ S` be a morphism with sections locally for the fpqc topology, `X` a scheme over `S`, and `q' : X_P ⟶ Y'` a faithfully flat and
quasi-compact morphism of `P`-schemes, with `Y'` affine over `P`. Suppose that the relation "`x` and `x'` have the same image in `Y'`"
between points of `X` does not depend on the map to `P`.

* `exists_objDescent_of_quotient`: there is a descent datum on `Y'` which is compatible with `q'`.
* `exists_over_quotient`: there is a morphism `q : X ⟶ Y`, with `Y` affine over `S`, whose base change to `P` is `q'`.
* `exists_grp_quotient`: the same for a homomorphism `q'` of group schemes.

This is the argument of SGA 3 IV 3.5.2, in terms of points.
-/

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open MonObj SGA.SGA3.ExposeVIII SGA.SGA3.ExposeIX GroupScheme SGA.SGA1.ExposeXI

namespace SGA.SGA3.ExposeX

variable {S : Scheme.{u}} {P X : Over S} {Y' : Over P.left} {Z Z' : Over S}

section Tr

variable (q' : (Over.pullback P.hom).obj X ⟶ Y')

/-- The image in `Y'` of a point of `X`. -/
noncomputable def qPt (a : Z ⟶ P) (x : Z ⟶ X) : OPts Y' a := lpt a x ≫ q'

lemma qPt_comp (a : Z ⟶ P) (x : Z ⟶ X) (k : Z' ⟶ Z) {a' : Z' ⟶ P} (e : k ≫ a = a') :
    qPt q' a' (k ≫ x) = pullO k e (qPt q' a x) := by
  subst e
  rw [qPt, lpt_comp]
  exact Category.assoc _ _ _

/-- Points with values in a scheme are determined by their restriction to a faithfully flat and quasi-compact scheme. -/
lemma oPts_ext_of_fpqc {a : Z ⟶ P} {y y' : OPts Y' a} (k : Z' ⟶ Z) [Flat k.left] [Surjective k.left] [QuasiCompact k.left]
    {a' : Z' ⟶ P} (e : k ≫ a = a') (h : pullO k e y = pullO k e y') : y = y' :=
  oPts_ext ((cancel_epi k.left).mp congr(($h).left))

/-- Every point of `Y'` comes from a point of `X`, locally for the fpqc topology. -/
lemma exists_qPt_eq [Flat q'.left] [Surjective q'.left] [QuasiCompact q'.left] (a : Z ⟶ P) (y : OPts Y' a) :
    ∃ (Z' : Over S) (k : Z' ⟶ Z) (x : Z' ⟶ X), Flat k.left ∧ Surjective k.left ∧ QuasiCompact k.left ∧
      ∀ {a' : Z' ⟶ P} (e : k ≫ a = a'), pullO k e y = qPt q' a' x := by
  let W : Scheme.{u} := pullback y.left q'.left
  let k : Over.mk (pullback.fst y.left q'.left ≫ Z.hom) ⟶ Z := Over.homMk (pullback.fst y.left q'.left)
  have hy : y.left ≫ Y'.hom = a.left := Over.w y
  have hq : q'.left ≫ Y'.hom = pullback.snd X.hom P.hom := Over.w q'
  have hw : (pullback.snd y.left q'.left ≫ pullback.fst X.hom P.hom) ≫ X.hom = pullback.fst y.left q'.left ≫ Z.hom := by
    have h1 : a.left ≫ P.hom = Z.hom := Over.w a
    rw [Category.assoc, pullback.condition, ← hq, Category.assoc, ← pullback.condition_assoc, reassoc_of% hy, h1]
  let x : Over.mk (pullback.fst y.left q'.left ≫ Z.hom) ⟶ X :=
    Over.homMk (pullback.snd y.left q'.left ≫ pullback.fst X.hom P.hom) hw
  refine ⟨_, k, x, inferInstanceAs (Flat (pullback.fst y.left q'.left)), inferInstanceAs (Surjective (pullback.fst y.left q'.left)),
    inferInstanceAs (QuasiCompact (pullback.fst y.left q'.left)), fun {a'} e ↦ ?_⟩
  subst e
  refine oPts_ext ?_
  have h2 : (lpt (k ≫ a) x).left = pullback.snd y.left q'.left := by
    refine pullback.hom_ext ?_ ?_
    · exact lpt_left_fst (k ≫ a) x
    · refine (Over.w (lpt (k ≫ a) x)).trans ?_
      change pullback.fst y.left q'.left ≫ a.left = pullback.snd y.left q'.left ≫ pullback.snd X.hom P.hom
      rw [← hq, ← hy, pullback.condition_assoc]
  have h3 : (qPt q' (k ≫ a) x).left = (lpt (k ≫ a) x).left ≫ q'.left := rfl
  rw [pullO_left, h3, h2]
  exact pullback.condition

variable (hq : ∀ ⦃Z : Over S⦄ (a b : Z ⟶ P) (x x' : Z ⟶ X), qPt q' a x = qPt q' a x' → qPt q' b x = qPt q' b x')

include hq in
/-- The identification of the points of `Y'` over `a` and over `b`. -/
lemma exists_tr [Flat q'.left] [Surjective q'.left] [QuasiCompact q'.left] (a b : Z ⟶ P) (y : OPts Y' a) :
    ∃ y₁ : OPts Y' b, ∀ ⦃Z' : Over S⦄ (k : Z' ⟶ Z) {a' b' : Z' ⟶ P} (e : k ≫ a = a') (e' : k ≫ b = b') (x : Z' ⟶ X),
      pullO k e y = qPt q' a' x → pullO k e' y₁ = qPt q' b' x := by
  obtain ⟨Z₁, k, x, _, _, _, hk⟩ := exists_qPt_eq q' a y
  have hk := hk (a' := k ≫ a) rfl
  have : EffectiveEpi k.left := inferInstance
  -- descent
  have hd : ∀ {T : Scheme.{u}} (g₁ g₂ : T ⟶ Z₁.left), g₁ ≫ k.left = g₂ ≫ k.left →
      g₁ ≫ (qPt q' (k ≫ b) x).left = g₂ ≫ (qPt q' (k ≫ b) x).left := by
    intro T g₁ g₂ hg
    let T' : Over S := Over.mk (g₁ ≫ Z₁.hom)
    have hw : g₂ ≫ Z₁.hom = g₁ ≫ Z₁.hom := by rw [← Over.w k, reassoc_of% hg]
    let m₁ : T' ⟶ Z₁ := Over.homMk g₁
    let m₂ : T' ⟶ Z₁ := Over.homMk g₂ hw
    have hm : m₁ ≫ k = m₂ ≫ k := Over.OverMorphism.ext hg
    have e₂ (c : Z ⟶ P) : m₂ ≫ k ≫ c = m₁ ≫ k ≫ c := by rw [← Category.assoc, ← hm, Category.assoc]
    have h1 : qPt q' (m₁ ≫ k ≫ a) (m₁ ≫ x) = qPt q' (m₁ ≫ k ≫ a) (m₂ ≫ x) := by
      rw [qPt_comp q' (k ≫ a) x m₁ rfl, qPt_comp q' (k ≫ a) x m₂ (e₂ a), ← hk, pullO_pullO, pullO_pullO, pullO_congr hm]
    have h2 := hq _ (m₁ ≫ k ≫ b) _ _ h1
    rw [qPt_comp q' (k ≫ b) x m₁ rfl, qPt_comp q' (k ≫ b) x m₂ (e₂ b)] at h2
    exact congr(($h2).left)
  let f : Z.left ⟶ Y'.left := EffectiveEpi.desc k.left (qPt q' (k ≫ b) x).left hd
  have hf : k.left ≫ f = (qPt q' (k ≫ b) x).left := EffectiveEpi.fac k.left _ hd
  have hfw : f ≫ Y'.hom = b.left := by
    rw [← cancel_epi k.left, reassoc_of% hf]
    exact Over.w (qPt q' (k ≫ b) x)
  let y₁ : OPts Y' b := Over.homMk f hfw
  have hy₁ : pullO k rfl y₁ = qPt q' (k ≫ b) x := oPts_ext hf
  refine ⟨y₁, fun Z' k' a' b' e e' x' hx' ↦ ?_⟩
  subst e e'
  -- a common refinement
  let W : Over S := Over.mk (pullback.snd k.left k'.left ≫ Z'.hom)
  let m' : W ⟶ Z' := Over.homMk (pullback.snd k.left k'.left)
  let m : W ⟶ Z₁ := Over.homMk (pullback.fst k.left k'.left) (by
    change pullback.fst k.left k'.left ≫ Z₁.hom = pullback.snd k.left k'.left ≫ Z'.hom
    rw [← Over.w k, ← Over.w k', pullback.condition_assoc])
  have hm : m ≫ k = m' ≫ k' := Over.OverMorphism.ext pullback.condition
  have e₂ (c : Z ⟶ P) : m ≫ k ≫ c = m' ≫ k' ≫ c := by rw [← Category.assoc, hm, Category.assoc]
  have h1 : qPt q' (m' ≫ k' ≫ a) (m ≫ x) = qPt q' (m' ≫ k' ≫ a) (m' ≫ x') := by
    rw [qPt_comp q' (k ≫ a) x m (e₂ a), qPt_comp q' (k' ≫ a) x' m' rfl, ← hk, ← hx', pullO_pullO, pullO_pullO, pullO_congr hm]
  have h2 := hq _ (m' ≫ k' ≫ b) _ _ h1
  rw [qPt_comp q' (k ≫ b) x m (e₂ b), qPt_comp q' (k' ≫ b) x' m' rfl, ← hy₁, pullO_pullO, pullO_congr hm] at h2
  have i1 : Flat m'.left := inferInstanceAs (Flat (pullback.snd k.left k'.left))
  have i2 : Surjective m'.left := inferInstanceAs (Surjective (pullback.snd k.left k'.left))
  have i3 : QuasiCompact m'.left := inferInstanceAs (QuasiCompact (pullback.snd k.left k'.left))
  refine oPts_ext_of_fpqc m' rfl ?_
  rw [pullO_pullO, ← h2]

include hq in
/-- A quotient over `P` defines a descent datum. -/
theorem exists_objDescent_of_quotient [Flat q'.left] [Surjective q'.left] [QuasiCompact q'.left] :
    ∃ D : ObjDescent Y', ∀ ⦃Z : Over S⦄ (a b : Z ⟶ P) (x : Z ⟶ X), D.tr a b (qPt q' a x) = qPt q' b x := by
  choose tr htr using fun (Z : Over S) (a b : Z ⟶ P) (y : OPts Y' a) ↦ exists_tr q' hq a b y
  have hid {Z : Over S} {a : Z ⟶ P} (y : OPts Y' a) : pullO (𝟙 Z) (Category.id_comp a) y = y := pullO_id _ _
  refine ⟨⟨fun {Z} a b ↦ tr Z a b, fun {Z Z' a b a' b'} h e e' y ↦ ?_, fun {Z} a b c y ↦ ?_, fun {Z} a y ↦ ?_⟩, fun Z a b x ↦ ?_⟩
  · subst e e'
    obtain ⟨Z₁, k, x, _, _, _, hk⟩ := exists_qPt_eq q' (h ≫ a) (pullO h rfl y)
    refine oPts_ext_of_fpqc k (a' := k ≫ h ≫ b) rfl ?_
    have h1 := htr Z' (h ≫ a) (h ≫ b) (pullO h rfl y) k rfl rfl x (hk rfl)
    have h2 := htr Z a b y (k ≫ h) (a' := k ≫ h ≫ a) (b' := k ≫ h ≫ b) (Category.assoc _ _ _) (Category.assoc _ _ _) x
      (by rw [← hk rfl, pullO_pullO])
    rw [h1, ← h2, pullO_pullO]
  · obtain ⟨Z₁, k, x, _, _, _, hk⟩ := exists_qPt_eq q' a y
    refine oPts_ext_of_fpqc k (a' := k ≫ c) rfl ?_
    have h1 := htr Z a b y k (a' := k ≫ a) (b' := k ≫ b) rfl rfl x (hk rfl)
    have h2 := htr Z b c _ k (a' := k ≫ b) (b' := k ≫ c) rfl rfl x h1
    have h3 := htr Z a c y k (a' := k ≫ a) (b' := k ≫ c) rfl rfl x (hk rfl)
    rw [h2, h3]
  · obtain ⟨Z₁, k, x, _, _, _, hk⟩ := exists_qPt_eq q' a y
    refine oPts_ext_of_fpqc k (a' := k ≫ a) rfl ?_
    rw [htr Z a a y k (a' := k ≫ a) (b' := k ≫ a) rfl rfl x (hk rfl), hk rfl]
  · have h1 := htr Z a b (qPt q' a x) (𝟙 Z) (Category.id_comp a) (Category.id_comp b) x (hid _)
    rw [hid] at h1
    exact h1

end Tr

section Object

variable {Y : Over S} (e : (Over.pullback P.hom).obj Y ≅ Y')

lemma lpt_map (a : Z ⟶ P) (x : Z ⟶ X) (q : X ⟶ Y) : lpt a x ≫ (Over.pullback P.hom).map q = lpt a (x ≫ q) := by
  refine oPts_ext (pullback.hom_ext ?_ ?_)
  · have h1 := (isPullback_pullback_map_left P.hom q).w
    refine Eq.trans ?_ (lpt_left_fst a (x ≫ q)).symm
    refine (Category.assoc _ _ _).trans ((congrArg ((lpt a x).left ≫ ·) h1.symm).trans ?_)
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ q.left) (lpt_left_fst a x))
  · exact (Over.w (lpt a x ≫ (Over.pullback P.hom).map q)).trans (Over.w (lpt a (x ≫ q))).symm

/-- The points of `X_P` over `a` are the points of `X`. -/
lemma bijective_lpt (a : Z ⟶ P) : Function.Bijective (lpt (X := X) a) := by
  refine ⟨fun x x' h ↦ Over.OverMorphism.ext ?_, fun z ↦ ?_⟩
  · rw [← lpt_left_fst a x, ← lpt_left_fst a x', h]
  · have hz : z.left ≫ pullback.snd X.hom P.hom = a.left := Over.w z
    refine ⟨Over.homMk (z.left ≫ pullback.fst X.hom P.hom) ?_, oPts_ext (pullback.hom_ext ?_ ?_)⟩
    · have h1 : a.left ≫ P.hom = Z.hom := Over.w a
      rw [Category.assoc, pullback.condition, reassoc_of% hz, h1]
    · exact lpt_left_fst a _
    · exact (Over.w (lpt a _)).trans hz.symm

/-- The points of `Y` are the points of `Y'` over `a`. -/
noncomputable def ptsO (a : Z ⟶ P) : (Z ⟶ Y) ≃ OPts Y' a := (Equiv.ofBijective _ (bijective_lpt (X := Y) a)).trans e.homToEquiv

lemma ptsO_apply (a : Z ⟶ P) (y : Z ⟶ Y) : ptsO e a y = lpt a y ≫ e.hom := rfl

lemma ptsO_comp (a : Z ⟶ P) (k : Z' ⟶ Z) (y : Z ⟶ Y) {a' : Z' ⟶ P} (ha : k ≫ a = a') :
    ptsO e a' (k ≫ y) = pullO k ha (ptsO e a y) := qPt_comp e.hom a y k ha

/-- The universal point of `X_P`. -/
lemma lpt_univ (X : Over S) : (lpt (P := P) (Z := (Over.map P.hom).obj ((Over.pullback P.hom).obj X))
    (Over.homMk ((Over.pullback P.hom).obj X).hom rfl) (Over.homMk (pullback.fst X.hom P.hom) pullback.condition)).left = 𝟙 _ :=
  pullback.hom_ext ((lpt_left_fst _ _).trans (Category.id_comp _).symm) ((pullback.lift_snd _ _ _).trans (Category.id_comp _).symm)

/-- Let `P ⟶ S` have sections locally for the fpqc topology, and let `q' : X_P ⟶ Y'` be faithfully flat and quasi-compact, with `Y'`
affine over `P`. If the relation on the points of `X` defined by `q'` does not depend on the map to `P`, then `q'` is the base change of
a morphism `q : X ⟶ Y`, with `Y` affine over `S`. -/
theorem exists_over_quotient (hP : HasLocalSections P) [IsAffineHom Y'.hom] (q' : (Over.pullback P.hom).obj X ⟶ Y') [Flat q'.left]
    [Surjective q'.left] [QuasiCompact q'.left]
    (hq : ∀ ⦃Z : Over S⦄ (a b : Z ⟶ P) (x x' : Z ⟶ X), qPt q' a x = qPt q' a x' → qPt q' b x = qPt q' b x') :
    ∃ (Y : Over S) (e : (Over.pullback P.hom).obj Y ≅ Y') (q : X ⟶ Y), IsAffineHom Y.hom ∧ (Over.pullback P.hom).map q ≫ e.hom = q' := by
  obtain ⟨D, hD⟩ := exists_objDescent_of_quotient q' hq
  obtain ⟨Y, e, hY, he⟩ := D.exists_over hP
  let val {Z : Over S} (t : Z ⟶ X) (a : Z ⟶ P) : Z ⟶ Y := (ptsO e a).symm (qPt q' a t)
  have hval {Z : Over S} (t : Z ⟶ X) (a : Z ⟶ P) : ptsO e a (val t a) = qPt q' a t := Equiv.apply_symm_apply _ _
  have hind {Z : Over S} (t : Z ⟶ X) (a b : Z ⟶ P) : val t a = val t b := by
    refine (ptsO e b).injective ?_
    rw [hval, ptsO_apply, ← he a b, ← ptsO_apply, hval, hD]
  have hnat {Z Z' : Over S} (t : Z ⟶ X) (a : Z ⟶ P) (k : Z' ⟶ Z) : k ≫ val t a = val (k ≫ t) (k ≫ a) := by
    refine (ptsO e (k ≫ a)).injective ?_
    rw [hval, ptsO_comp e a k _ rfl, hval, qPt_comp q' a t k rfl]
  let R : Sieve X := (Sieve.generate (Presieve.singleton (toUnit P))).pullback (toUnit X)
  have hR : R ∈ SGA.SGA1.ExposeXI.fpqc S X := GrothendieckTopology.pullback_stable _ _ hP.generate_mem
  have hfac {T : Over S} (f : T ⟶ X) (hf : R f) : Nonempty (T ⟶ P) := by
    obtain ⟨W, g, _, ⟨rfl⟩, -⟩ := hf
    exact ⟨g⟩
  let fam : Presieve.FamilyOfElements (yoneda.obj Y) R.arrows := fun Z f hf ↦ val f (hfac f hf).some
  have hfam : fam.Compatible := (Presieve.compatible_iff_sieveCompatible fam).mpr fun Z Z' f g hf ↦ by
    change val (g ≫ f) _ = g ≫ val f _
    rw [hnat]
    exact hind _ _ _
  obtain ⟨q, hq', -⟩ := isSheaf_yoneda Y R hR fam hfam
  have hqv {Z : Over S} (t : Z ⟶ X) (a : Z ⟶ P) : t ≫ q = val t a :=
    (hq' t ⟨P, a, toUnit P, Presieve.singleton_self _, toUnit_unique _ _⟩).trans (hind _ _ _)
  refine ⟨Y, e, q, hY, ?_⟩
  let a : (Over.map P.hom).obj ((Over.pullback P.hom).obj X) ⟶ P := Over.homMk ((Over.pullback P.hom).obj X).hom rfl
  let t : (Over.map P.hom).obj ((Over.pullback P.hom).obj X) ⟶ X := Over.homMk (pullback.fst X.hom P.hom) pullback.condition
  have h1 : lpt a t ≫ (Over.pullback P.hom).map q ≫ e.hom = lpt a t ≫ q' := by
    rw [← Category.assoc, lpt_map, hqv t a]
    exact hval t a
  have h2 := congr(($h1).left)
  ext1
  have hu : (lpt a t).left = 𝟙 _ := lpt_univ X
  rw [Over.comp_left, Over.comp_left _ _ _ (lpt a t) q', hu] at h2
  exact (Category.id_comp _).symm.trans (h2.trans (Category.id_comp _))

end Object

section Local

/-- A property of morphisms which is local for the fpqc topology on the target can be checked on a morphism which has sections locally
for the fpqc topology. -/
theorem of_hasLocalSections {p : MorphismProperty Scheme.{u}} [IsZariskiLocalAtTarget p] [p.IsStableUnderBaseChange]
    [p.DescendsAlong (@Surjective ⊓ @Flat ⊓ @QuasiCompact)] (hP : HasLocalSections P) {X Y : Over S} (u : X ⟶ Y)
    (h : p ((Over.pullback P.hom).map u).left) : p u.left := by
  refine of_fpqc_local u fun s ↦ ?_
  obtain ⟨U, B, f, σ, hs, h1, h2, h3, hσ⟩ := hP s
  refine ⟨U, B, f, hs, h1, h2, h3, ?_⟩
  rw [← hσ]
  let m : pullback Y.hom (σ ≫ P.hom) ⟶ pullback Y.hom P.hom :=
    pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ σ) (by rw [Category.assoc, pullback.condition])
  have hm : m ≫ pullback.fst Y.hom P.hom = pullback.fst Y.hom (σ ≫ P.hom) := pullback.lift_fst _ _ _
  have hu := isPullback_pullback_map_left (σ ≫ P.hom) u
  rw [← hm] at hu
  exact MorphismProperty.of_isPullback (hu.of_right' (isPullback_pullback_map_left P.hom u)) h

end Local

section Group

variable {H : Grp (Over S)} {A : Grp (Over P.left)}

lemma lpt_eq_leftPoints (a : Z ⟶ P) (x : Z ⟶ H.X) : lpt a x = leftPoints H a x := by
  refine (GroupScheme.pointsMulEquiv P.hom H.X (overLeft a)).injective ?_
  refine Eq.trans ?_ (MulEquiv.apply_symm_apply (GroupScheme.pointsMulEquiv P.hom H.X (overLeft a)) _).symm
  ext1
  rw [GroupScheme.pointsMulEquiv_apply_left, lpt_left_fst]
  exact (Category.id_comp _).symm

variable (q' : (GroupScheme.baseChange P.hom).obj H ⟶ A)

/-- The morphism of `P`-schemes underlying a homomorphism. -/
noncomputable def homX : (Over.pullback P.hom).obj H.X ⟶ A.X := q'.hom.hom

/-- The image in `A` of a point of `H`, as a homomorphism. -/
noncomputable def qHom (a : Z ⟶ P) : (Z ⟶ H.X) →* PtsOver A a where
  toFun x := leftPoints H a x ≫ q'.hom.hom
  map_one' := by
    rw [map_one]
    exact MonObj.one_comp (M := ((GroupScheme.baseChange P.hom).obj H).X) (N := A.X) q'.hom.hom
  map_mul' x y := by
    rw [map_mul]
    exact MonObj.mul_comp (M := ((GroupScheme.baseChange P.hom).obj H).X) (N := A.X) _ _ q'.hom.hom

lemma qHom_apply (a : Z ⟶ P) (x : Z ⟶ H.X) : qHom q' a x = leftPoints H a x ≫ q'.hom.hom := rfl

lemma qHom_eq_qPt (a : Z ⟶ P) (x : Z ⟶ H.X) : qHom q' a x = qPt (homX q') a x := by
  exact congrArg (· ≫ homX q') (lpt_eq_leftPoints a x).symm

/-- Let `P ⟶ S` have sections locally for the fpqc topology, and let `q' : H_P ⟶ A` be a faithfully flat and quasi-compact homomorphism
of group schemes, with `A` affine over `P`. If the condition "`x` is in the kernel of `q'`" on the points of `H` does not depend on the
map to `P`, then `q'` is the base change of a homomorphism `q : H ⟶ H'`, with `H'` affine over `S`. -/
theorem exists_grp_quotient (hP : HasLocalSections P) [IsAffineHom A.X.hom] [Flat (homX q').left]
    [Surjective (homX q').left] [QuasiCompact (homX q').left]
    (hq : ∀ ⦃Z : Over S⦄ (a b : Z ⟶ P) (x : Z ⟶ H.X), qHom q' a x = 1 → qHom q' b x = 1) :
    ∃ (H' : Grp (Over S)) (e : (GroupScheme.baseChange P.hom).obj H' ≅ A) (q : H ⟶ H'), IsAffineHom H'.X.hom ∧
      (GroupScheme.baseChange P.hom).map q ≫ e.hom = q' := by
  have hq₂ ⦃Z : Over S⦄ (a b : Z ⟶ P) (x x' : Z ⟶ H.X) (h : qPt (homX q') a x =
      qPt (homX q') a x') :
      qPt (homX q') b x = qPt (homX q') b x' := by
    rw [← qHom_eq_qPt, ← qHom_eq_qPt, ← div_eq_one, ← map_div] at h ⊢
    exact hq a b _ h
  obtain ⟨D, hD⟩ := exists_objDescent_of_quotient (homX q') hq₂
  have hD' ⦃Z : Over S⦄ (a b : Z ⟶ P) (x : Z ⟶ H.X) : D.tr a b (qHom q' a x) = qHom q' b x := by
    rw [qHom_eq_qPt, qHom_eq_qPt]
    exact hD a b x
  have hmul ⦃Z : Over S⦄ (a b : Z ⟶ P) (y₁ y₂ : PtsOver A a) : (show PtsOver A b from D.tr a b (y₁ * y₂)) =
      (show PtsOver A b from D.tr a b y₁) * (show PtsOver A b from D.tr a b y₂) := by
    obtain ⟨Z₁, k₁, x₁, i1, i2, i3, hk₁⟩ := exists_qPt_eq (homX q') a y₁
    obtain ⟨Z₂, k₂, x₂, j1, j2, j3, hk₂⟩ := exists_qPt_eq (homX q') (k₁ ≫ a)
      (pull (G' := A) k₁ (rfl : k₁ ≫ a = k₁ ≫ a) y₂)
    have hk₁ := hk₁ (a' := k₁ ≫ a) rfl
    have hk₂ := hk₂ (a' := k₂ ≫ k₁ ≫ a) rfl
    let k : Z₂ ⟶ Z := k₂ ≫ k₁
    have f1 : Flat k.left := inferInstanceAs (Flat (k₂.left ≫ k₁.left))
    have f2 : Surjective k.left := inferInstanceAs (Surjective (k₂.left ≫ k₁.left))
    have f3 : QuasiCompact k.left := inferInstanceAs (QuasiCompact (k₂.left ≫ k₁.left))
    have h1 : pull (G' := A) k (a' := k₂ ≫ k₁ ≫ a) (Category.assoc _ _ _) y₁ = qHom q' _ (k₂ ≫ x₁) := by
      rw [qHom_eq_qPt, qPt_comp (homX q') (k₁ ≫ a) x₁ k₂ rfl, ← hk₁]
      exact (pull_pull k₁ rfl k₂ rfl y₁).symm
    have h2 : pull (G' := A) k (a' := k₂ ≫ k₁ ≫ a) (Category.assoc _ _ _) y₂ = qHom q' _ x₂ := by
      rw [qHom_eq_qPt, ← hk₂]
      exact (pull_pull k₁ rfl k₂ rfl y₂).symm
    have key (y : PtsOver A a) (x : Z₂ ⟶ H.X) (h : pull (G' := A) k (a' := k₂ ≫ k₁ ≫ a) (Category.assoc _ _ _) y = qHom q' _ x) :
        pull (G' := A) k (a' := k₂ ≫ k₁ ≫ b) (Category.assoc _ _ _) (show PtsOver A b from D.tr a b y) = qHom q' _ x := by
      refine (D.tr_pull k (Category.assoc k₂ k₁ a) (Category.assoc k₂ k₁ b) y).symm.trans ?_
      exact (congrArg (D.tr (k₂ ≫ k₁ ≫ a) (k₂ ≫ k₁ ≫ b)) h).trans (hD' _ _ x)
    refine oPts_ext_of_fpqc (Y' := A.X) k (a' := k₂ ≫ k₁ ≫ b) (Category.assoc _ _ _) ?_
    refine (key (y₁ * y₂) ((k₂ ≫ x₁) * x₂) (by rw [map_mul, h1, h2, map_mul])).trans ?_
    have h3 := map_mul (pull (G' := A) k (a' := k₂ ≫ k₁ ≫ b) (Category.assoc _ _ _)) (show PtsOver A b from D.tr a b y₁)
      (show PtsOver A b from D.tr a b y₂)
    refine Eq.trans ?_ h3.symm
    rw [key y₁ _ h1, key y₂ _ h2, map_mul]
  let D' : GroupDescent A :=
    { tr := fun a b ↦ MonoidHom.mk' (fun y ↦ D.tr a b y) (hmul a b)
      tr_pull := fun h e e' x ↦ D.tr_pull h e e' x
      tr_tr := fun a b c x ↦ D.tr_tr a b c x
      tr_self := fun a x ↦ D.tr_self a x }
  obtain ⟨H', e, hH', he⟩ := D'.exists_grp hP
  let ptsG {Z : Over S} (a : Z ⟶ P) : (Z ⟶ H'.X) ≃* PtsOver A a := (leftPoints H' a).trans (postcompMulEquiv e (overLeft a))
  have hptsG {Z Z' : Over S} (a : Z ⟶ P) (k : Z' ⟶ Z) (y : Z ⟶ H'.X) : ptsG (k ≫ a) (k ≫ y) = pull k rfl (ptsG a y) := by
    change leftPoints H' (k ≫ a) (k ≫ y) ≫ e.hom.hom.hom = _
    rw [leftPoints_comp]
    exact Category.assoc _ _ _
  have hind {Z : Over S} (a b : Z ⟶ P) (t : Z ⟶ H.X) : (ptsG a).symm (qHom q' a t) = (ptsG b).symm (qHom q' b t) := by
    refine (ptsG b).injective ?_
    rw [MulEquiv.apply_symm_apply]
    have h1 := he a b ((ptsG a).symm (qHom q' a t))
    have h2 : leftPoints H' a ((ptsG a).symm (qHom q' a t)) ≫ e.hom.hom.hom = qHom q' a t :=
      MulEquiv.apply_symm_apply (ptsG a) _
    refine Eq.trans ?_ (hD' a b t)
    refine h1.symm.trans ?_
    rw [h2]
    rfl
  let φ : HomSections H H' P := HomSections.mk' (fun _ a t ↦ (ptsG a).symm (qHom q' a t)) (fun _ a t t' ↦ by rw [map_mul, map_mul])
    fun Z Z' a k t ↦ by
      refine (ptsG (k ≫ a)).injective ?_
      rw [MulEquiv.apply_symm_apply, hptsG, MulEquiv.apply_symm_apply, qHom_apply, qHom_apply, leftPoints_comp]
      exact Category.assoc _ _ _
  obtain ⟨q, hq'⟩ := exists_sectionOf_eq hP φ (HomSections.ext_app fun Z f t ↦ hind (f ≫ fst P P) (f ≫ snd P P) t)
  refine ⟨H', e, q, hH', Grp.hom_ext _ _ (Over.OverMorphism.ext ?_)⟩
  let a : (Over.map P.hom).obj ((Over.pullback P.hom).obj H.X) ⟶ P := Over.homMk ((Over.pullback P.hom).obj H.X).hom rfl
  let t : (Over.map P.hom).obj ((Over.pullback P.hom).obj H.X) ⟶ H.X := Over.homMk (pullback.fst H.X.hom P.hom) pullback.condition
  have h0 : t ≫ q.hom.hom = (ptsG a).symm (qHom q' a t) := congrArg (fun χ : HomSections H H' P ↦ χ.app a t) hq'
  let eX : (Over.pullback P.hom).obj H'.X ⟶ A.X := homX e.hom
  have h1 : lpt a t ≫ (Over.pullback P.hom).map q.hom.hom ≫ eX = lpt a t ≫ homX q' := by
    rw [← Category.assoc, lpt_map, h0]
    refine (congrArg (· ≫ eX) (lpt_eq_leftPoints a _)).trans ?_
    refine (MulEquiv.apply_symm_apply (ptsG a) (qHom q' a t)).trans ?_
    exact qHom_eq_qPt q' a t
  have h2 := congr(($h1).left)
  have hu : (lpt a t).left = 𝟙 _ := lpt_univ H.X
  rw [Over.comp_left, Over.comp_left _ _ _ (lpt a t) (homX q'), hu] at h2
  exact (Category.id_comp _).symm.trans (h2.trans (Category.id_comp _))

end Group

end SGA.SGA3.ExposeX
