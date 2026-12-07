/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.GroupScheme.AgreementNear
import SGA.SGA3.ExposeIX.TorsionPoints
import SGA.SGA3.ExposeIX.TrivialActions

/-!
# Homomorphisms which agree over a scheme `P` over `S`

Let `u, v : H ⟶ G` be homomorphisms of group schemes over `S`.

* `AgreeOver u v P`: `u` and `v` have the same values on all points with values in `P`-schemes. This is the same as `u_P = v_P`
  (`agreeOver_iff`).
* `CentralOver u P`: over `P`, the values of `u` commute with all points of `G`.
* `AgreeOver.of_openCover`: one can check `AgreeOver` on an open cover of `P`.
* `AgreeOver.of_specMap_pow`: SGA 3 IX 3.4 for all powers of an ideal.
* `AgreeOver.of_closedPoint`: over a noetherian local ring, two homomorphisms from a group of multiplicative type and of finite type
  are equal if they agree and are central over the closed point. This is the main step of IX 5.1.
-/

set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open MonObj SGA.SGA3.ExposeVIII SGA.SGA3.ExposeX GroupScheme

namespace SGA.SGA3.ExposeIX

section Definitions

variable {S : Scheme.{u}} {G H : Grp (Over S)} (u v : H ⟶ G)

/-- `u` and `v` have the same values on all points with values in `P`-schemes. -/
def AgreeOver (P : Over S) : Prop :=
  ∀ ⦃T : Over S⦄ (_ : T ⟶ P) (x : T ⟶ H.X), x ≫ u.hom.hom = x ≫ v.hom.hom

/-- Over `P`, the values of `u` commute with all points of `G`. -/
def CentralOver (P : Over S) : Prop :=
  ∀ ⦃T : Over S⦄ (_ : T ⟶ P) (h : T ⟶ H.X) (g : T ⟶ G.X), Commute g (h ≫ u.hom.hom)

variable {u v} {P P' : Over S}

lemma AgreeOver.of_hom (h : AgreeOver u v P) (f : P' ⟶ P) : AgreeOver u v P' := fun _ t x ↦ h (t ≫ f) x

lemma CentralOver.of_hom (h : CentralOver u P) (f : P' ⟶ P) : CentralOver u P' := fun _ t x ↦ h (t ≫ f) x

lemma AgreeOver.symm (h : AgreeOver u v P) : AgreeOver v u P := fun _ t x ↦ (h t x).symm

lemma AgreeOver.centralOver (h : AgreeOver u v P) (hu : CentralOver u P) : CentralOver v P := fun _ t x g ↦ by
  rw [← h t x]
  exact hu t x g

variable (u v) in
/-- `u` and `v` agree over `P` if and only if their base changes to `P` are equal. -/
lemma agreeOver_iff {P : Scheme.{u}} (f : P ⟶ S) :
    AgreeOver u v (Over.mk f) ↔ (GroupScheme.baseChange f).map u = (GroupScheme.baseChange f).map v := by
  constructor
  · intro h
    refine Grp.hom_ext _ _ ?_
    refine (GroupScheme.pointsMulEquiv f G.X _).injective ?_
    have e1 := GroupScheme.pointsMulEquiv_comp_map f u (𝟙 ((Over.pullback f).obj H.X))
    have e2 := GroupScheme.pointsMulEquiv_comp_map f v (𝟙 ((Over.pullback f).obj H.X))
    rw [Category.id_comp] at e1 e2
    exact e1.trans ((h (Over.homMk ((Over.pullback f).obj H.X).hom rfl) _).trans e2.symm)
  · intro h T t x
    refine (leftPoints G t).injective ?_
    rw [← leftPoints_comp_map, ← leftPoints_comp_map]
    exact congr(leftPoints H t x ≫ ($h).hom.hom)

/-- If `u` and `v` agree over `𝟙 S`, they are equal. -/
lemma eq_of_agreeOver {P : Scheme.{u}} {f : P ⟶ S} (s : S ⟶ P) (hs : s ≫ f = 𝟙 S) (h : AgreeOver u v (Over.mk f)) : u = v :=
  Grp.hom_ext _ _ (by
    simpa using h (Over.homMk (H.X.hom ≫ s) (by simp [hs]) : H.X ⟶ Over.mk f) (𝟙 H.X))

lemma agreeOver_of_eq (h : u = v) (P : Over S) : AgreeOver u v P := fun _ _ _ ↦ by rw [h]

/-- One can check `AgreeOver` after base change. -/
lemma agreeOver_baseChange_iff {S' : Scheme.{u}} (f : S' ⟶ S) (P : Over S') :
    AgreeOver ((GroupScheme.baseChange f).map u) ((GroupScheme.baseChange f).map v) P ↔ AgreeOver u v ((Over.map f).obj P) := by
  constructor
  · intro h T t x
    let T' : Over S' := Over.mk (t.left ≫ P.hom)
    let i : (Over.map f).obj T' ⟶ T := Over.homMk (𝟙 _) (by simpa [T'] using (Over.w t).symm)
    let i' : T ⟶ (Over.map f).obj T' := Over.homMk (𝟙 _) (by simpa [T'] using Over.w t)
    have hi : i' ≫ i = 𝟙 T := Over.OverMorphism.ext (Category.id_comp _)
    have h1 := h (Over.homMk t.left rfl : T' ⟶ P) ((GroupScheme.pointsMulEquiv f H.X T').symm (i ≫ x))
    have h2 := congrArg (GroupScheme.pointsMulEquiv f G.X T') h1
    have e1 := GroupScheme.pointsMulEquiv_comp_map f u ((GroupScheme.pointsMulEquiv f H.X T').symm (i ≫ x))
    have e2 := GroupScheme.pointsMulEquiv_comp_map f v ((GroupScheme.pointsMulEquiv f H.X T').symm (i ≫ x))
    rw [MulEquiv.apply_symm_apply] at e1 e2
    have h3 : (i ≫ x) ≫ u.hom.hom = (i ≫ x) ≫ v.hom.hom := e1.symm.trans (h2.trans e2)
    have h4 := congrArg (i' ≫ ·) h3
    simpa only [← Category.assoc, hi, Category.id_comp] using h4
  · intro h T t x
    refine (GroupScheme.pointsMulEquiv f G.X T).injective ?_
    refine (GroupScheme.pointsMulEquiv_comp_map f u x).trans (Eq.trans ?_ (GroupScheme.pointsMulEquiv_comp_map f v x).symm)
    exact h ((Over.map f).map t) _

/-- One can check `CentralOver` after base change. -/
lemma CentralOver.baseChange {S' : Scheme.{u}} (f : S' ⟶ S) {P : Over S'} (h : CentralOver u ((Over.map f).obj P)) :
    CentralOver ((GroupScheme.baseChange f).map u) P := by
  intro T t x g
  have h1 := h ((Over.map f).map t) (GroupScheme.pointsMulEquiv f H.X T x) (GroupScheme.pointsMulEquiv f G.X T g)
  have e1 := GroupScheme.pointsMulEquiv_comp_map f u x
  refine (GroupScheme.pointsMulEquiv f G.X T).injective ?_
  refine (map_mul (GroupScheme.pointsMulEquiv f G.X T) _ _).trans (Eq.trans ?_ (map_mul (GroupScheme.pointsMulEquiv f G.X T) _ _).symm)
  have h2 := h1.eq
  rw [← e1] at h2
  exact h2

/-- `AgreeOver` can be checked on an open cover. -/
lemma AgreeOver.of_openCover (h : ∀ p : P.left, ∃ W : P.left.Opens, p ∈ W ∧ AgreeOver u v (Over.mk (W.ι ≫ P.hom))) :
    AgreeOver u v P := by
  intro T t x
  choose W hW hP using h
  refine Over.OverMorphism.ext ?_
  let 𝒰 : T.left.OpenCover := Scheme.openCoverOfIsOpenCover T.left (fun p ↦ t.left ⁻¹ᵁ W p)
    (TopologicalSpace.IsOpenCover.mk (top_unique fun z _ ↦ TopologicalSpace.Opens.mem_iSup.mpr ⟨t.left z, hW _⟩))
  refine 𝒰.hom_ext _ _ fun p ↦ ?_
  let V := t.left ⁻¹ᵁ W p
  let T' : Over S := Over.mk (V.ι ≫ T.hom)
  let a : T' ⟶ T := Over.homMk V.ι rfl
  let b : T' ⟶ Over.mk ((W p).ι ≫ P.hom) := Over.homMk (t.left ∣_ W p) (by
    change t.left ∣_ W p ≫ (W p).ι ≫ P.hom = V.ι ≫ T.hom
    rw [← Category.assoc, morphismRestrict_ι, Category.assoc, Over.w])
  have := congr(($(hP p b (a ≫ x))).left)
  rw [Category.assoc, Category.assoc] at this
  exact this

/-- `AgreeOver` descends along faithfully flat and quasi-compact morphisms. -/
lemma AgreeOver.of_fpqc (f : P' ⟶ P) [Flat f.left] [Surjective f.left] [QuasiCompact f.left] (h : AgreeOver u v P') :
    AgreeOver u v P := by
  intro T t x
  have hsq := IsPullback.of_hasPullback t f
  have hsql : IsPullback (pullback.fst t f).left (pullback.snd t f).left t.left f.left := hsq.map (Over.forget S)
  have h1 : Flat (pullback.fst t f).left := MorphismProperty.of_isPullback (P := @Flat) hsql.flip ‹_›
  have h2 : Surjective (pullback.fst t f).left := MorphismProperty.of_isPullback (P := @Surjective) hsql.flip ‹_›
  have h3 : QuasiCompact (pullback.fst t f).left := MorphismProperty.of_isPullback (P := @QuasiCompact) hsql.flip ‹_›
  have := epi_of_fpqc (pullback.fst t f)
  rw [← cancel_epi (pullback.fst t f), ← Category.assoc, ← Category.assoc]
  exact h (pullback.snd t f) _

end Definitions

section Affine

variable {R : Type u} [CommRing R] {H G : Grp (Over (Spec (.of R)))} {u v : H ⟶ G}

lemma isCentralHom_iff : IsCentralHom u ↔ CentralOver u (𝟙_ _) :=
  ⟨fun h _ _ x g ↦ h x g, fun h T x g ↦ h (toUnit T) x g⟩

/-- IX.3.4: let `H` be a group of multiplicative type over `Spec R`, `J` an ideal, and `u, v : H ⟶ G` two homomorphisms which agree over
`Spec (R / J)`, and which are central over `Spec (R / J)`. They agree over `Spec (R / J ^ n)` for all `n`. -/
theorem AgreeOver.of_pow (hH : IsMultiplicativeType H) (J : Ideal R) (huv : AgreeOver u v (closedOver J))
    (hu : CentralOver u (closedOver J)) (n : ℕ) : AgreeOver u v (closedOver (J ^ n)) := by
  let R' := R ⧸ J ^ n
  let J' : Ideal R' := J.map (Ideal.Quotient.mk (J ^ n))
  have hJ' : IsNilpotent J' := ⟨n, by
    rw [← Ideal.map_pow, Ideal.map_quotient_self]
    rfl⟩
  -- points over `R' / J'` are points over `R / J`
  let j : R ⧸ J →+* R' ⧸ J' := Ideal.quotientMap J' (Ideal.Quotient.mk (J ^ n)) Ideal.le_comap_map
  let f : Spec (.of R') ⟶ Spec (.of R) := specBase R R'
  let c : (Over.map f).obj (closedOver J') ⟶ closedOver J := Over.homMk (Spec.map (CommRingCat.ofHom j)) (by
    change Spec.map _ ≫ Spec.map _ = Spec.map _ ≫ Spec.map _
    rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
    congr 2)
  refine (agreeOver_iff u v f).mpr ?_
  have h1 : AgreeOver ((GroupScheme.baseChange f).map u) ((GroupScheme.baseChange f).map v) (closedOver J') :=
    (agreeOver_baseChange_iff f _).mpr (huv.of_hom c)
  have h2 : CentralOver ((GroupScheme.baseChange f).map u) (closedOver J') := (hu.of_hom c).baseChange f
  refine eq_of_isCentralHom (hH.baseChange f) hJ' ?_ ((agreeOver_iff _ _ _).mp h1)
  exact isCentralHom_of_closed (hH.baseChange f) _ hJ' fun T t g x ↦ h2 t g x

end Affine

end SGA.SGA3.ExposeIX
