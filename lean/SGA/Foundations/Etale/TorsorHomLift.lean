/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Etale.InverseImageCompact
import SGA.Foundations.Etale.SectionMapSheafify
import SGA.Foundations.Etale.LocalAcyclicityConstant
import SGA.Foundations.Etale.TorsorHomSheafEtale

/-!
# Lifting a map between the inverse images of two torsors

Let `m : T' ⟶ T` be a morphism of schemes. Let `P` and `Q` be torsors on `T`, and `P'` a torsor on `T'` which is the inverse image of both.

* `existsUnique_section_of_cover`, `section_eq_of_local`: gluing of sections of an étale sheaf.
* `SectionMap.pushSquare`: the direct image of a map of sections, for a commutative square.
* `TorsorHomCompat`: a local map from `P` to `Q` is compatible with the maps to `P'`.
* `exists_section_homSheaf`: `P'` gives a section of the inverse image of the sheaf `Hom(P, Q)`.
* `exists_torsorHomCompat`, `exists_map_eq_of_torsorHomCompat`: if the base change map of `Hom(P, Q)` is an isomorphism, then near each point of the base there is
  exactly one compatible map from `P` to `Q`.
-/

universe u

open CategoryTheory Limits Opposite

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace AlgebraicGeometry.Scheme

section Glue

/-- Sections over an étale covering, which agree on the fibre products, come from exactly one section. -/
theorem existsUnique_section_of_cover {X : Scheme.{u}} (A : Sheaf X.smallEtaleTopology (Type u)) (V : X.Etale) {ι : Type*} (W : ι → X.Etale)
    (a : ∀ i, W i ⟶ V) (hcov : ∀ v : V.left, ∃ (i : ι) (w : (W i).left), (a i).left w = v) (s : ∀ i, A.obj.obj (op (W i)))
    (hs : ∀ (i j : ι) (Z : X.Etale) (p : Z ⟶ W i) (q : Z ⟶ W j), p ≫ a i = q ≫ a j → A.obj.map p.op (s i) = A.obj.map q.op (s j)) :
    ∃! x : A.obj.obj (op V), ∀ i, A.obj.map (a i).op x = s i := by
  have hA := (isSheaf_iff_isSheaf_of_type _ _).1 A.property
  have hR : Sieve.ofArrows W a ∈ X.smallEtaleTopology V := (mem_smallEtaleTopology_iff _ _).2 fun v ↦ by
    obtain ⟨i, w, hw⟩ := hcov v
    exact ⟨W i, a i, w, Sieve.ofArrows_mk W a i, hw⟩
  exact (Presieve.isSheafFor_arrows_iff _ _).1 ((Presieve.isSheafFor_iff_generate _).2 (hA _ hR)) s hs

/-- Two sections which agree near each point are equal. -/
lemma section_eq_of_local {X : Scheme.{u}} (A : Sheaf X.smallEtaleTopology (Type u)) {V : X.Etale} {x y : A.obj.obj (op V)}
    (h : ∀ v : V.left, ∃ (W : X.Etale) (a : W ⟶ V) (w : W.left), a.left w = v ∧ A.obj.map a.op x = A.obj.map a.op y) : x = y :=
  eq_of_etaleAgreementLocus_eq_univ fun v ↦ by
    obtain ⟨W, a, w, hw, e⟩ := h v
    exact ⟨W, a, w, e, hw⟩

end Glue

section Lift

variable {T T' : Scheme.{u}} {m : T' ⟶ T}

lemma Etale.comp_hom_eq {W : T.Etale} {V V' : T'.Etale} {k : V.left ⟶ W.left} (a : V' ⟶ V) (hk : k ≫ W.hom = V.hom ≫ m) :
    (a.left ≫ k) ≫ W.hom = V'.hom ≫ m := by
  have h₁ : a.left ≫ V.hom = V'.hom := MorphismProperty.Over.w a
  rw [Category.assoc, hk, reassoc_of% h₁]

/-- A map `k : V ⟶ W` over `m` lifts near `v` to an étale `W₁ ⟶ W` with a point over `k v`. -/
lemma Etale.exists_lift_of_apply_eq {W W₁ : T.Etale} {V : T'.Etale} (k : V.left ⟶ W.left) (hk : k ≫ W.hom = V.hom ≫ m) (b : W₁ ⟶ W) (v : V.left)
    (w : W₁.left) (hw : b.left w = k v) : ∃ (V₁ : T'.Etale) (a : V₁ ⟶ V) (k₁ : V₁.left ⟶ W₁.left) (v₁ : V₁.left),
      k₁ ≫ W₁.hom = V₁.hom ≫ m ∧ k₁ ≫ b.left = a.left ≫ k ∧ a.left v₁ = v ∧ k₁ v₁ = w := by
  have hV : Etale V.hom := V.prop
  have hb : Etale b.left := etale_etaleHom_left b
  obtain ⟨z, hz₁, hz₂⟩ := Pullback.exists_preimage_pullback (f := k) (g := b.left) v w hw.symm
  let V₁ : T'.Etale := Etale.mk (pullback.fst k b.left ≫ V.hom)
  refine ⟨V₁, MorphismProperty.Over.homMk (pullback.fst k b.left) rfl, pullback.snd k b.left, z, ?_, pullback.condition.symm, hz₁, hz₂⟩
  have h₁ : b.left ≫ W.hom = W₁.hom := MorphismProperty.Over.w b
  change pullback.snd k b.left ≫ W₁.hom = (pullback.fst k b.left ≫ V.hom) ≫ m
  rw [← h₁, ← pullback.condition_assoc, hk, Category.assoc]

/-- The map to a fibre product of étale schemes. -/
def Etale.overProdLift {W₁ W₂ : T.Etale} {V : T'.Etale} (k₁ : V.left ⟶ W₁.left) (hk₁ : k₁ ≫ W₁.hom = V.hom ≫ m) (k₂ : V.left ⟶ W₂.left)
    (hk₂ : k₂ ≫ W₂.hom = V.hom ≫ m) : V.left ⟶ (Etale.fibreProd W₁ W₂).left :=
  pullback.lift k₁ k₂ (hk₁.trans hk₂.symm)

section

variable {W₁ W₂ : T.Etale} {V : T'.Etale} (k₁ : V.left ⟶ W₁.left) (hk₁ : k₁ ≫ W₁.hom = V.hom ≫ m) (k₂ : V.left ⟶ W₂.left)
    (hk₂ : k₂ ≫ W₂.hom = V.hom ≫ m)

lemma Etale.overProdLift_fst : Etale.overProdLift k₁ hk₁ k₂ hk₂ ≫ (Etale.fibreFst W₁ W₂).left = k₁ := pullback.lift_fst _ _ _

lemma Etale.overProdLift_snd : Etale.overProdLift k₁ hk₁ k₂ hk₂ ≫ (Etale.fibreSnd W₁ W₂).left = k₂ := pullback.lift_snd _ _ _

lemma Etale.overProdLift_hom : Etale.overProdLift k₁ hk₁ k₂ hk₂ ≫ (Etale.fibreProd W₁ W₂).hom = V.hom ≫ m := by
  have h : (Etale.fibreFst W₁ W₂).left ≫ W₁.hom = (Etale.fibreProd W₁ W₂).hom := MorphismProperty.Over.w _
  rw [← h, ← Category.assoc, overProdLift_fst, hk₁]

end

namespace SectionMap

variable {A : T.Etaleᵒᵖ ⥤ Type u} {A' : T'.Etaleᵒᵖ ⥤ Type u} {Φ : SectionMap m A A'}

/-- Two sections which become equal along `k : V ⟶ W` are equal after refinements of `V` and `W`. -/
lemma IsInverseImage.exists_map_eq (H : Φ.IsInverseImage) {W : T.Etale} {x y : A.obj (op W)} {V : T'.Etale} {k : V.left ⟶ W.left}
    {hk : k ≫ W.hom = V.hom ≫ m} (h : Φ.app k hk x = Φ.app k hk y) (v : V.left) :
    ∃ (V₁ : T'.Etale) (a : V₁ ⟶ V) (W₁ : T.Etale) (b : W₁ ⟶ W) (k₁ : V₁.left ⟶ W₁.left) (v₁ : V₁.left),
      k₁ ≫ W₁.hom = V₁.hom ≫ m ∧ k₁ ≫ b.left = a.left ≫ k ∧ a.left v₁ = v ∧ A.map b.op x = A.map b.op y := by
  obtain ⟨W₁, b, w, hw, e⟩ := H.eq_local W x y V k hk h v
  obtain ⟨V₁, a, k₁, v₁, h₁, h₂, h₃, -⟩ := Etale.exists_lift_of_apply_eq k hk b v w hw
  exact ⟨V₁, a, W₁, b, k₁, v₁, h₁, h₂, h₃, e⟩

lemma isInverseImage_of_family (H : IsInverseImageMap m A A' Φ.family) : Φ.IsInverseImage where
  exists_local V x' v := by
    obtain ⟨V', a, W, k, x, hv, hx⟩ := H.exists_local V x' v
    have hw : (k.left ≫ pullback.fst W.hom m) ≫ W.hom = V'.hom ≫ m := by
      have h₁ : k.left ≫ pullback.snd W.hom m = V'.hom := MorphismProperty.Over.w k
      rw [Category.assoc, pullback.condition, reassoc_of% h₁]
    exact ⟨V', a, W, _, hw, x, hv, hx.trans (Φ.map_family k _ hw rfl x)⟩
  eq_local W x y V k hk h v := by
    obtain ⟨W', b, w, hw, hb⟩ := H.eq_local W x y V (Etale.toPullback k hk) (by
      rw [Φ.map_family (Etale.toPullback k hk) k hk (Etale.toPullback_left_fst k hk),
        Φ.map_family (Etale.toPullback k hk) k hk (Etale.toPullback_left_fst k hk), h]) v
    exact ⟨W', b, w, hw.trans ((Scheme.Hom.comp_apply _ _ _).symm.trans congr($(Etale.toPullback_left_fst k hk) v)), hb⟩

/-- A map of sections and the restrictions of the source and of the target. -/
lemma map_app_eq (Φ : SectionMap m A A') {W W' : T.Etale} {V V' : T'.Etale} (k : V.left ⟶ W.left) (hk : k ≫ W.hom = V.hom ≫ m) (a : V' ⟶ V)
    (b : W' ⟶ W) (k' : V'.left ⟶ W'.left) (hk' : k' ≫ W'.hom = V'.hom ≫ m) (e : k' ≫ b.left = a.left ≫ k) (x : A.obj (op W)) :
    A'.map a.op (Φ.app k hk x) = Φ.app k' hk' (A.map b.op x) := by
  have h₁ : (a.left ≫ k) ≫ W.hom = V'.hom ≫ m := by
    have h₂ : a.left ≫ V.hom = V'.hom := MorphismProperty.Over.w a
    rw [Category.assoc, hk, reassoc_of% h₂]
  exact (Φ.map_app k hk a _ h₁ rfl x).trans (Φ.app_map k' hk' b _ h₁ e x).symm

/-- The composite with two equal maps. -/
lemma app_congr (Φ : SectionMap m A A') {W : T.Etale} {V : T'.Etale} {k k' : V.left ⟶ W.left} (e : k = k') (hk : k ≫ W.hom = V.hom ≫ m)
    (hk' : k' ≫ W.hom = V.hom ≫ m) (x : A.obj (op W)) : Φ.app k hk x = Φ.app k' hk' x := by
  subst e
  rfl

/-- The map of sections from a sheaf to its inverse image. -/
def unitSheaf (m : T' ⟶ T) (A : Sheaf T.smallEtaleTopology (Type u)) : SectionMap m A.obj ((etalePullback m).obj A).obj :=
  ofFamily (etaleUnitApp m A) (isInverseImageMap_unit m A).naturality

lemma isInverseImage_unitSheaf (m : T' ⟶ T) (A : Sheaf T.smallEtaleTopology (Type u)) : (unitSheaf m A).IsInverseImage :=
  isInverseImage_ofFamily (isInverseImageMap_unit m A)

section Base

variable {Y Y' : Scheme.{u}} {f : T ⟶ Y} {f' : T' ⟶ Y'} {k : Y' ⟶ Y}

/-- The map of sections between the direct images, for a commutative square. -/
def pushSquare {A : T.Etaleᵒᵖ ⥤ Type u} {A' : T'.Etaleᵒᵖ ⥤ Type u} (Θ : SectionMap m A A') (w : m ≫ f = f' ≫ k) :
    SectionMap k ((Etale.pullback f).op ⋙ A) ((Etale.pullback f').op ⋙ A') where
  app l hl x := Θ.app (directImageMap w l hl) (directImageMap_hom w l hl) x
  map_app {W V V'} l hl a l' hl' h x := by
    refine Θ.map_app _ _ ((Etale.pullback f').map a) _ _ (pullback.hom_ext ?_ ?_) x
    · have h₁ := directImageMap_fst w l hl
      have h₂ := directImageMap_fst w l' hl'
      have h₃ := Etale.pullback_map_left_fst f' a
      rw [Category.assoc]
      refine (congrArg (((Etale.pullback f').map a).left ≫ ·) h₁).trans ?_
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ l) h₃).trans ?_)
      exact (Category.assoc _ _ _).trans ((congrArg (pullback.fst V'.hom f' ≫ ·) h).trans h₂.symm)
    · have h₁ := directImageMap_hom w l hl
      have h₂ := directImageMap_hom w l' hl'
      have h₃ := MorphismProperty.Over.w ((Etale.pullback f').map a)
      rw [Category.assoc]
      refine (congrArg (((Etale.pullback f').map a).left ≫ ·) h₁).trans ?_
      exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ m) h₃).trans h₂.symm)
  app_map {W W' V} l hl b l' hl' h x := by
    refine Θ.app_map _ _ ((Etale.pullback f).map b) _ _ (pullback.hom_ext ?_ ?_) x
    · have h₁ := directImageMap_fst w l hl
      have h₂ := directImageMap_fst w l' hl'
      have h₃ := Etale.pullback_map_left_fst f b
      rw [Category.assoc]
      refine (congrArg (directImageMap w l hl ≫ ·) h₃).trans ?_
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ b.left) h₁).trans ?_)
      exact (Category.assoc _ _ _).trans ((congrArg (pullback.fst V.hom f' ≫ ·) h).trans h₂.symm)
    · have h₁ := directImageMap_hom w l hl
      have h₂ := directImageMap_hom w l' hl'
      have h₃ := MorphismProperty.Over.w ((Etale.pullback f).map b)
      rw [Category.assoc]
      exact (congrArg (directImageMap w l hl ≫ ·) h₃).trans (h₁.trans h₂.symm)

/-- If the base change map is an isomorphism, the direct image of an inverse image is the inverse image of the direct image. -/
theorem IsInverseImage.pushSquare {A : Sheaf T.smallEtaleTopology (Type u)} {A' : Sheaf T'.smallEtaleTopology (Type u)}
    {Φ : SectionMap m A.obj A'.obj} (H : Φ.IsInverseImage) (w : m ≫ f = f' ≫ k) [IsIso ((etaleBaseChangeMap w).app A)] :
    (Φ.pushSquare w).IsInverseImage := by
  refine isInverseImage_of_family ?_
  have h₁ := IsInverseImageMap.pushforward (A := A) (A' := A') H.isInverseImageMap w
  refine Eq.mp (congrArg (IsInverseImageMap k ((etalePushforward f).obj A).obj ((etalePushforward f').obj A').obj) ?_) h₁
  funext V x
  refine Φ.map_family _ _ _ ?_ x
  apply pullback.hom_ext
  · refine ((Category.assoc _ _ _).trans (Etale.baseChangeComparisonHom_fst_fst' w V)).trans ?_
    exact (directImageMap_fst w _ _).symm
  · refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (Etale.baseChangeComparisonHom w V.hom ≫ ·) pullback.condition).trans ?_
    have h₂ := directImageMap_hom (V := (Etale.pullback k).obj V) w (pullback.fst V.hom k) pullback.condition
    have h₃ : Etale.baseChangeComparisonHom w V.hom ≫ pullback.snd ((Etale.pullback f).obj V).hom m = ((Etale.pullback f').obj ((Etale.pullback k).obj V)).hom :=
      MorphismProperty.Over.w ((Etale.baseChangeComparison w).app V)
    refine Eq.trans ?_ h₂.symm
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ m) h₃)

end Base

end SectionMap

/-- The fibre product of two étale schemes over a third one. -/
def Etale.fibreProdOver {U V W : T.Etale} (a : U ⟶ W) (b : V ⟶ W) : T.Etale :=
  haveI : Etale a.left := etale_etaleHom_left a
  haveI : Etale V.hom := V.prop
  Etale.mk (pullback.snd a.left b.left ≫ V.hom)

section

variable {U V W : T.Etale} (a : U ⟶ W) (b : V ⟶ W)

/-- The second projection. -/
def Etale.overSnd : Etale.fibreProdOver a b ⟶ V := MorphismProperty.Over.homMk (pullback.snd a.left b.left) rfl

/-- The first projection. -/
def Etale.overFst : Etale.fibreProdOver a b ⟶ U := MorphismProperty.Over.homMk (pullback.fst a.left b.left) (by
  change pullback.fst a.left b.left ≫ U.hom = pullback.snd a.left b.left ≫ V.hom
  rw [← MorphismProperty.Over.w a, pullback.condition_assoc, MorphismProperty.Over.w b])

lemma Etale.over_condition : Etale.overFst a b ≫ a = Etale.overSnd a b ≫ b := MorphismProperty.Over.Hom.ext pullback.condition

variable {a b} {N : T'.Etale} (k₁ : N.left ⟶ U.left) (k₂ : N.left ⟶ V.left) (h : k₁ ≫ a.left = k₂ ≫ b.left)

/-- The map to the fibre product. -/
def Etale.overLift : N.left ⟶ (Etale.fibreProdOver a b).left := pullback.lift k₁ k₂ h

lemma Etale.overLift_fst : Etale.overLift k₁ k₂ h ≫ (Etale.overFst a b).left = k₁ := pullback.lift_fst _ _ _

lemma Etale.overLift_snd : Etale.overLift k₁ k₂ h ≫ (Etale.overSnd a b).left = k₂ := pullback.lift_snd _ _ _

lemma Etale.overLift_hom (hk₂ : k₂ ≫ V.hom = N.hom ≫ m) : Etale.overLift k₁ k₂ h ≫ (Etale.fibreProdOver a b).hom = N.hom ≫ m := by
  have h₁ : (Etale.overSnd a b).left ≫ V.hom = (Etale.fibreProdOver a b).hom := MorphismProperty.Over.w _
  rw [← h₁, ← Category.assoc, overLift_snd, hk₂]

lemma Etale.exists_over_point (u : U.left) (v : V.left) (h : a.left u = b.left v) :
    ∃ z : (Etale.fibreProdOver a b).left, (Etale.overFst a b).left z = u ∧ (Etale.overSnd a b).left z = v :=
  Pullback.exists_preimage_pullback (f := a.left) (g := b.left) u v h

end

end Lift

section Hom

variable {T T' : Scheme.{u}} {m : T' ⟶ T} {G : T.Etaleᵒᵖ ⥤ GrpCat.{u}} {G' : T'.Etaleᵒᵖ ⥤ GrpCat.{u}} {P Q : Torsor T.smallEtaleTopology G}

/-- The value of a local map of torsors at a section. -/
def torsorHomEv {K : T.Etale} (ι : (Torsor.homSheaf P Q).obj.obj (op K)) (p : P.obj.obj (op K)) : Q.obj.obj (op K) :=
  Torsor.homEvalAt (Torsor.homSheafEquiv P Q K ι) p

/-- The local map of torsors which sends `p` to `q`. -/
def torsorHomMk {K : T.Etale} (p : P.obj.obj (op K)) (q : Q.obj.obj (op K)) : (Torsor.homSheaf P Q).obj.obj (op K) :=
  (Torsor.homSheafEquiv P Q K).symm (Torsor.homOfSections p q)

section Ev

variable {K K' : T.Etale} (a : K' ⟶ K) (ι : (Torsor.homSheaf P Q).obj.obj (op K)) (p : P.obj.obj (op K)) (q : Q.obj.obj (op K)) (g : G.obj (op K))

lemma map_torsorHomEv : Q.obj.map a.op (torsorHomEv ι p) = torsorHomEv ((Torsor.homSheaf P Q).obj.map a.op ι) (P.obj.map a.op p) :=
  (NatTrans.naturality_apply (Torsor.evalHomSheaf P Q).hom a.op
    ((ι, p) : (Torsor.homSheaf P Q).obj.obj (op K) × P.obj.obj (op K))).symm

lemma torsorHomEv_smul : torsorHomEv ι (g • p) = g • torsorHomEv ι p := Torsor.homEvalAt_smul _ g p

lemma torsorHomEv_torsorHomMk : torsorHomEv (torsorHomMk p q) p = q := by
  rw [torsorHomEv, torsorHomMk, Equiv.apply_symm_apply, Torsor.homEvalAt_homOfSections]

lemma torsorHomMk_smul : torsorHomMk (g • p) (g • q) = torsorHomMk p q := congrArg _ (Torsor.homOfSections_smul g p q)

variable {ι} in
lemma eq_of_torsorHomEv_eq {ι' : (Torsor.homSheaf P Q).obj.obj (op K)} (h : torsorHomEv ι p = torsorHomEv ι' p) : ι = ι' :=
  (Torsor.homSheafEquiv P Q K).injective (Torsor.over_hom_ext p h)

lemma torsorHomMk_torsorHomEv : torsorHomMk p (torsorHomEv ι p) = ι := eq_of_torsorHomEv_eq p (torsorHomEv_torsorHomMk p _)

lemma map_torsorHomMk : (Torsor.homSheaf P Q).obj.map a.op (torsorHomMk p q) = torsorHomMk (P.obj.map a.op p) (Q.obj.map a.op q) :=
  eq_of_torsorHomEv_eq (P.obj.map a.op p) (by rw [← map_torsorHomEv, torsorHomEv_torsorHomMk, torsorHomEv_torsorHomMk])

end Ev

variable {P' : Torsor T'.smallEtaleTopology G'} (Θ : SectionMap m P.obj P'.obj) (Ξ : SectionMap m Q.obj P'.obj)

/-- The local map `ι` from `P` to `Q` is compatible, along `j : M ⟶ K`, with the maps from `P` and `Q` to `P'`. -/
def TorsorHomCompat {K : T.Etale} {M : T'.Etale} (j : M.left ⟶ K.left) (ι : (Torsor.homSheaf P Q).obj.obj (op K)) : Prop :=
  ∀ ⦃K₁ : T.Etale⦄ (κ : K₁ ⟶ K) ⦃M₁ : T'.Etale⦄ (μ : M₁ ⟶ M) (j₁ : M₁.left ⟶ K₁.left) (hj₁ : j₁ ≫ K₁.hom = M₁.hom ≫ m)
    (_ : j₁ ≫ κ.left = μ.left ≫ j) (p : P.obj.obj (op K₁)),
      Ξ.app j₁ hj₁ (torsorHomEv ((Torsor.homSheaf P Q).obj.map κ.op ι) p) = Θ.app j₁ hj₁ p

variable {Θ Ξ} {Φ : SectionMap m (G ⋙ CategoryTheory.forget GrpCat) (G' ⋙ CategoryTheory.forget GrpCat)} (H : Φ.IsInverseImage) (h : Φ.IsGroupMap)
  (hΘ : Φ.IsEquivariant Θ) (hΞ : Φ.IsEquivariant Ξ)

include H h hΘ in
lemma isInverseImage_of_isEquivariant : Θ.IsInverseImage :=
  SectionMap.isInverseImage_of_family ((H.isInverseImageMap_hom h).torsor Θ.family_naturality fun _ g x ↦ hΘ _ _ g x)

include hΘ hΞ in
/-- It is enough to check the compatibility for one section near each point. -/
lemma TorsorHomCompat.of_local {K : T.Etale} {M : T'.Etale} {j : M.left ⟶ K.left} {ι : (Torsor.homSheaf P Q).obj.obj (op K)}
    (hloc : ∀ z : M.left, ∃ (K₁ : T.Etale) (κ : K₁ ⟶ K) (M₁ : T'.Etale) (μ : M₁ ⟶ M) (j₁ : M₁.left ⟶ K₁.left) (hj₁ : j₁ ≫ K₁.hom = M₁.hom ≫ m)
      (p : P.obj.obj (op K₁)) (z₁ : M₁.left), j₁ ≫ κ.left = μ.left ≫ j ∧ μ.left z₁ = z ∧
        Ξ.app j₁ hj₁ (torsorHomEv ((Torsor.homSheaf P Q).obj.map κ.op ι) p) = Θ.app j₁ hj₁ p) : TorsorHomCompat Θ Ξ j ι := by
  intro K₂ κ₂ M₂ μ₂ j₂ hj₂ e₂ p₂
  refine section_eq_of_local P'.toSheaf fun z₂ ↦ ?_
  obtain ⟨K₁, κ₁, M₁, μ₁, j₁, hj₁, p₁, z₁, e₁, hz₁, hp⟩ := hloc (μ₂.left z₂)
  obtain ⟨z, hz, hz'⟩ := Etale.exists_over_point (a := μ₁) (b := μ₂) z₁ z₂ hz₁
  let N := Etale.fibreProdOver μ₁ μ₂
  let L := Etale.fibreProdOver κ₁ κ₂
  have hc : ((Etale.overFst μ₁ μ₂).left ≫ j₁) ≫ κ₁.left = ((Etale.overSnd μ₁ μ₂).left ≫ j₂) ≫ κ₂.left := by
    have h₁ : (Etale.overFst μ₁ μ₂).left ≫ μ₁.left = (Etale.overSnd μ₁ μ₂).left ≫ μ₂.left := congrArg (fun r ↦ r.left) (Etale.over_condition μ₁ μ₂)
    rw [Category.assoc, Category.assoc, e₁, e₂, reassoc_of% h₁]
  let l : N.left ⟶ L.left := Etale.overLift _ _ hc
  have hl₁ : l ≫ (Etale.overFst κ₁ κ₂).left = (Etale.overFst μ₁ μ₂).left ≫ j₁ := Etale.overLift_fst _ _ hc
  have hl₂ : l ≫ (Etale.overSnd κ₁ κ₂).left = (Etale.overSnd μ₁ μ₂).left ≫ j₂ := Etale.overLift_snd _ _ hc
  have hl : l ≫ L.hom = N.hom ≫ m := Etale.overLift_hom _ _ hc (by
    have h₁ : (Etale.overSnd μ₁ μ₂).left ≫ M₂.hom = N.hom := MorphismProperty.Over.w _
    rw [Category.assoc, hj₂, reassoc_of% h₁])
  refine ⟨N, Etale.overSnd μ₁ μ₂, z, hz', ?_⟩
  let ιL := (Torsor.homSheaf P Q).obj.map (Etale.overFst κ₁ κ₂ ≫ κ₁).op ι
  let p := P.obj.map (Etale.overFst κ₁ κ₂).op p₁
  let p' := P.obj.map (Etale.overSnd κ₁ κ₂).op p₂
  let g := P.diff p p'
  have hg : g • p = p' := P.diff_smul p p'
  have e₃ : P'.obj.map (Etale.overSnd μ₁ μ₂).op (Θ.app j₂ hj₂ p₂) = Θ.app l hl p' := Θ.map_app_eq j₂ hj₂ _ _ l hl hl₂ p₂
  have e₄ : P'.obj.map (Etale.overSnd μ₁ μ₂).op (Ξ.app j₂ hj₂ (torsorHomEv ((Torsor.homSheaf P Q).obj.map κ₂.op ι) p₂)) = Ξ.app l hl (torsorHomEv ιL p') := by
    refine (Ξ.map_app_eq j₂ hj₂ _ _ l hl hl₂ _).trans (congrArg (Ξ.app l hl) ?_)
    refine (map_torsorHomEv _ _ _).trans (congrArg (fun i ↦ torsorHomEv i p') ?_)
    rw [← Functor.map_comp_apply, ← op_comp, ← Etale.over_condition]
  have e₅ : Ξ.app l hl (torsorHomEv ιL p) = Θ.app l hl p := by
    have h₁ := congrArg (P'.obj.map (Etale.overFst μ₁ μ₂).op) hp
    rw [Ξ.map_app_eq j₁ hj₁ _ _ l hl hl₁ _, Θ.map_app_eq j₁ hj₁ _ _ l hl hl₁ _, map_torsorHomEv, ← Functor.map_comp_apply, ← op_comp] at h₁
    exact h₁
  refine e₄.trans (Eq.trans ?_ e₃.symm)
  rw [← hg, torsorHomEv_smul, hΞ l hl g, hΘ l hl g, e₅]

include H h hΘ hΞ in
/-- The section of the inverse image of `Hom(P, Q)` given by two maps to `P'`. -/
theorem exists_section_homSheaf : ∃ φ : ((etalePullback m).obj (Torsor.homSheaf P Q)).obj.obj (op (Etale.top T')),
    ∀ (K : T.Etale) (M : T'.Etale) (j : M.left ⟶ K.left) (hj : j ≫ K.hom = M.hom ≫ m) (a : M ⟶ Etale.top T')
      (ι : (Torsor.homSheaf P Q).obj.obj (op K)), TorsorHomCompat Θ Ξ j ι ↔
        (SectionMap.unitSheaf m (Torsor.homSheaf P Q)).app j hj ι = ((etalePullback m).obj (Torsor.homSheaf P Q)).obj.map a.op φ := by
  let D := Torsor.homSheaf P Q
  let D' := (etalePullback m).obj D
  let Υ : SectionMap m D.obj D'.obj := SectionMap.unitSheaf m D
  have HΥ : Υ.IsInverseImage := SectionMap.isInverseImage_unitSheaf m D
  have HΞ := isInverseImage_of_isEquivariant H h hΞ
  -- the local pieces
  let I := Σ (M : T'.Etale) (K : T.Etale), { x : (M.left ⟶ K.left) × P.obj.obj (op K) × Q.obj.obj (op K) //
    ∃ hj : x.1 ≫ K.hom = M.hom ≫ m, Θ.app x.1 hj x.2.1 = Ξ.app x.1 hj x.2.2 }
  let s (i : I) : D'.obj.obj (op i.1) := Υ.app i.2.2.1.1 i.2.2.2.choose (torsorHomMk i.2.2.1.2.1 i.2.2.1.2.2)
  have hT (M : T'.Etale) (a b : M ⟶ Etale.top T') : a = b := (Etale.isTerminalTop T').hom_ext a b
  -- they cover
  have hcov (t : T') : ∃ (i : I) (w : i.1.left), i.1.hom w = t := by
    obtain ⟨K, c, v, ⟨p⟩, hv⟩ := (mem_smallEtaleTopology_iff _ _).1 (P.nonemptySieve_mem (Etale.top T)) (m t)
    obtain ⟨M, a, k, w, hk, hkc, hw, -⟩ := Etale.exists_lift_of_apply_eq (m := m) (W := Etale.top T) (V := Etale.top T') m
      ((Category.comp_id _).trans (Category.id_comp _).symm) c t v hv
    have ha : a.left = M.hom := (Category.comp_id _).symm.trans (MorphismProperty.Over.w a)
    obtain ⟨M₁, b, K₁, k₁, hk₁, q, ⟨w₁, hw₁⟩, hq⟩ := HΞ.exists_local M (Θ.app k hk p) w
    -- a common étale scheme
    have hbk : (b.left ≫ k) ≫ K.hom = M₁.hom ≫ m := Etale.comp_hom_eq b hk
    let K₂ := Etale.fibreProd K K₁
    let k₂ := Etale.overProdLift (b.left ≫ k) hbk k₁ hk₁
    have hk₂ := Etale.overProdLift_hom (b.left ≫ k) hbk k₁ hk₁
    refine ⟨⟨M₁, K₂, ⟨⟨k₂, P.obj.map (Etale.fibreFst K K₁).op p, Q.obj.map (Etale.fibreSnd K K₁).op q⟩, hk₂, ?_⟩⟩, w₁, ?_⟩
    · have e₁ := Θ.map_app_eq k hk b (Etale.fibreFst K K₁) k₂ hk₂ (Etale.overProdLift_fst _ hbk _ hk₁) p
      have e₂ := Ξ.app_map k₂ hk₂ (Etale.fibreSnd K K₁) k₁ hk₁ (Etale.overProdLift_snd _ hbk _ hk₁) q
      exact e₁.symm.trans (hq.trans e₂.symm)
    · have h₁ : b.left ≫ M.hom = M₁.hom := MorphismProperty.Over.w b
      refine (congr($h₁.symm w₁)).trans ((Scheme.Hom.comp_apply _ _ _).trans ?_)
      rw [hw₁]
      exact (congr($ha.symm w)).trans hw
  have hs (i j : I) (Z : T'.Etale) (p : Z ⟶ i.1) (q : Z ⟶ j.1) : D'.obj.map p.op (s i) = D'.obj.map q.op (s j) := by
    obtain ⟨M₁, K₁, ⟨⟨j₁, p₁, q₁⟩, hj₁, e₁⟩⟩ := i
    obtain ⟨M₂, K₂, ⟨⟨j₂, p₂, q₂⟩, hj₂, e₂⟩⟩ := j
    change D'.obj.map p.op (Υ.app j₁ hj₁ (torsorHomMk p₁ q₁)) = D'.obj.map q.op (Υ.app j₂ hj₂ (torsorHomMk p₂ q₂))
    change Θ.app j₁ hj₁ p₁ = Ξ.app j₁ hj₁ q₁ at e₁
    change Θ.app j₂ hj₂ p₂ = Ξ.app j₂ hj₂ q₂ at e₂
    replace hj₁ : j₁ ≫ K₁.hom = M₁.hom ≫ m := hj₁
    replace hj₂ : j₂ ≫ K₂.hom = M₂.hom ≫ m := hj₂
    have h₁ : (p.left ≫ j₁) ≫ K₁.hom = Z.hom ≫ m := Etale.comp_hom_eq p hj₁
    have h₂ : (q.left ≫ j₂) ≫ K₂.hom = Z.hom ≫ m := Etale.comp_hom_eq q hj₂
    let K₃ := Etale.fibreProd K₁ K₂
    let k := Etale.overProdLift _ h₁ _ h₂
    have hk := Etale.overProdLift_hom _ h₁ _ h₂
    have hk₁ : k ≫ (Etale.fibreFst K₁ K₂).left = p.left ≫ j₁ := Etale.overProdLift_fst _ h₁ _ h₂
    have hk₂ : k ≫ (Etale.fibreSnd K₁ K₂).left = q.left ≫ j₂ := Etale.overProdLift_snd _ h₁ _ h₂
    let x₁ := P.obj.map (Etale.fibreFst K₁ K₂).op p₁
    let x₂ := P.obj.map (Etale.fibreSnd K₁ K₂).op p₂
    let y₁ := Q.obj.map (Etale.fibreFst K₁ K₂).op q₁
    let y₂ := Q.obj.map (Etale.fibreSnd K₁ K₂).op q₂
    let g := P.diff x₁ x₂
    let g' := Q.diff y₁ y₂
    have hg : g • x₁ = x₂ := P.diff_smul _ _
    have hg' : g' • y₁ = y₂ := Q.diff_smul _ _
    have f₁ : Θ.app k hk x₁ = Ξ.app k hk y₁ := by
      rw [← Θ.map_app_eq j₁ hj₁ p _ k hk hk₁, ← Ξ.map_app_eq j₁ hj₁ p _ k hk hk₁, e₁]
    have f₂ : Θ.app k hk x₂ = Ξ.app k hk y₂ := by
      rw [← Θ.map_app_eq j₂ hj₂ q _ k hk hk₂, ← Ξ.map_app_eq j₂ hj₂ q _ k hk hk₂, e₂]
    have f₃ : Φ.gapp k hk g = Φ.gapp k hk g' := by
      rw [← hg, ← hg', hΘ k hk g, hΞ k hk g', f₁] at f₂
      exact P'.smul_left_injective _ f₂
    refine section_eq_of_local D' fun z ↦ ?_
    obtain ⟨Z₁, a, K₄, b, k₁, z₁, hk₄, hkb, hz, hgg⟩ := H.exists_map_eq f₃ z
    refine ⟨Z₁, a, z₁, hz, ?_⟩
    have hgg' : G.map b.op g = G.map b.op g' := hgg
    rw [Υ.map_app_eq j₁ hj₁ p _ k hk hk₁, Υ.map_app_eq j₂ hj₂ q _ k hk hk₂, Υ.map_app_eq k hk a b k₁ hk₄ hkb, Υ.map_app_eq k hk a b k₁ hk₄ hkb]
    congr 1
    rw [map_torsorHomMk, map_torsorHomMk, map_torsorHomMk, map_torsorHomMk]
    change torsorHomMk (P.obj.map b.op x₁) (Q.obj.map b.op y₁) = torsorHomMk (P.obj.map b.op x₂) (Q.obj.map b.op y₂)
    rw [← hg, ← hg', P.map_smul', Q.map_smul', hgg', torsorHomMk_smul]
  let a (i : I) : i.1 ⟶ Etale.top T' := (Etale.isTerminalTop T').from i.1
  have ha (i : I) : (a i).left = i.1.hom := (Category.comp_id _).symm.trans (MorphismProperty.Over.w (a i))
  obtain ⟨φ, hφ, -⟩ := existsUnique_section_of_cover D' (Etale.top T') (fun i : I ↦ i.1) a (fun t ↦ by
    obtain ⟨i, w, hw⟩ := hcov t
    exact ⟨i, w, (congr($(ha i) w)).trans hw⟩) s fun i j Z p q _ ↦ hs i j Z p q
  refine ⟨φ, fun K M j hj c ι ↦ ?_⟩
  -- near each point, a piece
  have hloc (z : M.left) : ∃ (i : I) (N : T'.Etale) (p : N ⟶ i.1) (q : N ⟶ M) (n : N.left), q.left n = z := by
    obtain ⟨i, w, hw⟩ := hcov (M.hom z)
    obtain ⟨n, -, hn⟩ := Etale.exists_over_point (a := a i) (b := c) w z (by
      have hc : c.left = M.hom := (Category.comp_id _).symm.trans (MorphismProperty.Over.w c)
      exact (congr($(ha i) w)).trans (hw.trans (congr($hc z)).symm))
    exact ⟨i, _, Etale.overFst (a i) c, Etale.overSnd (a i) c, n, hn⟩
  constructor
  · intro hι
    refine section_eq_of_local D' fun z ↦ ?_
    obtain ⟨⟨M₁, K₁, ⟨⟨j₁, p₁, q₁⟩, hj₁, e₁⟩⟩, N, p, q, n, hn⟩ := hloc z
    replace hj₁ : j₁ ≫ K₁.hom = M₁.hom ≫ m := hj₁
    have h₁ : (p.left ≫ j₁) ≫ K₁.hom = N.hom ≫ m := Etale.comp_hom_eq p hj₁
    have h₂ : (q.left ≫ j) ≫ K.hom = N.hom ≫ m := Etale.comp_hom_eq q hj
    let K₃ := Etale.fibreProd K₁ K
    let k := Etale.overProdLift _ h₁ _ h₂
    have hk := Etale.overProdLift_hom _ h₁ _ h₂
    have hk₁ : k ≫ (Etale.fibreFst K₁ K).left = p.left ≫ j₁ := Etale.overProdLift_fst _ h₁ _ h₂
    have hk₂ : k ≫ (Etale.fibreSnd K₁ K).left = q.left ≫ j := Etale.overProdLift_snd _ h₁ _ h₂
    let x := P.obj.map (Etale.fibreFst K₁ K).op p₁
    let ι₃ := D.obj.map (Etale.fibreSnd K₁ K).op ι
    have e₂ : Ξ.app k hk (torsorHomEv ι₃ x) = Θ.app k hk x := hι (Etale.fibreSnd K₁ K) q k hk hk₂ x
    let i₃ : I := ⟨N, K₃, ⟨⟨k, x, torsorHomEv ι₃ x⟩, hk, e₂.symm⟩⟩
    refine ⟨N, q, n, hn, ?_⟩
    have e₃ : s i₃ = D'.obj.map (q ≫ c).op φ := (hφ i₃).symm.trans (congrArg (fun r : N ⟶ Etale.top T' ↦ D'.obj.map r.op φ) (hT N _ _))
    have e₄ : s i₃ = Υ.app k hk ι₃ := congrArg (Υ.app k hk) (torsorHomMk_torsorHomEv ι₃ x)
    rw [Υ.map_app_eq j hj q _ k hk hk₂, ← Functor.map_comp_apply, ← op_comp, ← e₃, e₄]
  · intro hι
    refine TorsorHomCompat.of_local hΘ hΞ fun z ↦ ?_
    obtain ⟨⟨M₁, K₁, ⟨⟨j₁, p₁, q₁⟩, hj₁, e₁⟩⟩, N, p, q, n, hn⟩ := hloc z
    change Θ.app j₁ hj₁ p₁ = Ξ.app j₁ hj₁ q₁ at e₁
    replace hj₁ : j₁ ≫ K₁.hom = M₁.hom ≫ m := hj₁
    have h₁ : (p.left ≫ j₁) ≫ K₁.hom = N.hom ≫ m := Etale.comp_hom_eq p hj₁
    have h₂ : (q.left ≫ j) ≫ K.hom = N.hom ≫ m := Etale.comp_hom_eq q hj
    let k := Etale.overProdLift _ h₁ _ h₂
    have hk := Etale.overProdLift_hom _ h₁ _ h₂
    have hk₁ : k ≫ (Etale.fibreFst K₁ K).left = p.left ≫ j₁ := Etale.overProdLift_fst _ h₁ _ h₂
    have hk₂ : k ≫ (Etale.fibreSnd K₁ K).left = q.left ≫ j := Etale.overProdLift_snd _ h₁ _ h₂
    let i₁ : I := ⟨M₁, K₁, ⟨⟨j₁, p₁, q₁⟩, hj₁, e₁⟩⟩
    have e₂ : D'.obj.map p.op (s i₁) = D'.obj.map (q ≫ c).op φ := by
      rw [← hφ i₁, ← Functor.map_comp_apply, ← op_comp]
      exact congrArg (fun r : N ⟶ Etale.top T' ↦ D'.obj.map r.op φ) (hT N _ _)
    have e₃ : Υ.app k hk (D.obj.map (Etale.fibreFst K₁ K).op (torsorHomMk p₁ q₁)) = Υ.app k hk (D.obj.map (Etale.fibreSnd K₁ K).op ι) := by
      rw [← Υ.map_app_eq j₁ hj₁ p _ k hk hk₁, ← Υ.map_app_eq j hj q _ k hk hk₂]
      refine e₂.trans ?_
      rw [hι, op_comp, Functor.map_comp_apply]
    obtain ⟨N₁, b, K₄, b', k₄, n₁, hk₄, hkb, hn₁, e₄⟩ := HΥ.exists_map_eq e₃ n
    refine ⟨K₄, b' ≫ Etale.fibreSnd K₁ K, N₁, b ≫ q, k₄, hk₄, P.obj.map (b' ≫ Etale.fibreFst K₁ K).op p₁, n₁, ?_, ?_, ?_⟩
    · change k₄ ≫ b'.left ≫ (Etale.fibreSnd K₁ K).left = (b.left ≫ q.left) ≫ j
      rw [reassoc_of% hkb, hk₂, Category.assoc]
    · change (b.left ≫ q.left) n₁ = z
      rw [Scheme.Hom.comp_apply, hn₁, hn]
    · have e₅ : D.obj.map (b' ≫ Etale.fibreSnd K₁ K).op ι = torsorHomMk (P.obj.map (b' ≫ Etale.fibreFst K₁ K).op p₁)
          (Q.obj.map (b' ≫ Etale.fibreFst K₁ K).op q₁) := by
        rw [← map_torsorHomMk, op_comp, Functor.map_comp_apply, op_comp, Functor.map_comp_apply]
        exact e₄.symm
      have hb : k₄ ≫ (b' ≫ Etale.fibreFst K₁ K).left = (b ≫ p).left ≫ j₁ := by
        change k₄ ≫ b'.left ≫ (Etale.fibreFst K₁ K).left = (b.left ≫ p.left) ≫ j₁
        rw [reassoc_of% hkb, hk₁, Category.assoc]
      refine (congrArg (fun i ↦ Ξ.app k₄ hk₄ (torsorHomEv i _)) e₅).trans ?_
      rw [torsorHomEv_torsorHomMk, ← Ξ.map_app_eq j₁ hj₁ (b ≫ p) _ k₄ hk₄ hb, ← Θ.map_app_eq j₁ hj₁ (b ≫ p) _ k₄ hk₄ hb, e₁]

section Base

variable {Y Y' : Scheme.{u}} {f : T ⟶ Y} {f' : T' ⟶ Y'} {k : Y' ⟶ Y} (w : m ≫ f = f' ≫ k)
  [IsIso ((etaleBaseChangeMap w).app (Torsor.homSheaf P Q))]

include H h hΘ hΞ

/-- Let `P` and `Q` be torsors on `T` with the same inverse image `P'` on `T'`. If the base change map of `Hom(P, Q)` is an isomorphism, then near each
point of the base there is a map from `P` to `Q` which is compatible with the maps to `P'`. -/
theorem exists_torsorHomCompat (y : Y') : ∃ (N : Y'.Etale) (n : N.left) (V : Y.Etale) (l : N.left ⟶ V.left) (hl : l ≫ V.hom = N.hom ≫ k)
    (ι : (Torsor.homSheaf P Q).obj.obj (op ((Etale.pullback f).obj V))), N.hom n = y ∧ TorsorHomCompat Θ Ξ (SectionMap.directImageMap w l hl) ι := by
  obtain ⟨φ, hφ⟩ := exists_section_homSheaf H h hΘ hΞ
  let D := Torsor.homSheaf P Q
  let D' := (etalePullback m).obj D
  have HD := (SectionMap.isInverseImage_unitSheaf m D).pushSquare w
  let a : (Etale.pullback f').obj (Etale.top Y') ⟶ Etale.top T' := (Etale.isTerminalTop T').from _
  obtain ⟨N, b, V, l, hl, ι, ⟨n, hn⟩, e⟩ := HD.exists_local (Etale.top Y') (D'.obj.map a.op φ) y
  have hb : b.left = N.hom := (Category.comp_id _).symm.trans (MorphismProperty.Over.w b)
  refine ⟨N, n, V, l, hl, ι, (congr($hb.symm n)).trans hn, ?_⟩
  refine (hφ _ _ _ (SectionMap.directImageMap_hom w l hl) ((Etale.pullback f').map b ≫ a) ι).2 ?_
  refine Eq.trans e.symm ?_
  rw [op_comp, Functor.map_comp_apply]
  rfl

/-- Two maps from `P` to `Q` which are compatible with the maps to `P'` are equal near each point. -/
theorem exists_map_eq_of_torsorHomCompat {N : Y'.Etale} {V : Y.Etale} {l : N.left ⟶ V.left} (hl : l ≫ V.hom = N.hom ≫ k)
    {ι ι' : (Torsor.homSheaf P Q).obj.obj (op ((Etale.pullback f).obj V))} (hι : TorsorHomCompat Θ Ξ (SectionMap.directImageMap w l hl) ι)
    (hι' : TorsorHomCompat Θ Ξ (SectionMap.directImageMap w l hl) ι') (n : N.left) : ∃ (V₁ : Y.Etale) (b : V₁ ⟶ V) (v : V₁.left), b.left v = l n ∧
      (Torsor.homSheaf P Q).obj.map ((Etale.pullback f).map b).op ι = (Torsor.homSheaf P Q).obj.map ((Etale.pullback f).map b).op ι' := by
  obtain ⟨φ, hφ⟩ := exists_section_homSheaf H h hΘ hΞ
  let D := Torsor.homSheaf P Q
  have HD := (SectionMap.isInverseImage_unitSheaf m D).pushSquare w
  let a : (Etale.pullback f').obj N ⟶ Etale.top T' := (Etale.isTerminalTop T').from _
  have e₁ := (hφ _ _ _ (SectionMap.directImageMap_hom w l hl) a ι).1 hι
  have e₂ := (hφ _ _ _ (SectionMap.directImageMap_hom w l hl) a ι').1 hι'
  exact HD.eq_local V ι ι' N l hl (e₁.trans e₂.symm) n

end Base

end Hom

end AlgebraicGeometry.Scheme
