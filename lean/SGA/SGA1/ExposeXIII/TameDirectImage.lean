/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Etale.SectionMapSheafify
import SGA.Foundations.Etale.TorsorClassInverseImage
import SGA.SGA1.ExposeXIII.TameInverseImage
import SGA.SGA1.ExposeXIII.TameBaseChangeR1Injective

/-!
# SGA 1, Exposé XIII, 2.1.2 and 2.1.5: the sheaves `R¹_tame`

Let `Y` be the support of a divisor of `X` with normal crossings relative to `S`, `i : U ⟶ X` the open complement, and `F` a sheaf
of groups on `U`.

* `tameH1`, `tameH1Presheaf`: the classes of tame torsors under `F` on `U ×_X V`, for `V` étale over `X`, and the presheaf they form.
* `tameR1`: the sheaf `R¹_tame i_* F`. `tameR1Pushforward`: the sheaf `R¹_tame g_* F` of XIII 2.1.2, for `g : U ⟶ X ⟶ T`.
* `tameR1Map`, `tameR1PushforwardMap`: the base change map `h^*(R¹_tame g_* F) ⟶ R¹_tame g'_* F'` (XIII 2.1.5.3), as a map of sections.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite TopologicalSpace
open AlgebraicGeometry.Scheme (SectionMap etalePullback etalePullbackTorsor etaleRestrictTorsor etaleSheafify etaleToSheafify)

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace SGA.SGA1.ExposeXIII

open SGA.SGA1.ExposeV

section Change

variable {X X' S S' U U' : Scheme.{u}}

/-- Two pairs `(X, U)` over `S` and `(X', U')` over `S'`, where the second one comes from the first one by a change of base. -/
structure TameChange (p : X ⟶ S) (Y : Set X) (i : U ⟶ X) (p' : X' ⟶ S') (Y' : Set X') (i' : U' ⟶ X') (g : X' ⟶ X) (h : U' ⟶ U)
    (t : S' ⟶ S) : Prop where
  isPullback : IsPullback g p' p t
  w : h ≫ i = i' ≫ g
  preimage : Y' = g ⁻¹' Y

lemma TameChange.refl (p : X ⟶ S) (Y : Set X) (i : U ⟶ X) : TameChange p Y i p Y i (𝟙 X) (𝟙 U) (𝟙 S) where
  isPullback := IsPullback.of_horiz_isIso ⟨by simp⟩
  w := by simp
  preimage := by ext; rfl

/-- XIII 2.1.5, over schemes étale over `X` and `X'`. -/
lemma TameChange.isTameOn {p : X ⟶ S} {Y : Set X} {i : U ⟶ X} {p' : X' ⟶ S'} {Y' : Set X'} {i' : U' ⟶ X'} {g : X' ⟶ X} {h : U' ⟶ U}
    {t : S' ⟶ S} (H : TameChange p Y i p' Y' i' g h t) (hY : IsNormalCrossingsSupport p Y) {Q Q' W W' : Scheme.{u}} (q : Q ⟶ X) [Etale q]
    (q' : Q' ⟶ X') [Etale q'] (n : Q' ⟶ Q) (hn : n ≫ q = q' ≫ g) {j : W ⟶ Q} [IsOpenImmersion j] {j' : W' ⟶ Q'} [IsOpenImmersion j']
    (c : W' ⟶ W) (hc : c ≫ j = j' ≫ n) {A : Sheaf W.smallEtaleTopology (Type u)} (hA : IsTameOn (q ≫ p) (q ⁻¹' Y) j A) :
    IsTameOn (q' ≫ p') (q' ⁻¹' Y') j' ((etalePullback c).obj A) := by
  let X₁ := pullback (q ≫ p) t
  let g₁ : X₁ ⟶ Q := pullback.fst (q ≫ p) t
  let p₁ : X₁ ⟶ S' := pullback.snd (q ≫ p) t
  have hsq : IsPullback g₁ p₁ (q ≫ p) t := IsPullback.of_hasPullback (q ≫ p) t
  let b : X₁ ⟶ X' := H.isPullback.lift (g₁ ≫ q) p₁ (by rw [Category.assoc, hsq.w])
  have hb₁ : b ≫ g = g₁ ≫ q := H.isPullback.lift_fst _ _ _
  have hb₂ : b ≫ p' = p₁ := H.isPullback.lift_snd _ _ _
  have hb : IsPullback g₁ b q g := IsPullback.of_bot (by rwa [hb₂]) hb₁.symm H.isPullback
  have hbe : Etale b := MorphismProperty.of_isPullback hb inferInstance
  let e : Q' ⟶ X₁ := hsq.lift n (q' ≫ p') (by rw [reassoc_of% hn, H.isPullback.w, Category.assoc])
  have he₁ : e ≫ g₁ = n := hsq.lift_fst _ _ _
  have he₂ : e ≫ p₁ = q' ≫ p' := hsq.lift_snd _ _ _
  have heb : e ≫ b = q' := by
    apply H.isPullback.hom_ext
    · rw [Category.assoc, hb₁, reassoc_of% he₁, hn]
    · rw [Category.assoc, hb₂, he₂]
  have hee : Etale e := by
    have : Etale (e ≫ b) := by rw [heb]; infer_instance
    exact Etale.of_comp e b
  have h₁ := hA.of_isPullback_of_etale (hY.comp_etale q) hsq e (i' := j') c (by rw [he₁, hc])
  refine IsTamelyRamifiedSheaf.congr he₂ ?_ h₁
  ext z
  rw [H.preimage]
  have h₂ : q (g₁ (e z)) = g (q' z) := by
    rw [← Scheme.Hom.comp_apply e, he₁, ← Scheme.Hom.comp_apply, hn, Scheme.Hom.comp_apply]
  change q (g₁ (e z)) ∈ Y ↔ g (q' z) ∈ Y
  rw [h₂]

end Change

section Classes

variable {X S U : Scheme.{u}} (p : X ⟶ S) (Y : Set X) (i : U ⟶ X) [IsOpenImmersion i] (F : U.Etaleᵒᵖ ⥤ GrpCat.{u})

/-- The open subscheme `U ×_X V` of `V`, as a scheme étale over `U`. -/
abbrev openPart (q : X.Etale) : U.Etale := (Scheme.Etale.pullback i).obj q

instance etale_openPart_hom (q : X.Etale) : Etale (openPart i q).hom := (openPart i q).prop

instance isOpenImmersion_openPart (q : X.Etale) : IsOpenImmersion (pullback.fst q.hom i) := inferInstance

/-- XIII 2.1.2: the set `H¹_tame(U ×_X V, F)` of classes of tame torsors under `F`, for `V` étale over `X`. -/
def tameH1 (q : X.Etale) : Set (H1 (openPart i q).left.smallEtaleTopology (restrictGroup F (openPart i q).hom)) :=
  {c | ∃ P : Torsor (openPart i q).left.smallEtaleTopology (restrictGroup F (openPart i q).hom), P.class = c ∧
    IsTameOn (q.hom ≫ p) (q.hom ⁻¹' Y) (pullback.fst q.hom i) P.toSheaf}

end Classes

section Map

variable {X X' S S' U U' : Scheme.{u}} {p : X ⟶ S} {Y : Set X} {i : U ⟶ X} [IsOpenImmersion i] {p' : X' ⟶ S'} {Y' : Set X'}
  {i' : U' ⟶ X'} [IsOpenImmersion i'] {g : X' ⟶ X} {h : U' ⟶ U} {t : S' ⟶ S} (H : TameChange p Y i p' Y' i' g h t)
  (hY : IsNormalCrossingsSupport p Y) {F : U.Etaleᵒᵖ ⥤ GrpCat.{u}} {F' : U'.Etaleᵒᵖ ⥤ GrpCat.{u}}
  (hF : Presieve.IsSheaf U.smallEtaleTopology (F ⋙ forget GrpCat)) (hF' : Presieve.IsSheaf U'.smallEtaleTopology (F' ⋙ forget GrpCat))
  {Φ : SectionMap h (F ⋙ forget GrpCat) (F' ⋙ forget GrpCat)} (HΦ : Φ.IsInverseImage) (hΦ : Φ.IsGroupMap)

omit [IsOpenImmersion i] [IsOpenImmersion i'] in
include H in
/-- The map between the open subschemes. -/
def TameChange.openMap {q : X.Etale} {q' : X'.Etale} (k : q'.left ⟶ q.left) (hk : k ≫ q.hom = q'.hom ≫ g) :
    (openPart i' q').left ⟶ (openPart i q).left :=
  pullback.lift (pullback.fst q'.hom i' ≫ k) (pullback.snd q'.hom i' ≫ h)
    (by rw [Category.assoc, hk, Category.assoc, H.w, pullback.condition_assoc])

omit [IsOpenImmersion i] [IsOpenImmersion i'] in
lemma TameChange.openMap_fst {q : X.Etale} {q' : X'.Etale} (k : q'.left ⟶ q.left) (hk : k ≫ q.hom = q'.hom ≫ g) :
    H.openMap k hk ≫ pullback.fst q.hom i = pullback.fst q'.hom i' ≫ k := pullback.lift_fst _ _ _

omit [IsOpenImmersion i] [IsOpenImmersion i'] in
lemma TameChange.openMap_hom {q : X.Etale} {q' : X'.Etale} (k : q'.left ⟶ q.left) (hk : k ≫ q.hom = q'.hom ≫ g) :
    H.openMap k hk ≫ (openPart i q).hom = (openPart i' q').hom ≫ h := pullback.lift_snd _ _ _

variable (Φ) in
/-- The map of sections between the restrictions of the groups to the open subschemes. -/
abbrev TameChange.openGroupMap {q : X.Etale} {q' : X'.Etale} (k : q'.left ⟶ q.left) (hk : k ≫ q.hom = q'.hom ≫ g) :
    SectionMap (H.openMap k hk) (restrictGroup F (openPart i q).hom ⋙ forget GrpCat)
      (restrictGroup F' (openPart i' q').hom ⋙ forget GrpCat) :=
  Φ.restrict (openPart i q).hom (openPart i' q').hom (H.openMap k hk) (H.openMap_hom k hk)

omit [IsOpenImmersion i] [IsOpenImmersion i'] in
include HΦ in
lemma TameChange.isInverseImage_openGroupMap {q : X.Etale} {q' : X'.Etale} (k : q'.left ⟶ q.left) (hk : k ≫ q.hom = q'.hom ≫ g) :
    (H.openGroupMap Φ k hk).IsInverseImage :=
  HΦ.restrict _ _ _ _

omit [IsOpenImmersion i] [IsOpenImmersion i'] in
include hΦ in
lemma TameChange.isGroupMap_openGroupMap {q : X.Etale} {q' : X'.Etale} (k : q'.left ⟶ q.left) (hk : k ≫ q.hom = q'.hom ≫ g) :
    (H.openGroupMap Φ k hk).IsGroupMap :=
  hΦ.restrict _ _ _ _

include H hY HΦ hΦ in
/-- XIII 2.1.5: the inverse image of a class of tame torsors is a class of tame torsors. -/
lemma TameChange.classMap_mem {q : X.Etale} {q' : X'.Etale} (k : q'.left ⟶ q.left) (hk : k ≫ q.hom = q'.hom ≫ g)
    {c : H1 (openPart i q).left.smallEtaleTopology (restrictGroup F (openPart i q).hom)} (hc : c ∈ tameH1 p Y i F q) :
    SectionMap.classMap (isSheaf_restrictGroup hF _) (isSheaf_restrictGroup hF' _) (H.isInverseImage_openGroupMap HΦ k hk)
      (H.isGroupMap_openGroupMap hΦ k hk) c ∈ tameH1 p' Y' i' F' q' := by
  obtain ⟨P, rfl, hP⟩ := hc
  obtain ⟨P', Θ, hΘ, hP'⟩ := SectionMap.exists_torsor_toSheaf (isSheaf_restrictGroup hF _) (isSheaf_restrictGroup hF' _)
    (H.isInverseImage_openGroupMap HΦ k hk) (H.isGroupMap_openGroupMap hΦ k hk) P
  refine ⟨P', (SectionMap.classMap_class _ _ _ _ ⟨Θ, hΘ⟩).symm, ?_⟩
  have hq : Etale q.hom := q.prop
  have hq' : Etale q'.hom := q'.prop
  rw [hP']
  exact H.isTameOn hY q.hom q'.hom k hk (H.openMap k hk) (H.openMap_fst k hk) hP

/-- The inverse image of a class of tame torsors. -/
def TameChange.tameClassMap {q : X.Etale} {q' : X'.Etale} (k : q'.left ⟶ q.left) (hk : k ≫ q.hom = q'.hom ≫ g)
    (c : tameH1 p Y i F q) : tameH1 p' Y' i' F' q' :=
  ⟨_, H.classMap_mem hY hF hF' HΦ hΦ k hk c.2⟩

end Map

section Comp

variable {X X' X'' S S' S'' U U' U'' : Scheme.{u}} {p : X ⟶ S} {Y : Set X} {i : U ⟶ X} [IsOpenImmersion i] {p' : X' ⟶ S'} {Y' : Set X'}
  {i' : U' ⟶ X'} [IsOpenImmersion i'] {p'' : X'' ⟶ S''} {Y'' : Set X''} {i'' : U'' ⟶ X''} [IsOpenImmersion i'']
  {g : X' ⟶ X} {h : U' ⟶ U} {t : S' ⟶ S} (H : TameChange p Y i p' Y' i' g h t)
  {g' : X'' ⟶ X'} {h' : U'' ⟶ U'} {t' : S'' ⟶ S'} (H' : TameChange p' Y' i' p'' Y'' i'' g' h' t')
  {g'' : X'' ⟶ X} {h'' : U'' ⟶ U} {t'' : S'' ⟶ S} (H'' : TameChange p Y i p'' Y'' i'' g'' h'' t'')
  (hY : IsNormalCrossingsSupport p Y) (hY' : IsNormalCrossingsSupport p' Y')
  {F : U.Etaleᵒᵖ ⥤ GrpCat.{u}} {F' : U'.Etaleᵒᵖ ⥤ GrpCat.{u}} {F'' : U''.Etaleᵒᵖ ⥤ GrpCat.{u}}
  (hF : Presieve.IsSheaf U.smallEtaleTopology (F ⋙ forget GrpCat)) (hF' : Presieve.IsSheaf U'.smallEtaleTopology (F' ⋙ forget GrpCat))
  (hF'' : Presieve.IsSheaf U''.smallEtaleTopology (F'' ⋙ forget GrpCat))
  {Φ : SectionMap h (F ⋙ forget GrpCat) (F' ⋙ forget GrpCat)} (HΦ : Φ.IsInverseImage) (hΦ : Φ.IsGroupMap)
  {Φ' : SectionMap h' (F' ⋙ forget GrpCat) (F'' ⋙ forget GrpCat)} (HΦ' : Φ'.IsInverseImage) (hΦ' : Φ'.IsGroupMap)
  {Φ'' : SectionMap h'' (F ⋙ forget GrpCat) (F'' ⋙ forget GrpCat)} (HΦ'' : Φ''.IsInverseImage) (hΦ'' : Φ''.IsGroupMap)
  (hh : h' ≫ h = h'')
  (hcomp : ∀ ⦃W : U.Etale⦄ ⦃N : U''.Etale⦄ (j : N.left ⟶ W.left) (hj : j ≫ W.hom = N.hom ≫ h'') (x : F.obj (op W)),
    (Φ.comp Φ' h'' hh).app j hj x = Φ''.app j hj x)

include hh hcomp in
/-- The inverse images of classes of tame torsors compose. -/
lemma tameClassMap_comp {q : X.Etale} {q' : X'.Etale} {q'' : X''.Etale} (k : q'.left ⟶ q.left) (hk : k ≫ q.hom = q'.hom ≫ g)
    (k' : q''.left ⟶ q'.left) (hk' : k' ≫ q'.hom = q''.hom ≫ g') (k'' : q''.left ⟶ q.left) (hk'' : k'' ≫ q.hom = q''.hom ≫ g'')
    (hkk : k' ≫ k = k'') (c : tameH1 p Y i F q) :
    H'.tameClassMap hY' hF' hF'' HΦ' hΦ' k' hk' (H.tameClassMap hY hF hF' HΦ hΦ k hk c) =
      H''.tameClassMap hY hF hF'' HΦ'' hΦ'' k'' hk'' c := by
  have ho : H'.openMap k' hk' ≫ H.openMap k hk = H''.openMap k'' hk'' := by
    apply pullback.hom_ext
    · rw [Category.assoc, H.openMap_fst, H''.openMap_fst, reassoc_of% (H'.openMap_fst k' hk'), hkk]
    · have e₁ := H.openMap_hom k hk
      have e₂ := H'.openMap_hom k' hk'
      have e₃ := H''.openMap_hom k'' hk''
      change (H'.openMap k' hk' ≫ H.openMap k hk) ≫ (openPart i q).hom = H''.openMap k'' hk'' ≫ (openPart i q).hom
      rw [Category.assoc, e₁, reassoc_of% e₂, e₃, hh]
  refine Subtype.ext ?_
  refine SectionMap.classMap_comp (Φ := H.openGroupMap Φ k hk) (Φ' := H'.openGroupMap Φ' k' hk') (Φ'' := H''.openGroupMap Φ'' k'' hk'')
    (ht := ho) (isSheaf_restrictGroup hF _) (isSheaf_restrictGroup hF' _) (isSheaf_restrictGroup hF'' _)
    (H.isInverseImage_openGroupMap HΦ k hk) (H.isGroupMap_openGroupMap hΦ k hk) (H'.isInverseImage_openGroupMap HΦ' k' hk')
    (H'.isGroupMap_openGroupMap hΦ' k' hk') (H''.isInverseImage_openGroupMap HΦ'' k'' hk'') (H''.isGroupMap_openGroupMap hΦ'' k'' hk'')
    (fun W N j hj x ↦ ?_) c.1
  have hj' : j ≫ W.hom ≫ (openPart i q).hom = (N.hom ≫ (openPart i'' q'').hom) ≫ h'' := by
    rw [reassoc_of% hj, H''.openMap_hom, Category.assoc]
  refine (SectionMap.restrict_comp_app Φ Φ' hh _ _ _ _ (H.openMap_hom k hk) _ (H'.openMap_hom k' hk') ho j hj hj' x).trans ?_
  exact hcomp _ _ _

end Comp

section Presheaf

variable {X S U : Scheme.{u}} {p : X ⟶ S} {Y : Set X} {i : U ⟶ X} [IsOpenImmersion i] (hY : IsNormalCrossingsSupport p Y)
  {F : U.Etaleᵒᵖ ⥤ GrpCat.{u}} (hF : Presieve.IsSheaf U.smallEtaleTopology (F ⋙ forget GrpCat))

lemma etale_w_id {q q' : X.Etale} (a : q' ⟶ q) : a.left ≫ q.hom = q'.hom ≫ 𝟙 X :=
  (MorphismProperty.Over.w a).trans (Category.comp_id _).symm

include hY hF in
/-- The restriction of classes of tame torsors. -/
def tameH1Restrict {q q' : X.Etale} (a : q' ⟶ q) (c : tameH1 p Y i F q) : tameH1 p Y i F q' :=
  (TameChange.refl p Y i).tameClassMap hY hF hF SectionMap.isInverseImage_id SectionMap.isGroupMap_id a.left (etale_w_id a) c

/-- The presheaf `V ↦ H¹_tame(U ×_X V, F)` on the étale site of `X`. -/
def tameH1Presheaf : X.Etaleᵒᵖ ⥤ Type (u + 1) where
  obj q := tameH1 p Y i F q.unop
  map a := ↾(tameH1Restrict hY hF a.unop)
  map_id q := by
    refine ConcreteCategory.hom_ext _ _ fun c ↦ Subtype.ext ?_
    refine SectionMap.classMap_eq_self ?_ (isSheaf_restrictGroup hF _) (isSheaf_restrictGroup hF _)
      ((TameChange.refl p Y i).isInverseImage_openGroupMap SectionMap.isInverseImage_id _ (etale_w_id (𝟙 q.unop)))
      ((TameChange.refl p Y i).isGroupMap_openGroupMap SectionMap.isGroupMap_id _ (etale_w_id (𝟙 q.unop))) (fun W N j hj x ↦ ?_) c.1
    · apply pullback.hom_ext
      · exact ((TameChange.refl p Y i).openMap_fst _ _).trans ((Category.comp_id _).trans (Category.id_comp _).symm)
      · exact ((TameChange.refl p Y i).openMap_hom _ _).trans ((Category.comp_id _).trans (Category.id_comp _).symm)
    · rfl
  map_comp a b := by
    refine ConcreteCategory.hom_ext _ _ fun c ↦ ?_
    exact (tameClassMap_comp (TameChange.refl p Y i) (TameChange.refl p Y i) (TameChange.refl p Y i) hY hY hF hF hF
      SectionMap.isInverseImage_id SectionMap.isGroupMap_id SectionMap.isInverseImage_id SectionMap.isGroupMap_id
      SectionMap.isInverseImage_id SectionMap.isGroupMap_id (Category.id_comp _)
      (fun _ _ j hj x ↦ SectionMap.id_comp_app (SectionMap.id (F ⋙ forget GrpCat)) j hj x) _ _ _ _ _ _ rfl c).symm

/-- XIII 2.1.2 for `g = i`: the sheaf `R¹_tame i_* F` on the étale site of `X`, associated with `V ↦ H¹_tame(U ×_X V, F)`. -/
abbrev tameR1 : X.Etaleᵒᵖ ⥤ Type (u + 1) :=
  etaleSheafify (tameH1Presheaf hY hF (i := i))

/-- XIII 2.1.2: the sheaf `R¹_tame g_* F`, for `g : U ⟶ X ⟶ T`. It is associated with `V ↦ H¹_tame(U ×_T V, F)`. -/
abbrev tameR1Pushforward {T : Scheme.{u}} (f : X ⟶ T) : T.Etaleᵒᵖ ⥤ Type (u + 1) :=
  etaleSheafify ((Scheme.Etale.pullback f).op ⋙ tameH1Presheaf hY hF (i := i))

end Presheaf

section BaseChange

variable {X X' S S' U U' : Scheme.{u}} {p : X ⟶ S} {Y : Set X} {i : U ⟶ X} [IsOpenImmersion i] {p' : X' ⟶ S'} {Y' : Set X'}
  {i' : U' ⟶ X'} [IsOpenImmersion i'] {g : X' ⟶ X} {h : U' ⟶ U} {t : S' ⟶ S} (H : TameChange p Y i p' Y' i' g h t)
  (hY : IsNormalCrossingsSupport p Y) (hY' : IsNormalCrossingsSupport p' Y') {F : U.Etaleᵒᵖ ⥤ GrpCat.{u}} {F' : U'.Etaleᵒᵖ ⥤ GrpCat.{u}}
  (hF : Presieve.IsSheaf U.smallEtaleTopology (F ⋙ forget GrpCat)) (hF' : Presieve.IsSheaf U'.smallEtaleTopology (F' ⋙ forget GrpCat))
  {Φ : SectionMap h (F ⋙ forget GrpCat) (F' ⋙ forget GrpCat)} (HΦ : Φ.IsInverseImage) (hΦ : Φ.IsGroupMap)

/-- The inverse image of classes of tame torsors, as a map of sections along `g : X' ⟶ X`. -/
def tameH1Map : SectionMap g (tameH1Presheaf hY hF (i := i)) (tameH1Presheaf hY' hF' (i := i')) where
  app k hk c := H.tameClassMap hY hF hF' HΦ hΦ k hk c
  map_app _ _ _ _ _ hkk c := tameClassMap_comp H (TameChange.refl p' Y' i') H hY hY' hF hF' hF' HΦ hΦ
    SectionMap.isInverseImage_id SectionMap.isGroupMap_id HΦ hΦ
    (Category.id_comp h) (fun _ _ j hj x ↦ SectionMap.comp_id_app Φ j hj x) _ _ _ _ _ _ hkk c
  app_map _ _ _ _ _ hkk c := tameClassMap_comp (TameChange.refl p Y i) H H hY hY hF hF hF' SectionMap.isInverseImage_id
    SectionMap.isGroupMap_id HΦ hΦ HΦ hΦ
    (Category.comp_id h) (fun _ _ j hj x ↦ SectionMap.id_comp_app Φ j hj x) _ _ _ _ _ _ hkk c

/-- The base change map `Ψ : g^*(R¹_tame i_* F) ⟶ R¹_tame i'_* F'` of XIII 2.4, as a map of sections. -/
def tameR1Map : SectionMap g (tameR1 hY hF (i := i)) (tameR1 hY' hF' (i := i')) :=
  (tameH1Map H hY hY' hF hF' HΦ hΦ).sheafify

/-- XIII 2.1.5.3: the base change map `k^*(R¹_tame g_* F) ⟶ R¹_tame g'_* F'`, as a map of sections along `k : T' ⟶ T`. -/
def tameR1PushforwardMap {T T' : Scheme.{u}} {f : X ⟶ T} {f' : X' ⟶ T'} {k : T' ⟶ T} (sq : g ≫ f = f' ≫ k) :
    SectionMap k (tameR1Pushforward hY hF f (i := i)) (tameR1Pushforward hY' hF' f' (i := i')) :=
  ((tameH1Map H hY hY' hF hF' HΦ hΦ).directImage sq).sheafify

end BaseChange

end SGA.SGA1.ExposeXIII
