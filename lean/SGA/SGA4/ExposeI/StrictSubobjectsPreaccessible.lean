/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA4.ExposeI.AccessibleFunctors
import SGA.SGA4.ExposeI.GeneratingFamilies
import SGA.SGA4.ExposeI.IndObjects
import Mathlib.CategoryTheory.Filtered.Connected
import Mathlib.CategoryTheory.Limits.Connected
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
import Mathlib.CategoryTheory.Subobject.Basic
import Mathlib.CategoryTheory.Limits.Types.Colimits

/-!
# SGA 4, Exposé I, 9.11 (first assertion) and 9.11.1: preaccessible objects

Lemma 9.11.1: if `E` satisfies `L_κ`, the kernel functor `lim : Hom(⇉, E) → E` is `κ`-accessible and
`X` has at most `κ` strict subobjects, then `X` is `κ`-preaccessible. With 7.4 (the strict
subobjects form a small set when `E` has a small separating family) this gives the first assertion
of 9.11: every object is preaccessible.

The proof follows SGA. Two arrows `X ⇉ Y_i` that agree in `colim Y` give the double arrows
`(u_j, v_j)` for `j ≥ i`, whose colimit is `(u, u)`; accessibility of `Ker` makes the strict
subobjects `Ker(u_j, v_j)` jointly epimorphic onto `X`. There are at most `κ` of them, so one of
them contains all, hence is all of `X`.

Missing: the second assertion of 9.11 (9.11.2).
-/

open CategoryTheory Limits Functor Opposite Cardinal
universe w u
namespace SGA.SGA4.ExposeI
variable {E : Type u} [Category.{w} E] {K : Type w} [SmallCategory K]

/-- The diagram of parallel pairs `j ↦ (u_j, v_j : X ⇉ Z_j)`. -/
@[simps]
def pairDiagram {X : E} {Z : K ⥤ E} (u v : (Functor.const K).obj X ⟶ Z) :
    K ⥤ (WalkingParallelPair ⥤ E) where
  obj j := parallelPair (u.app j) (v.app j)
  map {j j'} f := parallelPairHom _ _ _ _ (𝟙 X) (Z.map f)
    (by simpa using (u.naturality f).symm) (by simpa using (v.naturality f).symm)
  map_id j := by ext k; cases k <;> simp
  map_comp f g := by ext k; cases k <;> simp

variable [IsConnected K] {X : E} {Z : K ⥤ E} (u v : (Functor.const K).obj X ⟶ Z) (c : Cocone Z)

/-- The cocone `(u_j, v_j) → (u, v) : X ⇉ colim Z`. -/
@[simps]
noncomputable def pairCocone : Cocone (pairDiagram u v) where
  pt := parallelPair (u.app (Classical.arbitrary K) ≫ c.ι.app (Classical.arbitrary K))
    (v.app (Classical.arbitrary K) ≫ c.ι.app (Classical.arbitrary K))
  ι :=
    { app j := parallelPairHom _ _ _ _ (𝟙 X) (c.ι.app j)
        (by simpa using nat_trans_from_is_connected (u ≫ c.ι) j (Classical.arbitrary K))
        (by simpa using nat_trans_from_is_connected (v ≫ c.ι) j (Classical.arbitrary K))
      naturality j j' f := by
        apply NatTrans.ext
        funext k
        cases k
        · change 𝟙 X ≫ 𝟙 X = 𝟙 X ≫ 𝟙 X
          rfl
        · change Z.map f ≫ c.ι.app j' = c.ι.app j ≫ 𝟙 _
          rw [c.w f, Category.comp_id] }

/-- The cocone of parallel pairs is a colimit if `c` is. -/
noncomputable def isColimitPairCocone (hc : IsColimit c) : IsColimit (pairCocone u v c) := by
  refine evaluationJointlyReflectsColimits _ fun k ↦ ?_
  cases k
  · exact
      { desc s := s.ι.app (Classical.arbitrary K)
        fac s j := by
          have hconst : ∀ j j' : K, (s.ι.app j : X ⟶ s.pt) = s.ι.app j' :=
            constant_of_preserves_morphisms (α := X ⟶ s.pt) (fun j ↦ s.ι.app j)
              (fun _ _ f ↦ ((Category.id_comp _).symm.trans (s.w f)).symm)
          exact (Category.id_comp _).trans (hconst _ _)
        uniq s m hm := (Category.id_comp m).symm.trans (hm (Classical.arbitrary K)) }
  · exact hc

/-- If `lim` on parallel pairs commutes with colimits of shape `K`, and `u_j, v_j : X ⇉ Z_j` become
equal in `colim Z`, the equalizer inclusions `Eq(u_j, v_j) → X` are jointly epimorphic. -/
theorem eq_of_forall_equalizer_ι_comp [HasLimitsOfShape WalkingParallelPair E]
    [PreservesColimitsOfShape K (lim : (WalkingParallelPair ⥤ E) ⥤ E)] (hc : IsColimit c)
    (huv : ∀ j, u.app j ≫ c.ι.app j = v.app j ≫ c.ι.app j) {T : E} (f g : X ⟶ T)
    (h : ∀ j, limit.π (parallelPair (u.app j) (v.app j)) .zero ≫ f =
      limit.π (parallelPair (u.app j) (v.app j)) .zero ≫ g) : f = g := by
  have hP := isColimitOfPreserves lim (isColimitPairCocone u v c hc)
  have : IsIso (limit.π (pairCocone u v c).pt .zero) := by
    have := isIso_limit_cone_parallelPair_of_eq (huv _) (limit.isLimit (pairCocone u v c).pt)
    exact this
  have key : limit.π (pairCocone u v c).pt .zero ≫ f =
      limit.π (pairCocone u v c).pt .zero ≫ g := by
    refine hP.hom_ext fun j ↦ ?_
    simp only [Functor.mapCocone_ι_app, lim_map]
    erw [limMap_π_assoc, limMap_π_assoc]
    change limit.π (parallelPair (u.app j) (v.app j)) .zero ≫ 𝟙 X ≫ f =
      limit.π (parallelPair (u.app j) (v.app j)) .zero ≫ 𝟙 X ≫ g
    exact (congrArg (limit.π (parallelPair (u.app j) (v.app j)) .zero ≫ ·)
      (Category.id_comp f)).trans ((h j).trans (congrArg
        (limit.π (parallelPair (u.app j) (v.app j)) .zero ≫ ·) (Category.id_comp g)).symm)
  have he : Epi (limit.π (pairCocone u v c).pt .zero) := @IsIso.epi_of_iso _ _ _ _ _ this
  exact he.left_cancellation f g key

section Ici

variable {I : Type w} [PartialOrder I] [IsDirected I (· ≤ ·)]

/-- `{j ≥ i}` is directed when `I` is. -/
instance isDirected_Ici (i : I) : IsDirected (Set.Ici i) (· ≤ ·) :=
  ⟨fun a b ↦ by
    obtain ⟨c, hac, hbc⟩ := directed_of (· ≤ ·) a.1 b.1
    exact ⟨⟨c, a.2.trans hac⟩, hac, hbc⟩⟩

/-- In a directed ordered set, the inclusion of `{j ≥ i}` is cofinal. -/
theorem final_Ici (i : I) : (Subtype.mono_coe (· ∈ Set.Ici i)).functor.Final := by
  apply final_of_isFiltered
  · intro j
    obtain ⟨k, hik, hjk⟩ := directed_of (· ≤ ·) i j
    exact ⟨⟨k, hik⟩, ⟨homOfLE hjk⟩⟩
  · intro j k s s'
    exact ⟨k, 𝟙 _, Subsingleton.elim _ _⟩

end Ici

section Main

variable {E : Type u} [Category.{w} E]

/-- A strict monomorphism stays strict after composing with an isomorphism. -/
theorem IsStrictMono.iso_comp {A B X : E} (e : A ≅ B) {f : B ⟶ X} (hf : IsStrictMono f) :
    IsStrictMono (e.hom ≫ f) := fun T t ht ↦ by
  obtain ⟨s, hs, hu⟩ := hf t fun Z a b hab ↦ ht a b (by simp [hab])
  refine ⟨s ≫ e.inv, by simp [hs], fun s' hs' ↦ ?_⟩
  rw [← hu (s' ≫ e.hom) (by simpa using hs')]
  simp

/-- A directed ordered set large compared to `κ` stays so above any `i`. -/
theorem IsLargeComparedTo.Ici {I : Type w} [PartialOrder I] {κ : Cardinal.{w}}
    (hI : IsLargeComparedTo I κ) (i : I) : IsLargeComparedTo (Set.Ici i) κ := by
  have := hI.1.2
  refine ⟨⟨⟨⟨i, le_refl i⟩⟩, isDirected_Ici i⟩, fun t ht ↦ ?_⟩
  obtain ⟨m, hm⟩ := hI.2 (Subtype.val '' t) ((mk_image_le).trans ht)
  obtain ⟨m', him', hmm'⟩ := directed_of (· ≤ ·) i m
  exact ⟨⟨m', him'⟩, fun j hj ↦ (hm ⟨j, hj, rfl⟩).trans hmm'⟩

/-- **I.9.11.1**: let `κ` be a cardinal such that `E` satisfies `L_κ`, the kernel functor
`lim : Hom(⇉, E) → E` is `κ`-accessible and the set of strict subobjects of `X` has cardinality at
most `κ` (it is the range of a family indexed by a set of cardinality at most `κ`). Then `X` is
`κ`-preaccessible. -/
theorem isPreaccessibleFor_coyoneda_of_strictSubobjects [HasLimitsOfShape WalkingParallelPair E]
    {κ : Cardinal.{w}} (hL : SatisfiesL E κ)
    (hKer : IsAccessibleFor (lim : (WalkingParallelPair ⥤ E) ⥤ E) κ) (X : E)
    (hX : ∃ (ι : Type w) (A : ι → Subobject X), #ι ≤ κ ∧
      ∀ P : Subobject X, IsStrictMono P.arrow → P ∈ Set.range A) :
    IsPreaccessibleFor (coyoneda.obj (op X)) κ := by
  obtain ⟨ι, A, hι, hA⟩ := hX
  refine ⟨hL, fun I _ hI Y _ _ ↦ ?_⟩
  have hdir := hI.1.2
  rw [mono_iff_injective]
  intro x y hxy
  obtain ⟨i₁, a₁, rfl⟩ := Types.jointly_surjective' x
  obtain ⟨i₂, b₁, rfl⟩ := Types.jointly_surjective' y
  obtain ⟨i, h₁, h₂⟩ := directed_of (· ≤ ·) i₁ i₂
  have e₁ := colimit.w_apply (F := Y ⋙ coyoneda.obj (op X)) (homOfLE h₁) a₁
  have e₂ := colimit.w_apply (F := Y ⋙ coyoneda.obj (op X)) (homOfLE h₂) b₁
  rw [← e₁, ← e₂] at hxy ⊢
  set a : X ⟶ Y.obj i := (Y ⋙ coyoneda.obj (op X)).map (homOfLE h₁) a₁
  set b : X ⟶ Y.obj i := (Y ⋙ coyoneda.obj (op X)).map (homOfLE h₂) b₁
  have hab : a ≫ colimit.ι Y i = b ≫ colimit.ι Y i := by
    have h : ∀ (j : I) (z : X ⟶ Y.obj j), colimit.post Y (coyoneda.obj (op X))
        (colimit.ι (Y ⋙ coyoneda.obj (op X)) j z) = z ≫ colimit.ι Y j := fun j z ↦
      ConcreteCategory.congr_hom (colimit.ι_post Y (coyoneda.obj (op X)) j) z
    rw [h, h] at hxy
    exact hxy
  let F : Set.Ici i ⥤ I := (Subtype.mono_coe (· ∈ Set.Ici i)).functor
  have : Nonempty (Set.Ici i) := ⟨⟨i, le_refl i⟩⟩
  have : IsConnected (Set.Ici i) := IsFiltered.isConnected _
  have hK : IsLargeComparedTo (Set.Ici i) κ := hI.Ici i
  have : F.Final := final_Ici i
  have : PreservesColimitsOfShape (Set.Ici i) (lim : (WalkingParallelPair ⥤ E) ⥤ E) :=
    hKer.2 _ hK
  let Z := F ⋙ Y
  have nat : ∀ (z : X ⟶ Y.obj i) (j j' : Set.Ici i) (f : j ⟶ j'),
      ((Functor.const (Set.Ici i)).obj X).map f ≫ z ≫ Y.map (homOfLE j'.2) =
        (z ≫ Y.map (homOfLE j.2)) ≫ Z.map f := fun z j j' f ↦ by
    simp only [Functor.const_obj_map, Category.assoc, Z, Functor.comp_map, ← Y.map_comp]
    exact (Category.id_comp _).trans (congrArg (z ≫ ·) (congrArg Y.map (Subsingleton.elim _ _)))
  let u : (Functor.const (Set.Ici i)).obj X ⟶ Z :=
    { app j := a ≫ Y.map (homOfLE j.2), naturality := nat a }
  let v : (Functor.const (Set.Ici i)).obj X ⟶ Z :=
    { app j := b ≫ Y.map (homOfLE j.2), naturality := nat b }
  let c := (colimit.cocone Y).whisker F
  have hc : IsColimit c := (Functor.Final.isColimitWhiskerEquiv F _).symm (colimit.isColimit Y)
  have huv : ∀ j, u.app j ≫ c.ι.app j = v.app j ≫ c.ι.app j := fun j ↦ by
    simp only [u, v, c, Cocone.whisker_ι, whiskerLeft_app, colimit.cocone_ι, Category.assoc]
    erw [colimit.w]
    exact hab
  let P : Set.Ici i → Subobject X := fun j ↦ Subobject.mk (equalizer.ι (u.app j) (v.app j))
  have hP : ∀ j, IsStrictMono (P j).arrow := fun j ↦ by
    rw [← Subobject.underlyingIso_hom_comp_eq_mk]
    exact (isStrictMono_equalizer _ _).iso_comp _
  choose τ hτ using fun j ↦ hA (P j) (hP j)
  let rep : Set.range τ → Set.Ici i := fun t ↦ t.2.choose
  have hrep : ∀ t, τ (rep t) = t := fun t ↦ t.2.choose_spec
  obtain ⟨j₀, hj₀⟩ := hK.2 (Set.range rep)
    (mk_range_le.trans ((mk_le_of_injective Subtype.val_injective).trans hι))
  have hmono : ∀ j j' : Set.Ici i, j ≤ j' → P j ≤ P j' := fun j j' hjj' ↦ by
    have hu := u.naturality (homOfLE hjj')
    have hv := v.naturality (homOfLE hjj')
    refine Subobject.mk_le_mk_of_comm (equalizer.lift (equalizer.ι (u.app j) (v.app j)) ?_)
      (equalizer.lift_ι _ _)
    have e := equalizer.condition (u.app j) (v.app j)
    have hu' : u.app j' = u.app j ≫ Z.map (homOfLE hjj') := (Category.id_comp _).symm.trans hu
    have hv' : v.app j' = v.app j ≫ Z.map (homOfLE hjj') := (Category.id_comp _).symm.trans hv
    rw [hu', hv', ← Category.assoc, e, Category.assoc]
  have hle : ∀ j, P j ≤ P j₀ := fun j ↦ by
    have e : P j = P (rep ⟨τ j, j, rfl⟩) := by
      rw [← hτ j, ← hτ (rep ⟨τ j, j, rfl⟩), hrep]
    rw [e]
    exact hmono _ _ (hj₀ ⟨_, rfl⟩)
  have hepi : Epi (equalizer.ι (u.app j₀) (v.app j₀)) :=
    ⟨fun f g hfg ↦ eq_of_forall_equalizer_ι_comp u v c hc huv f g fun j ↦ by
      change equalizer.ι (u.app j) (v.app j) ≫ f = equalizer.ι (u.app j) (v.app j) ≫ g
      rw [← Subobject.ofMkLEMk_comp (hle j), Category.assoc, Category.assoc, hfg]⟩
  have := (isStrictMono_equalizer (u.app j₀) (v.app j₀)).isIso_of_epi
  have heq : u.app j₀ = v.app j₀ := (cancel_epi _).1 (equalizer.condition _ _)
  rw [← colimit.w_apply (F := Y ⋙ coyoneda.obj (op X)) (homOfLE j₀.2) a,
    ← colimit.w_apply (F := Y ⋙ coyoneda.obj (op X)) (homOfLE j₀.2) b]
  exact congrArg (colimit.ι (Y ⋙ coyoneda.obj (op X)) j₀.1) heq

/-- I.7.4, as used in 9.11: with a small separating family `G`, the strict subobjects of `X` are
the range of a family indexed by a small set. -/
theorem exists_range_strictSubobjects {ι : Type w} (G : ι → E)
    (hG : (ObjectProperty.ofObj G).IsSeparating) (X : E) :
    ∃ (ι' : Type w) (A : ι' → Subobject X),
      ∀ P : Subobject X, IsStrictMono P.arrow → P ∈ Set.range A := by
  let code : Subobject X → ((t : ι) → Set (G t ⟶ X)) :=
    fun P t ↦ {f | ∃ g : G t ⟶ (P : E), g ≫ P.arrow = f}
  have hinj : ∀ P Q : Subobject X, IsStrictMono P.arrow → IsStrictMono Q.arrow →
      code P = code Q → P = Q := fun P Q hP hQ h ↦ by
    rw [← Subobject.mk_arrow P, ← Subobject.mk_arrow Q]
    refine subobject_mk_eq_of_isSeparating hG _ _ hP hQ fun H hH f ↦ ?_
    obtain ⟨t⟩ := hH
    exact Set.ext_iff.1 (congrFun h t) f
  refine ⟨{T // ∃ P : Subobject X, IsStrictMono P.arrow ∧ code P = T},
    fun T ↦ T.2.choose, fun P hP ↦ ⟨⟨code P, P, hP, rfl⟩, ?_⟩⟩
  have := (⟨code P, P, hP, rfl⟩ :
    {T // ∃ P : Subobject X, IsStrictMono P.arrow ∧ code P = T}).2.choose_spec
  exact hinj _ _ this.1 hP this.2

/-- **I.9.11**, first assertion: let `E` satisfy `L_κ₀`, have a small separating family, and have
kernels of double arrows with `Ker` accessible. Then every object of `E` is preaccessible. (SGA says
"generating"; its proof, through 7.4, uses "generating by epimorphisms", that is, separating.) -/
theorem exists_isPreaccessibleFor_coyoneda [HasLimitsOfShape WalkingParallelPair E]
    {ι : Type w} (G : ι → E) (hG : (ObjectProperty.ofObj G).IsSeparating) {κ₀ κ₁ : Cardinal.{w}}
    (hL : SatisfiesL E κ₀) (hKer : IsAccessibleFor (lim : (WalkingParallelPair ⥤ E) ⥤ E) κ₁)
    (X : E) : ∃ κ : Cardinal.{w}, IsPreaccessibleFor (coyoneda.obj (op X)) κ := by
  obtain ⟨ι', A, hA⟩ := exists_range_strictSubobjects G hG X
  refine ⟨max (max κ₀ κ₁) #ι', isPreaccessibleFor_coyoneda_of_strictSubobjects
    (hL.mono (le_max_left _ _ |>.trans' (le_max_left _ _)))
    (hKer.mono (le_max_left _ _ |>.trans' (le_max_right _ _))) X ⟨ι', A, le_max_right _ _, hA⟩⟩

end Main

end SGA.SGA4.ExposeI
