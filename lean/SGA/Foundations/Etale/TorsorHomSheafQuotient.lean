/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Etale.TorsorHomSheaf
import SGA.Foundations.Etale.TorsorQuotient

/-!
# Maps of torsors under a subgroup

Let `φ : F ⟶ G` be an injective map of sheaves of groups, `P ⟶ Q` and `P' ⟶ Q'` equivariant maps from `F`-torsors to
`G`-torsors, and `A = Q'/F`.

* `Torsor.exists_isLimit_fork_homSheaf`: the sheaf `Hom(P, P')` is the equalizer of two maps `Hom(Q, Q') ⇉ Q'/F`. The first one
  sends `v` to the image by `v` of the section of `Q/F` defined by `P`; the second one is constant, equal to the section of
  `Q'/F` defined by `P'`.

## References

* [J. Giraud, *Cohomologie non abélienne*, III 3.2][giraud1971]
-/

universe w v u

open CategoryTheory Opposite Limits

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

/-- Let `κ : E ⟶ B` be a map from a presheaf which is locally surjective. A map from `E` to a sheaf that is compatible with `κ`
gives a map from `B`. -/
theorem exists_desc_of_locally_surjective {E B A : Cᵒᵖ ⥤ Type w} (hA : Presieve.IsSheaf J A) (κ : E ⟶ B)
    (hκ : ∀ (U : C) (b : B.obj (op U)), ∃ S ∈ J U, ∀ ⦃V : C⦄ (f : V ⟶ U), S f → ∃ e, κ.app (op V) e = B.map f.op b)
    (τ : E ⟶ A) (h : ∀ (U : C) (e e' : E.obj (op U)), κ.app _ e = κ.app _ e' → τ.app _ e = τ.app _ e') :
    ∃ δ : B ⟶ A, ∀ (U : C) (e : E.obj (op U)), δ.app _ (κ.app _ e) = τ.app _ e := by
  have key {U : C} (b : B.obj (op U)) : ∃! a : A.obj (op U), ∀ ⦃V : C⦄ (f : V ⟶ U) (e : E.obj (op V)),
      κ.app _ e = B.map f.op b → A.map f.op a = τ.app _ e := by
    obtain ⟨S, hS, hSe⟩ := hκ U b
    choose e he using hSe
    obtain ⟨a, ha, hau⟩ := hA S hS (fun V f hf ↦ τ.app _ (e f hf)) fun Y₁ Y₂ Z g₁ g₂ f₁ f₂ h₁ h₂ w ↦ by
      change A.map g₁.op (τ.app _ (e f₁ h₁)) = A.map g₂.op (τ.app _ (e f₂ h₂))
      rw [← NatTrans.naturality_apply, ← NatTrans.naturality_apply]
      refine h _ _ _ ?_
      rw [NatTrans.naturality_apply, NatTrans.naturality_apply, he, he, ← Functor.map_comp_apply, ← Functor.map_comp_apply,
        ← op_comp, ← op_comp, w]
    refine ⟨a, fun V f e' he' ↦ ?_, fun a' ha' ↦ hau a' fun V f hf ↦ ha' f _ (he f hf)⟩
    refine (hA _ (J.pullback_stable f hS)).isSeparatedFor.ext fun W g hg ↦ ?_
    have hg' : S (g ≫ f) := hg
    have h₁ : A.map (g ≫ f).op a = τ.app _ (e (g ≫ f) hg') := ha (g ≫ f) hg'
    rw [← Functor.map_comp_apply, ← op_comp, h₁, ← NatTrans.naturality_apply]
    refine h _ _ _ ?_
    rw [he, NatTrans.naturality_apply, he', op_comp, Functor.map_comp_apply]
  choose δ hδ hδu using fun (U : C) (b : B.obj (op U)) ↦ key b
  refine ⟨{ app := fun U ↦ ↾fun b ↦ δ U.unop b, naturality := fun U V f ↦ ?_ }, fun U e ↦ ?_⟩
  · refine ConcreteCategory.hom_ext _ _ fun b ↦ ?_
    change δ V.unop (B.map f b) = A.map f (δ U.unop b)
    refine (hδu V.unop _ _ fun W g e he ↦ ?_).symm
    rw [← Functor.map_comp_apply]
    refine hδ U.unop b (g ≫ f.unop) e (he.trans ?_)
    rw [← Functor.map_comp_apply]
    rfl
  · have h₁ := hδ U (κ.app _ e) (𝟙 U) e (by simp)
    rw [op_id, CategoryTheory.Functor.map_id] at h₁
    exact h₁

/-- A diagram of sheaves of sets `F ⟶ G ⇉ H` is an equalizer if it is so on sections. -/
theorem nonempty_isLimit_fork_of_sections {F G H : Sheaf J (Type w)} (i : F ⟶ G) (a b : G ⟶ H) (w : i ≫ a = i ≫ b)
    (hi : ∀ U : C, Function.Injective (i.hom.app (op U)))
    (he : ∀ (U : C) (x : G.obj.obj (op U)), a.hom.app _ x = b.hom.app _ x → ∃ y, i.hom.app (op U) y = x) :
    Nonempty (IsLimit (Fork.ofι i w)) := by
  refine ⟨Fork.IsLimit.mk' _ fun s ↦ ?_⟩
  have hs (U : C) (x : s.pt.obj.obj (op U)) : ∃ y, i.hom.app (op U) y = s.ι.hom.app (op U) x :=
    he U _ (Sheaf.hom_app_congr _ s.condition (op U) x)
  choose y hy using hs
  let l : s.pt ⟶ F := ObjectProperty.homMk (P := Presheaf.IsSheaf _)
    { app := fun U ↦ ↾fun x ↦ y U.unop x
      naturality := fun U V f ↦ ConcreteCategory.hom_ext _ _ fun x ↦ hi V.unop (by
        change i.hom.app V (y V.unop (s.pt.obj.map f x)) = i.hom.app V (F.obj.map f (y U.unop x))
        rw [NatTrans.naturality_apply i.hom]
        refine (hy V.unop _).trans ((NatTrans.naturality_apply s.ι.hom f x).trans ?_)
        exact congrArg _ (hy U.unop x).symm) }
  refine ⟨l, ObjectProperty.hom_ext _ (NatTrans.ext (funext fun U ↦ ConcreteCategory.hom_ext _ _ fun x ↦ hy U.unop x)),
    fun {m} hm ↦ ObjectProperty.hom_ext _ (NatTrans.ext (funext fun U ↦ ConcreteCategory.hom_ext _ _ fun x ↦
      hi U.unop ?_))⟩
  exact (Sheaf.hom_app_congr _ hm U x).trans (hy U.unop x).symm

/-- The presheaf of pairs of sections. -/
def pairPresheaf (E B : Cᵒᵖ ⥤ Type w) : Cᵒᵖ ⥤ Type w where
  obj U := E.obj U × B.obj U
  map {U V} f := ↾fun x : E.obj U × B.obj U ↦ ((E.map f x.1, B.map f x.2) : E.obj V × B.obj V)
  map_id U := by
    refine ConcreteCategory.hom_ext _ _ fun (x : E.obj U × B.obj U) ↦ ?_
    exact _root_.Prod.ext (ConcreteCategory.congr_hom (E.map_id U) x.1) (ConcreteCategory.congr_hom (B.map_id U) x.2)
  map_comp {U V W} f g := by
    refine ConcreteCategory.hom_ext _ _ fun (x : E.obj U × B.obj U) ↦ ?_
    exact _root_.Prod.ext (ConcreteCategory.congr_hom (E.map_comp f g) x.1)
      (ConcreteCategory.congr_hom (B.map_comp f g) x.2)

namespace Torsor

variable {F G : Cᵒᵖ ⥤ GrpCat.{w}}

lemma homOfSections_eq_iff {P Q : Torsor J G} {T : C} (p p' : P.obj.obj (op T)) (q q' : Q.obj.obj (op T)) :
    homOfSections p q = homOfSections p' q' ↔ q' = P.diff p p' • q := by
  constructor
  · intro h
    have h₁ := homEvalAt_smul (homOfSections p q) (P.diff p p') p
    rw [P.diff_smul, homEvalAt_homOfSections, h, homEvalAt_homOfSections] at h₁
    exact h₁
  · rintro rfl
    have h := homOfSections_smul (P := P) (Q := Q) (P.diff p p') p q
    rw [P.diff_smul] at h
    exact h.symm

variable {φ : F ⟶ G} (hφ : ∀ U, Function.Injective (φ.app U)) {P P' : Torsor J F} {Q Q' : Torsor J G}
  (ι : HomOver φ P Q) (ι' : HomOver φ P' Q') {A : Sheaf J (Type w)} {π : Q'.obj ⟶ A.obj}
  (hA : IsQuotient φ Q' A π) [∀ T : C, Small.{w} (P.over T ⟶ P'.over T)] [∀ T : C, Small.{w} (Q.over T ⟶ Q'.over T)]

omit [∀ T : C, Small.{w} (P.over T ⟶ P'.over T)] [∀ T : C, Small.{w} (Q.over T ⟶ Q'.over T)] in
lemma diff_homOver {T : C} {p p' : P.obj.obj (op T)} :
    Q.diff (ι.hom.app _ p) (ι.hom.app _ p') = φ.app _ (P.diff p p') :=
  Q.diff_eq_iff.2 (by rw [← ι.map_smul, P.diff_smul])

/-- The map `P × Q' ⟶ Hom(Q, Q')`. -/
noncomputable def pairToHom : pairPresheaf P.obj Q'.obj ⟶ (homSheaf Q Q').obj where
  app U := ↾fun x : P.obj.obj U × Q'.obj.obj U ↦ homShrink Q Q' U.unop (homOfSections (ι.hom.app U x.1) x.2)
  naturality U V f := ConcreteCategory.hom_ext _ _ fun (x : P.obj.obj U × Q'.obj.obj U) ↦ by
    change homShrink Q Q' V.unop (homOfSections (ι.hom.app V (P.obj.map f x.1)) (Q'.obj.map f x.2)) =
      (homPresheaf Q Q').map f (homShrink Q Q' U.unop (homOfSections (ι.hom.app U x.1) x.2))
    rw [NatTrans.naturality_apply ι.hom]
    refine Eq.trans ?_ (homPresheaf_map Q Q' f.unop _).symm
    exact congrArg _ (homRestrict_homOfSections f.unop _ _).symm

lemma pairToHom_apply {T : C} (p : P.obj.obj (op T)) (q : Q'.obj.obj (op T)) :
    (pairToHom ι (Q' := Q')).app (op T) (p, q) = homShrink Q Q' T (homOfSections (ι.hom.app _ p) q) := rfl

lemma pairToHom_eq_iff {T : C} (p p' : P.obj.obj (op T)) (q q' : Q'.obj.obj (op T)) :
    (pairToHom ι (Q' := Q')).app (op T) (p, q) = (pairToHom ι (Q' := Q')).app (op T) (p', q') ↔
      q' = φ.app _ (P.diff p p') • q := by
  have h₁ := homOfSections_eq_iff (P := Q) (Q := Q') (ι.hom.app (op T) p) (ι.hom.app (op T) p') q q'
  rw [diff_homOver] at h₁
  exact (homShrink Q Q' T).apply_eq_iff_eq.trans h₁

lemma pairToHom_locally_surjective (U : C) (b : (homSheaf Q Q').obj.obj (op U)) :
    ∃ S ∈ J U, ∀ ⦃V : C⦄ (f : V ⟶ U), S f → ∃ e, (pairToHom ι (Q' := Q')).app (op V) e = (homSheaf Q Q').obj.map f.op b := by
  refine ⟨P.nonemptySieve U, P.nonemptySieve_mem U, fun V f ⟨p⟩ ↦ ?_⟩
  obtain ⟨v, hv⟩ := (homShrink Q Q' V).surjective ((homSheaf Q Q').obj.map f.op b)
  refine ⟨(p, homEvalAt v (ι.hom.app _ p)), ?_⟩
  rw [pairToHom_apply, ← hv]
  refine congrArg _ (over_hom_ext (ι.hom.app _ p) ?_)
  rw [homEvalAt_homOfSections]

include hφ ι ι' hA in
/-- `Hom(P, P')` is the equalizer of two maps `Hom(Q, Q') ⇉ Q'/F`. -/
theorem exists_isLimit_fork_homSheaf : ∃ (i : homSheaf P P' ⟶ homSheaf Q Q') (a b : homSheaf Q Q' ⟶ A)
    (w : i ≫ a = i ≫ b), Nonempty (IsLimit (Fork.ofι i w)) := by
  have hAs := (isSheaf_iff_isSheaf_of_type _ _).1 A.property
  have hQs := (isSheaf_iff_isSheaf_of_type _ _).1 (homSheaf Q Q').property
  have hPs := (isSheaf_iff_isSheaf_of_type _ _).1 (homSheaf P P').property
  let idP : HomOver (𝟙 F) P P := HomOver.ofHom (𝟙 P)
  let κ₀ := pairToHom idP (Q' := P')
  let κ := pairToHom ι (Q' := Q')
  have hκ₀ {T : C} (p p' : P.obj.obj (op T)) (q q' : P'.obj.obj (op T)) :
      κ₀.app (op T) (p, q) = κ₀.app (op T) (p', q') ↔ q' = P.diff p p' • q := pairToHom_eq_iff idP p p' q q'
  -- the map `i`
  let τ₀ : pairPresheaf P.obj P'.obj ⟶ (homSheaf Q Q').obj :=
    { app := fun U ↦ ↾fun x : P.obj.obj U × P'.obj.obj U ↦
        κ.app U ((x.1, ι'.hom.app U x.2) : P.obj.obj U × Q'.obj.obj U)
      naturality := fun U V f ↦ ConcreteCategory.hom_ext _ _ fun (x : P.obj.obj U × P'.obj.obj U) ↦ by
        have h₁ : ι'.hom.app V (P'.obj.map f x.2) = Q'.obj.map f (ι'.hom.app U x.2) := NatTrans.naturality_apply ι'.hom f x.2
        have h₂ := NatTrans.naturality_apply κ f ((x.1, ι'.hom.app U x.2) : P.obj.obj U × Q'.obj.obj U)
        refine Eq.trans ?_ h₂
        exact congrArg (fun r ↦ κ.app V ((P.obj.map f x.1, r) : P.obj.obj V × Q'.obj.obj V)) h₁ }
  have hτ₀ {T : C} (p p' : P.obj.obj (op T)) (q q' : P'.obj.obj (op T)) :
      κ₀.app (op T) (p, q) = κ₀.app (op T) (p', q') ↔ τ₀.app (op T) (p, q) = τ₀.app (op T) (p', q') := by
    rw [hκ₀]
    change _ ↔ κ.app (op T) (p, ι'.hom.app _ q) = κ.app (op T) (p', ι'.hom.app _ q')
    rw [pairToHom_eq_iff, ← ι'.map_smul]
    refine ⟨fun h ↦ congrArg _ h, fun h ↦ ?_⟩
    have h₁ : φ.app _ (P'.diff (P.diff p p' • q) q') = 1 := by
      rw [← diff_homOver ι', Q'.diff_eq_iff, _root_.one_smul, h]
    have h₂ : P'.diff (P.diff p p' • q) q' = 1 := hφ _ (h₁.trans (map_one _).symm)
    rw [P'.diff_eq_iff, _root_.one_smul] at h₂
    exact h₂.symm
  obtain ⟨i₀, hi₀⟩ := exists_desc_of_locally_surjective hQs κ₀ (pairToHom_locally_surjective idP) τ₀
    fun U e e' h ↦ (hτ₀ e.1 e'.1 e.2 e'.2).1 h
  let i : homSheaf P P' ⟶ homSheaf Q Q' := ObjectProperty.homMk (P := Presheaf.IsSheaf _) i₀
  -- the map `a`
  let τ : pairPresheaf P.obj Q'.obj ⟶ A.obj :=
    { app := fun U ↦ ↾fun x : P.obj.obj U × Q'.obj.obj U ↦ π.app U x.2
      naturality := fun U V f ↦ ConcreteCategory.hom_ext _ _ fun (x : P.obj.obj U × Q'.obj.obj U) ↦
        NatTrans.naturality_apply π f x.2 }
  obtain ⟨a₀, ha₀⟩ := exists_desc_of_locally_surjective hAs κ (pairToHom_locally_surjective ι) τ fun U e e' h ↦ by
    have h₁ := (pairToHom_eq_iff ι e.1 e'.1 e.2 e'.2).1 h
    change π.app _ e.2 = π.app _ e'.2
    exact (hA.app_eq_iff _ _).2 ⟨_, h₁.symm⟩
  let a : homSheaf Q Q' ⟶ A := ObjectProperty.homMk (P := Presheaf.IsSheaf _) a₀
  -- the map `b`
  obtain ⟨x, hx, hxp⟩ := hA.exists_section ι'
  let b : homSheaf Q Q' ⟶ A := ObjectProperty.homMk (P := Presheaf.IsSheaf _)
    { app := fun U ↦ ↾fun _ ↦ x U
      naturality := fun U V f ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ (hx f).symm }
  have hcov₀ (U : C) (u : (homSheaf P P').obj.obj (op U)) : ∃ S ∈ J U, ∀ ⦃V : C⦄ (f : V ⟶ U), S f →
      ∃ e, κ₀.app (op V) e = (homSheaf P P').obj.map f.op u := pairToHom_locally_surjective idP U u
  have hw : i ≫ a = i ≫ b := by
    refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun U ↦ ConcreteCategory.hom_ext _ _ fun u ↦ ?_))
    change a₀.app U (i₀.app U u) = x U
    obtain ⟨S, hS, hSe⟩ := hcov₀ U.unop u
    refine (hAs S hS).isSeparatedFor.ext fun V f hf ↦ ?_
    obtain ⟨e, he⟩ := hSe f hf
    have h₁ : A.obj.map f.op (a₀.app U (i₀.app U u)) = a₀.app _ (i₀.app _ ((homSheaf P P').obj.map f.op u)) := by
      rw [NatTrans.naturality_apply i₀, NatTrans.naturality_apply a₀]
    refine h₁.trans ?_
    rw [← he, hi₀]
    exact ((ha₀ V _).trans (hxp _ e.2)).trans (hx f.op).symm
  refine ⟨i, a, b, hw, nonempty_isLimit_fork_of_sections i a b hw (fun U u u' h ↦ ?_) fun U v hv ↦ ?_⟩
  · obtain ⟨S, hS, hSe⟩ := hcov₀ U u
    obtain ⟨S', hS', hSe'⟩ := hcov₀ U u'
    refine (hPs _ (J.intersection_covering hS hS')).isSeparatedFor.ext fun V f hf ↦ ?_
    obtain ⟨e, he⟩ := hSe f hf.1
    obtain ⟨e', he'⟩ := hSe' f hf.2
    have h₁ : i₀.app _ ((homSheaf P P').obj.map f.op u) = i₀.app _ ((homSheaf P P').obj.map f.op u') := by
      rw [NatTrans.naturality_apply i₀, NatTrans.naturality_apply i₀]
      exact congrArg _ h
    rw [← he, ← he', hi₀, hi₀] at h₁
    rw [← he, ← he']
    exact (hτ₀ e.1 e'.1 e.2 e'.2).2 h₁
  · -- `v` comes locally from `Hom(P, P')`
    have hinj {V : C} (u u' : (homSheaf P P').obj.obj (op V)) (h : i₀.app (op V) u = i₀.app (op V) u') : u = u' := by
      obtain ⟨S, hS, hSe⟩ := hcov₀ V u
      obtain ⟨S', hS', hSe'⟩ := hcov₀ V u'
      refine (hPs _ (J.intersection_covering hS hS')).isSeparatedFor.ext fun W f hf ↦ ?_
      obtain ⟨e, he⟩ := hSe f hf.1
      obtain ⟨e', he'⟩ := hSe' f hf.2
      have h₁ : i₀.app _ ((homSheaf P P').obj.map f.op u) = i₀.app _ ((homSheaf P P').obj.map f.op u') := by
        rw [NatTrans.naturality_apply i₀, NatTrans.naturality_apply i₀, h]
      rw [← he, ← he', hi₀, hi₀] at h₁
      rw [← he, ← he']
      exact (hτ₀ e.1 e'.1 e.2 e'.2).2 h₁
    obtain ⟨S, hS, hSe⟩ := pairToHom_locally_surjective ι U v
    have hloc {V : C} (f : V ⟶ U) (hf : S f) : ∃ u : (homSheaf P P').obj.obj (op V),
        i₀.app _ u = (homSheaf Q Q').obj.map f.op v := by
      obtain ⟨⟨p, q⟩, he⟩ := hSe f hf
      have h₁ : π.app _ q = x (op V) := by
        have h₂ : a₀.app _ (κ.app (op V) (p, q)) = π.app _ q := ha₀ V (p, q)
        have h₃ : a₀.app _ ((homSheaf Q Q').obj.map f.op v) = x (op V) := by
          rw [NatTrans.naturality_apply a₀]
          exact (congrArg (A.obj.map f.op) hv).trans (hx f.op)
        rw [← h₂, he, h₃]
      obtain ⟨p', hp', -⟩ := hA.exists_of_app_eq hφ ι' hx hxp q h₁
      refine ⟨κ₀.app _ (p, p'), (hi₀ V (p, p')).trans ?_⟩
      change κ.app (op V) (p, ι'.hom.app _ p') = _
      rw [hp']
      exact he
    choose u hu using fun (V : C) (f : V ⟶ U) (hf : S f) ↦ hloc f hf
    obtain ⟨t, ht, -⟩ := hPs S hS (fun V f hf ↦ u V f hf) fun Y₁ Y₂ Z g₁ g₂ f₁ f₂ h₁ h₂ w ↦ hinj _ _ (by
      rw [NatTrans.naturality_apply i₀, NatTrans.naturality_apply i₀, hu, hu, ← Functor.map_comp_apply,
        ← Functor.map_comp_apply, ← op_comp, ← op_comp, w])
    refine ⟨t, (hQs S hS).isSeparatedFor.ext fun V f hf ↦ ?_⟩
    change (homSheaf Q Q').obj.map f.op (i₀.app _ t) = _
    rw [← NatTrans.naturality_apply i₀, ht f hf, hu]

end Torsor

end CategoryTheory
