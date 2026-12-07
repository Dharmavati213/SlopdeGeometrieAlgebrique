/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeVI.BaseChangeCartesian
import SGA.SGA4.ExposeVI.FibredCategoryColimits

/-!
# SGA 4 VI 6.7: the inductive limit of a fibred category and change of base

Let `p : F ⥤ E` be a fibred category over a cofiltered category, and let `φ : E' ⥤ E` be an initial functor (SGA:
"cofinal"), with `E'` cofiltered. Then `F` and its base change `F' = F ×_E E'` have the same inductive limit. The case
`E' = E/ξ` is VI.6.7 1).

SGA does not say in 6.7 2) that `E'` is cofiltered. Without this the statement is false. Take for `F` and `E` the category
with one arrow, and for `E'` a group `G ≠ 1`, seen as a category with one object. The functor `E' → E` is cofinal.
But the inductive limit of `F' = E'` is `G`, since all arrows of `F'` are isomorphisms.
-/

universe v u v' u' v₁ u₁ v₂ u₂ v₃ u₃

open CategoryTheory Limits Functor SGA.SGA1.ExposeVI

namespace SGA.SGA4.ExposeVI

section

variable {E : Type u} {F : Type u'} {E' : Type u₁} [Category.{v} E] [Category.{v'} F] [Category.{v₁} E']
  (p : F ⥤ E) (φ : E' ⥤ E)

/-- An arrow of the base change is cartesian iff its first part is cartesian. -/
theorem cartesianArrows_snd_iff {A B : BaseChange p φ} (m : A ⟶ B) :
    cartesianArrows (BaseChange.snd p φ) m ↔ cartesianArrows p m.left := by
  refine (BaseChange.isCartesian_iff' m).trans ?_
  have := m.over
  constructor
  · intro h
    have : p.IsHomLift (p.map m.left) m.left := IsHomLift.map p m.left
    refine ⟨fun {a'} φ' hφ' => ?_⟩
    have : p.IsHomLift (φ.map m.right) φ' := by
      have e := IsHomLift.fac p (φ.map m.right) m.left
      rw [e]
      infer_instance
    obtain ⟨q, ⟨hq, hqm⟩, hu⟩ := h.universal_property φ'
    have h1 : p.IsHomLift (𝟙 (p.obj A.val.1)) q := by
      have := IsHomLift.domain_eq p (φ.map m.right) m.left
      rw [this]
      exact hq
    refine ⟨q, ⟨h1, hqm⟩, ?_⟩
    rintro q' ⟨hq', hqm'⟩
    refine hu q' ⟨?_, hqm'⟩
    have := IsHomLift.domain_eq p (φ.map m.right) m.left
    rw [← this]
    exact hq'
  · intro h
    refine ⟨fun {a'} φ' hφ' => ?_⟩
    have : p.IsHomLift (p.map m.left) φ' := by
      have e := IsHomLift.fac' p (φ.map m.right) m.left
      rw [e]
      infer_instance
    obtain ⟨q, ⟨hq, hqm⟩, hu⟩ := h.universal_property φ'
    have hd := IsHomLift.domain_eq p (φ.map m.right) m.left
    refine ⟨q, ⟨by rw [← hd]; exact hq, hqm⟩, ?_⟩
    rintro q' ⟨hq', hqm'⟩
    exact hu q' ⟨by rw [hd]; exact hq', hqm'⟩

variable [p.IsFibered]

/-- Pull back an object `Z` of `F` along an arrow `φ(e) ⟶ p(Z)`. -/
theorem exists_baseChange_object (Z : F) (e : E') (w : φ.obj e ⟶ p.obj Z) :
    ∃ (Z' : BaseChange p φ) (t : Z'.val.1 ⟶ Z) (h : Z'.val.2 = e), cartesianArrows p t ∧
      p.map t = eqToHom (Z'.property.trans (congrArg φ.obj h)) ≫ w := by
  obtain ⟨X, t, h, ht, hpt⟩ := exists_cartesianArrow p w
  exact ⟨⟨(X, e), h⟩, t, rfl, ht, hpt⟩

omit [p.IsFibered] in
theorem eq_eqToHom_comp {a b c d : E} {m : a ⟶ b} {n : c ⟶ d} (hac : a = c) (hbd : b = d)
    (h : m ≫ eqToHom hbd = eqToHom hac ≫ n) : n = (eqToHom hac.symm ≫ m) ≫ eqToHom hbd := by
  subst hac hbd
  simpa using h.symm

omit [p.IsFibered] in
/-- An arrow of the base change is a pair of arrows with the same image in `E`. -/
def baseChangeHomMk {A B : BaseChange p φ} (m : A.val.1 ⟶ B.val.1) (n : A.val.2 ⟶ B.val.2)
    (h : p.map m ≫ eqToHom B.property = eqToHom A.property ≫ φ.map n) : A ⟶ B :=
  ⟨m, n, IsHomLift.of_fac p _ _ A.property B.property
    ((eq_eqToHom_comp A.property B.property h).trans (Category.assoc _ _ _))⟩

variable [IsCofiltered E'] [φ.Initial]

/-- The key step: a diagram `A ← Z → B` of `F`, with `A` and `B` in the base change, can be pulled back to a diagram of the
base change. -/
theorem exists_baseChange_span (A B : BaseChange p φ) (Z : F) (s : Z ⟶ A.val.1) (f : Z ⟶ B.val.1) :
    ∃ (Z' : BaseChange p φ) (t : Z'.val.1 ⟶ Z) (a : Z' ⟶ A) (b : Z' ⟶ B),
      cartesianArrows p t ∧ a.left = t ≫ s ∧ b.left = t ≫ f := by
  obtain ⟨c, ⟨w⟩⟩ := ((initial_iff_of_isCofiltered φ).1 inferInstance).1 (p.obj Z)
  -- An object `d` above `c` and the two objects of `E'` given by `A` and `B`.
  let d₀ := IsCofiltered.min A.val.2 B.val.2
  let d := IsCofiltered.min c d₀
  let dc : d ⟶ c := IsCofiltered.minToLeft c d₀
  let da : d ⟶ A.val.2 := IsCofiltered.minToRight c d₀ ≫ IsCofiltered.minToLeft _ _
  let db : d ⟶ B.val.2 := IsCofiltered.minToRight c d₀ ≫ IsCofiltered.minToRight _ _
  let k : φ.obj c ⟶ φ.obj A.val.2 := w ≫ p.map s ≫ eqToHom A.property
  let l : φ.obj c ⟶ φ.obj B.val.2 := w ≫ p.map f ≫ eqToHom B.property
  obtain ⟨d₁, x, hx⟩ := Functor.Initial.exists_eq φ (φ.map dc ≫ k) (φ.map da)
  obtain ⟨d₂, y, hy⟩ := Functor.Initial.exists_eq φ (φ.map (x ≫ dc) ≫ l) (φ.map (x ≫ db))
  obtain ⟨Z', t, h, ht, hpt⟩ := exists_baseChange_object p φ Z d₂ (φ.map (y ≫ x ≫ dc) ≫ w)
  subst h
  have hk : φ.map (y ≫ x ≫ dc) ≫ k = φ.map (y ≫ x ≫ da) := by
    rw [φ.map_comp, φ.map_comp, Category.assoc, Category.assoc, hx, ← φ.map_comp, ← φ.map_comp]
  have hl : φ.map (y ≫ x ≫ dc) ≫ l = φ.map (y ≫ x ≫ db) := by
    rw [φ.map_comp, Category.assoc, hy, ← φ.map_comp]
  refine ⟨Z', t, baseChangeHomMk p φ (t ≫ s) (y ≫ x ≫ da) ?_,
    baseChangeHomMk p φ (t ≫ f) (y ≫ x ≫ db) ?_, ht, rfl, rfl⟩
  · rw [← hk, p.map_comp, Category.assoc]
    refine (congrArg (fun r => r ≫ p.map s ≫ eqToHom A.property) hpt).trans ?_
    simp only [k, Category.assoc]
  · rw [← hl, p.map_comp, Category.assoc]
    refine (congrArg (fun r => r ≫ p.map f ≫ eqToHom B.property) hpt).trans ?_
    simp only [l, Category.assoc]

variable {D : Type u₂} [Category.{v₂} D] (Q : F ⥤ D) [Q.IsLocalization (cartesianArrows p)]
  {D' : Type u₃} [Category.{v₃} D'] (Q' : BaseChange p φ ⥤ D')
  [Q'.IsLocalization (cartesianArrows (BaseChange.snd p φ))]

include Q in
/-- Two arrows of the base change with the same image in the inductive limit of `F` have the same image in the inductive
limit of the base change. -/
theorem map_eq_of_map_left_eq [IsCofilteredOrEmpty E] {A B : BaseChange p φ} (f g : A ⟶ B)
    (h : Q.map f.left = Q.map g.left) : Q'.map f = Q'.map g := by
  obtain ⟨Z, s, hs, hfg⟩ := (MorphismProperty.map_eq_iff_precomp Q (cartesianArrows p) _ _).1 h
  obtain ⟨Z', t, a, b, ht, ha, -⟩ := exists_baseChange_span p φ A A Z s s
  -- The second parts of `f` and `g` agree after one more step.
  let x := IsCofiltered.eqHom (a.right ≫ f.right) (a.right ≫ g.right)
  have hx : x ≫ a.right ≫ f.right = x ≫ a.right ≫ g.right := IsCofiltered.eq_condition _ _
  obtain ⟨Z₂, t₂, e, ht₂, hpt₂⟩ := exists_baseChange_object p φ Z'.val.1 _ (φ.map x ≫ eqToHom Z'.property.symm)
  let y : Z₂ ⟶ Z' := baseChangeHomMk p φ t₂ (eqToHom e ≫ x) (by
    rw [hpt₂]
    simp [eqToHom_map])
  have hya : cartesianArrows (BaseChange.snd p φ) (y ≫ a) := by
    rw [cartesianArrows_snd_iff]
    change cartesianArrows p (t₂ ≫ a.left)
    rw [ha]
    exact (cartesianArrows p).comp_mem _ _ ht₂ ((cartesianArrows p).comp_mem _ _ ht hs)
  refine (MorphismProperty.map_eq_iff_precomp Q' (cartesianArrows (BaseChange.snd p φ)) _ _).2
    ⟨Z₂, y ≫ a, hya, BaseChange.Hom.ext ?_ ?_⟩
  · change (t₂ ≫ a.left) ≫ f.left = (t₂ ≫ a.left) ≫ g.left
    rw [ha]
    simp only [Category.assoc, hfg]
  · change ((eqToHom e ≫ x) ≫ a.right) ≫ f.right = ((eqToHom e ≫ x) ≫ a.right) ≫ g.right
    simp only [Category.assoc, hx]

variable (G : D' ⥤ D) (i : Q' ⋙ G ≅ BaseChange.fst p φ ⋙ Q)

include Q Q' i in
/-- VI.6.7 2): let `E` and `E'` be cofiltered and `φ : E' ⥤ E` initial. The functor from the inductive limit of the base change
`F'` to the inductive limit of `F` is an equivalence of categories. (SGA does not say that `E'` is cofiltered, but the
statement needs it; see the top of the file.) -/
theorem isEquivalence_fibredColimit_baseChange [IsCofilteredOrEmpty E] : G.IsEquivalence := by
  have hQ := Localization.essSurj Q (cartesianArrows p)
  have hQ' := Localization.essSurj Q' (cartesianArrows (BaseChange.snd p φ))
  -- It is enough to look at objects of the form `Q' A`.
  have hfull : ∀ (A B : BaseChange p φ) (g : G.obj (Q'.obj A) ⟶ G.obj (Q'.obj B)),
      ∃ k : Q'.obj A ⟶ Q'.obj B, G.map k = g := by
    intro A B g
    obtain ⟨ψ, hψ⟩ := Localization.exists_rightFraction Q (cartesianArrows p) (i.inv.app A ≫ g ≫ i.hom.app B)
    obtain ⟨Z', t, a, b, ht, ha, hb⟩ := exists_baseChange_span p φ A B ψ.X' ψ.s ψ.f
    have hac : cartesianArrows (BaseChange.snd p φ) a := by
      rw [cartesianArrows_snd_iff, ha]
      exact (cartesianArrows p).comp_mem _ _ ht ψ.hs
    have := Localization.inverts Q' (cartesianArrows (BaseChange.snd p φ)) a hac
    refine ⟨inv (Q'.map a) ≫ Q'.map b, ?_⟩
    rw [G.map_comp, Functor.map_inv, IsIso.inv_comp_eq]
    have hna : G.map (Q'.map a) ≫ i.hom.app A = i.hom.app Z' ≫ (BaseChange.fst p φ ⋙ Q).map a := i.hom.naturality a
    have hnb : G.map (Q'.map b) ≫ i.hom.app B = i.hom.app Z' ≫ (BaseChange.fst p φ ⋙ Q).map b := i.hom.naturality b
    have h1 : Q.map ψ.s ≫ i.inv.app A ≫ g ≫ i.hom.app B = Q.map ψ.f := by
      rw [hψ]
      exact ψ.map_s_comp_map Q _
    have h2 : (BaseChange.fst p φ ⋙ Q).map b =
        (BaseChange.fst p φ ⋙ Q).map a ≫ i.inv.app A ≫ g ≫ i.hom.app B := by
      change Q.map b.left = Q.map a.left ≫ _
      rw [hb, ha]
      refine (Q.map_comp _ _).trans ((congrArg (fun r => Q.map t ≫ r) h1.symm).trans ?_)
      exact (Category.assoc _ _ _).symm.trans (congrArg (fun r => r ≫ _) (Q.map_comp _ _).symm)
    rw [← cancel_mono (i.hom.app B), hnb, h2]
    refine (Category.assoc _ _ _).symm.trans ((congrArg (fun r => r ≫ _) hna.symm).trans ?_)
    have h3 : i.hom.app A ≫ i.inv.app A = 𝟙 _ := i.hom_inv_id_app A
    rw [Category.assoc, reassoc_of% h3, Category.assoc]
  have hfaith : ∀ (A B : BaseChange p φ) (f g : Q'.obj A ⟶ Q'.obj B), G.map f = G.map g → f = g := by
    intro A B f g h
    obtain ⟨ψ, rfl⟩ := Localization.exists_rightFraction Q' (cartesianArrows (BaseChange.snd p φ)) f
    obtain ⟨χ, hχ⟩ := Localization.exists_rightFraction Q' (cartesianArrows (BaseChange.snd p φ))
      (Q'.map ψ.s ≫ g)
    have h1 := Localization.inverts Q' (cartesianArrows (BaseChange.snd p φ)) ψ.s ψ.hs
    have h2 := Localization.inverts Q' (cartesianArrows (BaseChange.snd p φ)) χ.s χ.hs
    have hf : Q'.map ψ.s ≫ ψ.map Q' (Localization.inverts _ _) = Q'.map ψ.f := ψ.map_s_comp_map Q' _
    have hg : Q'.map χ.s ≫ Q'.map ψ.s ≫ g = Q'.map χ.f := by rw [hχ]; exact χ.map_s_comp_map Q' _
    have key : Q'.map (χ.s ≫ ψ.f) = Q'.map χ.f := by
      refine map_eq_of_map_left_eq p φ Q Q' _ _ ?_
      have h3 : G.map (Q'.map (χ.s ≫ ψ.f)) = G.map (Q'.map χ.f) := by
        rw [Q'.map_comp, ← hf, ← hg, G.map_comp, G.map_comp, h, G.map_comp, G.map_comp]
      have n1 : G.map (Q'.map (χ.s ≫ ψ.f)) ≫ i.hom.app B = i.hom.app _ ≫ Q.map (χ.s ≫ ψ.f).left :=
        i.hom.naturality _
      have n2 : G.map (Q'.map χ.f) ≫ i.hom.app B = i.hom.app _ ≫ Q.map χ.f.left := i.hom.naturality _
      exact (cancel_epi (i.hom.app χ.X')).1 (n1.symm.trans ((congrArg (fun r => r ≫ _) h3).trans n2))
    rw [← cancel_epi (Q'.map ψ.s), hf, ← cancel_epi (Q'.map χ.s), hg, ← Q'.map_comp, key]
  have e : G.Full := ⟨fun {X Y} g => by
    let a := Q'.objObjPreimageIso X
    let b := Q'.objObjPreimageIso Y
    obtain ⟨k, hk⟩ := hfull _ _ (G.map a.hom ≫ g ≫ G.map b.inv)
    refine ⟨a.inv ≫ k ≫ b.hom, ?_⟩
    rw [G.map_comp, G.map_comp, hk]
    simp [← G.map_comp, ← G.map_comp_assoc]⟩
  have e' : G.Faithful := ⟨fun {X Y} f g h => by
    let a := Q'.objObjPreimageIso X
    let b := Q'.objObjPreimageIso Y
    have := hfaith _ _ (a.hom ≫ f ≫ b.inv) (a.hom ≫ g ≫ b.inv) (by simp [h])
    simpa using this⟩
  have e'' : G.EssSurj := ⟨fun Y => by
    let X := Q.objPreimage Y
    obtain ⟨c, ⟨w⟩⟩ := ((initial_iff_of_isCofiltered φ).1 inferInstance).1 (p.obj X)
    obtain ⟨Z, t, -, ht, -⟩ := exists_baseChange_object p φ X c w
    have hi : IsIso (Q.map t) := Localization.inverts Q (cartesianArrows p) t ht
    exact ⟨Q'.obj Z, ⟨i.app Z ≪≫ @asIso _ _ _ _ (Q.map t) hi ≪≫ Q.objObjPreimageIso Y⟩⟩⟩
  exact { }

end

section

variable {E : Type u} {F : Type u'} {E' : Type u₁} [Category.{v} E] [Category.{v'} F] [Category.{v₁} E']
  (p : F ⥤ E) (φ : E' ⥤ E)

/-- The functor between the inductive limits given by a change of base. -/
noncomputable def fibredColimitBaseChange : FibredColimit (BaseChange.snd p φ) ⥤ FibredColimit p :=
  Localization.Construction.lift (BaseChange.fst p φ ⋙ (cartesianArrows p).Q) fun _ _ m hm =>
    (cartesianArrows p).Q_inverts _ ((cartesianArrows_snd_iff p φ m).1 hm)

/-- VI.6.7 2), for the category `FibredColimit` itself. -/
theorem isEquivalence_fibredColimitBaseChange [p.IsFibered] [IsCofiltered E'] [φ.Initial]
    [IsCofilteredOrEmpty E] : (fibredColimitBaseChange p φ).IsEquivalence :=
  isEquivalence_fibredColimit_baseChange p φ (cartesianArrows p).Q (cartesianArrows (BaseChange.snd p φ)).Q _
    (eqToIso (Localization.Construction.fac _ _))

/-- VI.6.7 1): the case of `E/ξ ⥤ E`. -/
theorem isEquivalence_fibredColimitBaseChange_over [p.IsFibered] [IsCofiltered E] (ξ : E) :
    (fibredColimitBaseChange p (Over.forget ξ)).IsEquivalence := by
  have : IsCofiltered (Over ξ) := inferInstance
  have : (Over.forget ξ).Initial := inferInstance
  exact isEquivalence_fibredColimitBaseChange p (Over.forget ξ)

end

end SGA.SGA4.ExposeVI
