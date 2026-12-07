/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeV.GaloisCategories

/-!
# SGA 1, Exposé V, 5.11: principal homogeneous objects

Let `C` be a Galois category, `F` a fibre functor, and `X` an object on which a finite group `G` acts on
the right (`α : G →* (Aut X)ᵐᵒᵖ`).

SGA calls `X` formally principal homogeneous if `X × G_C ⟶ X × X` is an isomorphism, and principal
homogeneous if moreover `X/G` is the final object. Here `X × G_C` is the sum of copies of `X`, one for
each element of `G`, and the map is `actionMap`.

* `isFormallyPrincipal_iff`: `X` is formally principal homogeneous if and only if any two points of
  `F(X)` are related by exactly one element of `G`, i.e. `F(X)` is principal homogeneous or empty.
* `isPrincipal_iff`: `X` is principal homogeneous if and only if moreover `F(X)` is not empty.
* `existsUnique_iso_of_torsorHom_eq`: a triple `(X, G, a)`, with `a ∈ F(X)`, is determined by its
  homomorphism `π → G`, up to a unique isomorphism. (Every continuous homomorphism occurs:
  `exists_torsorHom_eq`.)

The definition `IsPrincipalHomogeneous` of `GaloisCategories` is the condition of the first point. So it
also allows the empty object.
-/

universe u₁ u₂ w

namespace SGA.SGA1.ExposeV

open CategoryTheory Limits PreGaloisCategory Functor

variable {C : Type u₁} [Category.{u₂} C] [GaloisCategory C] (F : C ⥤ FintypeCat.{w}) [FiberFunctor F]
  {G : Type*} [Group G] [Finite G] {X : C} (α : G →* (Aut X)ᵐᵒᵖ)

/-- V.5.11: the canonical map `X × G_C ⟶ X × X`, `(x, g) ↦ (x, x g)`. The object `X × G_C` is the sum of
copies of `X`, one for each `g ∈ G`. -/
noncomputable def actionMap : (∐ fun _ : G ↦ X) ⟶ X ⨯ X :=
  Sigma.desc fun g ↦ prod.lift (𝟙 X) (α g).unop.hom

/-- V.5.11: `X` is *formally principal homogeneous* under `G` if `X × G_C ⟶ X × X` is an
isomorphism. -/
def IsFormallyPrincipal : Prop := IsIso (actionMap α)

omit [Finite G] in
/-- V.5.11: the final object is the quotient of `X` by `G`: every map from `X` which is invariant under
`G` comes from exactly one map from the final object. -/
def IsQuotientTerminal : Prop :=
  ∀ ⦃Z : C⦄ (h : X ⟶ Z), (∀ g, (α g).unop.hom ≫ h = h) →
    ∃! e : ⊤_ C ⟶ Z, terminal.from X ≫ e = h

/-- V.5.11: `X` is *principal homogeneous* under `G` if it is formally principal homogeneous and `X/G`
is the final object. -/
def IsPrincipal : Prop := IsFormallyPrincipal α ∧ IsQuotientTerminal α

/-- The fibre of a finite sum is a disjoint union. -/
lemma eq_of_map_sigmaι_eq {J : Type*} [Finite J] (f : J → C) {i j : J} {a : F.obj (f i)}
    {b : F.obj (f j)} (h : F.map (Sigma.ι f i) a = F.map (Sigma.ι f j) b) : i = j := by
  let hc := isColimitOfPreserves (F ⋙ FintypeCat.incl) (coproductIsCoproduct f)
  let s : Cocone (Discrete.functor f ⋙ F ⋙ FintypeCat.incl) :=
    { pt := ULift.{w} Prop
      ι := Discrete.natTrans fun k ↦ ↾fun _ ↦ ULift.up (k.as = j) }
  have hk (k : J) (c : F.obj (f k)) :
      (hc.desc s : (F ⋙ FintypeCat.incl).obj (∐ f) ⟶ _) (F.map (Sigma.ι f k) c) =
        ULift.up (k = j) :=
    ConcreteCategory.congr_hom (hc.fac s ⟨k⟩) c
  have h₁ := (hk i a).symm.trans ((congrArg _ h).trans (hk j b))
  have h₂ : (i = j) = (j = j) := ULift.up_injective h₁
  exact h₂.mpr rfl

/-- V.5.11: `X` is formally principal homogeneous if and only if any two points of the fibre are related
by exactly one element of `G` (so `F(X)` is principal homogeneous or empty). -/
theorem isFormallyPrincipal_iff : IsFormallyPrincipal α ↔ IsPrincipalHomogeneous F α := by
  have hfst (g : G) (x : F.obj X) :
      F.map prod.fst (F.map (actionMap α) (F.map (Sigma.ι (fun _ : G ↦ X) g) x)) = x := by
    have h : Sigma.ι (fun _ : G ↦ X) g ≫ actionMap α ≫ prod.fst = 𝟙 X := by
      rw [actionMap, Sigma.ι_desc_assoc, prod.lift_fst]
    rw [← FintypeCat.comp_apply, ← F.map_comp, ← FintypeCat.comp_apply, ← F.map_comp, h, F.map_id,
      FintypeCat.id_apply]
  have hsnd (g : G) (x : F.obj X) :
      F.map prod.snd (F.map (actionMap α) (F.map (Sigma.ι (fun _ : G ↦ X) g) x)) =
        F.map (α g).unop.hom x := by
    have h : Sigma.ι (fun _ : G ↦ X) g ≫ actionMap α ≫ prod.snd = (α g).unop.hom := by
      rw [actionMap, Sigma.ι_desc_assoc, prod.lift_snd]
    rw [← FintypeCat.comp_apply, ← F.map_comp, ← FintypeCat.comp_apply, ← F.map_comp, h]
  have hiso : IsFormallyPrincipal α ↔ Function.Bijective (F.map (actionMap α)) := by
    rw [IsFormallyPrincipal, ← isIso_iff_of_reflects_iso (actionMap α) F]
    exact ConcreteCategory.isIso_iff_bijective _
  rw [hiso]
  constructor
  · intro hb x y
    obtain ⟨z, hz₁, hz₂⟩ := exists_map_fst_snd F (A := X) (X := X) x y
    obtain ⟨t, rfl⟩ := hb.2 z
    obtain ⟨g, b, rfl⟩ := exists_map_sigmaι F (fun _ : G ↦ X) t
    rw [hfst] at hz₁
    rw [hsnd] at hz₂
    subst hz₁
    refine ⟨g, hz₂, fun g' hg' ↦ ?_⟩
    refine eq_of_map_sigmaι_eq F (fun _ : G ↦ X) (a := b) (b := b) (hb.1 ?_)
    refine ext_map_fst_snd F ?_ ?_
    · rw [hfst, hfst]
    · rw [hsnd, hsnd, hz₂]
      exact hg'
  · intro h
    constructor
    · intro t t' htt'
      obtain ⟨g, b, rfl⟩ := exists_map_sigmaι F (fun _ : G ↦ X) t
      obtain ⟨g', b', rfl⟩ := exists_map_sigmaι F (fun _ : G ↦ X) t'
      have h₁ := congrArg (F.map prod.fst) htt'
      have h₂ := congrArg (F.map prod.snd) htt'
      rw [hfst, hfst] at h₁
      rw [hsnd, hsnd] at h₂
      subst h₁
      rw [(h b _).unique rfl h₂.symm]
    · intro z
      obtain ⟨g, hg, -⟩ := h (F.map prod.fst z) (F.map prod.snd z)
      refine ⟨F.map (Sigma.ι (fun _ : G ↦ X) g) (F.map prod.fst z), ext_map_fst_snd F ?_ ?_⟩
      · rw [hfst]
      · rw [hsnd, hg]

omit [Finite G] in
/-- V.5.11: for a formally principal homogeneous object, "`X/G` is the final object" means that the
fibre is not empty. -/
theorem isQuotientTerminal_iff (hα : IsPrincipalHomogeneous F α) :
    IsQuotientTerminal α ↔ Nonempty (F.obj X) := by
  constructor
  · intro h
    by_contra hX
    rw [not_nonempty_iff] at hX
    -- an object with empty fibre is initial
    have hI : IsInitial X := ((initial_iff_fiber_empty F X).mpr hX).some
    obtain ⟨e, -, -⟩ := h (𝟙 X) fun g ↦ hI.hom_ext _ _
    obtain ⟨t⟩ := nonempty_obj_terminal F
    exact hX.false (F.map e t)
  · rintro ⟨x⟩ Z h hh
    have := subsingleton_obj_terminal F
    have hconst (y : F.obj X) : F.map h y = F.map h x := by
      obtain ⟨g, hg, -⟩ := hα x y
      rw [← hg, ← FintypeCat.comp_apply, ← F.map_comp, hh]
    -- the point `F(h)(x)` is fixed by `Aut F`, so it comes from a map from the final object
    let ψ : (functorToAction F).obj (⊤_ C) ⟶ (functorToAction F).obj Z :=
      ⟨FintypeCat.homMk fun _ ↦ F.map h x, fun σ ↦ by
        ext t
        exact ((mulAction_naturality F σ h x).trans (hconst _)).symm⟩
    obtain ⟨e, hψ⟩ := (functorToAction F).map_surjective ψ
    have he (t : F.obj (⊤_ C)) : F.map e t = F.map h x :=
      ConcreteCategory.congr_hom (congrArg Action.Hom.hom hψ) t
    -- maps are determined on fibres
    have hfaith {A B : C} {a b : A ⟶ B} (hab : ∀ t, F.map a t = F.map b t) : a = b :=
      F.map_injective (FintypeCat.hom_ext _ _ hab)
    refine ⟨e, hfaith fun t ↦ ?_, fun e' he' ↦ hfaith fun t ↦ ?_⟩
    · rw [F.map_comp, FintypeCat.comp_apply, he]
      exact (hconst t).symm
    · have ht : t = F.map (terminal.from X) x :=
        Subsingleton.elim (α := F.obj (⊤_ C)) _ _
      rw [he, ht, ← FintypeCat.comp_apply, ← F.map_comp, he']

/-- V.5.11: `X` is principal homogeneous under `G` if and only if its fibre is a principal homogeneous
set under `G`: it is not empty, and any two points are related by exactly one element of `G`. -/
theorem isPrincipal_iff :
    IsPrincipal α ↔ IsPrincipalHomogeneous F α ∧ Nonempty (F.obj X) := by
  rw [IsPrincipal, isFormallyPrincipal_iff F α]
  exact and_congr_right fun h ↦ isQuotientTerminal_iff F α h

section Uniqueness

variable {F α}

omit [Finite G] in
/-- V.5.11, "in an essentially unique way": two principal homogeneous objects under `G` with marked
points, which define the same homomorphism `π → G`, are isomorphic by exactly one isomorphism which is
compatible with `G` and with the marked points. -/
theorem existsUnique_iso_of_torsorHom_eq {X' : C} {α' : G →* (Aut X')ᵐᵒᵖ}
    (hα : IsPrincipalHomogeneous F α) (hα' : IsPrincipalHomogeneous F α') (a : F.obj X)
    (a' : F.obj X') (h : torsorHom hα a = torsorHom hα' a') :
    ∃! e : X ≅ X', (∀ g, (α g).unop.hom ≫ e.hom = e.hom ≫ (α' g).unop.hom) ∧
      F.map e.hom a = a' := by
  -- the bijection `a g ↦ a' g` of the fibres
  let u := Equiv.ofBijective _ (hα.bijective a)
  let u' := Equiv.ofBijective _ (hα'.bijective a')
  have hu (g : G) : u g = F.map (α g).unop.hom a := rfl
  have hu' (g : G) : u' g = F.map (α' g).unop.hom a' := rfl
  have hmul (g g' : G) : F.map (α g').unop.hom (u g) = u (g * g') := by
    rw [hu, hu, ← FintypeCat.comp_apply, ← F.map_comp, map_mul]
    rfl
  have hmul' (g g' : G) : F.map (α' g').unop.hom (u' g) = u' (g * g') := by
    rw [hu', hu', ← FintypeCat.comp_apply, ← F.map_comp, map_mul]
    rfl
  have hsmul (σ : Aut F) (g : G) : σ • u g = u (torsorHom hα a σ * g) := by
    rw [hu, mulAction_naturality, ← torsorHom_spec hα a σ, ← hu (torsorHom hα a σ), hmul]
  have hsmul' (σ : Aut F) (g : G) : σ • u' g = u' (torsorHom hα a σ * g) := by
    rw [hu', mulAction_naturality, ← torsorHom_spec hα' a' σ, ← hu' (torsorHom hα' a' σ), hmul', h]
  let θ : F.obj X ≃ F.obj X' := u.symm.trans u'
  have hθ (g : G) : θ (u g) = u' g := congrArg u' (u.symm_apply_apply g)
  let φ : (functorToAction F).obj X ⟶ (functorToAction F).obj X' :=
    ⟨FintypeCat.homMk θ, fun σ ↦ by
      ext x
      obtain ⟨g, rfl⟩ := u.surjective x
      change θ (σ • u g) = σ • θ (u g)
      rw [hsmul, hθ, hθ, hsmul']⟩
  obtain ⟨f, hf⟩ := (functorToAction F).map_surjective φ
  have hfθ (x : F.obj X) : F.map f x = θ x :=
    ConcreteCategory.congr_hom (congrArg Action.Hom.hom hf) x
  have hiso : IsIso f := by
    rw [← isIso_iff_of_reflects_iso f F, ConcreteCategory.isIso_iff_bijective]
    have : (F.map f : F.obj X → F.obj X') = θ := funext hfθ
    exact this ▸ θ.bijective
  have hfaith {A B : C} {a b : A ⟶ B} (hab : ∀ t, F.map a t = F.map b t) : a = b :=
    F.map_injective (FintypeCat.hom_ext _ _ hab)
  have ha : u 1 = a := by
    rw [hu, map_one]
    change F.map (𝟙 X) a = a
    rw [F.map_id, FintypeCat.id_apply]
  have ha' : u' 1 = a' := by
    rw [hu', map_one]
    change F.map (𝟙 X') a' = a'
    rw [F.map_id, FintypeCat.id_apply]
  refine ⟨asIso f, ⟨fun g ↦ hfaith fun x ↦ ?_, ?_⟩, fun e ⟨he₁, he₂⟩ ↦ ?_⟩
  · obtain ⟨g', rfl⟩ := u.surjective x
    rw [asIso_hom, F.map_comp, F.map_comp, FintypeCat.comp_apply, FintypeCat.comp_apply, hmul, hfθ,
      hfθ, hθ, hθ, hmul']
  · rw [asIso_hom, hfθ, ← ha, hθ, ha']
  · refine Iso.ext (hfaith fun x ↦ ?_)
    obtain ⟨g, rfl⟩ := u.surjective x
    rw [asIso_hom, hfθ, hθ, hu, ← FintypeCat.comp_apply, ← F.map_comp, he₁, F.map_comp,
      FintypeCat.comp_apply, he₂, hu']

end Uniqueness

end SGA.SGA1.ExposeV
