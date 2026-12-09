/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA4.ExposeIV.RightAdjoints
import SGA.Foundations.Topos.MorphismOfTopoi

/-!
# SGA 4, Exposé IV, 4.7.5: a counterexample

SGA's 4.7.5 describes the morphisms of topoi which come from cocontinuous functors of sites. A note
of the new edition says the statement is not correct: the condition given amounts to `F^*`
commuting with all products, while for the identity functor `(C, J) → (C, ⊥)`, which is
cocontinuous, `F^*` is the associated sheaf functor, which in general does not.

Here `C = ℕᵒᵖ` with the dense topology (a sieve on `n` covers when it is not empty), where a sheaf
is a germ at infinity. The presheaves `Pᵢ : n ↦ [i ≤ n]` each have a section over `0` after
sheafification (`nonempty_obj_zero`), while their product is empty, hence an empty sheaf
(`not_preservesLimitsOfShape_presheafToSheaf`). The inverse image of the morphism of topoi given by
the identity is the associated sheaf functor on the nose
(`not_preservesLimitsOfShape_inverseImage_ofIsCocontinuous`).
-/

open CategoryTheory Limits Opposite

namespace SGA.SGA4.ExposeIV

/-- The dense topology on `ℕᵒᵖ`: a sieve on `n` covers if it contains some `m → n`. -/
abbrev denseNat : GrothendieckTopology ℕᵒᵖ := GrothendieckTopology.dense

/-- The presheaf `n ↦ [i ≤ n]` on `ℕᵒᵖ`. -/
def atLeastPresheaf (i : ℕ) : (ℕᵒᵖ)ᵒᵖ ⥤ Type where
  obj n := PLift (i ≤ n.unop.unop)
  map {n m} h := ↾fun p ↦ ⟨p.down.trans (leOfHom h.unop.unop)⟩

/-- The empty presheaf is a sheaf for the dense topology: no covering sieve is empty. -/
lemma isSheaf_const_pEmpty : Presheaf.IsSheaf denseNat ((Functor.const (ℕᵒᵖ)ᵒᵖ).obj PEmpty) := by
  rw [isSheaf_iff_isSheaf_of_type]
  intro X S hS x _
  obtain ⟨Z, g, hg⟩ := hS (𝟙 X)
  exact (x _ hg).elim

/-- An initial sheaf has no sections. -/
lemma isEmpty_obj_of_isInitial {G : Sheaf denseNat Type} (hG : IsInitial G) (X : (ℕᵒᵖ)ᵒᵖ) :
    IsEmpty (G.obj.obj X) :=
  ⟨fun y ↦ ((hG.to ⟨_, isSheaf_const_pEmpty⟩).hom.app X y).elim⟩

/-- A section of a sheaf over `i` extends to `0`. -/
lemma nonempty_obj_zero (F : Sheaf denseNat Type) {i : ℕ} (x : F.obj.obj (op (op i))) :
    Nonempty (F.obj.obj (op (op 0))) := by
  let f : (op i : ℕᵒᵖ) ⟶ op 0 := (homOfLE (Nat.zero_le i)).op
  let S : Sieve (op 0 : ℕᵒᵖ) := Sieve.generate (Presieve.singleton f)
  have hle {Y : ℕᵒᵖ} {g : Y ⟶ op 0} (hg : S.arrows g) : i ≤ Y.unop := by
    obtain ⟨_, a, _, ⟨⟩, -⟩ := hg
    exact leOfHom a.unop
  have hS : S ∈ denseNat (op 0) := by
    intro Y g
    refine ⟨op (max Y.unop i), (homOfLE (le_max_left _ _)).op, ?_⟩
    exact ⟨op i, (homOfLE (le_max_right _ _)).op, f, Presieve.singleton_self f,
      Subsingleton.elim _ _⟩
  let y : Presieve.FamilyOfElements F.obj S.arrows := fun Y g hg ↦
    F.obj.map (homOfLE (hle (g := g) hg)).op.op x
  have hy : y.Compatible := by
    intro Y₁ Y₂ Z g₁ g₂ f₁ f₂ h₁ h₂ _
    simp only [y, ← Functor.map_comp_apply]
    congr 1
  exact ⟨((isSheaf_iff_isSheaf_of_type denseNat F.obj).1 F.property S hS).amalgamate y hy⟩

/-- **IV 4.7.5** is false as printed (note of the new edition): sheafification for the dense
topology on `ℕᵒᵖ`, the inverse image of the morphism of topoi given by the cocontinuous functor
`id : (ℕᵒᵖ, dense) → (ℕᵒᵖ, trivial)`, does not commute with countable products. The product of the
presheaves `n ↦ [i ≤ n]` is empty, while each of them has a section on the associated sheaf. -/
theorem not_preservesLimitsOfShape_presheafToSheaf :
    ¬ PreservesLimitsOfShape (Discrete ℕ) (presheafToSheaf denseNat Type) := by
  intro h
  -- the product of the presheaves is empty, so initial
  have hQ (X : (ℕᵒᵖ)ᵒᵖ) : IsEmpty ((∏ᶜ atLeastPresheaf).obj X) :=
    ⟨fun q ↦ by
      have := ((Pi.π atLeastPresheaf (X.unop.unop + 1)).app X q).down
      omega⟩
  have hQi : IsInitial (∏ᶜ atLeastPresheaf) := IsInitial.ofUniqueHom
    (fun R ↦ ⟨fun X ↦ ↾fun q ↦ (hQ X).elim q, fun X _ _ ↦ by ext q; exact (hQ X).elim q⟩)
    fun R m ↦ NatTrans.ext (funext fun X ↦ by ext q; exact (hQ X).elim q)
  have ha : IsInitial ((presheafToSheaf denseNat Type).obj (∏ᶜ atLeastPresheaf)) :=
    IsInitial.isInitialObj (presheafToSheaf denseNat Type) _ hQi
  have hP : IsInitial (∏ᶜ fun i ↦ (presheafToSheaf denseNat Type).obj (atLeastPresheaf i)) :=
    ha.ofIso (PreservesProduct.iso (presheafToSheaf denseNat Type) atLeastPresheaf)
  -- but the product of the associated sheaves has a section over `0`
  have hne (i : ℕ) :
      Nonempty (((presheafToSheaf denseNat Type).obj (atLeastPresheaf i)).obj.obj (op (op 0))) :=
    nonempty_obj_zero _ ((toSheafify denseNat (atLeastPresheaf i)).app (op (op i)) ⟨le_refl i⟩)
  let G := fun i ↦ (presheafToSheaf denseNat Type).obj (atLeastPresheaf i)
  let e := PreservesProduct.iso (sheafToPresheaf denseNat Type ⋙ (evaluation _ _).obj (op (op 0))) G
  have := isEmpty_obj_of_isInitial hP (op (op 0))
  exact this.elim (e.inv ((Types.productIso _).inv fun i ↦ (hne i).some))


/-- The identity is cocontinuous from `(ℕᵒᵖ, dense)` to `(ℕᵒᵖ, ⊥)`: the only covering sieves of `⊥`
are the maximal ones. -/
instance : (𝟭 ℕᵒᵖ).IsCocontinuous denseNat ⊥ where
  cover_lift {X S} hS := by
    obtain rfl := GrothendieckTopology.bot_covering.mp hS
    rw [Sieve.functorPullback_top]
    exact denseNat.top_mem _

/-- **IV 4.7.5**, the counterexample of the new edition: the inverse image of the morphism of topoi
`(ℕᵒᵖ, dense)~ → (ℕᵒᵖ, ⊥)~` defined by the cocontinuous identity functor does not commute with
countable products, so it has no left adjoint. -/
theorem not_preservesLimitsOfShape_inverseImage_ofIsCocontinuous :
    ¬ PreservesLimitsOfShape (Discrete ℕ)
      (MorphismOfTopoi.ofIsCocontinuous Type (𝟭 ℕᵒᵖ) denseNat ⊥).inverseImage := by
  intro h
  refine not_preservesLimitsOfShape_presheafToSheaf ?_
  let e : (sheafBotEquivalence Type).inverse ⋙
      (MorphismOfTopoi.ofIsCocontinuous Type (𝟭 ℕᵒᵖ) denseNat ⊥).inverseImage ≅
      presheafToSheaf denseNat Type := Iso.refl _
  exact preservesLimitsOfShape_of_natIso e

end SGA.SGA4.ExposeIV
