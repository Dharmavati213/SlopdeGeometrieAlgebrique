/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.Algebra.Group.Shrink
import SGA.SGA3.ExposeX.HomDescent

/-!
# The characters of a group scheme over a test scheme

Let `H` be a group scheme over `S`. For an `S`-scheme `T`, `Chars H T` is the group of homomorphisms from `H` to the
multiplicative group over `T`.

* `charOf`: if `H_T` is isomorphic to `D_T(M)`, every `m ∈ M` defines a character over every `T`-scheme `T₀`.
* `bijective_charOf`: if `T₀` is connected, these are all the characters over `T₀`.
* `charsMap`: a homomorphism `H ⟶ G` over `T` defines a homomorphism `Chars G T →* Chars H T`.
* `bijective_charsMap`: if `T` is connected and `H_T` and `G_T` are diagonalizable, homomorphisms `H ⟶ G` over `T` are the same as
  homomorphisms `Chars G T →* Chars H T` (VIII 1.6).

## References

* SGA 3, Exposé VIII, 1.3, 1.6; Exposé X, §1.
-/

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open MonObj SGA.SGA3.ExposeVIII SGA.SGA3.ExposeIX GroupScheme

namespace SGA.SGA3.ExposeX

variable {S : Scheme.{u}} {H G K : Grp (Over S)} {M N : Type u} [CommGroup M] [CommGroup N]

section Chars

variable {T T₀ T₁ Z Z' : Over S}

/-- The characters of `H` over `T`: the homomorphisms from `H_T` to the multiplicative group. -/
abbrev Chars (H : Grp (Over S)) (T : Over S) : Type (u + 1) :=
  dualSubgroup (yonedaGrpObj H.X) (unitsFunctor S) (op T)

namespace Chars

/-- The value of a character at a point. -/
noncomputable def app (χ : Chars H T) (f : Z ⟶ T) (x : Z ⟶ H.X) : Γ(Z.left, ⊤)ˣ := χ.1 (op Z) f.op x

lemma app_mul (χ : Chars H T) (f : Z ⟶ T) (x y : Z ⟶ H.X) : χ.app f (x * y) = χ.app f x * χ.app f y :=
  map_mul (χ.1 (op Z) f.op) x y

lemma app_comp (χ : Chars H T) (f : Z ⟶ T) (h : Z' ⟶ Z) (x : Z ⟶ H.X) : χ.app (h ≫ f) (h ≫ x) =
    Units.map (h.left.appTop.hom : Γ(Z.left, ⊤) →* Γ(Z'.left, ⊤)) (χ.app f x) := (χ.2 f.op h.op x).symm

lemma ext_app {χ χ' : Chars H T} (h : ∀ ⦃Z : Over S⦄ (f : Z ⟶ T) (x : Z ⟶ H.X), χ.app f x = χ'.app f x) : χ = χ' :=
  dualSubgroup.ext fun _ f x ↦ h f.unop x

lemma mul_app (χ χ' : Chars H T) (f : Z ⟶ T) (x : Z ⟶ H.X) : (χ * χ').app f x = χ.app f x * χ'.app f x := rfl

lemma one_app (f : Z ⟶ T) (x : Z ⟶ H.X) : (1 : Chars H T).app f x = 1 := rfl

/-- The restriction of a character along `g : T₀ ⟶ T`. -/
noncomputable def res (g : T₀ ⟶ T) : Chars H T →* Chars H T₀ := dualSubgroup.restrict g.op

lemma res_app (g : T₀ ⟶ T) (χ : Chars H T) (f : Z ⟶ T₀) (x : Z ⟶ H.X) : (res g χ).app f x = χ.app (f ≫ g) x := rfl

lemma res_res (g : T₀ ⟶ T) (g' : T₁ ⟶ T₀) (χ : Chars H T) : res g' (res g χ) = res (g' ≫ g) χ :=
  ext_app fun Z f x ↦ by rw [res_app, res_app, res_app, Category.assoc]

lemma res_id (χ : Chars H T) : res (𝟙 T) χ = χ := ext_app fun Z f x ↦ by rw [res_app, Category.comp_id]

/-- A character, from its values. -/
noncomputable def mk' (a : ∀ ⦃Z : Over S⦄ (_ : Z ⟶ T) (_ : Z ⟶ H.X), Γ(Z.left, ⊤)ˣ)
    (hmul : ∀ ⦃Z : Over S⦄ (f : Z ⟶ T) (x y : Z ⟶ H.X), a f (x * y) = a f x * a f y)
    (hcomp : ∀ ⦃Z Z' : Over S⦄ (f : Z ⟶ T) (h : Z' ⟶ Z) (x : Z ⟶ H.X), a (h ≫ f) (h ≫ x) =
      Units.map (h.left.appTop.hom : Γ(Z.left, ⊤) →* Γ(Z'.left, ⊤)) (a f x)) : Chars H T :=
  ⟨fun Z f ↦ MonoidHom.mk' (M := Z.unop ⟶ H.X) (G := Γ(Z.unop.left, ⊤)ˣ) (fun x ↦ a f.unop x) (fun x y ↦ hmul f.unop x y),
    fun _ _ f h x ↦ (hcomp f.unop h.unop x).symm⟩

lemma mk'_app (a : ∀ ⦃Z : Over S⦄ (_ : Z ⟶ T) (_ : Z ⟶ H.X), Γ(Z.left, ⊤)ˣ) (hmul hcomp) (f : Z ⟶ T) (x : Z ⟶ H.X) :
    (mk' (H := H) a hmul hcomp).app f x = a f x := rfl

/-- A character is determined by its value at the universal point. -/
lemma ext_univ {χ χ' : Chars H T} (h : χ.app (fst T H.X) (snd T H.X) = χ'.app (fst T H.X) (snd T H.X)) : χ = χ' :=
  ext_app fun Z f x ↦ by
    have e (χ : Chars H T) : χ.app f x = Units.map ((lift f x).left.appTop.hom :
        Γ((T ⊗ H.X).left, ⊤) →* Γ(Z.left, ⊤)) (χ.app (fst T H.X) (snd T H.X)) := by
      rw [← app_comp, lift_fst, lift_snd]
    rw [e, e, h]

instance : Small.{u} (Chars H T) :=
  small_of_injective (f := fun χ : Chars H T ↦ χ.app (fst T H.X) (snd T H.X)) fun _ _ h ↦ ext_univ h

end Chars

end Chars

section CharOf

variable {T T₀ T₁ : Over S} (e : (GroupScheme.baseChange T.hom).obj H ≅ Grp.mk (diagonalizableGroup T.left M))

/-- If `H_T` is isomorphic to `D_T(M)`, every element of `M` defines a character of `H` over every `T`-scheme. -/
noncomputable def charOf (g : T₀ ⟶ T) : M →* Chars H T₀ where
  toFun m := Chars.mk' (fun _ f x ↦ pointCharEquiv e (f ≫ g) x m) (fun _ f x y ↦ by rw [map_mul]; rfl)
    fun Z Z' f h x ↦ by
      have e₁ : (h ≫ f) ≫ g = h ≫ f ≫ g := Category.assoc _ _ _
      rw [e₁, pointCharEquiv_comp]
      rfl
  map_one' := Chars.ext_app fun _ f x ↦ map_one (pointCharEquiv e (f ≫ g) x)
  map_mul' m m' := Chars.ext_app fun _ f x ↦ map_mul (pointCharEquiv e (f ≫ g) x) m m'

lemma charOf_app (g : T₀ ⟶ T) (m : M) {Z : Over S} (f : Z ⟶ T₀) (x : Z ⟶ H.X) :
    (charOf e g m).app f x = pointCharEquiv e (f ≫ g) x m := rfl

lemma res_charOf (g : T₀ ⟶ T) (k : T₁ ⟶ T₀) (m : M) : Chars.res k (charOf e g m) = charOf e (k ≫ g) m :=
  Chars.ext_app fun Z f x ↦ by rw [Chars.res_app, charOf_app, charOf_app, Category.assoc]

/-- VIII 1.3: if `H_T` is isomorphic to `D_T(M)`, the characters of `H` over a connected `T`-scheme are the elements of `M`. -/
theorem bijective_charOf (g : T₀ ⟶ T) [ConnectedSpace T₀.left] : Function.Bijective (charOf e g) := by
  let t₀ : T₀.left := (inferInstance : Nonempty T₀.left).some
  have hb := constantPairing_left_bijective S M (op T₀)
  constructor
  · refine (injective_iff_map_eq_one _).mpr fun m hm ↦ ?_
    have h1 : (constantPairing S M).left (op T₀) (LocallyConstant.const T₀.left m) =
        (constantPairing S M).left (op T₀) (1 : LocallyConstant T₀.left M) := by
      refine dualSubgroup.ext fun Z f χ' ↦ ?_
      let χ : M →* Γ(Z.unop.left, ⊤)ˣ := χ'
      have h2 := congrArg (fun c : Chars H T₀ ↦ c.app f.unop ((pointCharEquiv e (f.unop ≫ g)).symm χ)) hm
      have h3 : pointCharEquiv e (f.unop ≫ g) ((pointCharEquiv e (f.unop ≫ g)).symm χ) m = 1 := h2
      have h5 : pointCharEquiv e (f.unop ≫ g) ((pointCharEquiv e (f.unop ≫ g)).symm χ) = χ :=
        MulEquiv.apply_symm_apply (pointCharEquiv e (f.unop ≫ g)) χ
      rw [h5] at h3
      exact ((Scheme.evalUnit_const (T := Z.unop.left) m χ).trans h3).trans
        (Scheme.evalUnit_one_left (T := Z.unop.left) χ).symm
    have h4 : LocallyConstant.const T₀.left m = (1 : LocallyConstant T₀.left M) := hb.1 h1
    exact congrArg (fun c : LocallyConstant T₀.left M ↦ c t₀) h4
  · intro χ
    let θ : dualSubgroup (characterFunctor S M) (unitsFunctor S) (op T₀) :=
      ⟨fun Z f ↦ MonoidHom.mk' (M := (M →* Γ(Z.unop.left, ⊤)ˣ)) (G := Γ(Z.unop.left, ⊤)ˣ)
        (fun c ↦ χ.app f.unop ((pointCharEquiv e (f.unop ≫ g)).symm c))
        (fun c c' ↦ by rw [map_mul, Chars.app_mul]), fun Z Z' f h c' ↦ by
          let c : M →* Γ(Z.unop.left, ⊤)ˣ := c'
          have h2 : (pointCharEquiv e (h.unop ≫ f.unop ≫ g)).symm ((Units.map (h.unop.left.appTop.hom :
              Γ(Z.unop.left, ⊤) →* Γ(Z'.unop.left, ⊤))).comp c) = h.unop ≫ (pointCharEquiv e (f.unop ≫ g)).symm c := by
            refine (pointCharEquiv e (h.unop ≫ f.unop ≫ g)).injective ?_
            have h5 := MulEquiv.apply_symm_apply (pointCharEquiv e (f.unop ≫ g)) c
            rw [pointCharEquiv_comp, h5]
            exact MulEquiv.apply_symm_apply (pointCharEquiv e (h.unop ≫ f.unop ≫ g)) _
          refine (χ.app_comp f.unop h.unop ((pointCharEquiv e (f.unop ≫ g)).symm c)).symm.trans ?_
          rw [← h2]
          have e₁ : (h.unop ≫ f.unop) ≫ g = h.unop ≫ f.unop ≫ g := Category.assoc _ _ _
          change _ = χ.app (h.unop ≫ f.unop) ((pointCharEquiv e ((h.unop ≫ f.unop) ≫ g)).symm _)
          rw [e₁]
          rfl⟩
    obtain ⟨c, hc⟩ := hb.2 θ
    let c' : LocallyConstant T₀.left M := c
    have hconst : c' = LocallyConstant.const T₀.left (c' t₀) := LocallyConstant.ext fun t ↦
      IsLocallyConstant.apply_eq_of_preconnectedSpace c'.isLocallyConstant t t₀
    refine ⟨c' t₀, Chars.ext_app fun Z f x ↦ ?_⟩
    have h1 : ((constantPairing S M).left (op T₀) c).1 (op Z) f.op (pointCharEquiv e (f ≫ g) x) = χ.app f x := by
      rw [hc]
      change χ.app f ((pointCharEquiv e (f ≫ g)).symm (pointCharEquiv e (f ≫ g) x)) = _
      rw [MulEquiv.symm_apply_apply]
    rw [← h1, charOf_app]
    have h2 : c = LocallyConstant.const T₀.left (c' t₀) := hconst
    rw [h2]
    exact (Scheme.evalUnit_const (T := Z.left) (c' t₀) (pointCharEquiv e (f ≫ g) x)).symm

/-- The characters of `H` over a connected `T`-scheme, if `H_T` is isomorphic to `D_T(M)`. -/
noncomputable def charEquiv (g : T₀ ⟶ T) [ConnectedSpace T₀.left] : M ≃* Chars H T₀ :=
  MulEquiv.ofBijective (charOf e g) (bijective_charOf e g)

lemma charEquiv_apply (g : T₀ ⟶ T) [ConnectedSpace T₀.left] (m : M) : charEquiv e g m = charOf e g m := rfl

/-- If `H_T` is diagonalizable, characters over a connected `T`-scheme do not change if one restricts them to a connected scheme. -/
theorem bijective_res_chars {T T₀ T₁ : Over S} (hT : IsDiagonalizable ((GroupScheme.baseChange T.hom).obj H)) (g : T₀ ⟶ T)
    (k : T₁ ⟶ T₀) [ConnectedSpace T₀.left] [ConnectedSpace T₁.left] : Function.Bijective (Chars.res (H := H) k) := by
  obtain ⟨M, _, ⟨e⟩⟩ := hT
  have h1 : (Chars.res (H := H) k) ∘ (charOf e g) = charOf e (k ≫ g) := funext fun m ↦ res_charOf e g k m
  exact (Function.Bijective.of_comp_iff _ (bijective_charOf e g)).mp (h1 ▸ bijective_charOf e (k ≫ g))

end CharOf

section CharsMap

variable {T T₀ : Over S}

/-- The homomorphism on characters defined by a homomorphism of groups over `T`. -/
noncomputable def charsMap (φ : HomSections H G T) : Chars G T →* Chars H T where
  toFun χ := Chars.mk' (fun _ f x ↦ χ.app f (φ.app f x)) (fun _ f x y ↦ by rw [HomSections.app_mul, Chars.app_mul])
    fun _ _ f h x ↦ by rw [HomSections.app_comp, Chars.app_comp]
  map_one' := rfl
  map_mul' _ _ := rfl

lemma charsMap_app (φ : HomSections H G T) (χ : Chars G T) {Z : Over S} (f : Z ⟶ T) (x : Z ⟶ H.X) :
    (charsMap φ χ).app f x = χ.app f (φ.app f x) := rfl

lemma res_charsMap (g : T₀ ⟶ T) (φ : HomSections H G T) (χ : Chars G T) :
    Chars.res g (charsMap φ χ) = charsMap (φ.res g) (Chars.res g χ) := rfl

/-- If `H_T` and `G_T` are isomorphic to `D_T(M)` and `D_T(N)`, the homomorphism on characters of the homomorphism defined by
`ψ : N →* M`. -/
lemma charsMap_sectionsOfLocallyConstant (e : (GroupScheme.baseChange T.hom).obj H ≅ Grp.mk (diagonalizableGroup T.left M))
    (e' : (GroupScheme.baseChange T.hom).obj G ≅ Grp.mk (diagonalizableGroup T.left N)) (g : T₀ ⟶ T) (ψ : N →* M) (n : N) :
    charsMap (sectionsOfLocallyConstant e e' g ((LocallyConstant.constMonoidHom (X := T₀.left)).comp ψ)) (charOf e' g n) =
      charOf e g (ψ n) := by
  refine Chars.ext_app fun Z f x ↦ ?_
  rw [charsMap_app, charOf_app, charOf_app]
  have h1 : (sectionsOfLocallyConstant e e' g ((LocallyConstant.constMonoidHom (X := T₀.left)).comp ψ)).app f x =
    (pointCharEquiv e' (f ≫ g)).symm (charApp (characterFunctorHomSectionsEquiv S N M (op T₀)
      ((LocallyConstant.constMonoidHom (X := T₀.left)).comp ψ)) f (pointCharEquiv e (f ≫ g) x)) := rfl
  rw [h1, MulEquiv.apply_symm_apply, charApp_equiv]
  exact Scheme.evalUnit_const (ψ n) _

/-- VIII 1.6: if `T` is connected and `H_T`, `G_T` are diagonalizable, the homomorphisms from `H` to `G` over `T` are the
homomorphisms from the group of characters of `G` to the group of characters of `H`. -/
theorem bijective_charsMap [ConnectedSpace T.left] (hH : IsDiagonalizable ((GroupScheme.baseChange T.hom).obj H))
    (hG : IsDiagonalizable ((GroupScheme.baseChange T.hom).obj G)) :
    Function.Bijective (charsMap (H := H) (G := G) (T := T)) := by
  obtain ⟨M, _, ⟨e⟩⟩ := hH
  obtain ⟨N, _, ⟨e'⟩⟩ := hG
  let t₀ : T.left := (inferInstance : Nonempty T.left).some
  have hc : Function.Bijective fun ψ : N →* M ↦ (LocallyConstant.constMonoidHom (X := T.left)).comp ψ := by
    refine ⟨fun ψ ψ' h ↦ MonoidHom.ext fun n ↦ ?_, fun ψ ↦ ⟨(LocallyConstant.evalMonoidHom t₀).comp ψ,
      MonoidHom.ext fun n ↦ LocallyConstant.ext fun t ↦ ?_⟩⟩
    · exact congrArg (fun c : N →* LocallyConstant T.left M ↦ c n t₀) h
    · exact IsLocallyConstant.apply_eq_of_preconnectedSpace (ψ n).isLocallyConstant t₀ t
  have h1 := (bijective_sectionsOfLocallyConstant e e' (𝟙 T)).comp hc
  refine (Function.Bijective.of_comp_iff _ h1).mp ?_
  let E := charEquiv e (𝟙 T)
  let E' := charEquiv e' (𝟙 T)
  let conj : (N →* M) ≃ (Chars G T →* Chars H T) := (E'.monoidHomCongrLeft.toEquiv).trans E.monoidHomCongrRight.toEquiv
  refine (congrArg Function.Bijective (funext fun ψ ↦ ?_)).mp conj.bijective
  refine MonoidHom.ext fun χ ↦ ?_
  obtain ⟨n, rfl⟩ := E'.surjective χ
  refine Eq.trans ?_ (charsMap_sectionsOfLocallyConstant e e' (𝟙 T) ψ n).symm
  change E (ψ (E'.symm (E' n))) = E (ψ n)
  rw [MulEquiv.symm_apply_apply]

end CharsMap

end SGA.SGA3.ExposeX
