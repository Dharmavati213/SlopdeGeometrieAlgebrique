/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeIX.Integral

/-!
# Homomorphisms of groups of multiplicative type, as a sheaf

Let `H` and `G` be group schemes over `S`. For an `S`-scheme `T`, `GroupHomSections H G T` is the set of homomorphisms from `H` to
`G` over `T`.

* `pointCharEquiv`: if `H_T` is isomorphic to `D_T(M)`, the points of `H` with values in the `T`-schemes are the characters of
  `M`.
* `homSectionsEquiv`: if `H_T` and `G_T` are isomorphic to `D_T(M)` and `D_T(N)`, the homomorphisms over `T` are the homomorphisms
  from `N` to the group of locally constant maps `T → M`. This is compatible with base change.
* `homOfSections`, `sectionsOfHom`: homomorphisms over `T` are homomorphisms of the base changes.

## References

* SGA 3, Exposé VIII, 1.4; Exposé X, 2.1.
-/

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open MonObj SGA.SGA3.ExposeVIII SGA.SGA3.ExposeIX GroupScheme

namespace SGA.SGA3.ExposeX

variable {S : Scheme.{u}} {H G : Grp (Over S)} {M N : Type u} [CommGroup M] [CommGroup N]

section Points

variable {T Z Z' : Over S}

/-- A `T`-scheme, as a scheme over the underlying scheme of `T`. -/
noncomputable abbrev overLeft (f : Z ⟶ T) : Over T.left := Over.mk f.left

/-- A `T`-scheme, as a scheme over `S`. -/
noncomputable def overLeftIso (f : Z ⟶ T) : (Over.map T.hom).obj (overLeft f) ≅ Z :=
  Over.isoMk (Iso.refl _) (by
    change 𝟙 _ ≫ Z.hom = f.left ≫ T.hom
    rw [Category.id_comp, Over.w])

/-- The points of `H` with values in a `T`-scheme are the points of the base change of `H`. -/
noncomputable def leftPoints (H : Grp (Over S)) (f : Z ⟶ T) :
    (Z ⟶ H.X) ≃* (overLeft f ⟶ (Over.pullback T.hom).obj H.X) :=
  (precompMulEquiv (overLeftIso f) H.X).trans (GroupScheme.pointsMulEquiv T.hom H.X (overLeft f)).symm

/-- The map of `T`-schemes defined by a map over `T`. -/
noncomputable abbrev overLeftMap (f : Z ⟶ T) (h : Z' ⟶ Z) : overLeft (h ≫ f) ⟶ overLeft f := Over.homMk h.left rfl

lemma leftPoints_comp (f : Z ⟶ T) (h : Z' ⟶ Z) (x : Z ⟶ H.X) :
    leftPoints H (h ≫ f) (h ≫ x) = overLeftMap f h ≫ leftPoints H f x := by
  refine (GroupScheme.pointsMulEquiv T.hom H.X (overLeft (h ≫ f))).injective ?_
  refine (MulEquiv.apply_symm_apply _ _).trans ?_
  refine Eq.trans ?_ (GroupScheme.pointsMulEquiv_comp _ _ _ _).symm
  refine Eq.trans ?_ (congrArg (_ ≫ ·) (MulEquiv.apply_symm_apply _ _)).symm
  ext1
  change 𝟙 _ ≫ h.left ≫ x.left = h.left ≫ 𝟙 _ ≫ x.left
  rw [Category.id_comp, Category.id_comp]

/-- If `H_T` is isomorphic to `D_T(M)`, the points of `H` with values in a `T`-scheme are the characters of `M`. -/
noncomputable def pointCharEquiv (e : (GroupScheme.baseChange T.hom).obj H ≅ Grp.mk (diagonalizableGroup T.left M))
    (f : Z ⟶ T) : (Z ⟶ H.X) ≃* (M →* Γ(Z.left, ⊤)ˣ) :=
  (leftPoints H f).trans ((postcompMulEquiv e (overLeft f)).trans (diagonalizableGroupPoints (M := M) (overLeft f)))

lemma pointCharEquiv_comp (e : (GroupScheme.baseChange T.hom).obj H ≅ Grp.mk (diagonalizableGroup T.left M))
    (f : Z ⟶ T) (h : Z' ⟶ Z) (x : Z ⟶ H.X) :
    pointCharEquiv e (h ≫ f) (h ≫ x) = (Units.map (h.left.appTop.hom : Γ(Z.left, ⊤) →* Γ(Z'.left, ⊤))).comp
      (pointCharEquiv e f x) := by
  have h1 : pointCharEquiv e (h ≫ f) (h ≫ x) = diagonalizableGroupPoints (overLeft (h ≫ f))
      (overLeftMap f h ≫ (leftPoints H f x ≫ e.hom.hom.hom)) := by
    change diagonalizableGroupPoints (overLeft (h ≫ f)) (leftPoints H (h ≫ f) (h ≫ x) ≫ e.hom.hom.hom) = _
    rw [leftPoints_comp]
    exact congrArg (diagonalizableGroupPoints (overLeft (h ≫ f))) (Category.assoc _ _ _)
  rw [h1]
  exact diagonalizableGroupPoints_comp (overLeftMap f h) (leftPoints H f x ≫ e.hom.hom.hom)

end Points

section Sections

/-- The homomorphisms from `H` to `G` over `T`. -/
abbrev HomSections (H G : Grp (Over S)) (T : Over S) : Type (u + 1) :=
  GroupHomSections (yonedaGrpObj H.X) (yonedaGrpObj G.X) (op T)

/-- The value of a homomorphism over `T` at a point. -/
noncomputable def HomSections.app {T : Over S} (φ : HomSections H G T) {Z : Over S} (f : Z ⟶ T) (x : Z ⟶ H.X) : Z ⟶ G.X :=
  φ.1 (op Z) f.op x

lemma HomSections.app_mul {T : Over S} (φ : HomSections H G T) {Z : Over S} (f : Z ⟶ T) (x y : Z ⟶ H.X) :
    φ.app f (x * y) = φ.app f x * φ.app f y := map_mul (φ.1 (op Z) f.op) x y

lemma HomSections.app_comp {T : Over S} (φ : HomSections H G T) {Z Z' : Over S} (f : Z ⟶ T) (h : Z' ⟶ Z) (x : Z ⟶ H.X) :
    φ.app (h ≫ f) (h ≫ x) = h ≫ φ.app f x := (φ.2 f.op h.op x).symm

lemma HomSections.ext_app {T : Over S} {φ ψ : HomSections H G T}
    (h : ∀ ⦃Z : Over S⦄ (f : Z ⟶ T) (x : Z ⟶ H.X), φ.app f x = ψ.app f x) : φ = ψ :=
  GroupHomSections.ext fun Z f x ↦ h f.unop x

/-- The restriction of a homomorphism over `T` along `g : T' ⟶ T`. -/
noncomputable def HomSections.res {T T' : Over S} (g : T' ⟶ T) (φ : HomSections H G T) : HomSections H G T' :=
  GroupHomSections.restrict g.op φ

lemma HomSections.res_app {T T' : Over S} (g : T' ⟶ T) (φ : HomSections H G T) {Z : Over S} (f : Z ⟶ T') (x : Z ⟶ H.X) :
    (φ.res g).app f x = φ.app (f ≫ g) x := rfl

/-- A homomorphism over `T`, from its values. -/
noncomputable def HomSections.mk' {T : Over S} (a : ∀ ⦃Z : Over S⦄ (_ : Z ⟶ T) (_ : Z ⟶ H.X), (Z ⟶ G.X))
    (hmul : ∀ ⦃Z : Over S⦄ (f : Z ⟶ T) (x y : Z ⟶ H.X), a f (x * y) = a f x * a f y)
    (hcomp : ∀ ⦃Z Z' : Over S⦄ (f : Z ⟶ T) (h : Z' ⟶ Z) (x : Z ⟶ H.X), a (h ≫ f) (h ≫ x) = h ≫ a f x) :
    HomSections H G T :=
  ⟨fun Z f ↦ MonoidHom.mk' (M := Z.unop ⟶ H.X) (G := Z.unop ⟶ G.X) (fun x ↦ a f.unop x) (fun x y ↦ hmul f.unop x y),
    fun Z Z' f h x ↦ (hcomp f.unop h.unop x).symm⟩

lemma HomSections.mk'_app {T : Over S} (a : ∀ ⦃Z : Over S⦄ (_ : Z ⟶ T) (_ : Z ⟶ H.X), (Z ⟶ G.X)) (hmul hcomp) {Z : Over S}
    (f : Z ⟶ T) (x : Z ⟶ H.X) : (HomSections.mk' (H := H) (G := G) a hmul hcomp).app f x = a f x := rfl

variable {T : Over S}

/-- The value at a character of a homomorphism of character functors. -/
noncomputable def charApp (θ : GroupHomSections (characterFunctor S M) (characterFunctor S N) (op T)) {Z : Over S}
    (f : Z ⟶ T) : (M →* Γ(Z.left, ⊤)ˣ) →* (N →* Γ(Z.left, ⊤)ˣ) := θ.1 (op Z) f.op

lemma charApp_comp (θ : GroupHomSections (characterFunctor S M) (characterFunctor S N) (op T)) {Z Z' : Over S}
    (f : Z ⟶ T) (h : Z' ⟶ Z) (χ : M →* Γ(Z.left, ⊤)ˣ) :
    charApp θ (h ≫ f) ((Units.map (h.left.appTop.hom : Γ(Z.left, ⊤) →* Γ(Z'.left, ⊤))).comp χ) =
      (Units.map (h.left.appTop.hom : Γ(Z.left, ⊤) →* Γ(Z'.left, ⊤))).comp (charApp θ f χ) := (θ.2 f.op h.op χ).symm

lemma charApp_ext {θ θ' : GroupHomSections (characterFunctor S M) (characterFunctor S N) (op T)}
    (h : ∀ ⦃Z : Over S⦄ (f : Z ⟶ T) (χ : M →* Γ(Z.left, ⊤)ˣ), charApp θ f χ = charApp θ' f χ) : θ = θ' :=
  GroupHomSections.ext fun _ f χ ↦ h f.unop χ

lemma charApp_equiv (ψ : N →* LocallyConstant T.left M) {Z : Over S} (f : Z ⟶ T) (χ : M →* Γ(Z.left, ⊤)ˣ) (n : N) :
    charApp (characterFunctorHomSectionsEquiv S N M (op T) ψ) f χ n =
      Scheme.evalUnit (Scheme.pullbackLocallyConstant f.left (ψ n)) χ :=
  characterFunctorHomSectionsEquiv_apply S N M ψ f.op χ n

/-- A homomorphism of character functors, from its values. -/
noncomputable def charMk (a : ∀ ⦃Z : Over S⦄ (_ : Z ⟶ T), (M →* Γ(Z.left, ⊤)ˣ) →* (N →* Γ(Z.left, ⊤)ˣ))
    (hcomp : ∀ ⦃Z Z' : Over S⦄ (f : Z ⟶ T) (h : Z' ⟶ Z) (χ : M →* Γ(Z.left, ⊤)ˣ),
      a (h ≫ f) ((Units.map (h.left.appTop.hom : Γ(Z.left, ⊤) →* Γ(Z'.left, ⊤))).comp χ) =
        (Units.map (h.left.appTop.hom : Γ(Z.left, ⊤) →* Γ(Z'.left, ⊤))).comp (a f χ)) :
    GroupHomSections (characterFunctor S M) (characterFunctor S N) (op T) :=
  ⟨fun _ f ↦ a f.unop, fun _ _ f h χ ↦ (hcomp f.unop h.unop χ).symm⟩

lemma charApp_charMk (a : ∀ ⦃Z : Over S⦄ (_ : Z ⟶ T), (M →* Γ(Z.left, ⊤)ˣ) →* (N →* Γ(Z.left, ⊤)ˣ)) (hcomp)
    {Z : Over S} (f : Z ⟶ T) : charApp (charMk a hcomp) f = a f := rfl

variable (e : (GroupScheme.baseChange T.hom).obj H ≅ Grp.mk (diagonalizableGroup T.left M))
  (e' : (GroupScheme.baseChange T.hom).obj G ≅ Grp.mk (diagonalizableGroup T.left N)) {T₀ : Over S} (g : T₀ ⟶ T)

/-- The homomorphism over `T₀` defined by a homomorphism from `N` to the group of locally constant maps `T₀ → M`, if `H_T` and
`G_T` are isomorphic to `D_T(M)` and `D_T(N)`, and `T₀` is a `T`-scheme. -/
noncomputable def sectionsOfLocallyConstant (ψ : N →* LocallyConstant T₀.left M) : HomSections H G T₀ :=
  HomSections.mk' (fun _ f x ↦ (pointCharEquiv e' (f ≫ g)).symm
      (charApp (characterFunctorHomSectionsEquiv S N M (op T₀) ψ) f (pointCharEquiv e (f ≫ g) x)))
    (fun _ f x y ↦ by rw [map_mul, map_mul, map_mul])
    fun _ _ f h x ↦ by
      have e₁ : (h ≫ f) ≫ g = h ≫ f ≫ g := Category.assoc _ _ _
      rw [e₁]
      refine (pointCharEquiv e' (h ≫ f ≫ g)).injective ?_
      rw [MulEquiv.apply_symm_apply, pointCharEquiv_comp e, pointCharEquiv_comp e', MulEquiv.apply_symm_apply, charApp_comp]

/-- If `H_T` and `G_T` are isomorphic to `D_T(M)` and `D_T(N)`, the homomorphisms over a `T`-scheme `T₀` are the homomorphisms
from `N` to the group of locally constant maps `T₀ → M`. -/
theorem bijective_sectionsOfLocallyConstant : Function.Bijective (sectionsOfLocallyConstant e e' g) := by
  refine ⟨fun ψ ψ' h ↦ (characterFunctorHomSectionsEquiv S N M (op T₀)).injective ?_, fun φ ↦ ?_⟩
  · refine charApp_ext fun Z f χ ↦ ?_
    have h1 := congrArg (fun φ : HomSections H G T₀ ↦
      pointCharEquiv e' (f ≫ g) (φ.app f ((pointCharEquiv e (f ≫ g)).symm χ))) h
    have key (ψ : N →* LocallyConstant T₀.left M) : pointCharEquiv e' (f ≫ g) ((sectionsOfLocallyConstant e e' g ψ).app f
        ((pointCharEquiv e (f ≫ g)).symm χ)) = charApp (characterFunctorHomSectionsEquiv S N M (op T₀) ψ) f χ :=
      (MulEquiv.apply_symm_apply (pointCharEquiv e' (f ≫ g)) _).trans
        (congrArg (charApp (characterFunctorHomSectionsEquiv S N M (op T₀) ψ) f)
          (MulEquiv.apply_symm_apply (pointCharEquiv e (f ≫ g)) χ))
    exact (key ψ).symm.trans (h1.trans (key ψ'))
  · let θ : GroupHomSections (characterFunctor S M) (characterFunctor S N) (op T₀) :=
      charMk (fun Z f ↦ MonoidHom.mk' (M := (M →* Γ(Z.left, ⊤)ˣ)) (G := (N →* Γ(Z.left, ⊤)ˣ))
        (fun χ ↦ pointCharEquiv e' (f ≫ g) (φ.app f ((pointCharEquiv e (f ≫ g)).symm χ)))
        (fun χ χ' ↦ by rw [map_mul, HomSections.app_mul, map_mul])) fun Z Z' f h χ ↦ by
          have h2 : (pointCharEquiv e (h ≫ f ≫ g)).symm ((Units.map (h.left.appTop.hom :
              Γ(Z.left, ⊤) →* Γ(Z'.left, ⊤))).comp χ) = h ≫ (pointCharEquiv e (f ≫ g)).symm χ := by
            refine (pointCharEquiv e (h ≫ f ≫ g)).injective ?_
            rw [MulEquiv.apply_symm_apply, pointCharEquiv_comp, MulEquiv.apply_symm_apply]
          have e₁ : (h ≫ f) ≫ g = h ≫ f ≫ g := Category.assoc _ _ _
          change pointCharEquiv e' ((h ≫ f) ≫ g) (φ.app (h ≫ f) ((pointCharEquiv e ((h ≫ f) ≫ g)).symm
              ((Units.map _).comp χ))) =
            (Units.map _).comp (pointCharEquiv e' (f ≫ g) (φ.app f ((pointCharEquiv e (f ≫ g)).symm χ)))
          rw [e₁, h2, HomSections.app_comp, pointCharEquiv_comp]
    obtain ⟨ψ, hψ⟩ := (characterFunctorHomSectionsEquiv S N M (op T₀)).surjective θ
    refine ⟨ψ, HomSections.ext_app fun Z f x ↦ (pointCharEquiv e' (f ≫ g)).injective ?_⟩
    refine (MulEquiv.apply_symm_apply (pointCharEquiv e' (f ≫ g)) _).trans ?_
    rw [hψ]
    change pointCharEquiv e' (f ≫ g) (φ.app f ((pointCharEquiv e (f ≫ g)).symm (pointCharEquiv e (f ≫ g) x))) = _
    rw [MulEquiv.symm_apply_apply]

/-- Let `g : T₀ ⟶ T` be a map of `S`-schemes which is a homeomorphism. If `H_T` and `G_T` are isomorphic to `D_T(M)` and
`D_T(N)`, every homomorphism over `T₀` comes from exactly one homomorphism over `T`. -/
theorem bijective_res_of_isHomeomorph (hM : IsSplitBy ((GroupScheme.baseChange T.hom).obj H) M)
    (hN : IsSplitBy ((GroupScheme.baseChange T.hom).obj G) N) (hg : IsHomeomorph g.left) :
    Function.Bijective (HomSections.res (H := H) (G := G) g) := by
  obtain ⟨e⟩ := hM
  obtain ⟨e'⟩ := hN
  let p : LocallyConstant T.left M ≃* LocallyConstant T₀.left M :=
    MulEquiv.ofBijective (LocallyConstant.comapMonoidHom ⟨g.left, g.left.continuous⟩) (by
      refine ⟨fun a b h ↦ LocallyConstant.ext fun x ↦ ?_, fun a ↦ ?_⟩
      · obtain ⟨y, rfl⟩ := hg.surjective x
        exact congrArg (fun c : LocallyConstant T₀.left M ↦ c y) h
      · refine ⟨a.comap ⟨hg.homeomorph.symm, hg.homeomorph.symm.continuous⟩, LocallyConstant.ext fun y ↦ ?_⟩
        change a (hg.homeomorph.symm (g.left y)) = a y
        exact congrArg a (hg.homeomorph.symm_apply_apply y))
  have key (ψ : N →* LocallyConstant T.left M) : HomSections.res g (sectionsOfLocallyConstant e e' (𝟙 T) ψ) =
      sectionsOfLocallyConstant e e' g (p.toMonoidHom.comp ψ) := by
    refine HomSections.ext_app fun Z f x ↦ ?_
    change (pointCharEquiv e' ((f ≫ g) ≫ 𝟙 T)).symm (charApp (characterFunctorHomSectionsEquiv S N M (op T) ψ) (f ≫ g)
      (pointCharEquiv e ((f ≫ g) ≫ 𝟙 T) x)) = (pointCharEquiv e' (f ≫ g)).symm (charApp
        (characterFunctorHomSectionsEquiv S N M (op T₀) (p.toMonoidHom.comp ψ)) f (pointCharEquiv e (f ≫ g) x))
    rw [Category.comp_id]
    refine congrArg _ (MonoidHom.ext fun n ↦ ?_)
    rw [charApp_equiv, charApp_equiv]
    rfl
  have h1 : Function.Bijective fun ψ : N →* LocallyConstant T.left M ↦ p.toMonoidHom.comp ψ :=
    ⟨fun ψ ψ' h ↦ MonoidHom.ext fun n ↦ p.injective congr($h n), fun ψ ↦ ⟨p.symm.toMonoidHom.comp ψ,
      MonoidHom.ext fun n ↦ p.apply_symm_apply _⟩⟩
  have h2 := (bijective_sectionsOfLocallyConstant e e' g).comp h1
  have h3 : HomSections.res (H := H) (G := G) g ∘ sectionsOfLocallyConstant e e' (𝟙 T) =
      sectionsOfLocallyConstant e e' g ∘ fun ψ ↦ p.toMonoidHom.comp ψ := funext key
  rw [← h3] at h2
  exact (Function.Bijective.of_comp_iff _ (bijective_sectionsOfLocallyConstant e e' (𝟙 T))).mp h2

end Sections

end SGA.SGA3.ExposeX
