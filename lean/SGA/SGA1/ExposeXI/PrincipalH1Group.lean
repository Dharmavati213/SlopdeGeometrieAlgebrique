/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXI.FundamentalGroupCohomology
import Mathlib.Topology.Algebra.ContinuousMonoidHom

/-!
# SGA 1, Exposé XI.2 and XI.5: the group `H¹(X, G)` for a finite commutative group `G`

XI.2 uses the group structure of the set `H¹(X, G)` of classes of principal bundles under a finite
commutative group `G`, and the isomorphism `H¹(X, G) = Hom(π₁(X), G)`.

We work in a Galois category with a fibre functor `F`, as in `FundamentalGroupCohomology`:

* `PrincipalObject.IsSum P Q R`: there is a morphism `P × Q ⟶ R` equivariant along the
  multiplication `G × G ⟶ G` (the product is given by its projections on fibres), i.e. `R` is the
  contracted product of `P × Q` along the multiplication;
* `PrincipalH1.commGroup`: the group structure of `PrincipalH1 F G`;
* `principalH1MulEquiv`: the isomorphism of groups `H¹ ≅ Hom(π, G)` (continuous homomorphisms);
* `PrincipalH1.mk_mul_mk_eq_iff`: `[P] + [Q] = [R]` if and only if `R` is a contracted product of
  `P × Q` along the multiplication;
* `PrincipalH1.mk_eq_one_iff`: `[P] = 0` if and only if `π` fixes a point of the fibre of `P`.
-/

universe u₁ u₂ w

open CategoryTheory Limits PreGaloisCategory

namespace SGA.SGA1.ExposeXI

variable {C : Type u₁} [Category.{u₂} C] {F : C ⥤ FintypeCat.{w}} {G : Type w} [CommGroup G]

namespace PrincipalObject

lemma map_hom_act (P : PrincipalObject F G) {W : C} (p : W ⟶ P.X) (σ : Aut F) (w : F.obj W) :
    F.map p (σ • w) = σ • F.map p w :=
  (mulAction_naturality F σ p w).symm

/-- Commutative `G`: the homomorphism `π → G` does not depend on the base point. -/
lemma hom_eq_hom (P : PrincipalObject F G) (a b : F.obj P.X) : P.hom a = P.hom b := by
  obtain ⟨g, hg⟩ := (P.isPrincipalHomogeneous.bijective a).2 b
  have hg' : P.act g a = b := hg
  ext σ
  rw [← hg', P.torsorHom_act, mul_comm g⁻¹, mul_assoc, inv_mul_cancel, mul_one]

/-- For commutative `G`: `σ x = x · φ(σ)` for every point `x` of the fibre. -/
lemma act_hom (P : PrincipalObject F G) (a x : F.obj P.X) (σ : Aut F) :
    P.act (P.hom a σ) x = σ • x := by
  rw [P.hom_eq_hom a x, P.hom_spec]

/-- For commutative `G`, isomorphic principal objects have the same homomorphism `π → G`. -/
lemma hom_eq_of_isIso {P Q : PrincipalObject F G} (h : P.IsIso Q) (a : F.obj P.X)
    (b : F.obj Q.X) : P.hom a = Q.hom b := by
  obtain ⟨φ, hφ⟩ := h
  rw [← P.torsorHom_map Q φ hφ a]
  exact Q.hom_eq_hom _ _

variable [GaloisCategory C] [FiberFunctor F]

/-- XI.2, XI.5: for principal objects `P`, `Q`, `R` under a commutative group `G`, `R` is a
contracted product of `P × Q` along the multiplication `G × G ⟶ G`: there is a morphism
`f : P × Q ⟶ R` with `f (x g, y h) = f (x, y) (g h)`. -/
def IsSum (P Q R : PrincipalObject F G) : Prop :=
  ∃ f : (P.X ⨯ Q.X : C) ⟶ R.X, ∀ g h,
    prod.map (P.α g).unop.hom (Q.α h).unop.hom ≫ f = f ≫ (R.α (g * h)).unop.hom

omit [GaloisCategory C] [FiberFunctor F] in
/-- If a morphism `f : W ⟶ R` and morphisms `p : W ⟶ P`, `q : W ⟶ Q` satisfy
`f w' = f w · (g h)` whenever `p w' = p w · g` and `q w' = q w · h`, then the homomorphism of `R`
is the product of those of `P` and `Q`. -/
lemma hom_eq_mul_of_map {P Q R : PrincipalObject F G} {W : C} (p : W ⟶ P.X) (q : W ⟶ Q.X)
    (f : W ⟶ R.X) (w₀ : F.obj W)
    (hf : ∀ (w' : F.obj W) (g h : G), F.map p w' = P.act g (F.map p w₀) →
      F.map q w' = Q.act h (F.map q w₀) → F.map f w' = R.act (g * h) (F.map f w₀))
    (a : F.obj P.X) (b : F.obj Q.X) (c : F.obj R.X) (σ : Aut F) :
    R.hom c σ = P.hom a σ * Q.hom b σ := by
  rw [R.hom_eq_hom c (F.map f w₀), R.hom_eq_iff, ← R.map_hom_act]
  refine (hf (σ • w₀) _ _ ?_ ?_).symm
  · rw [P.map_hom_act, P.act_hom]
  · rw [Q.map_hom_act, Q.act_hom]

/-- Conversely, if the homomorphism of `R` is the product of those of `P` and `Q`, then for all
`p : W ⟶ P` and `q : W ⟶ Q` there is `f : W ⟶ R` with `f w = c · (g h)` if `p w = a g`,
`q w = b h`. -/
lemma exists_map_of_hom_eq_mul {P Q R : PrincipalObject F G} {W : C} (p : W ⟶ P.X) (q : W ⟶ Q.X)
    (a : F.obj P.X) (b : F.obj Q.X) (c : F.obj R.X)
    (hR : ∀ σ, R.hom c σ = P.hom a σ * Q.hom b σ) :
    ∃ f : W ⟶ R.X, ∀ (w : F.obj W) (g h : G), F.map p w = P.act g a → F.map q w = Q.act h b →
      F.map f w = R.act (g * h) c := by
  let eP := Equiv.ofBijective _ (P.isPrincipalHomogeneous.bijective a)
  let eQ := Equiv.ofBijective _ (Q.isPrincipalHomogeneous.bijective b)
  have heP (g : G) : eP g = P.act g a := rfl
  have heQ (g : G) : eQ g = Q.act g b := rfl
  let ψ : F.obj W → F.obj R.X := fun w ↦
    R.act (eP.symm (F.map p w) * eQ.symm (F.map q w)) c
  have hψ (w : F.obj W) (g h : G) (hg : F.map p w = P.act g a) (hh : F.map q w = Q.act h b) :
      ψ w = R.act (g * h) c := by
    simp only [ψ]
    rw [hg, hh, ← heP, ← heQ, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  have hψσ (σ : Aut F) (w : F.obj W) : ψ (σ • w) = σ • ψ w := by
    obtain ⟨g, hg⟩ := eP.surjective (F.map p w)
    obtain ⟨h, hh⟩ := eQ.surjective (F.map q w)
    rw [hψ (σ • w) (P.hom a σ * g) (Q.hom b σ * h), hψ w g h hg.symm hh.symm, R.smul_act,
      ← R.act_hom c c σ, ← R.act_mul, hR, mul_mul_mul_comm]
    · rw [P.map_hom_act, ← hg, heP, P.smul_act, ← P.act_hom a a σ, ← P.act_mul]
    · rw [Q.map_hom_act, ← hh, heQ, Q.smul_act, ← Q.act_hom b b σ, ← Q.act_mul]
  let ψ' : (functorToAction F).obj W ⟶ (functorToAction F).obj R.X :=
    { hom := FintypeCat.homMk ψ
      comm := fun σ ↦ by
        ext x
        exact hψσ σ x }
  obtain ⟨f, hf⟩ := (functorToAction F).map_surjective ψ'
  have hFf (w : F.obj W) : F.map f w = ψ w := congrArg (fun k ↦ k.hom w) hf
  exact ⟨f, fun w g h hg hh ↦ (hFf w).trans (hψ w g h hg hh)⟩

lemma fiber_prod_ext {X Y : C} {w w' : F.obj (X ⨯ Y : C)}
    (h₁ : F.map prod.fst w = F.map prod.fst w') (h₂ : F.map prod.snd w = F.map prod.snd w') :
    w = w' := by
  obtain ⟨⟨x, y⟩, rfl⟩ := (fiberBinaryProductEquiv F X Y).symm.surjective w
  obtain ⟨⟨x', y'⟩, rfl⟩ := (fiberBinaryProductEquiv F X Y).symm.surjective w'
  rw [fiberBinaryProductEquiv_symm_fst_apply, fiberBinaryProductEquiv_symm_fst_apply] at h₁
  rw [fiberBinaryProductEquiv_symm_snd_apply, fiberBinaryProductEquiv_symm_snd_apply] at h₂
  rw [h₁, h₂]

/-- XI.2, XI.5: `R` is a contracted product of `P × Q` along the multiplication if and only if its
homomorphism `π → G` is the product of those of `P` and `Q`. -/
theorem isSum_iff (P Q R : PrincipalObject F G) (a : F.obj P.X) (b : F.obj Q.X) (c : F.obj R.X) :
    P.IsSum Q R ↔ ∀ σ, R.hom c σ = P.hom a σ * Q.hom b σ := by
  constructor
  · rintro ⟨f, hf⟩ σ
    let w₀ := (fiberBinaryProductEquiv F P.X Q.X).symm (a, b)
    refine hom_eq_mul_of_map prod.fst prod.snd f w₀ (fun w' g h hg hh ↦ ?_) a b c σ
    have hw : w' = F.map (prod.map (P.α g).unop.hom (Q.α h).unop.hom) w₀ := by
      refine fiber_prod_ext ?_ ?_
      · rw [hg, ← FintypeCat.comp_apply, ← F.map_comp, prod.map_fst, F.map_comp,
          FintypeCat.comp_apply]
      · rw [hh, ← FintypeCat.comp_apply, ← F.map_comp, prod.map_snd, F.map_comp,
          FintypeCat.comp_apply]
    rw [hw, ← FintypeCat.comp_apply, ← F.map_comp, hf, F.map_comp, FintypeCat.comp_apply]
  · intro hR
    obtain ⟨f, hf⟩ := exists_map_of_hom_eq_mul (W := (P.X ⨯ Q.X : C)) prod.fst prod.snd a b c hR
    refine ⟨f, fun g h ↦ F.map_injective ?_⟩
    ext w
    obtain ⟨x, hx⟩ := (P.isPrincipalHomogeneous.bijective a).2 (F.map prod.fst w)
    obtain ⟨y, hy⟩ := (Q.isPrincipalHomogeneous.bijective b).2 (F.map prod.snd w)
    have hx' : P.act x a = F.map prod.fst w := hx
    have hy' : Q.act y b = F.map prod.snd w := hy
    rw [F.map_comp, F.map_comp, FintypeCat.comp_apply, FintypeCat.comp_apply]
    rw [hf w x y hx'.symm hy'.symm, hf _ (x * g) (y * h)]
    · change _ = R.act (g * h) (R.act (x * y) c)
      rw [← R.act_mul, mul_mul_mul_comm]
    · rw [← FintypeCat.comp_apply, ← F.map_comp, prod.map_fst, F.map_comp,
        FintypeCat.comp_apply, ← hx', P.act_mul]
    · rw [← FintypeCat.comp_apply, ← F.map_comp, prod.map_snd, F.map_comp,
        FintypeCat.comp_apply, ← hy', Q.act_mul]

omit [GaloisCategory C] [FiberFunctor F] in
/-- Commutative `G`: isomorphic principal objects are those with the same homomorphism. -/
lemma isIso_iff [GaloisCategory C] [FiberFunctor F] (P Q : PrincipalObject F G)
    (a : F.obj P.X) (b : F.obj Q.X) : P.IsIso Q ↔ P.hom a = Q.hom b :=
  ⟨fun h ↦ hom_eq_of_isIso h a b, P.exists_iso_of_torsorHom_eq Q a b⟩

end PrincipalObject

section Group

/-- The class of a principal object. -/
def PrincipalH1.mk (P : PrincipalObject F G) : PrincipalH1 F G :=
  Quotient.mk _ P

lemma PrincipalH1.mk_surjective : Function.Surjective (PrincipalH1.mk (F := F) (G := G)) :=
  Quotient.mk_surjective

variable [GaloisCategory C] [FiberFunctor F] [Finite G]

section Topology

variable [TopologicalSpace G] [DiscreteTopology G]

/-- XI.2, XI.5: for a commutative group, the homomorphism `π → G` of a class of principal
objects. -/
noncomputable def principalH1ToContinuousHom : PrincipalH1 F G → (Aut F →ₜ* G) :=
  Quotient.lift (fun P : PrincipalObject F G ↦
      (⟨P.hom P.nonempty.some, ExposeV.continuous_torsorHom _ _⟩ : Aut F →ₜ* G))
    fun P Q h ↦ ContinuousMonoidHom.ext fun σ ↦
      DFunLike.congr_fun (PrincipalObject.hom_eq_of_isIso h P.nonempty.some Q.nonempty.some) σ

omit [GaloisCategory C] [FiberFunctor F] [Finite G] in
lemma principalH1ToContinuousHom_mk (P : PrincipalObject F G) (a : F.obj P.X) (σ : Aut F) :
    principalH1ToContinuousHom (.mk P : PrincipalH1 F G) σ = P.hom a σ :=
  DFunLike.congr_fun (P.hom_eq_hom P.nonempty.some a) σ

lemma bijective_principalH1ToContinuousHom :
    Function.Bijective (principalH1ToContinuousHom (F := F) (G := G)) := by
  constructor
  · intro c c' h
    obtain ⟨P, rfl⟩ := PrincipalH1.mk_surjective c
    obtain ⟨Q, rfl⟩ := PrincipalH1.mk_surjective c'
    refine Quotient.sound ((P.isIso_iff Q P.nonempty.some Q.nonempty.some).2
      (MonoidHom.ext fun σ ↦ ?_))
    exact DFunLike.congr_fun h σ
  · intro ρ
    obtain ⟨X, α, hα, a, h⟩ := ExposeV.exists_torsorHom_eq (F := F) ρ.toMonoidHom
      ρ.continuous_toFun
    refine ⟨.mk ⟨X, α, hα, ⟨a⟩⟩, ContinuousMonoidHom.ext fun σ ↦ ?_⟩
    rw [principalH1ToContinuousHom_mk _ a]
    exact DFunLike.congr_fun h σ

end Topology

/-- XI.2: the group structure of `H¹(X, G)` for a finite commutative group `G`; the sum of two
classes is given by the contracted product, see `PrincipalH1.mk_mul_mk_eq_iff`. -/
noncomputable instance PrincipalH1.commGroup : CommGroup (PrincipalH1 F G) :=
  letI : TopologicalSpace G := ⊥
  haveI : DiscreteTopology G := ⟨rfl⟩
  (Equiv.ofBijective _ (bijective_principalH1ToContinuousHom (F := F) (G := G))).commGroup

variable (F G) in
/-- XI.2 ("interpreting `H¹(X, G)` as `Hom(π₁(X), G)`"), XI.5 `(*)`: for a finite commutative group
`G`, `H¹(X, G)` is isomorphic, as a group, to the group of continuous homomorphisms `π → G`. -/
noncomputable def principalH1MulEquiv [TopologicalSpace G] [DiscreteTopology G] :
    PrincipalH1 F G ≃* (Aut F →ₜ* G) :=
  { Equiv.ofBijective _ (bijective_principalH1ToContinuousHom (F := F) (G := G)) with
    map_mul' := by
      obtain rfl : ‹TopologicalSpace G› = ⊥ := DiscreteTopology.eq_bot
      let _ : TopologicalSpace G := ⊥
      exact (Equiv.ofBijective _
        (bijective_principalH1ToContinuousHom (F := F) (G := G))).mulEquiv.map_mul' }

lemma principalH1MulEquiv_mk [TopologicalSpace G] [DiscreteTopology G] (P : PrincipalObject F G)
    (a : F.obj P.X) (σ : Aut F) : principalH1MulEquiv F G (.mk P) σ = P.hom a σ :=
  principalH1ToContinuousHom_mk P a σ

/-- XI.2, XI.5: the sum of the classes of `P` and `Q` in `H¹(X, G)` is the class of `R` if and
only if `R` is a contracted product of `P × Q` along the multiplication `G × G ⟶ G`. -/
theorem PrincipalH1.mk_mul_mk_eq_iff (P Q R : PrincipalObject F G) :
    mk P * mk Q = mk R ↔ P.IsSum Q R := by
  let _ : TopologicalSpace G := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  rw [P.isSum_iff Q R P.nonempty.some Q.nonempty.some R.nonempty.some,
    ← (principalH1MulEquiv F G).injective.eq_iff, map_mul]
  constructor
  · intro h σ
    exact (DFunLike.congr_fun h σ).symm
  · intro h
    exact ContinuousMonoidHom.ext fun σ ↦ (h σ).symm

/-- The class of `P` in `H¹(X, G)` is trivial if and only if `π` fixes a point of the fibre
of `P`. -/
theorem PrincipalH1.mk_eq_one_iff (P : PrincipalObject F G) :
    mk P = 1 ↔ ∃ a : F.obj P.X, ∀ σ : Aut F, σ • a = a := by
  let _ : TopologicalSpace G := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  rw [← (principalH1MulEquiv F G).injective.eq_iff, map_one]
  constructor
  · intro h
    refine ⟨P.nonempty.some, fun σ ↦ ?_⟩
    have h1 : P.hom P.nonempty.some σ = 1 := DFunLike.congr_fun h σ
    rw [← P.hom_spec, h1, P.act_one]
  · rintro ⟨a, ha⟩
    refine ContinuousMonoidHom.ext fun σ ↦ ?_
    rw [principalH1MulEquiv_mk P a]
    exact (P.hom_eq_iff a σ 1).2 ((P.act_one a).trans (ha σ).symm)

end Group

end SGA.SGA1.ExposeXI
