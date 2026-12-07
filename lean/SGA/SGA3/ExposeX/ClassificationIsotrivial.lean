/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeX.GaloisCoverings

/-!
# SGA 3, Exposé X, 1.2: isotrivial groups and modules over the fundamental group

Let `S` be a connected scheme, `s` a geometric point of `S`, and `π` the fundamental group of `S` at `s`.

* `geomAct`: the action of `π` on the characters of the fibre `H_s` of an isotrivial group `H` of multiplicative type.
* `geomModule`: the functor which sends `H` to the group of characters of `H_s`, with the action of `π`.
* 1.2: `isEquivalence_isotrivialCharModule`: the isotrivial groups of multiplicative type over `S` are anti-equivalent to the
  commutative groups `M` with an action of `π` such that some open subgroup of `π` acts trivially on `M`.

SGA asks only that the stabilizer of every element of `M` be open. With this condition 1.2 is false, if `M` is not finitely generated:
by definition an isotrivial group is diagonalizable over a *finite* étale covering, and this gives an open subgroup of `π` which acts
trivially on all of `M` (`exists_open_acts_trivially`). A counterexample: let `S = Spec ℚ`, and let `M` be the direct sum of the
permutation modules `ℤ[Gal(K/ℚ)]`, for all finite Galois extensions `K`. Every stabilizer is open, and no open subgroup acts trivially.
For finitely generated `M` the two conditions are equivalent (`exists_open_acts_trivially_of_fg`).
-/

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open MonObj SGA.SGA3.ExposeVIII SGA.SGA3.ExposeIX GroupScheme SGA.SGA1.ExposeV PreGaloisCategory

namespace SGA.SGA3.ExposeX

/-- A functor from étale coverings of `S` to finite sets, whose elements are points with values in a given `S`-scheme. The example
is the fibre functor at a geometric point (`geomFibre`). -/
structure PointedFibre (S : Scheme.{u}) where
  /-- The scheme in which the points have values. -/
  base : Over S
  /-- The functor. -/
  F : FEt S ⥤ FintypeCat.{u}
  /-- The point defined by an element. -/
  pt (X : FEt S) : F.obj X → (base ⟶ toOver X)
  pt_map (X Y : FEt S) (f : X ⟶ Y) (x : F.obj X) : pt Y (F.map f x) = pt X x ≫ toOverMap f

variable {S : Scheme.{u}} [ConnectedSpace S] {s : PointedFibre S} [FiberFunctor s.F] [ConnectedSpace s.base.left]
  {H G K : Grp (Over S)}

lemma connectedSpace_toOver (A : FEt S) [IsGalois A] : ConnectedSpace (toOver A).left :=
  FEt.connectedSpace_of_isConnected A

attribute [local instance] connectedSpace_toOver

section Restriction

/-- The restriction of characters to the geometric point. -/
noncomputable def resPt {X : FEt S} (x : s.F.obj X) : Chars H (toOver X) →* Chars H s.base :=
  Chars.res (s.pt _ x)

omit [ConnectedSpace S] [FiberFunctor s.F] [ConnectedSpace s.base.left] in
lemma resPt_map {X Y : FEt S} (f : X ⟶ Y) (x : s.F.obj X) (χ : Chars H (toOver Y)) :
    resPt (s.F.map f x) χ = resPt x (Chars.res (toOverMap f) χ) := by
  rw [resPt, resPt, s.pt_map, Chars.res_res]

omit [ConnectedSpace S] [FiberFunctor s.F] [ConnectedSpace s.base.left] in
lemma resPt_smul_map {X Y : FEt S} (f : X ⟶ Y) (σ : Aut s.F) (x : s.F.obj X)
    (χ : Chars H (toOver Y)) : resPt (σ • s.F.map f x) χ = resPt (σ • x) (Chars.res (toOverMap f) χ) := by
  rw [mulAction_naturality, resPt_map]

omit [FiberFunctor s.F] in
/-- The characters over a Galois covering on which `H` is diagonalizable are the characters over a geometric point. -/
theorem bijective_resPt {A : FEt S} [IsGalois A] (hA : splitOver (toOver A) H) (a : s.F.obj A) :
    Function.Bijective (resPt (H := H) a) :=
  bijective_res_chars hA (𝟙 _) (s.pt _ a)

omit [ConnectedSpace s.base.left] in
/-- Two pointed étale coverings are dominated by a Galois covering on which `H` is diagonalizable. -/
lemma exists_dominating (hH : IsIsotrivial H) {X Y : FEt S} (x : s.F.obj X) (y : s.F.obj Y) :
    ∃ (B : FEt S) (_ : IsGalois B) (b : s.F.obj B) (f : B ⟶ X) (g : B ⟶ Y),
      splitOver (toOver B) H ∧ s.F.map f b = x ∧ s.F.map g b = y := by
  obtain ⟨A, hA, hsplit⟩ := exists_isGalois_split hH
  obtain ⟨a⟩ := nonempty_fiber_of_isConnected s.F A
  obtain ⟨Z₁, f₁, z₁, _, h₁⟩ := exists_hom_from_galois_of_fiber s.F (X ⨯ Y)
    ((fiberBinaryProductEquiv s.F X Y).symm (x, y))
  obtain ⟨B, f, b, hB, hb⟩ := exists_hom_from_galois_of_fiber s.F (A ⨯ Z₁)
    ((fiberBinaryProductEquiv s.F A Z₁).symm (a, z₁))
  refine ⟨B, hB, b, f ≫ prod.snd ≫ f₁ ≫ prod.fst, f ≫ prod.snd ≫ f₁ ≫ prod.snd, ?_, ?_, ?_⟩
  · exact hsplit.of_comp (f ≫ prod.fst).left (Over.w (toOverMap (f ≫ prod.fst)))
  · simp only [Functor.map_comp, hb, FintypeCat.comp_apply, fiberBinaryProductEquiv_symm_snd_apply, h₁,
      fiberBinaryProductEquiv_symm_fst_apply]
  · simp only [Functor.map_comp, hb, FintypeCat.comp_apply, fiberBinaryProductEquiv_symm_snd_apply, h₁]

/-- Two isotrivial groups become diagonalizable over the same Galois covering. -/
lemma exists_common_split (s : PointedFibre S) [FiberFunctor s.F] (hH : IsIsotrivial H) (hG : IsIsotrivial G) :
    ∃ (B : FEt S) (_ : IsGalois B) (_ : s.F.obj B), splitOver (toOver B) H ∧ splitOver (toOver B) G := by
  obtain ⟨A, hA, hsplit⟩ := exists_isGalois_split hG
  obtain ⟨a⟩ := nonempty_fiber_of_isConnected s.F A
  obtain ⟨B, hB, b, f, -, h1, -, -⟩ := exists_dominating (s := s) hH a a
  exact ⟨B, hB, b, h1, hsplit.of_comp f.left (Over.w (toOverMap f))⟩

/-- The independence of the choices: a character which comes from a point of an étale covering `X`, and from a point of a Galois
covering `A`, has the same transport along `σ ∈ π` computed with `X` or with `A`. -/
lemma resPt_smul_eq (hH : IsIsotrivial H) {X Y : FEt S} (x : s.F.obj X) (y : s.F.obj Y)
    (χ : Chars H (toOver X)) (χ' : Chars H (toOver Y)) (h : resPt x χ = resPt y χ') (σ : Aut s.F) :
    resPt (σ • x) χ = resPt (σ • y) χ' := by
  obtain ⟨B, hB, b, f, g, hsplit, rfl, rfl⟩ := exists_dominating hH x y
  rw [resPt_map, resPt_map] at h
  rw [resPt_smul_map, resPt_smul_map, (bijective_resPt hsplit b).1 h]

/-- Every character of `H` over the geometric point comes from some étale covering. -/
lemma exists_resPt_eq (hH : IsIsotrivial H) (χ : Chars H s.base) :
    ∃ (X : FEt S) (x : s.F.obj X) (χ' : Chars H (toOver X)), resPt x χ' = χ := by
  obtain ⟨A, hA, hsplit⟩ := exists_isGalois_split hH
  obtain ⟨a⟩ := nonempty_fiber_of_isConnected s.F A
  obtain ⟨χ', h⟩ := (bijective_resPt hsplit a).2 χ
  exact ⟨A, a, χ', h⟩

end Restriction

section Action

/-- X.1.2: the action of `σ ∈ π` on the characters of `H` over the geometric point. If the character comes from the point `x` of an
étale covering, its image comes from the point `σ x` of that covering (`geomAct_resPt`). -/
noncomputable def geomAct (hH : IsIsotrivial H) (σ : Aut s.F) (χ : Chars H s.base) :
    Chars H s.base :=
  resPt (σ • (exists_resPt_eq hH χ).choose_spec.choose) (exists_resPt_eq hH χ).choose_spec.choose_spec.choose

lemma geomAct_resPt (hH : IsIsotrivial H) (σ : Aut s.F) {X : FEt S} (x : s.F.obj X)
    (χ : Chars H (toOver X)) : geomAct hH σ (resPt x χ) = resPt (σ • x) χ :=
  resPt_smul_eq hH _ _ _ _ (exists_resPt_eq hH (resPt x χ)).choose_spec.choose_spec.choose_spec σ

lemma geomAct_mul (hH : IsIsotrivial H) (σ : Aut s.F) (χ χ' : Chars H s.base) :
    geomAct hH σ (χ * χ') = geomAct hH σ χ * geomAct hH σ χ' := by
  obtain ⟨A, hA, hsplit⟩ := exists_isGalois_split hH
  obtain ⟨a⟩ := nonempty_fiber_of_isConnected s.F A
  obtain ⟨χ, rfl⟩ := (bijective_resPt hsplit a).2 χ
  obtain ⟨χ', rfl⟩ := (bijective_resPt hsplit a).2 χ'
  rw [← map_mul, geomAct_resPt, geomAct_resPt, geomAct_resPt, map_mul]

lemma geomAct_mul_smul (hH : IsIsotrivial H) (σ τ : Aut s.F) (χ : Chars H s.base) :
    geomAct hH (σ * τ) χ = geomAct hH σ (geomAct hH τ χ) := by
  obtain ⟨X, x, χ', rfl⟩ := exists_resPt_eq hH χ
  rw [geomAct_resPt, geomAct_resPt, geomAct_resPt, mul_smul]

lemma geomAct_one (hH : IsIsotrivial H) (χ : Chars H s.base) : geomAct hH 1 χ = χ := by
  obtain ⟨X, x, χ', rfl⟩ := exists_resPt_eq hH χ
  rw [geomAct_resPt, one_smul]

/-- The action of `σ ∈ π` on the characters, as a homomorphism. -/
noncomputable def geomActHom (hH : IsIsotrivial H) (σ : Aut s.F) :
    Chars H s.base →* Chars H s.base := MonoidHom.mk' (geomAct hH σ) (geomAct_mul hH σ)

lemma geomAct_charsMap (hH : IsIsotrivial H) (hG : IsIsotrivial G) (u : H ⟶ G) (σ : Aut s.F)
    (χ : Chars G s.base) : geomAct hH σ (charsMap (sectionOf _ u) χ) = charsMap (sectionOf _ u) (geomAct hG σ χ) := by
  obtain ⟨X, x, χ', rfl⟩ := exists_resPt_eq hG χ
  have h (y : s.F.obj X) : charsMap (sectionOf s.base u) (resPt y χ') =
    resPt y (charsMap (sectionOf (toOver X) u) χ') := rfl
  rw [h, geomAct_resPt, geomAct_resPt, h]

/-- X.1.2: if `H` is isotrivial, an open subgroup of `π` acts trivially on the characters of `H` over the geometric point. -/
theorem exists_open_acts_trivially (hH : IsIsotrivial H) : ∃ U : Subgroup (Aut s.F),
    IsOpen (U : Set (Aut s.F)) ∧ ∀ σ ∈ U, ∀ χ : Chars H s.base, geomAct hH σ χ = χ := by
  obtain ⟨A, hA, hsplit⟩ := exists_isGalois_split hH
  obtain ⟨a⟩ := nonempty_fiber_of_isConnected s.F A
  refine ⟨MulAction.stabilizer (Aut s.F) a, stabilizer_isOpen _ a, fun σ hσ χ ↦ ?_⟩
  obtain ⟨χ, rfl⟩ := (bijective_resPt hsplit a).2 χ
  rw [geomAct_resPt, MulAction.mem_stabilizer_iff.mp hσ]

end Action

section Modules

variable (s) in
/-- The isotrivial groups of multiplicative type over `S`. -/
abbrev isotrivialGroups (S : Scheme.{u}) : ObjectProperty (Grp (Over S)) := fun H ↦ IsIsotrivial H

/-- X.1.2: the characters of `H` over the geometric point, with the action of `π`. -/
noncomputable def geomModuleObj (hH : IsIsotrivial H) : Action CommGrpCat.{u} (Aut s.F) where
  V := CommGrpCat.of (SmallChars H s.base)
  ρ :=
    { toFun σ := CommGrpCat.ofHom (smallHom (geomActHom hH σ))
      map_one' := CommGrpCat.hom_ext (Eq.trans (congrArg smallHom (MonoidHom.ext (geomAct_one hH))) smallHom_id)
      map_mul' σ τ := CommGrpCat.hom_ext (Eq.trans (congrArg smallHom
        (MonoidHom.ext (geomAct_mul_smul hH σ τ) : geomActHom hH (σ * τ) = (geomActHom hH σ).comp (geomActHom hH τ)))
        (smallHom_comp _ _).symm) }

/-- X.1.2: the functor which sends an isotrivial group `H` to the characters of `H` over the geometric point, with the action of
`π`. -/
noncomputable def geomModule (s : PointedFibre S) [FiberFunctor s.F] [ConnectedSpace s.base.left] :
    (isotrivialGroups S).FullSubcategoryᵒᵖ ⥤ Action CommGrpCat.{u} (Aut s.F) where
  obj H := geomModuleObj H.unop.property
  map {H G} u :=
    { hom := CommGrpCat.ofHom (smallHom (charsMap (sectionOf s.base u.unop.hom)))
      comm σ := CommGrpCat.hom_ext (((smallHom_comp (geomActHom H.unop.property σ)
        (charsMap (sectionOf s.base u.unop.hom)))).trans ((congrArg smallHom (MonoidHom.ext fun χ ↦
          (geomAct_charsMap G.unop.property H.unop.property u.unop.hom σ χ).symm)).trans
            (smallHom_comp (charsMap (sectionOf s.base u.unop.hom)) (geomActHom G.unop.property σ)).symm)) }
  map_id H := by
    refine Action.Hom.ext (CommGrpCat.hom_ext (Eq.trans (congrArg smallHom ?_) smallHom_id))
    refine MonoidHom.ext fun χ ↦ Chars.ext_app fun Z f y ↦ ?_
    rw [charsMap_app, sectionOf_app]
    exact congrArg _ (Category.comp_id y)
  map_comp {H G K} u v := by
    refine Action.Hom.ext (CommGrpCat.hom_ext (Eq.trans (congrArg smallHom ?_) (smallHom_comp _ _).symm))
    refine MonoidHom.ext fun χ ↦ Chars.ext_app fun Z f y ↦ ?_
    rw [MonoidHom.comp_apply, charsMap_app, charsMap_app, charsMap_app, sectionOf_app, sectionOf_app, sectionOf_app]
    exact congrArg _ (Category.assoc _ _ _).symm

/-- The commutative groups with an action of `π` such that some open subgroup of `π` acts trivially. -/
def HasOpenKernel (π : Type*) [Group π] [TopologicalSpace π] : ObjectProperty (Action CommGrpCat.{u} π) :=
  fun A ↦ ∃ U : Subgroup π, IsOpen (U : Set π) ∧ ∀ σ ∈ U, A.ρ σ = 𝟙 A.V

lemma hasOpenKernel_geomModule (H : (isotrivialGroups S).FullSubcategoryᵒᵖ) :
    HasOpenKernel (Aut s.F) ((geomModule s).obj H) := by
  obtain ⟨U, hU, h⟩ := exists_open_acts_trivially (s := s) H.unop.property
  refine ⟨U, hU, fun σ hσ ↦ CommGrpCat.hom_ext (Eq.trans (congrArg smallHom ?_) smallHom_id)⟩
  exact MonoidHom.ext (h σ hσ)

/-- X.1.2: the functor `geomModule`, with values in the modules on which an open subgroup of `π` acts trivially. -/
noncomputable def isotrivialCharModule (s : PointedFibre S) [FiberFunctor s.F] [ConnectedSpace s.base.left] :
    (isotrivialGroups S).FullSubcategoryᵒᵖ ⥤ (HasOpenKernel.{u} (Aut s.F)).FullSubcategory :=
  (HasOpenKernel _).lift (geomModule s) hasOpenKernel_geomModule

end Modules

section Equivalence

omit [ConnectedSpace s.base.left] in
/-- The geometric point of a Galois covering and its automorphisms: `σ a = F(α)(a)`. -/
lemma exists_aut_eq {A : FEt S} [IsGalois A] (a : s.F.obj A) (σ : Aut s.F) :
    ∃ α : Aut A, s.F.map α.hom a = σ • a :=
  evaluation_aut_surjective_of_isGalois s.F A a (σ • a)

omit [ConnectedSpace s.base.left] in
lemma exists_smul_eq {A : FEt S} [IsGalois A] (a : s.F.obj A) (α : Aut A) :
    ∃ σ : Aut s.F, σ • a = s.F.map α.hom a :=
  MulAction.exists_smul_eq (Aut s.F) a (s.F.map α.hom a)

/-- If `σ a = F(α)(a)`, the action of `σ` on characters is the restriction along `α`. -/
lemma geomAct_eq_res (hH : IsIsotrivial H) {A : FEt S} (a : s.F.obj A) {α : Aut A}
    {σ : Aut s.F} (h : σ • a = s.F.map α.hom a) (χ : Chars H (toOver A)) :
    geomAct hH σ (resPt a χ) = resPt a (Chars.res (autAct A α).hom χ) := by
  rw [geomAct_resPt, h, resPt_map]
  rfl

lemma faithful_geomModule : (geomModule s).Faithful where
  map_injective {H G} u v h := by
    refine Quiver.Hom.unop_inj ((isotrivialGroups S).hom_ext ?_)
    obtain ⟨A, hA, a, h1, h2⟩ := exists_common_split s G.unop.property H.unop.property
    have := nonempty_left_of_isGalois A
    refine sectionOf_injective (hasLocalSections_toOver A) ((bijective_charsMap h1 h2).1 (MonoidHom.ext fun χ ↦ ?_))
    refine (bijective_resPt h1 a).1 ?_
    have h3 : charsMap (sectionOf s.base u.unop.hom) = charsMap (sectionOf s.base v.unop.hom) :=
      smallHom_injective (congrArg (fun k : (geomModule s).obj H ⟶ (geomModule s).obj G ↦ k.hom.hom) h)
    exact DFunLike.congr_fun h3 (resPt a χ)

lemma full_geomModule : (geomModule s).Full where
  map_surjective {H G} k := by
    let k' : SmallChars H.unop.obj s.base →* SmallChars G.unop.obj s.base := k.hom.hom
    have hk (σ : Aut s.F) : k'.comp (smallHom (geomActHom H.unop.property σ)) =
        (smallHom (geomActHom G.unop.property σ)).comp k' := congrArg CommGrpCat.Hom.hom (k.comm σ)
    obtain ⟨ψ, hψ⟩ := smallHom_surjective k'
    have hcomm (σ : Aut s.F) (χ : Chars H.unop.obj s.base) :
        ψ (geomAct H.unop.property σ χ) = geomAct G.unop.property σ (ψ χ) := by
      have h1 := hk σ
      rw [← hψ, smallHom_comp, smallHom_comp] at h1
      exact DFunLike.congr_fun (smallHom_injective h1) χ
    obtain ⟨A, hA, a, h1, h2⟩ := exists_common_split s G.unop.property H.unop.property
    have := nonempty_left_of_isGalois A
    -- the homomorphism over `A`
    let EG := MulEquiv.ofBijective _ (bijective_resPt (H := G.unop.obj) h1 a)
    let ψ' : Chars H.unop.obj (toOver A) →* Chars G.unop.obj (toOver A) := EG.symm.toMonoidHom.comp (ψ.comp (resPt a))
    have hψ' (χ : Chars H.unop.obj (toOver A)) : resPt a (ψ' χ) = ψ (resPt a χ) := EG.apply_symm_apply _
    obtain ⟨φ, hφ⟩ := (bijective_charsMap h1 h2).2 ψ'
    have hinv (α : Aut A) : φ.res (autAct A α).hom = φ := by
      refine (bijective_charsMap h1 h2).1 (MonoidHom.ext fun χ ↦ ?_)
      obtain ⟨χ, rfl⟩ : ∃ χ', Chars.res (autAct A α).hom χ' = χ := ⟨Chars.res (autAct A α⁻¹).hom χ, by
        rw [Chars.res_res, act_hom_inv, Chars.res_id]⟩
      have h3 : charsMap (φ.res (autAct A α).hom) (Chars.res (autAct A α).hom χ) =
        Chars.res (autAct A α).hom (charsMap φ χ) := rfl
      rw [h3, hφ]
      obtain ⟨σ, hσ⟩ := exists_smul_eq a α
      refine (bijective_resPt h1 a).1 ?_
      rw [← geomAct_eq_res G.unop.property a hσ, hψ', hψ', ← geomAct_eq_res H.unop.property a hσ, hcomm]
    obtain ⟨u, hu, -⟩ := homOfEquivariant (isPrincipalAction_of_isGalois A) (hasLocalSections_toOver A) φ hinv
    refine ⟨((isotrivialGroups S).homMk u).op, Action.Hom.ext (CommGrpCat.hom_ext ?_)⟩
    refine Eq.trans ?_ hψ
    change smallHom (charsMap (sectionOf s.base u)) = smallHom ψ
    refine congrArg smallHom (MonoidHom.ext fun χ ↦ ?_)
    obtain ⟨χ, rfl⟩ := (bijective_resPt h2 a).2 χ
    rw [← hψ', ← hφ, ← hu]
    rfl

/-- X.1.2, existence: a commutative group with an action of `π`, on which an open subgroup acts trivially, is the group of characters
of an isotrivial group of multiplicative type. -/
theorem exists_isotrivial (M : Type u) [CommGroup M] [MulDistribMulAction (Aut s.F) M]
    (U : Subgroup (Aut s.F)) (hU : IsOpen (U : Set (Aut s.F)))
    (hM : ∀ σ ∈ U, ∀ m : M, σ • m = m) : ∃ (H : Grp (Over S)) (hH : IsIsotrivial H) (ε : M ≃* Chars H s.base),
      ∀ (σ : Aut s.F) (m : M), geomAct hH σ (ε m) = ε (σ • m) := by
  obtain ⟨⟨A, a, hA⟩, -, hAU⟩ := (nhds_one_has_basis_stabilizers s.F).mem_iff.mp (hU.mem_nhds U.one_mem)
  have hA' : IsGalois A := hA
  have := nonempty_left_of_isGalois A
  -- the elements of `π` which act in the same way on `a` act in the same way on `M`
  have hind {σ τ : Aut s.F} (h : σ • a = τ • a) (m : M) : σ • m = τ • m := by
    have h1 : τ⁻¹ * σ ∈ U := hAU (MulAction.mem_stabilizer_iff.mpr (by rw [mul_smul, h, inv_smul_smul]))
    have h2 := hM _ h1 m
    rwa [mul_smul, inv_smul_eq_iff] at h2
  choose r hr using fun α : Aut A ↦ exists_smul_eq a α
  have hmul (α β : Aut A) (m : M) : r (α * β) • m = r β • r α • m := by
    rw [← mul_smul]
    refine hind ?_ m
    rw [hr, mul_smul, hr, mulAction_naturality, hr]
    change s.F.map (β.hom ≫ α.hom) a = _
    rw [Functor.map_comp]
    rfl
  have hone (m : M) : r 1 • m = m := by
    have h1 : r 1 • a = (1 : Aut s.F) • a := by
      rw [hr, one_smul]
      change s.F.map (𝟙 A) a = a
      rw [CategoryTheory.Functor.map_id]
      rfl
    rw [hind h1, one_smul]
  let _ : MulDistribMulAction (Aut A) M :=
    { smul α m := r α⁻¹ • m
      one_smul m := by
        change r 1⁻¹ • m = m
        rw [inv_one, hone]
      mul_smul α β m := by
        change r (α * β)⁻¹ • m = r α⁻¹ • r β⁻¹ • m
        rw [mul_inv_rev, hmul]
      smul_mul α m m' := smul_mul' _ m m'
      smul_one α := smul_one _ }
  have hsmul (α : Aut A) (m : M) : α • m = r α⁻¹ • m := rfl
  obtain ⟨H, e, -, he⟩ := exists_grp_of_module (isPrincipalAction_of_isGalois A) M (hasLocalSections_toOver A)
  have hsplit : splitOver (toOver A) H := ⟨M, inferInstance, ⟨e⟩⟩
  have hsurj : Surjective (toOver A).hom := ⟨fun t ↦ (FEt.range_eq_univ A).ge (Set.mem_univ t)⟩
  have hH : IsIsotrivial H := ⟨(toOver A).left, (toOver A).hom, inferInstance, inferInstance, hsurj, hsplit⟩
  refine ⟨H, hH, (charEquiv e (𝟙 (toOver A))).trans (MulEquiv.ofBijective _ (bijective_resPt hsplit a)), fun σ m ↦ ?_⟩
  change geomAct hH σ (resPt a (charOf e (𝟙 _) m)) = resPt a (charOf e (𝟙 _) (σ • m))
  obtain ⟨α, hα⟩ := exists_aut_eq a σ
  have h1 := he α⁻¹ m
  rw [inv_inv] at h1
  rw [geomAct_eq_res hH a hα.symm, h1, hsmul, inv_inv, hind ((hr α).trans hα)]

lemma essSurj_isotrivialCharModule : (isotrivialCharModule s).EssSurj where
  mem_essImage A := by
    let _ : MulDistribMulAction (Aut s.F) A.obj.V :=
      { smul σ m := (A.obj.ρ σ).hom m
        one_smul m := by
          change (A.obj.ρ 1).hom m = m
          rw [map_one]
          rfl
        mul_smul σ τ m := by
          change (A.obj.ρ (σ * τ)).hom m = (A.obj.ρ σ).hom ((A.obj.ρ τ).hom m)
          rw [map_mul]
          rfl
        smul_mul σ m m' := map_mul (A.obj.ρ σ).hom m m'
        smul_one σ := map_one (A.obj.ρ σ).hom }
    obtain ⟨U, hU, hUA⟩ := A.property
    obtain ⟨H, hH, ε, hε⟩ := exists_isotrivial (s := s) A.obj.V U hU fun σ hσ m ↦ by
      change (A.obj.ρ σ).hom m = m
      rw [hUA σ hσ]
      rfl
    let θ : SmallChars H s.base ≃* A.obj.V := Shrink.mulEquiv.trans ε.symm
    have hθ (σ : Aut s.F) (x : SmallChars H s.base) :
        θ (smallHom (geomActHom hH σ) x) = (A.obj.ρ σ).hom (θ x) := by
      refine ε.injective ?_
      have h1 (y : SmallChars H s.base) : ε (θ y) = Shrink.mulEquiv y := MulEquiv.apply_symm_apply _ _
      have h2 := hε σ (θ x)
      rw [h1] at h2
      rw [h1, mulEquiv_smallHom]
      exact h2
    refine ⟨op ⟨H, hH⟩, ⟨(HasOpenKernel _).isoMk (Action.mkIso (MulEquiv.toCommGrpIso θ) fun σ ↦ ?_)⟩⟩
    exact CommGrpCat.hom_ext (MonoidHom.ext (hθ σ))

/-- X.1.2 for any fibre functor whose elements are points with values in a connected `S`-scheme. The case of geometric points is
`isEquivalence_geomCharModule`. -/
theorem isEquivalence_isotrivialCharModule : (isotrivialCharModule s).IsEquivalence where
  faithful := have := faithful_geomModule (s := s); inferInstanceAs ((HasOpenKernel _).lift _ _).Faithful
  full := have := full_geomModule (s := s); inferInstanceAs ((HasOpenKernel _).lift _ _).Full
  essSurj := essSurj_isotrivialCharModule

end Equivalence

section FG

/-- For finitely generated modules, "all stabilizers are open" implies that an open subgroup acts trivially. -/
theorem exists_open_acts_trivially_of_fg {π : Type*} [Group π] [TopologicalSpace π] [IsTopologicalGroup π] {M : Type*} [CommGroup M]
    [MulDistribMulAction π M] [hM : Group.FG M] (h : ∀ m : M, IsOpen (MulAction.stabilizer π m : Set π)) :
    ∃ U : Subgroup π, IsOpen (U : Set π) ∧ ∀ σ ∈ U, ∀ m : M, σ • m = m := by
  obtain ⟨F, hF⟩ := Group.fg_def.mp hM
  refine ⟨⨅ m ∈ F, MulAction.stabilizer π m, ?_, fun σ hσ m ↦ ?_⟩
  · rw [Subgroup.coe_iInf]
    simp only [Subgroup.coe_iInf]
    exact isOpen_biInter_finset fun m _ ↦ h m
  · have h1 : m ∈ Subgroup.closure (F : Set M) := by rw [hF]; trivial
    refine Subgroup.closure_induction (p := fun m _ ↦ σ • m = m) (fun m hm ↦ ?_) (smul_one σ)
      (fun m m' _ _ hm hm' ↦ by rw [smul_mul', hm, hm']) (fun m _ hm ↦ by rw [smul_inv', hm]) h1
    exact (Subgroup.mem_iInf.mp (Subgroup.mem_iInf.mp hσ m) hm : σ ∈ MulAction.stabilizer π m)

end FG

section GeometricPoint

variable (Ω : Type u) [Field Ω] (t : Spec (CommRingCat.of Ω) ⟶ S)

/-- A point of the fibre, as a map of `S`-schemes. -/
noncomputable def geomPt (X : FEt S) (x : (FEt.fiber Ω t).obj X) : Over.mk t ⟶ toOver X := ptHom x

omit [ConnectedSpace S] in
lemma geomPt_map (X Y : FEt S) (f : X ⟶ Y) (x : (FEt.fiber Ω t).obj X) :
    geomPt Ω t Y ((FEt.fiber Ω t).map f x) = geomPt Ω t X x ≫ toOverMap f := ptHom_map f x

/-- The fibre functor at a geometric point. -/
noncomputable def geomFibre : PointedFibre S := PointedFibre.mk (Over.mk t) (FEt.fiber Ω t) (geomPt Ω t) (geomPt_map Ω t)

instance : ConnectedSpace (geomFibre Ω t).base.left := inferInstanceAs (ConnectedSpace (PrimeSpectrum Ω))

instance [IsSepClosed Ω] : FiberFunctor (geomFibre Ω t).F := inferInstanceAs (FiberFunctor (FEt.fiber Ω t))

omit [ConnectedSpace S] in
/-- The group which acts is the fundamental group of SGA 1 V. -/
lemma aut_geomFibre : Aut (geomFibre Ω t).F = etaleFundamentalGroup Ω t := rfl

/-- X.1.2: let `S` be a connected scheme, `t` a geometric point of `S`, and `π` the fundamental group of `S` at `t`. The isotrivial
groups of multiplicative type over `S` are anti-equivalent to the commutative groups `M` with an action of `π` such that some open
subgroup of `π` acts trivially on `M`; to `H` corresponds the group of characters of `H_t`. (SGA: the stabilizers are open. This is
not enough if `M` is not finitely generated, see the header of this file. Here the field of `t` is separably closed; SGA:
algebraically closed.) -/
theorem isEquivalence_geomCharModule [IsSepClosed Ω] : (isotrivialCharModule (geomFibre Ω t)).IsEquivalence :=
  isEquivalence_isotrivialCharModule

end GeometricPoint

end SGA.SGA3.ExposeX
