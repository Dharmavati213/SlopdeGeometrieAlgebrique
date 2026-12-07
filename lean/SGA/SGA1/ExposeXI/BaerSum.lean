/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXI.AbelianVarietyExtensionClasses
import SGA.SGA1.ExposeXI.PrincipalH1Group

/-!
# SGA 1, Exposé XI.2: `Ext(A, G) ≅ H¹(A, G)` as groups

XI.2: for an abelian variety `A` over an algebraically closed field `k` and an ordinary finite
commutative group `G`, the map `Ext(A, G) → H¹(A, G)` is an isomorphism of groups.
`AbelianVarietyExtensionClasses` proves that it is a bijection of sets. Here:

* `CommExtension.IsBaerSum T T' T''`: there is a homomorphism `E ×_A E' ⟶ E''` over `A` which is
  the multiplication `G × G ⟶ G` on the kernels, i.e. `T''` is the Baer sum of `T` and `T'`;
* `CommExtension.isBaerSum_iff`: this holds if and only if the class of `E''` in `H¹(A, G)` is the
  sum of the classes of `E` and `E'`, i.e. `E''` is the contracted product of `E ×_A E'` along
  `G × G ⟶ G`;
* `CommExt.commGroup`, `CommExt.mk_mul_mk_eq_iff`: the group `Ext(A, G)`, whose law is the Baer sum;
  `CommExt.mk_eq_one_iff`: its unit is the class of the extensions that have a section;
* `extMulEquivPrincipalH1`: `Ext(A, G) ≅ H¹(A, G)`, as groups;
  `extMulEquivHom`: `Ext(A, G) ≅ Hom(π₁(A), G)`, as groups.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry PreGaloisCategory MonoidalCategory
  CartesianMonoidalCategory MonObj

namespace SGA.SGA1.ExposeXI

variable {k : Type u} [Field k]

namespace CommExtension

variable {A : Over (Spec (.of k))} [GrpObj A] {G : Type u} [CommGroup G]
  (T T' T'' : CommExtension A G)

/-- The fibre product `E ×_A E'` of two extensions, as a scheme over `k`. -/
noncomputable abbrev fibreProduct : Over (Spec (.of k)) := pullback T.π T'.π

/-- The projection `E ×_A E' ⟶ A`. -/
noncomputable abbrev fibreProductπ : T.fibreProduct T' ⟶ A := pullback.fst T.π T'.π ≫ T.π

lemma finiteEtaleHom_fibreProductπ : ExposeV.finiteEtaleHom (T.fibreProductπ T').left := by
  have h : IsPullback (pullback.fst T.π T'.π).left (pullback.snd T.π T'.π).left T.π.left
      T'.π.left :=
    (IsPullback.of_hasPullback T.π T'.π).map (Over.forget _)
  have h1 : ExposeV.finiteEtaleHom (pullback.fst T.π T'.π).left :=
    MorphismProperty.of_isPullback h.flip ⟨T'.isFinite, T'.etale⟩
  exact MorphismProperty.comp_mem _ _ _ h1 ⟨T.isFinite, T.etale⟩

instance : IsFinite (T.fibreProductπ T').left := (T.finiteEtaleHom_fibreProductπ T').1

instance : Etale (T.fibreProductπ T').left := (T.finiteEtaleHom_fibreProductπ T').2

/-- XI.2: the extension `T''` of `A` by `G` is a Baer sum of the extensions `T` and `T'`: there is
a homomorphism `f : E ×_A E' ⟶ E''` over `A` which is the multiplication `G × G ⟶ G` on the
kernels. "Homomorphism" is stated on points with values in a variable `k`-scheme `Z`. -/
def IsBaerSum : Prop :=
  ∃ f : T.fibreProduct T' ⟶ T''.E, f ≫ T''.π = T.fibreProductπ T' ∧
    (∀ (Z : Over (Spec (.of k))) (x x' : Z ⟶ T.E) (y y' : Z ⟶ T'.E) (h : x ≫ T.π = y ≫ T'.π)
      (h' : x' ≫ T.π = y' ≫ T'.π) (h'' : (x * x') ≫ T.π = (y * y') ≫ T'.π),
      pullback.lift (x * x') (y * y') h'' ≫ f =
        (pullback.lift x y h ≫ f) * (pullback.lift x' y' h' ≫ f)) ∧
    ∀ (g g' : G) (h : T.incl g ≫ T.π = T'.incl g' ≫ T'.π),
      pullback.lift (T.incl g) (T'.incl g') h ≫ f = T''.incl (g * g')

lemma incl_one : T.incl 1 = η[T.E] := by rw [map_one, MonObj.one_eq_one]

section AlgClosed

variable [IsAlgClosed k] [ConnectedSpace A.left]

/-- The rational point `0` of the fibre of an extension at the origin. -/
noncomputable def fiberZero : (ExposeV.FEt.fiber k (unitSection A)).obj T.toPrincipalObject.X :=
  T.toPointedPrincipalCovering.fibEquiv 1

lemma act_eq_fibEquiv (g : G) : T.toPrincipalObject.act g T.fiberZero =
    T.toPointedPrincipalCovering.fibEquiv g := by
  have h := T.toPointedPrincipalCovering.map_actCov_fibEquiv g 1
  rw [_root_.one_mul] at h
  exact h

lemma fiberPoint_act_fiberZero (g : G) :
    ExposeV.FEt.fiberPoint k (T.toPrincipalObject.act g T.fiberZero) = (T.incl g).left := by
  rw [act_eq_fibEquiv]
  exact (PointedPrincipalCovering.fiberPoint_fibEquiv _ g).trans
    (congrArg CommaMorphism.left (T.toPointedPrincipalCovering_point g))

/-- The two projections of `E ×_A E'`, as morphisms of coverings of `A`. -/
noncomputable def fibreProductFst :
    homCovering (T.fibreProductπ T') ⟶ T.toPrincipalObject.X :=
  MorphismProperty.Over.homMk (pullback.fst T.π T'.π).left rfl

/-- The second projection of `E ×_A E'`, as a morphism of coverings of `A`. -/
noncomputable def fibreProductSnd :
    homCovering (T.fibreProductπ T') ⟶ T'.toPrincipalObject.X :=
  MorphismProperty.Over.homMk (pullback.snd T.π T'.π).left
    (congrArg CommaMorphism.left (pullback.condition (f := T.π) (g := T'.π)).symm)

variable {T T'} in
/-- The points of the fibre of `E ×_A E'` at the origin. -/
lemma fibreProduct_point (w : (ExposeV.FEt.fiber k (unitSection A)).obj
    (homCovering (T.fibreProductπ T'))) (g h : G)
    (hg : (ExposeV.FEt.fiber k (unitSection A)).map (T.fibreProductFst T') w =
      T.toPrincipalObject.act g T.fiberZero)
    (hh : (ExposeV.FEt.fiber k (unitSection A)).map (T.fibreProductSnd T') w =
      T'.toPrincipalObject.act h T'.fiberZero) :
    pointOfFiber (T.fibreProductπ T') η[A] w =
      pullback.lift (T.incl g) (T'.incl h) (by rw [incl_comp, incl_comp]) := by
  refine pullback.hom_ext ?_ ?_
  · rw [pullback.lift_fst]
    ext
    have h1 := congrArg (ExposeV.FEt.fiberPoint k) hg
    rw [T.fiberPoint_act_fiberZero, ExposeV.FEt.fiberPoint_map] at h1
    exact h1
  · rw [pullback.lift_snd]
    ext
    have h1 := congrArg (ExposeV.FEt.fiberPoint k) hh
    rw [T'.fiberPoint_act_fiberZero, ExposeV.FEt.fiberPoint_map] at h1
    exact h1

/-- The point of the fibre of `E ×_A E'` at the origin given by two elements of `G`. -/
noncomputable def fibreProductFiberMk (g h : G) : (ExposeV.FEt.fiber k (unitSection A)).obj
    (homCovering (T.fibreProductπ T')) :=
  fiberOfPoint (T.fibreProductπ T') η[A]
    (pullback.lift (T.incl g) (T'.incl h) (by rw [incl_comp, incl_comp]))
    (by rw [pullback.lift_fst_assoc, incl_comp])

omit [IsAlgClosed k] [ConnectedSpace A.left] in
lemma fiberPoint_fibreProductFiberMk (g h : G) :
    ExposeV.FEt.fiberPoint k (T.fibreProductFiberMk T' g h) =
      (pullback.lift (T.incl g) (T'.incl h) (by rw [incl_comp, incl_comp]) :
        _ ⟶ T.fibreProduct T').left :=
  fiberPoint_fiberOfPoint _ _ _ _

lemma map_fst_fibreProductFiberMk (g h : G) :
    (ExposeV.FEt.fiber k (unitSection A)).map (T.fibreProductFst T')
      (T.fibreProductFiberMk T' g h) = T.toPrincipalObject.act g T.fiberZero := by
  apply ExposeV.FEt.fiber_ext_point k
  rw [T.fiberPoint_act_fiberZero, ExposeV.FEt.fiberPoint_map, fiberPoint_fibreProductFiberMk]
  exact congrArg CommaMorphism.left (pullback.lift_fst (T.incl g) (T'.incl h) _)

lemma map_snd_fibreProductFiberMk (g h : G) :
    (ExposeV.FEt.fiber k (unitSection A)).map (T.fibreProductSnd T')
      (T.fibreProductFiberMk T' g h) = T'.toPrincipalObject.act h T'.fiberZero := by
  apply ExposeV.FEt.fiber_ext_point k
  rw [T'.fiberPoint_act_fiberZero, ExposeV.FEt.fiberPoint_map, fiberPoint_fibreProductFiberMk]
  exact congrArg CommaMorphism.left (pullback.lift_snd (T.incl g) (T'.incl h) _)

variable {T T'} in
omit [IsAlgClosed k] [ConnectedSpace A.left] in
lemma exists_point_eq_lift (z : 𝟙_ (Over (Spec (.of k))) ⟶ T.fibreProduct T')
    (hz : z ≫ T.fibreProductπ T' = η[A]) :
    ∃ g g' : G, z = pullback.lift (T.incl g) (T'.incl g') (by rw [incl_comp, incl_comp]) := by
  obtain ⟨g, hg⟩ := (T.existsUnique_incl (z ≫ pullback.fst _ _) (by
    rw [Category.assoc]; exact hz)).exists
  obtain ⟨g', hg'⟩ := (T'.existsUnique_incl (z ≫ pullback.snd _ _) (by
    rw [Category.assoc, ← pullback.condition]; exact hz)).exists
  refine ⟨g, g', pullback.hom_ext ?_ ?_⟩
  · rw [pullback.lift_fst, hg]
  · rw [pullback.lift_snd, hg']

/-- A morphism `E ×_A E' ⟶ E''` over `A` which is the multiplication on the kernels is a
homomorphism, because it is determined by its values on the fibre at the origin. -/
lemma lift_mul_comp_of_incl (f : T.fibreProduct T' ⟶ T''.E)
    (hf : f ≫ T''.π = T.fibreProductπ T')
    (hfG : ∀ (g g' : G) (h : T.incl g ≫ T.π = T'.incl g' ≫ T'.π),
      pullback.lift (T.incl g) (T'.incl g') h ≫ f = T''.incl (g * g'))
    (Z : Over (Spec (.of k))) (x x' : Z ⟶ T.E) (y y' : Z ⟶ T'.E) (h : x ≫ T.π = y ≫ T'.π)
    (h' : x' ≫ T.π = y' ≫ T'.π) (h'' : (x * x') ≫ T.π = (y * y') ≫ T'.π) :
    pullback.lift (x * x') (y * y') h'' ≫ f =
      (pullback.lift x y h ≫ f) * (pullback.lift x' y' h' ≫ f) := by
  have : ConnectedSpace (A ⊗ A).left := connectedSpace_tensor A A
  let W := T.fibreProduct T'
  let p : W ⟶ T.E := pullback.fst T.π T'.π
  let q : W ⟶ T'.E := pullback.snd T.π T'.π
  have hpq : p ≫ T.π = q ≫ T'.π := pullback.condition
  have hu : (((fst W W ≫ p) * (snd W W ≫ p)) : W ⊗ W ⟶ T.E) ≫ T.π =
      ((fst W W ≫ q) * (snd W W ≫ q)) ≫ T'.π := by
    rw [MonObj.mul_comp, MonObj.mul_comp, Category.assoc, Category.assoc, Category.assoc,
      Category.assoc, hpq]
  have hμ (w : W ⟶ A) : (w ⊗ₘ w) ≫ μ[A] = (fst W W ≫ w) * (snd W W ≫ w) := by
    rw [Hom.mul_def, ← tensorHom_fst w w, ← tensorHom_snd w w, lift_comp_fst_snd]
  have key : pullback.lift _ _ hu ≫ f = (fst W W ≫ f) * (snd W W ≫ f) := by
    refine hom_ext_of_points (T.fibreProductπ T' ⊗ₘ T.fibreProductπ T') (lift η[A] η[A]) T''.π
      μ[A] ?_ ?_ fun z hz ↦ ?_
    · rw [Category.assoc, hf, pullback.lift_fst_assoc, MonObj.mul_comp, Category.assoc,
        Category.assoc, hμ]
    · rw [MonObj.mul_comp, Category.assoc, Category.assoc, hf, hμ]
    · have hz₁ : (z ≫ fst W W) ≫ T.fibreProductπ T' = η[A] := by
        rw [Category.assoc, ← tensorHom_fst, ← Category.assoc, hz, lift_fst]
      have hz₂ : (z ≫ snd W W) ≫ T.fibreProductπ T' = η[A] := by
        rw [Category.assoc, ← tensorHom_snd, ← Category.assoc, hz, lift_snd]
      obtain ⟨g, g', hg⟩ := exists_point_eq_lift _ hz₁
      obtain ⟨l, l', hl⟩ := exists_point_eq_lift _ hz₂
      have e : z ≫ pullback.lift _ _ hu = pullback.lift (T.incl (g * l)) (T'.incl (g' * l'))
          (by rw [incl_comp, incl_comp]) := by
        have hgp : z ≫ fst W W ≫ p = T.incl g := by
          rw [← Category.assoc, hg, pullback.lift_fst]
        have hgq : z ≫ fst W W ≫ q = T'.incl g' := by
          rw [← Category.assoc, hg, pullback.lift_snd]
        have hlp : z ≫ snd W W ≫ p = T.incl l := by
          rw [← Category.assoc, hl, pullback.lift_fst]
        have hlq : z ≫ snd W W ≫ q = T'.incl l' := by
          rw [← Category.assoc, hl, pullback.lift_snd]
        refine pullback.hom_ext ?_ ?_
        · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst, MonObj.comp_mul, hgp, hlp,
            ← map_mul]
        · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, MonObj.comp_mul, hgq, hlq,
            ← map_mul]
      rw [MonObj.comp_mul, ← Category.assoc z (fst W W), ← Category.assoc z (snd W W), hg, hl,
        hfG, hfG, ← map_mul, ← Category.assoc, e, hfG, _root_.mul_mul_mul_comm]
  have hl₁ : lift (pullback.lift x y h) (pullback.lift x' y' h') ≫ fst W W =
      pullback.lift x y h := lift_fst _ _
  have hl₂ : lift (pullback.lift x y h) (pullback.lift x' y' h') ≫ snd W W =
      pullback.lift x' y' h' := lift_snd _ _
  have hfin := congrArg (lift (pullback.lift x y h) (pullback.lift x' y' h') ≫ ·) key
  simp only [MonObj.comp_mul] at hfin
  rw [← Category.assoc, ← Category.assoc, ← Category.assoc, hl₁, hl₂] at hfin
  rw [← hfin]
  congr 1
  refine pullback.hom_ext ?_ ?_
  · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst, MonObj.comp_mul, ← Category.assoc,
      ← Category.assoc, hl₁, hl₂, pullback.lift_fst, pullback.lift_fst]
  · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, MonObj.comp_mul, ← Category.assoc,
      ← Category.assoc, hl₁, hl₂, pullback.lift_snd, pullback.lift_snd]

/-- The value of the homomorphism `π₁(A) → G` of an extension is that of its class. -/
noncomputable abbrev monodromyHom : ExposeV.etaleFundamentalGroup k (unitSection A) →* G :=
  T.toPrincipalObject.hom T.fiberZero

lemma isBaerSum_iff_hom :
    T.IsBaerSum T' T'' ↔
      ∀ σ, T''.monodromyHom σ = T.monodromyHom σ * T'.monodromyHom σ := by
  constructor
  · rintro ⟨f, hf, -, hfG⟩
    let f' : homCovering (T.fibreProductπ T') ⟶ T''.toPrincipalObject.X :=
      MorphismProperty.Over.homMk f.left (congrArg CommaMorphism.left hf)
    have h₁ := T.map_fst_fibreProductFiberMk T' 1 1
    have h₂ := T.map_snd_fibreProductFiberMk T' 1 1
    rw [PrincipalObject.act_one] at h₁ h₂
    refine PrincipalObject.hom_eq_mul_of_map (T.fibreProductFst T') (T.fibreProductSnd T') f'
      (T.fibreProductFiberMk T' 1 1) (fun w' g h hg hh ↦ ?_) _ _ _
    rw [h₁] at hg
    rw [h₂] at hh
    have h₀ : (ExposeV.FEt.fiber k (unitSection A)).map f' (T.fibreProductFiberMk T' 1 1) =
        T''.fiberZero := by
      apply ExposeV.FEt.fiber_ext_point k
      rw [ExposeV.FEt.fiberPoint_map, fiberPoint_fibreProductFiberMk]
      have h3 := hfG 1 1 (by rw [incl_comp, incl_comp])
      rw [_root_.mul_one] at h3
      have h4 := T''.fiberPoint_act_fiberZero 1
      rw [PrincipalObject.act_one] at h4
      exact (congrArg CommaMorphism.left h3).trans h4.symm
    rw [h₀]
    apply ExposeV.FEt.fiber_ext_point k
    rw [T''.fiberPoint_act_fiberZero, ExposeV.FEt.fiberPoint_map]
    have hw := fibreProduct_point w' g h hg hh
    rw [← hfG g h (by rw [incl_comp, incl_comp]), ← hw]
    rfl
  · intro hR
    obtain ⟨f', hf'⟩ := PrincipalObject.exists_map_of_hom_eq_mul (T.fibreProductFst T')
      (T.fibreProductSnd T') T.fiberZero T'.fiberZero T''.fiberZero hR
    let fl : (T.fibreProduct T').left ⟶ T''.E.left := f'.left
    have hw' : fl ≫ T''.π.left = (T.fibreProductπ T').left := MorphismProperty.Over.w f'
    let f : T.fibreProduct T' ⟶ T''.E := Over.homMk fl (by
      rw [← Over.w T''.π, ← Category.assoc, hw', Over.w (T.fibreProductπ T')])
    have hf : f ≫ T''.π = T.fibreProductπ T' := by
      ext
      exact hw'
    have hfG (g g' : G) (h : T.incl g ≫ T.π = T'.incl g' ≫ T'.π) :
        pullback.lift (T.incl g) (T'.incl g') h ≫ f = T''.incl (g * g') := by
      have h1 := congrArg (ExposeV.FEt.fiberPoint k) (hf' (T.fibreProductFiberMk T' g g') g g'
        (T.map_fst_fibreProductFiberMk T' g g') (T.map_snd_fibreProductFiberMk T' g g'))
      rw [T''.fiberPoint_act_fiberZero, ExposeV.FEt.fiberPoint_map,
        fiberPoint_fibreProductFiberMk] at h1
      ext
      exact h1
    exact ⟨f, hf, T.lift_mul_comp_of_incl T' T'' f hf hfG, hfG⟩

variable [Finite G]

/-- XI.2: `T''` is the Baer sum of the extensions `T` and `T'` if and only if the class of the
principal covering `E''` in `H¹(A, G)` is the sum of the classes of `E` and `E'`. -/
theorem isBaerSum_iff :
    T.IsBaerSum T' T'' ↔
      PrincipalH1.mk T.toPrincipalObject * PrincipalH1.mk T'.toPrincipalObject =
        PrincipalH1.mk T''.toPrincipalObject := by
  rw [PrincipalH1.mk_mul_mk_eq_iff, isBaerSum_iff_hom]
  exact (PrincipalObject.isSum_iff _ _ _ _ _ _).symm

/-- An extension has a section which is a homomorphism if and only if the class of its principal
covering is trivial. -/
theorem exists_section_iff :
    (∃ s : A ⟶ T.E, IsMonHom s ∧ s ≫ T.π = 𝟙 A) ↔
      PrincipalH1.mk T.toPrincipalObject = 1 := by
  have : IsFinite (𝟙 A : A ⟶ A).left := inferInstanceAs (IsFinite (𝟙 A.left))
  have : Etale (𝟙 A : A ⟶ A).left := inferInstanceAs (Etale (𝟙 A.left))
  have : IsFinite (𝟙 (A ⊗ A) : A ⊗ A ⟶ A ⊗ A).left := inferInstanceAs (IsFinite (𝟙 (A ⊗ A).left))
  have : Etale (𝟙 (A ⊗ A) : A ⊗ A ⟶ A ⊗ A).left := inferInstanceAs (Etale (𝟙 (A ⊗ A).left))
  have : ConnectedSpace (A ⊗ A).left := connectedSpace_tensor A A
  let o : (ExposeV.FEt.fiber k (unitSection A)).obj (homCovering (𝟙 A)) :=
    fiberOfPoint (𝟙 A) η[A] η[A] (Category.comp_id _)
  have ho (w : (ExposeV.FEt.fiber k (unitSection A)).obj (homCovering (𝟙 A))) : w = o := by
    apply ExposeV.FEt.fiber_ext_point k
    have h1 : ExposeV.FEt.fiberPoint k o = (η[A]).left := fiberPoint_fiberOfPoint _ _ _ _
    rw [h1]
    exact congrArg CommaMorphism.left
      ((Category.comp_id _).symm.trans (pointOfFiber_comp (𝟙 A) η[A] w))
  rw [PrincipalH1.mk_eq_one_iff]
  constructor
  · rintro ⟨s, -, hs⟩
    let s' : homCovering (𝟙 A) ⟶ T.toPrincipalObject.X :=
      MorphismProperty.Over.homMk s.left (congrArg CommaMorphism.left hs)
    refine ⟨(ExposeV.FEt.fiber k (unitSection A)).map s' o, fun σ ↦ ?_⟩
    rw [← PrincipalObject.map_hom_act, ho (σ • o)]
  · rintro ⟨a, ha⟩
    let F := ExposeV.FEt.fiber k (unitSection A)
    let ψ : (functorToAction F).obj (homCovering (𝟙 A)) ⟶
        (functorToAction F).obj T.toPrincipalObject.X :=
      { hom := FintypeCat.homMk fun _ ↦ a
        comm := fun σ ↦ by
          ext x
          exact (ha σ).symm }
    obtain ⟨f', -⟩ := (functorToAction F).map_surjective ψ
    let fl : A.left ⟶ T.E.left := f'.left
    have hw' : fl ≫ T.π.left = 𝟙 A.left := MorphismProperty.Over.w f'
    let f : A ⟶ T.E := Over.homMk fl (by
      rw [← Over.w T.π, ← Category.assoc, hw', Category.id_comp])
    have hf : f ≫ T.π = 𝟙 A := by
      ext
      exact hw'
    obtain ⟨g, hg, -⟩ := T.existsUnique_incl (η[A] ≫ f) (by
      rw [Category.assoc, hf, Category.comp_id])
    obtain ⟨s, hsdef⟩ : ∃ s : A ⟶ T.E, s = f ≫ T.translation g⁻¹ := ⟨_, rfl⟩
    have hs : s ≫ T.π = 𝟙 A := by rw [hsdef, Category.assoc, T.translation_comp_π, hf]
    have hs1 : η[A] ≫ s = η[T.E] := by
      rw [hsdef, ← Category.assoc, ← hg, incl_comp_translation, mul_inv_cancel, T.incl_one]
    refine ⟨s, ⟨hs1, ?_⟩, hs⟩
    refine hom_ext_of_points (𝟙 (A ⊗ A)) (lift η[A] η[A]) T.π μ[A] ?_ ?_ fun z hz ↦ ?_
    · rw [Category.assoc, hs]
      exact (Category.comp_id _).trans (Category.id_comp _).symm
    · rw [Category.assoc, IsMonHom.mul_hom, ← Category.assoc, tensorHom_comp_tensorHom, hs,
        id_tensorHom_id]
    · rw [Category.comp_id] at hz
      rw [hz, ← Category.assoc, ← Category.assoc, lift_map, hs1, ← Hom.mul_def, ← Hom.mul_def]
      have h1 : (η[A] * η[A] : 𝟙_ _ ⟶ A) = η[A] := by
        rw [MonObj.one_eq_one, _root_.one_mul]
      have h2 : (η[T.E] * η[T.E] : 𝟙_ _ ⟶ T.E) = η[T.E] := by
        rw [MonObj.one_eq_one, _root_.one_mul]
      rw [h1, h2, hs1]

end AlgClosed

end CommExtension

section Group

variable [IsAlgClosed k] {A : Over (Spec (.of k))} [GrpObj A] [IsProper A.hom] [Smooth A.hom]
  [ConnectedSpace A.left] {G : Type u} [CommGroup G] [Finite G]

omit [IsProper A.hom] [Smooth A.hom] [Finite G] in
/-- The class of an extension. -/
def CommExt.mk (T : CommExtension A G) : CommExt A G :=
  Quotient.mk _ T

omit [IsAlgClosed k] [IsProper A.hom] [Smooth A.hom] [ConnectedSpace A.left] [Finite G] in
lemma CommExt.mk_surjective : Function.Surjective (CommExt.mk (A := A) (G := G)) :=
  Quotient.mk_surjective

/-- XI.2: the group structure of `Ext(A, G)`; its law is the Baer sum
(`CommExt.mk_mul_mk_eq_iff`). -/
noncomputable instance CommExt.commGroup : CommGroup (CommExt A G) :=
  (extEquivPrincipalH1 A G).commGroup

variable (A G) in
/-- XI.2: for an abelian variety `A` over an algebraically closed field and an ordinary finite
commutative group `G`, the canonical map `Ext(A, G) → H¹(A, G)` is an isomorphism of groups. Here
`Ext(A, G)` is the group of classes of commutative extensions with the Baer sum
(`CommExt.mk_mul_mk_eq_iff`) and `H¹(A, G)` the group of classes of principal coverings with the
contracted product (`PrincipalH1.mk_mul_mk_eq_iff`).

SGA also treats a commutative group scheme `G` of finite type (then the image consists of the
primitive classes, a theorem of Serre that SGA quotes); only its application to ordinary finite
groups is formalized. -/
noncomputable def extMulEquivPrincipalH1 :
    CommExt A G ≃* PrincipalH1 (ExposeV.FEt.fiber k (unitSection A)) G :=
  (extEquivPrincipalH1 A G).mulEquiv

@[simp]
lemma extMulEquivPrincipalH1_mk (T : CommExtension A G) :
    extMulEquivPrincipalH1 A G (.mk T) = .mk T.toPrincipalObject :=
  rfl

/-- XI.2: the law of the group `Ext(A, G)` is the Baer sum. -/
theorem CommExt.mk_mul_mk_eq_iff (T T' T'' : CommExtension A G) :
    mk T * mk T' = mk T'' ↔ T.IsBaerSum T' T'' := by
  rw [CommExtension.isBaerSum_iff, ← (extMulEquivPrincipalH1 A G).injective.eq_iff, map_mul]
  rfl

/-- XI.2: the Baer sum of two extensions exists (and is unique up to isomorphism, by
`CommExt.mk_mul_mk_eq_iff`). -/
theorem CommExtension.exists_isBaerSum (T T' : CommExtension A G) :
    ∃ T'', T.IsBaerSum T' T'' := by
  obtain ⟨T'', h⟩ := CommExt.mk_surjective (CommExt.mk T * CommExt.mk T')
  exact ⟨T'', (CommExt.mk_mul_mk_eq_iff T T' T'').1 h.symm⟩

/-- XI.2: the unit of the group `Ext(A, G)` is the class of the extensions with a section that is a
homomorphism, i.e. of the trivial extension. -/
theorem CommExt.mk_eq_one_iff (T : CommExtension A G) :
    mk T = 1 ↔ ∃ s : A ⟶ T.E, IsMonHom s ∧ s ≫ T.π = 𝟙 A := by
  rw [CommExtension.exists_section_iff, ← (extMulEquivPrincipalH1 A G).injective.eq_iff, map_one]
  rfl

variable (A G) in
/-- XI.2: for an abelian variety `A` and an ordinary finite commutative group `G`, the group
`Ext(A, G)` is isomorphic to the group `Hom(π₁(A), G)` of continuous homomorphisms. -/
noncomputable def extMulEquivHom [TopologicalSpace G] [DiscreteTopology G] :
    CommExt A G ≃* (ExposeV.etaleFundamentalGroup k (unitSection A) →ₜ* G) :=
  (extMulEquivPrincipalH1 A G).trans (principalH1MulEquiv _ G)

end Group

end SGA.SGA1.ExposeXI
