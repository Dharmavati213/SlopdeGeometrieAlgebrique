/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXI.AbelianH1
import SGA.Foundations.Etale.GroupObjectTorsor
import SGA.Foundations.Etale.TorsorPresheaf

/-!
# SGA 1, Exposé XI.2: principal bundles over an object, and their classes

Let `C` be a category with finite products and a subcanonical topology `J`, for example schemes over a field with the
fpqc topology. Let `G` be a group object.

* `LocallyLifts J p`: every point of the target of `p` lifts to the source, locally for `J`.
* `LocallyLifts.exists_desc`, `LocallyLifts.hom_ext`: such a `p` is a quotient map.
* `IsBundleOver J G π`: `π : E ⟶ A` is a principal bundle on `A` with group `G`. This means: `G` acts on `E` over `A`,
  two points of `E` over the same point of `A` differ by a unique point of `G`, and `π` locally lifts points.
* `BundleH1 J G A`: the set `H¹(A, G)`. If `G` is commutative, it is a commutative group.
* `IsBundleOver.class`: the class of a bundle in `H¹(A, G)`; `bundleH1Map` is the pullback of classes.
* `IsBundleOver.class_eq_class_iff`: two bundles have the same class if and only if they are isomorphic.
* `IsBundleOver.mul_class_eq_class_iff`: the sum of the classes of `E` and `E'` is the class of `E''` if and only if there
  is a map `E ×_A E' ⟶ E''` which multiplies the actions of `G`.
* `IsBundleOver.map_class_eq_mul_iff`: what it means for a class to be primitive.
-/

universe v u

open CategoryTheory Limits Opposite MonoidalCategory CartesianMonoidalCategory MonObj

namespace SGA.SGA1.ExposeXI

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)

/-- Every point of the target of `p` lifts to the source of `p`, locally for the topology `J`. -/
def LocallyLifts {Z W : C} (p : Z ⟶ W) : Prop :=
  ∀ ⦃T : C⦄ (a : T ⟶ W), ∃ R ∈ J T, ∀ ⦃V : C⦄ (f : V ⟶ T), R f → ∃ z : V ⟶ Z, z ≫ p = f ≫ a

variable {J}

namespace LocallyLifts

variable {Z W Y : C} {p : Z ⟶ W}

lemma hom_ext [J.Subcanonical] (hp : LocallyLifts J p) {f g : W ⟶ Y} (h : p ≫ f = p ≫ g) : f = g := by
  obtain ⟨R, hR, hz⟩ := hp (𝟙 W)
  refine ((GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable (yoneda.obj Y) R hR).isSeparatedFor.ext
    fun V a ha ↦ ?_)
  obtain ⟨z, hz⟩ := hz a ha
  change a ≫ f = a ≫ g
  rw [Category.comp_id] at hz
  rw [← hz, Category.assoc, Category.assoc, h]

/-- A map from `Z` which takes the same value on points of `Z` with the same image in `W` comes from a map from `W`. -/
lemma exists_desc [J.Subcanonical] (hp : LocallyLifts J p) (f : Z ⟶ Y)
    (hf : ∀ ⦃T : C⦄ (z z' : T ⟶ Z), z ≫ p = z' ≫ p → z ≫ f = z' ≫ f) : ∃ f' : W ⟶ Y, p ≫ f' = f := by
  obtain ⟨R, hR, hz⟩ := hp (𝟙 W)
  choose z hz using hz
  let x : Presieve.FamilyOfElements (yoneda.obj Y) (R : Presieve W) := fun V a ha ↦ z a ha ≫ f
  have hx : x.Compatible := by
    intro V₁ V₂ T g₁ g₂ a₁ a₂ h₁ h₂ e
    change g₁ ≫ z a₁ h₁ ≫ f = g₂ ≫ z a₂ h₂ ≫ f
    rw [← Category.assoc, ← Category.assoc]
    refine hf _ _ ?_
    rw [Category.assoc, Category.assoc, hz, hz, Category.comp_id, Category.comp_id, e]
  obtain ⟨f', hf', -⟩ := GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable (yoneda.obj Y) R hR x hx
  refine ⟨f', ?_⟩
  refine ((GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable (yoneda.obj Y) _
    (J.pullback_stable p hR)).isSeparatedFor.ext fun V a ha ↦ ?_)
  have ha' : R (a ≫ p) := ha
  have h : (a ≫ p) ≫ f' = z (a ≫ p) ha' ≫ f := hf' (a ≫ p) ha
  change a ≫ p ≫ f' = a ≫ f
  rw [← Category.assoc, h]
  exact hf _ _ ((hz (a ≫ p) ha').trans (Category.comp_id _))

lemma tensorHom [CartesianMonoidalCategory C] (hp : LocallyLifts J p) {Z' W' : C} {p' : Z' ⟶ W'}
    (hp' : LocallyLifts J p') : LocallyLifts J (p ⊗ₘ p') := by
  intro T a
  obtain ⟨R, hR, hz⟩ := hp (a ≫ fst _ _)
  obtain ⟨R', hR', hz'⟩ := hp' (a ≫ snd _ _)
  refine ⟨R ⊓ R', J.intersection_covering hR hR', fun V f hf ↦ ?_⟩
  obtain ⟨z, hz⟩ := hz f hf.1
  obtain ⟨z', hz'⟩ := hz' f hf.2
  refine ⟨lift z z', ?_⟩
  ext1 <;> simp [hz, hz']

end LocallyLifts

variable [CartesianMonoidalCategory C] (J) (G : C) [GrpObj G]

/-- XI.2: `π : E ⟶ A` is a principal bundle on `A` with group `G`: `G` acts on `E` over `A`, two points of `E` over the
same point of `A` differ by a unique point of `G`, and every point of `A` lifts to `E` locally. -/
structure IsBundleOver {E A : C} [ModObj G E] (π : E ⟶ A) : Prop where
  smul_comp {T : C} (g : T ⟶ G) (x : T ⟶ E) : (g • x) ≫ π = x ≫ π
  existsUnique_smul {T : C} (x y : T ⟶ E) (h : x ≫ π = y ≫ π) : ∃! g : T ⟶ G, g • x = y
  locallyLifts : LocallyLifts J π

/-- `H¹(A, G)`: the classes of torsors on `A` under the sheaf of points of `G`. -/
def BundleH1 (A : C) : Type _ := H1 (J.over A) (PresheafOfGroups.over (yonedaGrpObj G) A)

/-- The pullback of classes along `f : B ⟶ A`. -/
noncomputable def bundleH1Map {A B : C} (f : B ⟶ A) : BundleH1 J G A → BundleH1 J G B :=
  (H1.presheaf J (yonedaGrpObj G)).map f.op

variable {J G}

/-- The underlying point of a point over `A`. -/
abbrev overPt {E A : C} {π : E ⟶ A} {U : Over A} (x : U ⟶ Over.mk π) : U.left ⟶ E := x.left

namespace IsBundleOver

variable {E A : C} [ModObj G E] {π : E ⟶ A}

/-- Two points over the same point differ by a point of `G`. -/
lemma exists_smul (h : IsBundleOver J G π) {T : C} (x y : T ⟶ E) (hxy : x ≫ π = y ≫ π) : ∃ g : T ⟶ G, g • x = y :=
  (h.existsUnique_smul x y hxy).exists

lemma smul_injective (h : IsBundleOver J G π) {T : C} {g g' : T ⟶ G} {x : T ⟶ E} (hg : g • x = g' • x) : g = g' :=
  (h.existsUnique_smul x (g' • x) (h.smul_comp g' x).symm).unique hg rfl

variable [J.Subcanonical]

/-- The torsor of the points of a principal bundle. -/
def torsor (h : IsBundleOver J G π) : Torsor (J.over A) (PresheafOfGroups.over (yonedaGrpObj G) A) where
  obj := yoneda.obj (Over.mk π)
  isSheaf := GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _
  smul U g x := (Over.homMk ((show U.unop.left ⟶ G from g) • overPt (show U.unop ⟶ Over.mk π from x))
    ((h.smul_comp _ _).trans (Over.w (show U.unop ⟶ Over.mk π from x))) : U.unop ⟶ Over.mk π)
  one_smul U x := by
    refine Over.OverMorphism.ext ?_
    exact one_smul (U.unop.left ⟶ G) (overPt (show U.unop ⟶ Over.mk π from x))
  mul_smul U g g' x := by
    refine Over.OverMorphism.ext ?_
    exact mul_smul (show U.unop.left ⟶ G from g) (show U.unop.left ⟶ G from g') (overPt (show U.unop ⟶ Over.mk π from x))
  map_smul f g x := by
    refine Over.OverMorphism.ext ?_
    exact ModObj.comp_smul (X := E) f.unop.left _ _
  existsUnique_smul U x y := by
    let x' : U.unop ⟶ Over.mk π := x
    let y' : U.unop ⟶ Over.mk π := y
    obtain ⟨g, hg, huniq⟩ := h.existsUnique_smul (overPt x') (overPt y') ((Over.w x').trans (Over.w y').symm)
    exact ⟨g, Over.OverMorphism.ext hg, fun g' hg' ↦ huniq g' (congrArg CommaMorphism.left hg')⟩
  locallyNonempty U := by
    obtain ⟨R, hR, hz⟩ := h.locallyLifts U.hom
    refine ⟨(Sieve.overEquiv U).symm R, J.overEquiv_symm_mem_over _ _ hR, fun V f hf ↦ ?_⟩
    obtain ⟨z, hz⟩ := hz f.left ((Sieve.overEquiv_symm_iff _ _).1 hf)
    exact ⟨(Over.homMk z (hz.trans (Over.w f)) : V ⟶ Over.mk π)⟩

/-- The class of a principal bundle. -/
def «class» (h : IsBundleOver J G π) : BundleH1 J G A := h.torsor.class

section Compare

variable {E' : C} [ModObj G E'] {π' : E' ⟶ A}

/-- XI.2: two principal bundles have the same class if and only if there is a map between them, over `A`, which
commutes with `G`. -/
theorem class_eq_class_iff (h : IsBundleOver J G π) (h' : IsBundleOver J G π') :
    h.class = h'.class ↔ ∃ f : E ⟶ E', f ≫ π' = π ∧ ∀ ⦃T : C⦄ (g : T ⟶ G) (x : T ⟶ E), (g • x) ≫ f = g • (x ≫ f) := by
  refine (Torsor.class_eq_class_iff _ _).trans ⟨fun ⟨φ⟩ ↦ ?_, fun ⟨f, hf, hsmul⟩ ↦ ?_⟩
  · let φ' (U : Over A) (x : U ⟶ Over.mk π) : U ⟶ Over.mk π' := φ.hom.hom.app (op U) x
    let f : Over.mk π ⟶ Over.mk π' := φ' _ (𝟙 _)
    have hφ (U : Over A) (x : U ⟶ Over.mk π) : φ' U x = x ≫ f := by
      have := NatTrans.naturality_apply φ.hom.hom x.op (𝟙 (Over.mk π) : Over.mk π ⟶ Over.mk π)
      change φ' U (x ≫ 𝟙 _) = x ≫ f at this
      rwa [Category.comp_id] at this
    refine ⟨f.left, Over.w f, fun T g x ↦ ?_⟩
    let x' : Over.mk (x ≫ π) ⟶ Over.mk π := Over.homMk x
    let gx : Over.mk (x ≫ π) ⟶ Over.mk π := Over.homMk (g • x) (h.smul_comp g x)
    have key : φ' _ gx = h'.torsor.smul (op (Over.mk (x ≫ π))) g (φ' _ x') :=
      φ.hom.map_smul (op (Over.mk (x ≫ π))) g x'
    rw [hφ, hφ] at key
    exact congrArg CommaMorphism.left key
  · let f' : Over.mk π ⟶ Over.mk π' := Over.homMk f hf
    let ψ : h.torsor ⟶ h'.torsor :=
      { hom := (yoneda.map f' : yoneda.obj (Over.mk π) ⟶ yoneda.obj (Over.mk π'))
        map_smul U g x := Over.OverMorphism.ext (hsmul _ _) }
    exact ⟨asIso ψ⟩

end Compare

/-- The pullback of the class of a bundle, on torsors. -/
lemma bundleH1Map_class (h : IsBundleOver J G π) {B : C} (f : B ⟶ A) :
    bundleH1Map J G f h.class = (h.torsor.overMap f).class := rfl

end IsBundleOver

section Commutative

variable [J.Subcanonical] [BraidedCategory C] [IsCommMonObj G]

lemma isCommutative_over_yonedaGrpObj (A : C) :
    PresheafOfGroups.IsCommutative (PresheafOfGroups.over (yonedaGrpObj G) A) :=
  fun U a b ↦ isCommutative_yonedaGrpObj (op U.unop.left) a b

/-- `H¹(A, G)` is a commutative group, if `G` is commutative. -/
noncomputable instance bundleH1CommGroup (A : C) : CommGroup (BundleH1 J G A) :=
  H1.commGroup (isCommutative_over_yonedaGrpObj A) (H1.isSheaf_over (isSheaf_yonedaGrpObj G) A)

/-- The class of a torsor, in `H¹(A, G)`. -/
def bundleClass {A : C} (P : Torsor (J.over A) (PresheafOfGroups.over (yonedaGrpObj G) A)) : BundleH1 J G A := P.class

lemma mul_bundleClass_eq_iff {A : C} (P Q R : Torsor (J.over A) (PresheafOfGroups.over (yonedaGrpObj G) A)) :
    bundleClass P * bundleClass Q = bundleClass R ↔
      Nonempty (Torsor.HomOver (PresheafOfGroups.mulHom (isCommutative_over_yonedaGrpObj A)) (P.prod Q) R) :=
  H1.map_class_eq_class_iff _ _ _ _

/-- The pullback of classes is a homomorphism. -/
noncomputable def bundleH1Hom {A B : C} (f : B ⟶ A) : BundleH1 J G A →* BundleH1 J G B :=
  MonoidHom.mk' (bundleH1Map J G f) fun a b ↦ by
    obtain ⟨P, rfl⟩ := H1.mk_surjective a
    obtain ⟨Q, rfl⟩ := H1.mk_surjective b
    obtain ⟨R, hR⟩ := H1.mk_surjective (bundleClass P * bundleClass Q)
    obtain ⟨φ⟩ := (mul_bundleClass_eq_iff P Q R).1 hR.symm
    change bundleH1Map J G f (bundleClass P * bundleClass Q) = _
    rw [← hR]
    refine ((mul_bundleClass_eq_iff (P.overMap f) (Q.overMap f) (R.overMap f)).2 ⟨?_⟩).symm
    exact
      { hom := Functor.whiskerLeft (Over.map f).op φ.hom
        map_smul U g x := φ.map_smul ((Over.map f).op.obj U) g x }

@[simp]
lemma bundleH1Hom_apply {A B : C} (f : B ⟶ A) (c : BundleH1 J G A) : bundleH1Hom f c = bundleH1Map J G f c := rfl

/-- XI.2: the sum of the classes of `E` and `E'` is the class of `E''` if and only if there is a map `E ×_A E' ⟶ E''` over
`A` which multiplies the actions of `G`. -/
theorem IsBundleOver.mul_class_eq_class_iff {A E E' E'' : C} [ModObj G E] [ModObj G E'] [ModObj G E''] {π : E ⟶ A}
    {π' : E' ⟶ A} {π'' : E'' ⟶ A} (h : IsBundleOver J G π) (h' : IsBundleOver J G π') (h'' : IsBundleOver J G π'')
    [HasPullback π π'] : h.class * h'.class = h''.class ↔
      ∃ f : pullback π π' ⟶ E'', f ≫ π'' = pullback.fst π π' ≫ π ∧
        ∀ ⦃T : C⦄ (g g' : T ⟶ G) (x : T ⟶ E) (x' : T ⟶ E') (hx : x ≫ π = x' ≫ π'),
          pullback.lift (g • x) (g' • x') (by rw [h.smul_comp, h'.smul_comp, hx]) ≫ f =
            (g * g') • (pullback.lift x x' hx ≫ f) := by
  refine (mul_bundleClass_eq_iff h.torsor h'.torsor h''.torsor).trans ⟨fun ⟨φ⟩ ↦ ?_, fun ⟨f, hf, hsmul⟩ ↦ ?_⟩
  · let P : Over A := Over.mk (pullback.fst π π' ≫ π)
    let p : P ⟶ Over.mk π := Over.homMk (pullback.fst π π')
    let p' : P ⟶ Over.mk π' := Over.homMk (pullback.snd π π') pullback.condition.symm
    let φ' (U : Over A) (x : U ⟶ Over.mk π) (x' : U ⟶ Over.mk π') : U ⟶ Over.mk π'' := φ.hom.app (op U) (x, x')
    let f : P ⟶ Over.mk π'' := φ' P p p'
    have hφ (U : Over A) (x : U ⟶ Over.mk π) (x' : U ⟶ Over.mk π') (a : U ⟶ P) (ha : a ≫ p = x) (ha' : a ≫ p' = x') :
        φ' U x x' = a ≫ f := by
      subst ha ha'
      exact NatTrans.naturality_apply φ.hom a.op ((p, p') : (P ⟶ Over.mk π) × (P ⟶ Over.mk π'))
    refine ⟨f.left, Over.w f, fun T g g' x x' hx ↦ ?_⟩
    let U : Over A := Over.mk (x ≫ π)
    let y : U ⟶ Over.mk π := Over.homMk x
    let y' : U ⟶ Over.mk π' := Over.homMk x' hx.symm
    let gy : U ⟶ Over.mk π := Over.homMk (g • x) (h.smul_comp g x)
    let gy' : U ⟶ Over.mk π' := Over.homMk (g' • x') ((h'.smul_comp g' x').trans hx.symm)
    have hgx : (g • x) ≫ π = (g' • x') ≫ π' := by rw [h.smul_comp, h'.smul_comp, hx]
    let a : U ⟶ P := Over.homMk (pullback.lift x x' hx) (pullback.lift_fst_assoc _ _ _ _)
    let b : U ⟶ P := Over.homMk (pullback.lift (g • x) (g' • x') hgx)
      ((pullback.lift_fst_assoc _ _ _ _).trans (h.smul_comp g x))
    have key : φ' U gy gy' = h''.torsor.smul (op U) (g * g') (φ' U y y') := φ.map_smul (op U) (g, g') (y, y')
    rw [hφ U y y' a (Over.OverMorphism.ext (pullback.lift_fst _ _ _)) (Over.OverMorphism.ext (pullback.lift_snd _ _ _)),
      hφ U gy gy' b (Over.OverMorphism.ext (pullback.lift_fst _ _ _))
        (Over.OverMorphism.ext (pullback.lift_snd _ _ _))] at key
    exact congrArg CommaMorphism.left key
  · let φ' (U : Over A) (x : U ⟶ Over.mk π) (x' : U ⟶ Over.mk π') : U ⟶ Over.mk π'' :=
      Over.homMk ((pullback.lift (overPt x) (overPt x') ((Over.w x).trans (Over.w x').symm) : U.left ⟶ pullback π π') ≫ f)
        (by
          change (pullback.lift (f := π) (g := π') _ _ _ ≫ f) ≫ π'' = _
          rw [Category.assoc, hf, pullback.lift_fst_assoc]
          exact Over.w x)
    have hφ' {U V : Over A} (a : V ⟶ U) (x : U ⟶ Over.mk π) (x' : U ⟶ Over.mk π') :
        φ' V (a ≫ x) (a ≫ x') = a ≫ φ' U x x' := by
      refine Over.OverMorphism.ext ?_
      change pullback.lift (f := π) (g := π') (overPt (a ≫ x)) (overPt (a ≫ x')) _ ≫ f =
        a.left ≫ pullback.lift (f := π) (g := π') (overPt x) (overPt x') _ ≫ f
      rw [← Category.assoc]
      refine congrArg (· ≫ f) ?_
      apply pullback.hom_ext
      · rw [pullback.lift_fst, Category.assoc, pullback.lift_fst]; rfl
      · rw [pullback.lift_snd, Category.assoc, pullback.lift_snd]; rfl
    refine ⟨?_⟩
    exact
      { hom :=
          { app U := ↾fun x ↦ φ' U.unop x.1 x.2
            naturality U V a := by
              ext x
              exact hφ' a.unop x.1 x.2 }
        map_smul U g x := Over.OverMorphism.ext (hsmul (T := U.unop.left) g.1 g.2
          (overPt (π := π) (U := U.unop) x.1) (overPt (π := π') (U := U.unop) x.2) _) }

/-- XI.2: the class of a principal bundle `E` on `A` is primitive if and only if there is a map `m : E × E ⟶ E` over the
law `A × A ⟶ A`, such that `m (g x, h y) = g h m (x, y)`. Here the law of `A` can be any map `A × A ⟶ A`. -/
theorem IsBundleOver.map_class_eq_mul_iff {A E : C} [ModObj G E] {π : E ⟶ A} (h : IsBundleOver J G π)
    (law : A ⊗ A ⟶ A) :
    bundleH1Map J G law h.class = bundleH1Map J G (fst A A) h.class * bundleH1Map J G (snd A A) h.class ↔
      ∃ m : E ⊗ E ⟶ E, m ≫ π = (π ⊗ₘ π) ≫ law ∧ ∀ ⦃T : C⦄ (g g' : T ⟶ G) (x y : T ⟶ E),
        lift (g • x) (g' • y) ≫ m = (g * g') • (lift x y ≫ m) := by
  rw [eq_comm, h.bundleH1Map_class, h.bundleH1Map_class, h.bundleH1Map_class]
  refine (mul_bundleClass_eq_iff (h.torsor.overMap (fst A A)) (h.torsor.overMap (snd A A))
    (h.torsor.overMap law)).trans ⟨fun ⟨φ⟩ ↦ ?_, fun ⟨m, hm, hsmul⟩ ↦ ?_⟩
  · -- the universal pair of points
    let U : Over (A ⊗ A) := Over.mk (π ⊗ₘ π)
    let p : (Over.map (fst A A)).obj U ⟶ Over.mk π := Over.homMk (fst E E) (by simp [U])
    let q : (Over.map (snd A A)).obj U ⟶ Over.mk π := Over.homMk (snd E E) (by simp [U])
    let φ' (V : Over (A ⊗ A)) (x : (Over.map (fst A A)).obj V ⟶ Over.mk π)
        (y : (Over.map (snd A A)).obj V ⟶ Over.mk π) : (Over.map law).obj V ⟶ Over.mk π := φ.hom.app (op V) (x, y)
    let f : (Over.map law).obj U ⟶ Over.mk π := φ' U p q
    have hφ (V : Over (A ⊗ A)) (x : (Over.map (fst A A)).obj V ⟶ Over.mk π)
        (y : (Over.map (snd A A)).obj V ⟶ Over.mk π) (a : V ⟶ U) (ha : a.left ≫ fst E E = x.left)
        (ha' : a.left ≫ snd E E = y.left) :
        φ' V x y = (Over.map law).map a ≫ f := by
      have hx : x = (Over.map (fst A A)).map a ≫ p := Over.OverMorphism.ext ha.symm
      have hy : y = (Over.map (snd A A)).map a ≫ q := Over.OverMorphism.ext ha'.symm
      rw [hx, hy]
      exact NatTrans.naturality_apply φ.hom a.op
        ((p, q) : ((Over.map (fst A A)).obj U ⟶ Over.mk π) × ((Over.map (snd A A)).obj U ⟶ Over.mk π))
    refine ⟨f.left, Over.w f, fun T g g' x y ↦ ?_⟩
    let V : Over (A ⊗ A) := Over.mk (lift (x ≫ π) (y ≫ π))
    let x' : (Over.map (fst A A)).obj V ⟶ Over.mk π := Over.homMk x (by simp [V])
    let y' : (Over.map (snd A A)).obj V ⟶ Over.mk π := Over.homMk y (by simp [V])
    let gx : (Over.map (fst A A)).obj V ⟶ Over.mk π := Over.homMk (g • x) (by simp [V, h.smul_comp])
    let gy : (Over.map (snd A A)).obj V ⟶ Over.mk π := Over.homMk (g' • y) (by simp [V, h.smul_comp])
    let a : V ⟶ U := Over.homMk (lift x y) (by simp [U, V])
    let b : V ⟶ U := Over.homMk (lift (g • x) (g' • y)) (by simp [U, V, h.smul_comp])
    have key : φ' V gx gy = h.torsor.smul (op ((Over.map law).obj V)) (g * g') (φ' V x' y') :=
      φ.map_smul (op V) (g, g') (x', y')
    rw [hφ V x' y' a (by simp [a, x']) (by simp [a, y']), hφ V gx gy b (by simp [b, gx]) (by simp [b, gy])] at key
    exact congrArg CommaMorphism.left key
  · let φ' (V : Over (A ⊗ A)) (x : (Over.map (fst A A)).obj V ⟶ Over.mk π)
        (y : (Over.map (snd A A)).obj V ⟶ Over.mk π) : (Over.map law).obj V ⟶ Over.mk π :=
      let x₀ : V.left ⟶ E := x.left
      let y₀ : V.left ⟶ E := y.left
      Over.homMk (lift x₀ y₀ ≫ m) (by
        have h₁ : x₀ ≫ π = V.hom ≫ fst A A := Over.w x
        have h₂ : y₀ ≫ π = V.hom ≫ snd A A := Over.w y
        change (lift x₀ y₀ ≫ m) ≫ π = V.hom ≫ law
        rw [Category.assoc, hm, ← Category.assoc, lift_map, h₁, h₂, ← comp_lift, lift_fst_snd, Category.comp_id])
    have hφ' {U V : Over (A ⊗ A)} (a : V ⟶ U) (x : (Over.map (fst A A)).obj U ⟶ Over.mk π)
        (y : (Over.map (snd A A)).obj U ⟶ Over.mk π) :
        φ' V ((Over.map (fst A A)).map a ≫ x) ((Over.map (snd A A)).map a ≫ y) = (Over.map law).map a ≫ φ' U x y := by
      refine Over.OverMorphism.ext ?_
      let x₀ : U.left ⟶ E := x.left
      let y₀ : U.left ⟶ E := y.left
      change lift (a.left ≫ x₀) (a.left ≫ y₀) ≫ m = a.left ≫ lift x₀ y₀ ≫ m
      rw [← Category.assoc, comp_lift]
    refine ⟨?_⟩
    exact
      { hom :=
          { app U := ↾fun x ↦ φ' U.unop x.1 x.2
            naturality U V a := by
              ext x
              exact hφ' a.unop x.1 x.2 }
        map_smul U g x := Over.OverMorphism.ext (hsmul (T := U.unop.left) g.1 g.2
          (overPt (π := π) (U := (Over.map (fst A A)).obj U.unop) x.1)
          (overPt (π := π) (U := (Over.map (snd A A)).obj U.unop) x.2)) }

end Commutative

end SGA.SGA1.ExposeXI
