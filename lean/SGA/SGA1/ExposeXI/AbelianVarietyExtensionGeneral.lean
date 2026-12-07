/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXI.AbelianVarietyRigidity
import SGA.SGA1.ExposeXI.GroupSheaves
import SGA.SGA1.ExposeXI.PrimitiveBundle
import SGA.SGA1.ExposeXI.PrincipalBundle

/-!
# SGA 1, Exposé XI.2: `Ext(A, G)` for a commutative group scheme `G` of finite type

Let `A` be an abelian variety over an algebraically closed field `k`. Let `G` be a commutative group scheme, locally of
finite type over `k`.

* `GroupExtension A G`: the commutative extensions of `A` by `G`.
* `GroupExtension.bundleClass`: the class of an extension in `H¹(A, G)`. Here `H¹(A, G)` is the group of classes of torsors
  for the fpqc topology (`BundleH1`).
* `GroupExtension.bundleClass_eq_iff`: two extensions have the same class if and only if they are isomorphic. So the map
  `Ext(A, G) → H¹(A, G)` is injective.
* `GroupExtension.bundleClass_primitive`: the class of an extension is primitive.
* `GroupExtension.mul_bundleClass_eq_iff`: the map is compatible with sums. This means: `T''` is a Baer sum of `T` and `T'`
  if and only if its class is the sum of the two classes.

The file `AbelianVarietyPrimitive` proves that every primitive class comes from an extension.

SGA writes `π^* ξ = pr₁^* ξ + pr₂^* ξ` for "primitive". Here the law of `H¹(A, G)` is written as a product.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj

namespace SGA.SGA1.ExposeXI

variable {k : Type u} [Field k]

/-- XI.2: a commutative extension of `A` by `G`: a commutative group scheme `E`, a homomorphism `π : E ⟶ A`, faithfully flat
and quasi-compact, and an isomorphism `incl` of `G` with the kernel of `π`. -/
structure GroupExtension (A G : Over (Spec (.of k))) [GrpObj A] [GrpObj G] where
  /-- The middle term. -/
  E : Over (Spec (.of k))
  [grpObj : GrpObj E]
  [isCommMonObj : IsCommMonObj E]
  /-- The projection. -/
  π : E ⟶ A
  [isMonHom : IsMonHom π]
  [flat : Flat π.left]
  [surjective : Surjective π.left]
  [quasiCompact : QuasiCompact π.left]
  /-- The inclusion of `G`. -/
  incl : G ⟶ E
  [isMonHom_incl : IsMonHom incl]
  isPullback : IsPullback incl (toUnit G) π η[A]

attribute [instance] GroupExtension.grpObj GroupExtension.isCommMonObj GroupExtension.isMonHom GroupExtension.flat
  GroupExtension.surjective GroupExtension.quasiCompact GroupExtension.isMonHom_incl

/-- A faithfully flat quasi-compact morphism locally lifts points, for the fpqc topology. -/
lemma locallyLifts_of_flat {S : Scheme.{u}} {E A : Over S} (π : E ⟶ A) [Flat π.left] [Surjective π.left]
    [QuasiCompact π.left] : LocallyLifts (fpqc S) π := by
  intro T a
  refine ⟨(Sieve.overEquiv T).symm (Sieve.generate (Presieve.singleton (pullback.snd π.left a.left))), ?_,
    fun V f hV ↦ ?_⟩
  · exact (Scheme.fpqcTopology).overEquiv_symm_mem_over _ _
      (Precoverage.generate_mem_toGrothendieck (Scheme.Hom.singleton_mem_fpqcPrecoverage _))
  · obtain ⟨Z, b, c, hc, hb⟩ := (Sieve.overEquiv_symm_iff _ _).1 hV
    obtain ⟨⟩ := hc
    refine ⟨Over.homMk (b ≫ pullback.fst π.left a.left) ?_, ?_⟩
    · rw [Category.assoc, ← Over.w π, pullback.condition_assoc, Over.w a, ← Category.assoc, hb, Over.w f]
    · ext1
      change (b ≫ pullback.fst π.left a.left) ≫ π.left = f.left ≫ a.left
      rw [Category.assoc, pullback.condition, ← Category.assoc, hb]

section Iso

variable {C : Type*} [Category.{u} C] [CartesianMonoidalCategory C] {J : GrothendieckTopology C} [J.Subcanonical]
  {G E E' A : C} [GrpObj G] [ModObj G E] [ModObj G E'] {π : E ⟶ A} {π' : E' ⟶ A}

/-- A map of principal bundles is an isomorphism. -/
lemma IsBundleOver.isIso_of_equivariant (h : IsBundleOver J G π) (h' : IsBundleOver J G π') (f : E ⟶ E')
    (hf : f ≫ π' = π) (hsmul : ∀ ⦃T : C⦄ (g : T ⟶ G) (x : T ⟶ E), (g • x) ≫ f = g • (x ≫ f)) : IsIso f := by
  let f' : Over.mk π ⟶ Over.mk π' := Over.homMk f hf
  let ψ : h.torsor ⟶ h'.torsor :=
    { hom := (yoneda.map f' : yoneda.obj (Over.mk π) ⟶ yoneda.obj (Over.mk π'))
      map_smul U g x := Over.OverMorphism.ext (hsmul _ _) }
  have : IsIso (yoneda.map f') := by
    refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ fun U ↦ ?_
    rw [isIso_iff_bijective]
    exact Torsor.hom_app_bijective ψ U
  have : IsIso f' := isIso_of_fully_faithful yoneda f'
  exact inferInstanceAs (IsIso ((Over.forget A).map f'))

end Iso

namespace GroupExtension

variable {A G : Over (Spec (.of k))} [GrpObj A] [GrpObj G] (T T' T'' : GroupExtension A G)

/-- `G` acts on an extension by translations. -/
noncomputable instance modObj : ModObj G T.E :=
  letI : ModObj T.E T.E := .regular T.E
  Mod.scalarRestriction T.incl T.E

lemma smul_def {Z : Over (Spec (.of k))} (g : Z ⟶ G) (x : Z ⟶ T.E) : g • x = (g ≫ T.incl) * x := by
  rw [Hom.smul_def, Hom.mul_def]
  change lift g x ≫ T.incl ▷ T.E ≫ μ[T.E] = _
  rw [lift_whiskerRight_assoc]

lemma smul_eq {Z : Over (Spec (.of k))} (g : Z ⟶ G) (x : Z ⟶ T.E) : g • x = (g • (1 : Z ⟶ T.E)) * x := by
  rw [smul_def, smul_def, _root_.mul_one]

lemma isBundleOver : IsBundleOver (fpqc (Spec (.of k))) G T.π where
  smul_comp {Z} g x := by
    have h : g ≫ T.incl ≫ T.π = 1 := by rw [T.isPullback.w, ← Category.assoc, comp_toUnit]; rfl
    rw [smul_def, MonObj.mul_comp, Category.assoc, h, _root_.one_mul]
  existsUnique_smul {Z} x y h := by
    have hxy : (y * x⁻¹) ≫ T.π = toUnit Z ≫ η[A] := by
      rw [MonObj.mul_comp, GrpObj.inv_comp, h, mul_inv_cancel]; rfl
    refine ⟨T.isPullback.lift (y * x⁻¹) (toUnit Z) hxy, ?_, fun g hg ↦ T.isPullback.hom_ext ?_ (toUnit_unique _ _)⟩
    · change _ • x = y
      rw [smul_def, IsPullback.lift_fst, inv_mul_cancel_right]
    · rw [IsPullback.lift_fst]
      change g • x = y at hg
      rw [← hg, smul_def, mul_inv_cancel_right]
  locallyLifts := locallyLifts_of_flat T.π

/-- XI.2: the class in `H¹(A, G)` of an extension of `A` by `G`. -/
noncomputable def bundleClass : BundleH1 (fpqc (Spec (.of k))) G A := T.isBundleOver.class

/-- Two extensions are isomorphic if there is an isomorphism of group schemes between their middle terms, compatible with
the projections and the inclusions. -/
def IsIso (T T' : GroupExtension A G) : Prop :=
  ∃ φ : T.E ≅ T'.E, IsMonHom φ.hom ∧ φ.hom ≫ T'.π = T.π ∧ T.incl ≫ φ.hom = T'.incl

/-- XI.2: `T''` is a Baer sum of `T` and `T'`: there is a homomorphism `E ×_A E' ⟶ E''` over `A`, which is the
multiplication `G × G ⟶ G` on the kernels. "Homomorphism" is stated on points with values in a `k`-scheme `Z`. -/
def IsBaerSum : Prop :=
  ∃ f : pullback T.π T'.π ⟶ T''.E, f ≫ T''.π = pullback.fst T.π T'.π ≫ T.π ∧
    (∀ (Z : Over (Spec (.of k))) (x x' : Z ⟶ T.E) (y y' : Z ⟶ T'.E) (h : x ≫ T.π = y ≫ T'.π)
      (h' : x' ≫ T.π = y' ≫ T'.π) (h'' : (x * x') ≫ T.π = (y * y') ≫ T'.π),
      pullback.lift (x * x') (y * y') h'' ≫ f = (pullback.lift x y h ≫ f) * (pullback.lift x' y' h' ≫ f)) ∧
    ∀ (Z : Over (Spec (.of k))) (g g' : Z ⟶ G) (h : (g ≫ T.incl) ≫ T.π = (g' ≫ T'.incl) ≫ T'.π),
      pullback.lift (g ≫ T.incl) (g' ≫ T'.incl) h ≫ f = (g * g') ≫ T''.incl

lemma incl_comp_π {Z : Over (Spec (.of k))} (g : Z ⟶ G) : (g ≫ T.incl) ≫ T.π = 1 := by
  rw [Category.assoc, T.isPullback.w, ← Category.assoc, comp_toUnit]
  rfl

end GroupExtension

section AbelianVariety

variable [IsAlgClosed k] {A G : Over (Spec (.of k))} [GrpObj A] [IsProper A.hom] [Smooth A.hom] [ConnectedSpace A.left]
  [GrpObj G] [LocallyOfFiniteType G.hom]

lemma isRigid_abelianVariety : IsRigid A A G η[A] := fun f h₁ h₂ ↦
  have := isIntegral_abelianVariety (A := A)
  eq_one_of_abelianVariety η[A] f h₁ h₂

lemma isRigid_abelianVariety' : IsRigid A (A ⊗ A) G (lift η[A] η[A]) := fun f h₁ h₂ ↦
  have := isIntegral_abelianVariety (A := A)
  have := isIntegral_tensorObj_abelianVariety (A := A) A
  have : LocallyOfFiniteType (A ⊗ A).hom := by dsimp; infer_instance
  eq_one_of_abelianVariety _ f h₁ h₂

namespace GroupExtension

variable [IsCommMonObj G] (T T' T'' : GroupExtension A G)

/-- XI.2: the map `Ext(A, G) → H¹(A, G)` is injective. -/
theorem bundleClass_eq_iff : T.bundleClass = T'.bundleClass ↔ T.IsIso T' := by
  refine (T.isBundleOver.class_eq_class_iff T'.isBundleOver).trans ⟨fun ⟨f, hf, hsmul⟩ ↦ ?_, fun ⟨φ, _, hφ, hφ'⟩ ↦ ?_⟩
  · obtain ⟨g, hg⟩ := T'.isBundleOver.exists_smul (η[T.E] ≫ f) η[T'.E] (by
      rw [Category.assoc, hf, IsMonHom.one_hom, IsMonHom.one_hom])
    obtain ⟨f', hf'⟩ : ∃ f' : T.E ⟶ T'.E, ∀ ⦃Z : Over (Spec (.of k))⦄ (x : Z ⟶ T.E),
        x ≫ f' = (toUnit Z ≫ g) • (x ≫ f) :=
      ⟨(toUnit _ ≫ g) • f, fun Z x ↦ by rw [ModObj.comp_smul, ← Category.assoc, comp_toUnit]⟩
    have hπ : f' ≫ T'.π = T.π := by
      have := hf' (𝟙 _)
      rw [Category.id_comp, Category.id_comp] at this
      rw [this, T'.isBundleOver.smul_comp, hf]
    have hs ⦃Z : Over (Spec (.of k))⦄ (a : Z ⟶ G) (x : Z ⟶ T.E) : (a • x) ≫ f' = a • (x ≫ f') := by
      rw [hf', hf', hsmul, smul_smul, smul_smul, hom_mul_comm]
    have hη : η[T.E] ≫ f' = η[T'.E] := by
      rw [hf', toUnit_unique (toUnit (𝟙_ (Over (Spec (.of k))))) (𝟙 _), Category.id_comp, hg]
    have hm : IsMonHom f' := T.isBundleOver.isMonHom_of_equivariant (fun _ ↦ T.smul_eq) T'.isBundleOver
      (fun _ ↦ T'.smul_eq) isRigid_abelianVariety f' hπ hs hη
    have : CategoryTheory.IsIso f' := T.isBundleOver.isIso_of_equivariant T'.isBundleOver f' hπ hs
    refine ⟨asIso f', hm, hπ, ?_⟩
    have h₁ : T.incl = (𝟙 G) • (1 : G ⟶ T.E) := by rw [smul_def, Category.id_comp, _root_.mul_one]
    have h₂ : T'.incl = (𝟙 G) • (1 : G ⟶ T'.E) := by rw [smul_def, Category.id_comp, _root_.mul_one]
    rw [asIso_hom, h₁, hs, h₂, Hom.one_def, Category.assoc, hη, Hom.one_def]
  · refine ⟨φ.hom, hφ, fun Z g x ↦ ?_⟩
    rw [smul_def, smul_def, MonObj.mul_comp, Category.assoc, hφ']

omit [IsAlgClosed k] [IsProper A.hom] [Smooth A.hom] [ConnectedSpace A.left] [LocallyOfFiniteType G.hom] in
/-- XI.2: the class of an extension is primitive. -/
theorem bundleClass_primitive : bundleH1Map (fpqc (Spec (.of k))) G μ[A] T.bundleClass =
    bundleH1Map _ G (fst A A) T.bundleClass * bundleH1Map _ G (snd A A) T.bundleClass :=
  (T.isBundleOver.map_class_eq_mul_iff μ[A]).2 ⟨μ[T.E], IsMonHom.mul_hom T.π, fun Z g g' x y ↦ by
    rw [← Hom.mul_def, ← Hom.mul_def, smul_mul_smul_of_translation (fun _ ↦ T.smul_eq)]⟩

/-- XI.2: the map `Ext(A, G) → H¹(A, G)` is compatible with sums: `T''` is a Baer sum of `T` and `T'` if and only if its
class is the sum of the classes. (The law of `H¹(A, G)` is written as a product.) -/
theorem mul_bundleClass_eq_iff : T.bundleClass * T'.bundleClass = T''.bundleClass ↔ T.IsBaerSum T' T'' := by
  refine (T.isBundleOver.mul_class_eq_class_iff T'.isBundleOver T''.isBundleOver).trans
    ⟨fun ⟨f, hf, hsmul⟩ ↦ ?_, fun ⟨f, hf, hmul, hker⟩ ↦ ⟨f, hf, fun Z g g' x x' hx ↦ ?_⟩⟩
  · -- normalize `f`
    have hone : (η[T.E] : 𝟙_ (Over (Spec (.of k))) ⟶ T.E) ≫ T.π = η[T'.E] ≫ T'.π := by
      rw [IsMonHom.one_hom, IsMonHom.one_hom]
    obtain ⟨g₀, hg₀⟩ := T''.isBundleOver.exists_smul (pullback.lift η[T.E] η[T'.E] hone ≫ f) η[T''.E] (by
      rw [Category.assoc, hf, pullback.lift_fst_assoc, IsMonHom.one_hom, IsMonHom.one_hom])
    obtain ⟨f', hf'⟩ : ∃ f' : pullback T.π T'.π ⟶ T''.E, ∀ ⦃Z : Over (Spec (.of k))⦄ (x : Z ⟶ pullback T.π T'.π),
        x ≫ f' = (toUnit Z ≫ g₀) • (x ≫ f) :=
      ⟨(toUnit _ ≫ g₀) • f, fun Z x ↦ by rw [ModObj.comp_smul, ← Category.assoc, comp_toUnit]⟩
    have hπ : f' ≫ T''.π = pullback.fst T.π T'.π ≫ T.π := by
      have := hf' (𝟙 _)
      rw [Category.id_comp, Category.id_comp] at this
      rw [this, T''.isBundleOver.smul_comp, hf]
    have hs ⦃Z : Over (Spec (.of k))⦄ (g g' : Z ⟶ G) (x : Z ⟶ T.E) (x' : Z ⟶ T'.E) (hx : x ≫ T.π = x' ≫ T'.π)
        (hx' : (g • x) ≫ T.π = (g' • x') ≫ T'.π) :
        pullback.lift (g • x) (g' • x') hx' ≫ f' = (g * g') • (pullback.lift x x' hx ≫ f') := by
      rw [hf', hf', hsmul g g' x x' hx, smul_smul, smul_smul, hom_mul_comm]
    have h1 {Z : Over (Spec (.of k))} (h : (1 : Z ⟶ T.E) ≫ T.π = (1 : Z ⟶ T'.E) ≫ T'.π) :
        pullback.lift 1 1 h ≫ f' = 1 := by
      have e : pullback.lift 1 1 h = toUnit Z ≫ pullback.lift η[T.E] η[T'.E] hone := by
        apply pullback.hom_ext
        · rw [pullback.lift_fst, Category.assoc, pullback.lift_fst]; rfl
        · rw [pullback.lift_snd, Category.assoc, pullback.lift_snd]; rfl
      rw [hf', e, Category.assoc, ← ModObj.comp_smul, hg₀]
      rfl
    -- the points of the fibre product
    let P : Over (Spec (.of k)) := pullback T.π T'.π
    let ρ : P ⟶ A := pullback.fst T.π T'.π ≫ T.π
    have hpt {Z : Over (Spec (.of k))} (p : Z ⟶ P) :
        (p ≫ pullback.fst T.π T'.π) ≫ T.π = (p ≫ pullback.snd T.π T'.π) ≫ T'.π := by
      rw [Category.assoc, Category.assoc, pullback.condition]
    have hmulpt {Z : Over (Spec (.of k))} (p q : Z ⟶ P) :
        ((p ≫ pullback.fst T.π T'.π) * (q ≫ pullback.fst T.π T'.π)) ≫ T.π =
          ((p ≫ pullback.snd T.π T'.π) * (q ≫ pullback.snd T.π T'.π)) ≫ T'.π := by
      rw [MonObj.mul_comp, MonObj.mul_comp, hpt, hpt]
    let mulP {Z : Over (Spec (.of k))} (p q : Z ⟶ P) : Z ⟶ P := pullback.lift _ _ (hmulpt p q)
    have hcomp {Z W : Over (Spec (.of k))} (a : W ⟶ Z) (p q : Z ⟶ P) : a ≫ mulP p q = mulP (a ≫ p) (a ≫ q) := by
      apply pullback.hom_ext
      · simp only [mulP, Category.assoc, pullback.lift_fst, MonObj.comp_mul]
      · simp only [mulP, Category.assoc, pullback.lift_snd, MonObj.comp_mul]
    have hmulP {Z : Over (Spec (.of k))} (p q : Z ⟶ P) : mulP p q ≫ ρ = (p ≫ ρ) * (q ≫ ρ) := by
      simp only [mulP, ρ, pullback.lift_fst_assoc, MonObj.mul_comp, Category.assoc]
    -- two points with the same image differ by a pair of points of `G`
    have hdiff {Z : Over (Spec (.of k))} (p p' : Z ⟶ P) (h : p ≫ ρ = p' ≫ ρ) : ∃ g g' : Z ⟶ G,
        g • (p ≫ pullback.fst T.π T'.π) = p' ≫ pullback.fst T.π T'.π ∧
          g' • (p ≫ pullback.snd T.π T'.π) = p' ≫ pullback.snd T.π T'.π := by
      obtain ⟨g, hg⟩ := T.isBundleOver.exists_smul (p ≫ pullback.fst T.π T'.π) (p' ≫ pullback.fst T.π T'.π) (by
        simpa [ρ] using h)
      obtain ⟨g', hg'⟩ := T'.isBundleOver.exists_smul (p ≫ pullback.snd T.π T'.π) (p' ≫ pullback.snd T.π T'.π) (by
        rw [← hpt, ← hpt]; simpa [ρ] using h)
      exact ⟨g, g', hg, hg'⟩
    have hact {Z : Over (Spec (.of k))} (p p' : Z ⟶ P) (g g' : Z ⟶ G)
        (hg : g • (p ≫ pullback.fst T.π T'.π) = p' ≫ pullback.fst T.π T'.π)
        (hg' : g' • (p ≫ pullback.snd T.π T'.π) = p' ≫ pullback.snd T.π T'.π) : p' ≫ f' = (g * g') • (p ≫ f') := by
      have e₁ : p' = pullback.lift (g • (p ≫ pullback.fst T.π T'.π)) (g' • (p ≫ pullback.snd T.π T'.π))
          (by rw [hg, hg', hpt]) := by
        apply pullback.hom_ext
        · rw [pullback.lift_fst, hg]
        · rw [pullback.lift_snd, hg']
      have e₂ : p = pullback.lift (p ≫ pullback.fst T.π T'.π) (p ≫ pullback.snd T.π T'.π) (hpt p) := by
        apply pullback.hom_ext
        · rw [pullback.lift_fst]
        · rw [pullback.lift_snd]
      have := hs g g' (p ≫ pullback.fst T.π T'.π) (p ≫ pullback.snd T.π T'.π) (hpt p) (by rw [hg, hg', hpt])
      rwa [← e₁, ← e₂] at this
    have hlift : LocallyLifts (fpqc (Spec (.of k))) ρ := by
      intro Z a
      obtain ⟨R, hR, hz⟩ := T.isBundleOver.locallyLifts a
      obtain ⟨R', hR', hz'⟩ := T'.isBundleOver.locallyLifts a
      refine ⟨R ⊓ R', GrothendieckTopology.intersection_covering _ hR hR', fun V b hb ↦ ?_⟩
      obtain ⟨z, hz⟩ := hz b hb.1
      obtain ⟨z', hz'⟩ := hz' b hb.2
      exact ⟨pullback.lift z z' (hz.trans hz'.symm), by rw [pullback.lift_fst_assoc, hz]⟩
    let p₀ : 𝟙_ (Over (Spec (.of k))) ⟶ P := pullback.lift η[T.E] η[T'.E] hone
    have hp₀ : p₀ ≫ ρ = η[A] := by
      simp only [p₀, ρ, pullback.lift_fst_assoc]
      exact IsMonHom.one_hom T.π
    have hp₀f {Z : Over (Spec (.of k))} : (toUnit Z ≫ p₀) ≫ f' = 1 := by
      have e : toUnit Z ≫ p₀ = pullback.lift (1 : Z ⟶ T.E) (1 : Z ⟶ T'.E) (by
          rw [MonObj.one_comp, MonObj.one_comp]) := by
        apply pullback.hom_ext
        · rw [pullback.lift_fst, Category.assoc, pullback.lift_fst]; rfl
        · rw [pullback.lift_snd, Category.assoc, pullback.lift_snd]; rfl
      rw [e, h1]
    have hmul₁ {Z : Over (Spec (.of k))} (p : Z ⟶ P) : mulP p (toUnit Z ≫ p₀) = p := by
      apply pullback.hom_ext
      · simp only [mulP, p₀, pullback.lift_fst, Category.assoc]
        rw [← Hom.one_def, _root_.mul_one]
      · simp only [mulP, p₀, pullback.lift_snd, Category.assoc]
        rw [← Hom.one_def, _root_.mul_one]
    have hmul₂ {Z : Over (Spec (.of k))} (p : Z ⟶ P) : mulP (toUnit Z ≫ p₀) p = p := by
      apply pullback.hom_ext
      · simp only [mulP, p₀, pullback.lift_fst, Category.assoc]
        rw [← Hom.one_def, _root_.one_mul]
      · simp only [mulP, p₀, pullback.lift_snd, Category.assoc]
        rw [← Hom.one_def, _root_.one_mul]
    obtain ⟨d, hd⟩ := T''.isBundleOver.exists_smul ((fst P P ≫ f') * (snd P P ≫ f'))
      (mulP (fst P P) (snd P P) ≫ f') (by
        rw [MonObj.mul_comp, Category.assoc, Category.assoc, Category.assoc, hπ, hmulP])
    have hd' {Z : Over (Spec (.of k))} (p q : Z ⟶ P) : (lift p q ≫ d) • ((p ≫ f') * (q ≫ f')) = mulP p q ≫ f' := by
      have := congrArg (lift p q ≫ ·) hd
      simp only [ModObj.comp_smul, MonObj.comp_mul, lift_fst_assoc, lift_snd_assoc] at this
      rw [this, ← Category.assoc, hcomp, lift_fst, lift_snd]
    have hd1 : d = 1 := by
      refine eq_one_of_isRigid hlift hlift (f₀ := p₀) (by rw [hp₀]; exact isRigid_abelianVariety) hp₀ d
        (fun Z p p' q q' hp hq ↦ ?_) ?_ ?_
      · obtain ⟨g, g', hg, hg'⟩ := hdiff p p' hp
        obtain ⟨a, a', ha, ha'⟩ := hdiff q q' hq
        have e₁ := hact p p' g g' hg hg'
        have e₂ := hact q q' a a' ha ha'
        have e₃ : mulP p' q' ≫ f' = ((g * a) * (g' * a')) • (mulP p q ≫ f') := by
          refine hact _ _ _ _ ?_ ?_
          · simp only [mulP, pullback.lift_fst]
            rw [← hg, ← ha, smul_mul_smul_of_translation (fun _ ↦ T.smul_eq)]
          · simp only [mulP, pullback.lift_snd]
            rw [← hg', ← ha', smul_mul_smul_of_translation (fun _ ↦ T'.smul_eq)]
        refine T''.isBundleOver.smul_injective (x := (p' ≫ f') * (q' ≫ f')) ?_
        rw [hd' p' q', e₁, e₂, e₃, smul_mul_smul_of_translation (fun _ ↦ T''.smul_eq), smul_smul,
          hom_mul_comm (lift p q ≫ d), ← smul_smul, hd']
        congr 1
        let _ := Hom.commGroup (X := Z) (G := G)
        exact mul_mul_mul_comm (G := Z ⟶ G) _ _ _ _
      · refine T''.isBundleOver.smul_injective (x := (𝟙 P ≫ f') * ((toUnit P ≫ p₀) ≫ f')) ?_
        rw [hd', hmul₁, one_smul, hp₀f, _root_.mul_one]
      · refine T''.isBundleOver.smul_injective (x := ((toUnit P ≫ p₀) ≫ f') * (𝟙 P ≫ f')) ?_
        rw [hd', hmul₂, one_smul, hp₀f, _root_.one_mul]
    refine ⟨f', hπ, fun Z x x' y y' h h' h'' ↦ ?_, fun Z g g' h ↦ ?_⟩
    · have := hd' (Z := Z) (pullback.lift x y h) (pullback.lift x' y' h')
      rw [hd1, MonObj.comp_one, one_smul] at this
      rw [this]
      refine congrArg (· ≫ f') ?_
      apply pullback.hom_ext
      · simp only [mulP, pullback.lift_fst]
      · simp only [mulP, pullback.lift_snd]
    · have hg : g ≫ T.incl = g • (1 : Z ⟶ T.E) := by rw [smul_def, _root_.mul_one]
      have hg' : g' ≫ T'.incl = g' • (1 : Z ⟶ T'.E) := by rw [smul_def, _root_.mul_one]
      have e := hs g g' (1 : Z ⟶ T.E) (1 : Z ⟶ T'.E) (by rw [MonObj.one_comp, MonObj.one_comp])
        (by rw [← hg, ← hg', h])
      rw [h1, T''.smul_def (g * g') 1, _root_.mul_one] at e
      refine Eq.trans ?_ e
      refine congrArg (· ≫ f') ?_
      apply pullback.hom_ext
      · rw [pullback.lift_fst, pullback.lift_fst, hg]
      · rw [pullback.lift_snd, pullback.lift_snd, hg']
  · have hgg : (g ≫ T.incl) ≫ T.π = (g' ≫ T'.incl) ≫ T'.π := by rw [incl_comp_π, incl_comp_π]
    have hm := hmul Z (g ≫ T.incl) x (g' ≫ T'.incl) x' hgg hx (by
      rw [MonObj.mul_comp, MonObj.mul_comp, hgg, hx])
    rw [hker, ← T''.smul_def] at hm
    refine Eq.trans ?_ hm
    refine congrArg (· ≫ f) ?_
    apply pullback.hom_ext
    · rw [pullback.lift_fst, pullback.lift_fst, smul_def]
    · rw [pullback.lift_snd, pullback.lift_snd, smul_def]

end GroupExtension

end AbelianVariety

end SGA.SGA1.ExposeXI
