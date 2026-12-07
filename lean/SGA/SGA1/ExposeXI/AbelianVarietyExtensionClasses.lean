/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXI.AbelianVarietyExtension

/-!
# SGA 1, Exposé XI.2: `Ext(A, G) ≅ H¹(A, G)`

XI.2: for an abelian variety `A` over an algebraically closed field `k` and an ordinary finite
commutative group `G`, the canonical map from the set `Ext(A, G)` of classes of commutative
extensions of `A` by `G` to the set `H¹(A, G)` of classes of principal bundles on `A` with group
`G` is bijective.

* `CommExtension A G`: a commutative extension of `A` by the constant group `G`, i.e. a
  commutative `k`-group scheme `E` with a finite étale homomorphism `π : E ⟶ A` and an
  isomorphism `incl` of `G` onto the group of rational points of the kernel of `π`;
  `CommExt A G` is the set of their isomorphism classes;
* `CommExtension.toPrincipalObject`: the underlying principal covering of `A` with group `G`
  (`G` acts by translations), in the sense of XI.5 (`PrincipalObject`, V.2.7);
* `extToPrincipalH1`, `bijective_extToPrincipalH1`, `extEquivPrincipalH1`: the map
  `Ext(A, G) → H¹(A, G)` and its bijectivity. `H¹(A, G)` is `PrincipalH1`, the set of classes of
  principal coverings with group `G`, which is `H¹(π₁(A), G) = Hom(π₁(A), G)` by
  `principalCoveringH1Equiv`.

SGA states that the map is an isomorphism of groups; the group structures (Baer sum on
`Ext(A, G)`, contracted product on `H¹(A, G)`) are not defined here, only the bijection of sets
is proved. SGA's `G` is a commutative group scheme of finite type and the statement there is the
injectivity with image the primitive classes (Serre); only the case SGA applies it to, an
ordinary finite group, is treated.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry PreGaloisCategory MonoidalCategory
  CartesianMonoidalCategory MonObj

namespace SGA.SGA1.ExposeXI

section Extension

variable {k : Type u} [Field k]

/-- XI.2: a commutative extension of the `k`-group scheme `A` by the ordinary commutative group
`G` (the constant group scheme `G_k`): a commutative `k`-group scheme `E`, a finite étale
homomorphism `π : E ⟶ A` and an isomorphism `incl` of `G` onto the group of rational points of the
kernel of `π`.

Over an algebraically closed field `k`, for `A` connected and `G` finite, this is an exact
sequence `0 → G_k → E → A → 0` of commutative group schemes: `π` is surjective since its image is
open, closed and not empty, and its kernel, finite étale over `k`, is the constant group on its
rational points; conversely an epimorphism `E ⟶ A` with kernel `G_k` is a torsor under `G_k`,
hence finite étale. -/
structure CommExtension (A : Over (Spec (.of k))) [GrpObj A] (G : Type u) [CommGroup G] where
  /-- The middle term. -/
  E : Over (Spec (.of k))
  [grpObj : GrpObj E]
  [isCommMonObj : IsCommMonObj E]
  /-- The projection. -/
  π : E ⟶ A
  [isMonHom : IsMonHom π]
  [isFinite : IsFinite π.left]
  [etale : Etale π.left]
  /-- The inclusion of `G`, on rational points. -/
  incl : G →* (𝟙_ (Over (Spec (.of k))) ⟶ E)
  incl_comp (g : G) : incl g ≫ π = η[A]
  existsUnique_incl (x : 𝟙_ (Over (Spec (.of k))) ⟶ E) (hx : x ≫ π = η[A]) :
    ∃! g : G, incl g = x

attribute [instance] CommExtension.grpObj CommExtension.isCommMonObj CommExtension.isMonHom
  CommExtension.isFinite CommExtension.etale

namespace CommExtension

variable {A : Over (Spec (.of k))} [GrpObj A] {G : Type u} [CommGroup G]

/-- Two extensions are isomorphic if there is an isomorphism of group schemes between their
middle terms compatible with the projections to `A` and the inclusions of `G`. -/
def IsIso (T T' : CommExtension A G) : Prop :=
  ∃ φ : T.E ≅ T'.E, IsMonHom φ.hom ∧ φ.hom ≫ T'.π = T.π ∧ ∀ g, T.incl g ≫ φ.hom = T'.incl g

lemma isIso_equivalence : Equivalence (IsIso (A := A) (G := G)) where
  refl T := ⟨Iso.refl _, inferInstanceAs (IsMonHom (𝟙 T.E)), Category.id_comp _,
    fun g ↦ Category.comp_id _⟩
  symm := by
    rintro T T' ⟨φ, hφ, hπ, hι⟩
    have : IsMonHom φ.hom := hφ
    refine ⟨φ.symm, inferInstanceAs (IsMonHom φ.inv), ?_, fun g ↦ ?_⟩
    · rw [Iso.symm_hom, Iso.inv_comp_eq, hπ]
    · rw [Iso.symm_hom, ← hι, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  trans := by
    rintro T T' T'' ⟨φ, hφ, hπ, hι⟩ ⟨ψ, hψ, hπ', hι'⟩
    have : IsMonHom φ.hom := hφ
    have : IsMonHom ψ.hom := hψ
    refine ⟨φ ≪≫ ψ, inferInstanceAs (IsMonHom (φ.hom ≫ ψ.hom)), ?_, fun g ↦ ?_⟩
    · rw [Iso.trans_hom, Category.assoc, hπ', hπ]
    · rw [Iso.trans_hom, ← Category.assoc, hι, hι']

variable (T : CommExtension A G)

/-- The translation by the point `incl g`. -/
noncomputable def translation (g : G) : T.E ⟶ T.E := (toUnit T.E ≫ T.incl g) * 𝟙 T.E

lemma translation_comp_π (g : G) : T.translation g ≫ T.π = T.π := by
  rw [translation, MonObj.mul_comp, Category.assoc, T.incl_comp, ← Hom.one_def, _root_.one_mul,
    Category.id_comp]

lemma translation_mul (g h : G) :
    T.translation (g * h) = T.translation g ≫ T.translation h := by
  have h1 : T.translation g ≫ ((toUnit T.E ≫ T.incl h) * 𝟙 T.E) =
      (toUnit T.E ≫ T.incl h) * T.translation g := by
    rw [MonObj.comp_mul, Category.comp_id, ← Category.assoc,
      toUnit_unique (T.translation g ≫ toUnit T.E) (toUnit T.E)]
  have h2 : (toUnit T.E ≫ T.incl h) * ((toUnit T.E ≫ T.incl g) * 𝟙 T.E) =
      (toUnit T.E ≫ T.incl (g * h)) * 𝟙 T.E := by
    rw [← _root_.mul_assoc, ← MonObj.comp_mul, ← map_mul, mul_comm h g]
  exact h2.symm.trans h1.symm

lemma η_comp_translation (g : G) : η[T.E] ≫ T.translation g = T.incl g := by
  rw [translation, MonObj.comp_mul, Category.comp_id, ← Category.assoc,
    toUnit_unique (η[T.E] ≫ toUnit T.E) (𝟙 _), Category.id_comp, MonObj.one_eq_one,
    _root_.mul_one]

/-- XI.2: the principal covering of `A` with group `G`, pointed at the origin, underlying an
extension of `A` by `G`: `G` acts by translations. -/
noncomputable def toPointedPrincipalCovering : PointedPrincipalCovering A G where
  X := T.E
  p := T.π
  act := T.translation
  act_comp := T.translation_comp_π
  act_mul := T.translation_mul
  pt := η[T.E]
  pt_comp := IsMonHom.one_hom T.π
  existsUnique_pt_act x hx := by
    obtain ⟨g, hg, huniq⟩ := T.existsUnique_incl x hx
    exact ⟨g, (T.η_comp_translation g).trans hg,
      fun g' hg' ↦ huniq g' ((T.η_comp_translation g').symm.trans hg')⟩

@[simp]
lemma toPointedPrincipalCovering_point (g : G) : T.toPointedPrincipalCovering.point g = T.incl g :=
  T.η_comp_translation g

end CommExtension

end Extension

section PrincipalObject

variable {k : Type u} [Field k] [IsAlgClosed k] {A : Over (Spec (.of k))} [GrpObj A]
  [ConnectedSpace A.left] {G : Type u} [CommGroup G]

namespace PointedPrincipalCovering

variable (Q : PointedPrincipalCovering A G)

lemma act_one : Q.act 1 = 𝟙 Q.X := by
  refine hom_ext_of_points Q.p η[A] Q.p (𝟙 A) ?_ ?_ fun z hz ↦ ?_
  · rw [Q.act_comp, Category.comp_id]
  · rw [Category.id_comp, Category.comp_id]
  · obtain ⟨g, rfl⟩ := Q.exists_point_eq z hz
    rw [Q.point_act, _root_.mul_one, Category.comp_id]

lemma act_comp_act_inv (g : G) : Q.act g ≫ Q.act g⁻¹ = 𝟙 Q.X := by
  rw [← Q.act_mul, mul_inv_cancel, Q.act_one]

lemma act_inv_comp_act (g : G) : Q.act g⁻¹ ≫ Q.act g = 𝟙 Q.X := by
  rw [← Q.act_mul, inv_mul_cancel, Q.act_one]

/-- The action of `g`, as an automorphism of the covering. -/
noncomputable def autCov (g : G) : Aut Q.cov where
  hom := Q.actCov g
  inv := Q.actCov g⁻¹
  hom_inv_id := by
    apply MorphismProperty.Over.Hom.ext
    exact (congrArg CommaMorphism.left (Q.act_comp_act_inv g) :)
  inv_hom_id := by
    apply MorphismProperty.Over.Hom.ext
    exact (congrArg CommaMorphism.left (Q.act_inv_comp_act g) :)

/-- XI.2, XI.5: a pointed principal covering of `A` with group `G` in the language of
`k`-schemes is a principal covering in the sense of XI.5 (V.2.7). -/
noncomputable def toPrincipalObject :
    PrincipalObject (ExposeV.FEt.fiber k (unitSection A)) G where
  X := Q.cov
  α :=
    { toFun := fun g ↦ MulOpposite.op (Q.autCov g)
      map_one' := by
        refine congrArg MulOpposite.op (Iso.ext ?_)
        apply MorphismProperty.Over.Hom.ext
        exact (congrArg CommaMorphism.left Q.act_one :)
      map_mul' := fun g h ↦ by
        refine congrArg MulOpposite.op (Iso.ext ?_)
        apply MorphismProperty.Over.Hom.ext
        exact (congrArg CommaMorphism.left (Q.act_mul g h) :) }
  isPrincipalHomogeneous := fun x y ↦ by
    obtain ⟨a, rfl⟩ := Q.fibEquiv.surjective x
    obtain ⟨b, rfl⟩ := Q.fibEquiv.surjective y
    refine ⟨a⁻¹ * b, ?_, fun g hg ↦ ?_⟩
    · change (ExposeV.FEt.fiber k (η[A].left)).map (Q.actCov (a⁻¹ * b)) (Q.fibEquiv a) = _
      rw [Q.map_actCov_fibEquiv, mul_inv_cancel_left]
    · have h : (ExposeV.FEt.fiber k (η[A].left)).map (Q.actCov g) (Q.fibEquiv a) =
          Q.fibEquiv b := hg
      rw [Q.map_actCov_fibEquiv] at h
      rw [← Q.fibEquiv.injective h, inv_mul_cancel_left]
  nonempty := ⟨Q.fibEquiv 1⟩

variable {Q} in
/-- An isomorphism of principal coverings in the language of `k`-schemes gives an isomorphism of
principal coverings in the sense of XI.5. -/
lemma isIso_toPrincipalObject {Q' : PointedPrincipalCovering A G} (φ : Q.X ≅ Q'.X)
    (hp : φ.hom ≫ Q'.p = Q.p) (hact : ∀ g, Q.act g ≫ φ.hom = φ.hom ≫ Q'.act g) :
    PrincipalObject.IsIso Q.toPrincipalObject Q'.toPrincipalObject := by
  have hp' : φ.inv ≫ Q.p = Q'.p := by rw [← hp, Iso.inv_hom_id_assoc]
  refine ⟨⟨MorphismProperty.Over.homMk φ.hom.left (congrArg CommaMorphism.left hp),
    MorphismProperty.Over.homMk φ.inv.left (congrArg CommaMorphism.left hp'), ?_, ?_⟩,
    fun g ↦ ?_⟩
  · apply MorphismProperty.Over.Hom.ext
    exact (congrArg CommaMorphism.left φ.hom_inv_id :)
  · apply MorphismProperty.Over.Hom.ext
    exact (congrArg CommaMorphism.left φ.inv_hom_id :)
  · apply MorphismProperty.Over.Hom.ext
    exact (congrArg CommaMorphism.left (hact g) :)

end PointedPrincipalCovering

namespace CommExtension

variable (T : CommExtension A G)

/-- XI.2: the principal covering of `A` with group `G` underlying an extension of `A` by `G`. -/
noncomputable def toPrincipalObject : PrincipalObject (ExposeV.FEt.fiber k (unitSection A)) G :=
  T.toPointedPrincipalCovering.toPrincipalObject

omit [IsAlgClosed k] [ConnectedSpace A.left] in
lemma incl_comp_translation (g h : G) : T.incl g ≫ T.translation h = T.incl (g * h) := by
  have key := T.toPointedPrincipalCovering.point_act g h
  rw [toPointedPrincipalCovering_point, toPointedPrincipalCovering_point] at key
  exact key

omit [IsAlgClosed k] [ConnectedSpace A.left] in
lemma translation_comp_of_isMonHom {T' : CommExtension A G} (f : T.E ⟶ T'.E) [IsMonHom f]
    (hf : ∀ g, T.incl g ≫ f = T'.incl g) (g : G) :
    T.translation g ≫ f = f ≫ T'.translation g := by
  rw [translation, translation, MonObj.mul_comp, MonObj.comp_mul, Category.assoc, hf,
    Category.id_comp, Category.comp_id, ← Category.assoc, toUnit_unique (f ≫ toUnit T'.E)]

lemma isIso_toPrincipalObject {T T' : CommExtension A G} (h : T.IsIso T') :
    PrincipalObject.IsIso T.toPrincipalObject T'.toPrincipalObject := by
  obtain ⟨φ, hφ, hπ, hincl⟩ := h
  have : IsMonHom φ.hom := hφ
  exact PointedPrincipalCovering.isIso_toPrincipalObject φ hπ
    (T.translation_comp_of_isMonHom φ.hom hincl)

end CommExtension

variable (A G) in
/-- XI.2: the set `Ext(A, G)` of classes of commutative extensions of `A` by the ordinary
commutative group `G`. (SGA considers it as a group, for the Baer sum, which is not defined
here.) -/
def CommExt : Type _ :=
  Quotient (⟨CommExtension.IsIso, CommExtension.isIso_equivalence⟩ :
    Setoid (CommExtension A G))

/-- XI.2: the canonical map `Ext(A, G) → H¹(A, G)`, sending an extension `G → E → A` to the
class of the principal covering `E` of `A` with group `G`. -/
noncomputable def extToPrincipalH1 :
    CommExt A G → PrincipalH1 (ExposeV.FEt.fiber k (unitSection A)) G :=
  Quotient.lift (fun T : CommExtension A G ↦ Quotient.mk _ T.toPrincipalObject)
    fun _ _ h ↦ Quotient.sound (CommExtension.isIso_toPrincipalObject h)

end PrincipalObject

section Bijective

variable {k : Type u} [Field k] [IsAlgClosed k] {A : Over (Spec (.of k))} [GrpObj A]
  [IsProper A.hom] [Smooth A.hom] [ConnectedSpace A.left] {G : Type u} [CommGroup G]

/-- XI.2, surjectivity of `Ext(A, G) → H¹(A, G)`: every principal covering of an abelian variety
`A` with commutative group `G` underlies an extension of `A` by `G`
(`existsUnique_grpObj_principalCovering`). -/
theorem surjective_extToPrincipalH1 :
    Function.Surjective (extToPrincipalH1 (A := A) (G := G)) := by
  intro c
  induction c using Quotient.inductionOn with | h P => ?_
  obtain ⟨o, ho⟩ := P.exists_point
  let Q := PointedPrincipalCovering.ofPrincipalObject P o ho
  obtain ⟨H, ⟨hH1, hHp, hH⟩, -⟩ := Q.existsUnique_grpObj
  have hcomm := Q.isCommMonObj H hHp hH
  let T : CommExtension A G :=
    { E := Q.X
      grpObj := H
      isCommMonObj := hcomm
      π := Q.p
      isMonHom := hHp
      incl :=
        { toFun := Q.point
          map_one' := Q.point_one.trans (hH1.symm.trans (MonObj.one_eq_one _))
          map_mul' := fun g h ↦
            (PointedPrincipalCovering.lift_point_point_mul H hH g h).symm }
      incl_comp := Q.point_comp
      existsUnique_incl := fun x hx ↦ Q.existsUnique_pt_act x hx }
  have h1 : PrincipalObject.IsIso T.toPrincipalObject Q.toPrincipalObject :=
    PointedPrincipalCovering.isIso_toPrincipalObject (Q := T.toPointedPrincipalCovering) (Q' := Q)
      (Iso.refl _) (Category.id_comp _) fun g ↦ by
        rw [Iso.refl_hom]
        exact (Category.comp_id _).trans ((hH g).trans (Category.id_comp _).symm)
  have h2 : PrincipalObject.IsIso Q.toPrincipalObject P := by
    refine ⟨MorphismProperty.Over.isoMk (Iso.refl _) (Category.id_comp _), fun g ↦ ?_⟩
    apply MorphismProperty.Over.Hom.ext
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  exact ⟨Quotient.mk _ T, Quotient.sound (PrincipalObject.isIso_equivalence.trans h1 h2)⟩

omit [IsProper A.hom] [Smooth A.hom] in
/-- XI.2, injectivity of `Ext(A, G) → H¹(A, G)` (for any connected `k`-group scheme `A`): two
extensions of `A` by `G` whose underlying principal coverings are isomorphic are isomorphic. An
isomorphism of principal coverings becomes, after a translation by an element of `G`, an
isomorphism of pointed principal coverings, which is a homomorphism because it is determined by
its values on the fibre at the origin. -/
theorem injective_extToPrincipalH1 :
    Function.Injective (extToPrincipalH1 (A := A) (G := G)) := by
  intro c c' h
  induction c using Quotient.inductionOn with | h T => ?_
  induction c' using Quotient.inductionOn with | h T' => ?_
  obtain ⟨φ, hφ⟩ := Quotient.exact h
  refine Quotient.sound ?_
  have : ConnectedSpace (A ⊗ A).left := connectedSpace_tensor A A
  let fl : T.E.left ⟶ T'.E.left := φ.hom.left
  let fl' : T'.E.left ⟶ T.E.left := φ.inv.left
  have hfl : fl ≫ T'.π.left = T.π.left := MorphismProperty.Over.w φ.hom
  have hfl' : fl' ≫ T.π.left = T'.π.left := MorphismProperty.Over.w φ.inv
  have hfE : fl ≫ T'.E.hom = T.E.hom := by
    rw [← Over.w T'.π, ← Category.assoc, hfl, Over.w T.π]
  have hfE' : fl' ≫ T.E.hom = T'.E.hom := by
    rw [← Over.w T.π, ← Category.assoc, hfl', Over.w T'.π]
  let f : T.E ⟶ T'.E := Over.homMk fl hfE
  let f' : T'.E ⟶ T.E := Over.homMk fl' hfE'
  have hf : f ≫ T'.π = T.π := by
    ext
    exact hfl
  have hff' : f ≫ f' = 𝟙 _ := by
    ext
    exact (congrArg (fun a ↦ a.left) φ.hom_inv_id :)
  have hf'f : f' ≫ f = 𝟙 _ := by
    ext
    exact (congrArg (fun a ↦ a.left) φ.inv_hom_id :)
  have hact (g : G) : T.translation g ≫ f = f ≫ T'.translation g := by
    ext
    exact (congrArg (fun a ↦ a.left) (hφ g) :)
  obtain ⟨g₀, hg₀⟩ := (T'.existsUnique_incl (η[T.E] ≫ f) (by
    rw [Category.assoc, hf, IsMonHom.one_hom])).exists
  have hti : T'.translation g₀⁻¹ ≫ T'.translation g₀ = 𝟙 _ :=
    T'.toPointedPrincipalCovering.act_inv_comp_act g₀
  have hti' : T'.translation g₀ ≫ T'.translation g₀⁻¹ = 𝟙 _ :=
    T'.toPointedPrincipalCovering.act_comp_act_inv g₀
  obtain ⟨ψ, hψdef⟩ : ∃ ψ : T.E ≅ T'.E, ψ.hom = f ≫ T'.translation g₀⁻¹ :=
    ⟨{  hom := f ≫ T'.translation g₀⁻¹
        inv := T'.translation g₀ ≫ f'
        hom_inv_id := by
          rw [Category.assoc, ← Category.assoc (T'.translation g₀⁻¹), hti, Category.id_comp,
            hff']
        inv_hom_id := by
          rw [Category.assoc, ← Category.assoc f', hf'f, Category.id_comp, hti'] }, rfl⟩
  have hψπ : ψ.hom ≫ T'.π = T.π := by
    rw [hψdef, Category.assoc, T'.translation_comp_π, hf]
  have hψincl (g : G) : T.incl g ≫ ψ.hom = T'.incl g := by
    have h1 : T.incl g ≫ f = T'.incl (g₀ * g) := by
      rw [← T.η_comp_translation g, Category.assoc, hact, ← Category.assoc, ← hg₀,
        T'.incl_comp_translation]
    rw [hψdef, ← Category.assoc, h1, T'.incl_comp_translation, mul_comm g₀,
      mul_inv_cancel_right]
  have hpt (g h : G) : lift (T.incl g) (T.incl h) ≫ μ[T.E] ≫ ψ.hom =
      lift (T.incl g) (T.incl h) ≫ (ψ.hom ⊗ₘ ψ.hom) ≫ μ[T'.E] := by
    rw [← Category.assoc, ← Hom.mul_def, ← map_mul, hψincl, ← Category.assoc, lift_map,
      hψincl, hψincl, ← Hom.mul_def, ← map_mul]
  have hψ : IsMonHom ψ.hom :=
    { one_hom := by
        have h1 := hψincl 1
        rw [map_one, map_one, ← MonObj.one_eq_one, ← MonObj.one_eq_one] at h1
        exact h1
      mul_hom := by
        refine hom_ext_of_points (T.π ⊗ₘ T.π) (lift η[A] η[A]) T'.π μ[A] ?_ ?_ fun z hz ↦ ?_
        · rw [Category.assoc, hψπ, IsMonHom.mul_hom]
        · rw [Category.assoc, IsMonHom.mul_hom, ← Category.assoc, tensorHom_comp_tensorHom,
            hψπ]
        · obtain ⟨g, h, rfl⟩ := T.toPointedPrincipalCovering.exists_lift_point_eq z hz
          rw [T.toPointedPrincipalCovering_point, T.toPointedPrincipalCovering_point]
          exact hpt g h }
  exact ⟨ψ, hψ, hψπ, hψincl⟩

/-- XI.2: for an abelian variety `A` over an algebraically closed field and an ordinary finite
commutative group `G`, the canonical map `Ext(A, G) → H¹(A, G)` is bijective: "every principal
covering of `A` with commutative structure group `G` [...] is endowed in a unique way with a
structure of algebraic group [...]".

Differences with SGA: `Ext(A, G)` and `H¹(A, G)` are sets here, not groups, so the statement is
the bijectivity and not that the map is a homomorphism; `H¹(A, G)` is the set `PrincipalH1` of
classes of principal coverings of `A` with group `G` (V.2.7, XI.5), i.e. of principal
homogeneous bundles under the constant group `G_A`; an extension is a `CommExtension`. No
finiteness of `G` is assumed: it follows from the existence of an extension or of a principal
covering. -/
theorem bijective_extToPrincipalH1 :
    Function.Bijective (extToPrincipalH1 (A := A) (G := G)) :=
  ⟨injective_extToPrincipalH1, surjective_extToPrincipalH1⟩

variable (A G) in
/-- XI.2: `Ext(A, G) ≅ H¹(A, G)` for an abelian variety `A` over an algebraically closed field
and an ordinary finite commutative group `G`, as a bijection of sets
(`bijective_extToPrincipalH1`). -/
noncomputable def extEquivPrincipalH1 :
    CommExt A G ≃ PrincipalH1 (ExposeV.FEt.fiber k (unitSection A)) G :=
  Equiv.ofBijective _ bijective_extToPrincipalH1

end Bijective

end SGA.SGA1.ExposeXI
