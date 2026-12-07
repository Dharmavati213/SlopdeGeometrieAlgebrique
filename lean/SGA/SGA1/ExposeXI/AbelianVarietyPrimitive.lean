/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXI.AbelianVarietyExtensionGeneral
import SGA.SGA1.ExposeXI.BundleRepresentability

/-!
# SGA 1, Exposé XI.2: `Ext(A, G)` is the group of primitive classes (Serre)

Let `A` be an abelian variety over an algebraically closed field `k`. Let `G` be a commutative group scheme, locally of
finite type over `k`. XI.2 says that `Ext(A, G) → H¹(A, G)` is an injective homomorphism, and that its image is the set of
primitive classes.

* `exists_groupExtension_of_primitive`: a principal bundle on `A` with group `G` and with a primitive class is isomorphic to
  an extension of `A` by `G`.
* `GroupExt A G`: the set `Ext(A, G)`; `groupExtToH1`: the map to `H¹(A, G)`; `injective_groupExtToH1`: it is injective.
* `range_groupExtToH1`: the image is the set of primitive classes of principal bundles, i.e. of torsors that are schemes.
* For `G` affine, every torsor is a scheme. So the image is the group of all primitive classes (`primitiveClasses`), and
  `Ext(A, G)` is a group: `groupExtMulEquiv` is the isomorphism, and `GroupExt.mk_mul_mk_eq_iff` says that the law of
  `Ext(A, G)` is the Baer sum.

Difference from SGA: for `G` not affine, the group law of `Ext(A, G)` is not constructed. In this case the compatibility
with sums is `GroupExtension.mul_bundleClass_eq_iff`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj

namespace SGA.SGA1.ExposeXI

variable {k : Type u} [Field k]

section FiniteType

variable {A G E : Over (Spec (.of k))} [GrpObj G] [ModObj G E] {π : E ⟶ A}

/-- A principal bundle is locally of finite type over its base, if its group is. -/
lemma locallyOfFiniteType_of_isBundleOver [LocallyOfFiniteType G.hom] [Flat π.left] [Surjective π.left]
    [QuasiCompact π.left] (h : IsBundleOver (fpqc (Spec (.of k))) G π) : LocallyOfFiniteType π.left := by
  have hsq : IsPullback (snd G E) (lift (fst G E) (snd G E) ≫ γ[G, E]) π π := by
    have hγ : lift (fst G E) (snd G E) ≫ γ[G, E] = fst G E • snd G E := rfl
    have hlift {Z : Over (Spec (.of k))} (g : Z ⟶ G) (x : Z ⟶ E) :
        lift g x ≫ lift (fst G E) (snd G E) ≫ γ[G, E] = g • x := by
      rw [hγ, ModObj.comp_smul, lift_fst, lift_snd]
    refine IsPullback.of_isLimit' ⟨by rw [hγ, h.smul_comp]⟩ (PullbackCone.IsLimit.mk _
      (fun s ↦ lift (h.exists_smul s.fst s.snd s.condition).choose s.fst) (fun s ↦ lift_snd _ _) (fun s ↦ ?_)
      (fun s m h₁ h₂ ↦ ?_))
    · rw [hlift, (h.exists_smul s.fst s.snd s.condition).choose_spec]
    · have hm : m = lift (m ≫ fst G E) s.fst := by
        rw [← h₁, ← comp_lift, lift_fst_snd, Category.comp_id]
      rw [hm]
      congr 1
      refine h.smul_injective (x := s.fst) ?_
      rw [(h.exists_smul s.fst s.snd s.condition).choose_spec, ← h₂, ← hlift, ← hm]
  have hsq' := hsq.map (Over.forget _)
  have hfst : LocallyOfFiniteType (snd G E).left := by dsimp; infer_instance
  exact MorphismProperty.of_isPullback_of_descendsAlong (P := @LocallyOfFiniteType)
    (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact) hsq' ⟨⟨‹_›, ‹_›⟩, ‹_›⟩ hfst

/-- Over an algebraically closed field, a surjective map locally of finite type lifts rational points. -/
lemma exists_point_lift [IsAlgClosed k] [LocallyOfFiniteType π.left] [Surjective π.left]
    (a : 𝟙_ (Over (Spec (.of k))) ⟶ A) : ∃ e : 𝟙_ (Over (Spec (.of k))) ⟶ E, e ≫ π = a := by
  let F : Scheme := pullback π.left a.left
  let p : F ⟶ Spec (.of k) := pullback.snd π.left a.left
  have : LocallyOfFiniteType p := inferInstanceAs (LocallyOfFiniteType (pullback.snd π.left a.left))
  have hp : Surjective p := inferInstanceAs (Surjective (pullback.snd π.left a.left))
  have : JacobsonSpace F := LocallyOfFiniteType.jacobsonSpace p
  obtain ⟨x, -⟩ := hp.surj (IsLocalRing.closedPoint k)
  obtain ⟨y, -, hy⟩ := nonempty_inter_closedPoints (Z := (Set.univ : Set F)) ⟨x, trivial⟩ isOpen_univ.isLocallyClosed
  have hpt : pointOfClosedPoint p y hy ≫ p = 𝟙 _ := pointOfClosedPoint_comp p y hy
  have h : (pointOfClosedPoint p y hy ≫ pullback.fst π.left a.left) ≫ π.left = a.left := by
    rw [Category.assoc, pullback.condition, ← Category.assoc]
    exact (congrArg (· ≫ a.left) hpt).trans (Category.id_comp _)
  refine ⟨Over.homMk (pointOfClosedPoint p y hy ≫ pullback.fst π.left a.left) ?_, Over.OverMorphism.ext h⟩
  rw [← Over.w π, ← Category.assoc, h]
  exact Over.w a

end FiniteType

variable [IsAlgClosed k] {A G : Over (Spec (.of k))} [GrpObj A] [IsProper A.hom] [Smooth A.hom] [ConnectedSpace A.left]
  [GrpObj G] [LocallyOfFiniteType G.hom] [IsCommMonObj G]

/-- A class in `H¹(A, G)` is primitive if its inverse image by the law of `A` is the sum of its inverse images by the two
projections `A × A ⟶ A`. These classes form a subgroup. -/
noncomputable def primitiveClasses (A G : Over (Spec (.of k))) [GrpObj A] [GrpObj G] [IsCommMonObj G] :
    Subgroup (BundleH1 (fpqc (Spec (.of k))) G A) where
  carrier := {c | bundleH1Map _ G μ[A] c = bundleH1Map _ G (fst A A) c * bundleH1Map _ G (snd A A) c}
  mul_mem' {a b} ha hb := by
    simp only [← bundleH1Hom_apply, Set.mem_ofPred_eq] at ha hb ⊢
    rw [map_mul, map_mul, map_mul, ha, hb, _root_.mul_mul_mul_comm]
  one_mem' := by
    simp only [← bundleH1Hom_apply, Set.mem_ofPred_eq]
    rw [map_one, map_one, map_one, _root_.mul_one]
  inv_mem' {a} ha := by
    simp only [← bundleH1Hom_apply, Set.mem_ofPred_eq] at ha ⊢
    rw [map_inv, map_inv, map_inv, ha, mul_inv]

omit [IsAlgClosed k] [IsProper A.hom] [Smooth A.hom] [ConnectedSpace A.left] [LocallyOfFiniteType G.hom] in
lemma mem_primitiveClasses {c : BundleH1 (fpqc (Spec (.of k))) G A} : c ∈ primitiveClasses A G ↔
    bundleH1Map _ G μ[A] c = bundleH1Map _ G (fst A A) c * bundleH1Map _ G (snd A A) c := Iff.rfl

/-- The map `G ⟶ E` that takes `g` to the translate of the origin by `g`. -/
noncomputable def translateOne (G E : Over (Spec (.of k))) [GrpObj G] [GrpObj E] [ModObj G E] : G ⟶ E :=
  𝟙 G • (1 : G ⟶ E)

omit [IsAlgClosed k] [LocallyOfFiniteType G.hom] [IsCommMonObj G] in
lemma comp_translateOne {E : Over (Spec (.of k))} [GrpObj E] [ModObj G E] {Z : Over (Spec (.of k))} (g : Z ⟶ G) :
    g ≫ translateOne G E = g • (1 : Z ⟶ E) := by
  rw [translateOne, ModObj.comp_smul, Category.comp_id, MonObj.comp_one]

omit [IsAlgClosed k] [LocallyOfFiniteType G.hom] [IsCommMonObj G] in
lemma isMonHom_translateOne {E : Over (Spec (.of k))} [GrpObj E] [ModObj G E]
    (hact : ∀ ⦃Z : Over (Spec (.of k))⦄ (g : Z ⟶ G) (x : Z ⟶ E), g • x = (g • (1 : Z ⟶ E)) * x) :
    IsMonHom (translateOne G E) := by
  refine ⟨?_, ?_⟩
  · rw [comp_translateOne, MonObj.one_eq_one, one_smul, MonObj.one_eq_one]
  · have e₁ : μ[G] = fst G G * snd G G := by rw [Hom.mul_def, lift_fst_snd, Category.id_comp]
    have e₂ : (translateOne G E ⊗ₘ translateOne G E) ≫ μ[E] =
        (fst G G ≫ translateOne G E) * (snd G G ≫ translateOne G E) := by
      rw [Hom.mul_def]
      congr 1
    rw [e₁, e₂, comp_translateOne, comp_translateOne, comp_translateOne, mul_smul, hact]

omit [IsAlgClosed k] [IsProper A.hom] [Smooth A.hom] [ConnectedSpace A.left] [LocallyOfFiniteType G.hom]
  [IsCommMonObj G] in
lemma isPullback_translateOne {E : Over (Spec (.of k))} [ModObj G E] [GrpObj E] {π : E ⟶ A} [IsMonHom π]
    (h : IsBundleOver (fpqc (Spec (.of k))) G π) : IsPullback (translateOne G E) (toUnit G) π η[A] := by
  have hone (s : PullbackCone π η[A]) : (1 : s.pt ⟶ E) ≫ π = s.fst ≫ π := by
    rw [s.condition, MonObj.one_comp, toUnit_unique s.snd (toUnit _)]; rfl
  refine IsPullback.of_isLimit' ⟨?_⟩ (PullbackCone.IsLimit.mk _
    (fun s ↦ (h.exists_smul (1 : s.pt ⟶ E) s.fst (hone s)).choose)
    (fun s ↦ ?_) (fun s ↦ toUnit_unique _ _) (fun s m h₁ h₂ ↦ ?_))
  · rw [translateOne, h.smul_comp, MonObj.one_comp]
    rfl
  · rw [comp_translateOne]
    exact (h.exists_smul (1 : s.pt ⟶ E) s.fst (hone s)).choose_spec
  · refine h.smul_injective (x := (1 : s.pt ⟶ E)) ?_
    rw [(h.exists_smul (1 : s.pt ⟶ E) s.fst (hone s)).choose_spec, ← comp_translateOne, h₁]

omit [IsAlgClosed k] [IsProper A.hom] [Smooth A.hom] [ConnectedSpace A.left] [LocallyOfFiniteType G.hom] in
/-- A bundle that is a group, with a homomorphism to `A`, and on which `G` acts by translations, is an extension. -/
noncomputable def groupExtensionOfGrpObj {E : Over (Spec (.of k))} [ModObj G E] [GrpObj E] [IsCommMonObj E]
    {π : E ⟶ A} [IsMonHom π] [Flat π.left] [Surjective π.left] [QuasiCompact π.left]
    (h : IsBundleOver (fpqc (Spec (.of k))) G π)
    (hact : ∀ ⦃Z : Over (Spec (.of k))⦄ (g : Z ⟶ G) (x : Z ⟶ E), g • x = (g • (1 : Z ⟶ E)) * x) :
    GroupExtension A G :=
  have := isMonHom_translateOne hact
  { E := E
    π := π
    incl := translateOne G E
    isPullback := isPullback_translateOne h }

omit [IsAlgClosed k] [IsProper A.hom] [Smooth A.hom] [ConnectedSpace A.left] [LocallyOfFiniteType G.hom]
  [IsCommMonObj G] in
lemma bundleClass_groupExtensionOfGrpObj {E : Over (Spec (.of k))} [ModObj G E] [GrpObj E] [IsCommMonObj E]
    {π : E ⟶ A} [IsMonHom π] [Flat π.left] [Surjective π.left] [QuasiCompact π.left]
    (h : IsBundleOver (fpqc (Spec (.of k))) G π)
    (hact : ∀ ⦃Z : Over (Spec (.of k))⦄ (g : Z ⟶ G) (x : Z ⟶ E), g • x = (g • (1 : Z ⟶ E)) * x) :
    (groupExtensionOfGrpObj h hact).bundleClass = h.class := by
  have key (T : GroupExtension A G) (f : T.E ⟶ E) (hf : f ≫ π = T.π)
      (hs : ∀ ⦃Z : Over (Spec (.of k))⦄ (g : Z ⟶ G) (x : Z ⟶ T.E), ((g ≫ T.incl) * x) ≫ f = g • (x ≫ f)) :
      T.bundleClass = h.class :=
    (T.isBundleOver.class_eq_class_iff h).2 ⟨f, hf, fun Z g x ↦ by rw [T.smul_def, hs]⟩
  refine key (groupExtensionOfGrpObj h hact) (𝟙 E) (Category.id_comp _) fun Z g (x : Z ⟶ E) ↦ ?_
  have e : (g ≫ translateOne G E) * x = g • x := by rw [comp_translateOne, ← hact]
  exact (Category.comp_id _).trans (e.trans (congrArg (g • ·) (Category.comp_id x).symm))

/-- XI.2 (Serre): a principal bundle on an abelian variety `A` with commutative group `G`, whose class is primitive, is an
extension of `A` by `G`. -/
theorem exists_groupExtension_of_primitive {E : Over (Spec (.of k))} [ModObj G E] {π : E ⟶ A} [Flat π.left]
    [Surjective π.left] [QuasiCompact π.left] (h : IsBundleOver (fpqc (Spec (.of k))) G π)
    (hprim : h.class ∈ primitiveClasses A G) : ∃ T : GroupExtension A G, T.bundleClass = h.class := by
  have := isCommMonObj_of_smooth A
  have := locallyOfFiniteType_of_isBundleOver h
  obtain ⟨e, he⟩ := exists_point_lift (π := π) η[A]
  obtain ⟨m, hm, hsmul⟩ := (h.map_class_eq_mul_iff μ[A]).1 hprim
  obtain ⟨H, hη, hcomm, hπ, hact⟩ := h.exists_grpObj_of_primitive he isRigid_abelianVariety isRigid_abelianVariety' m hm
    hsmul
  have hact' {Z : Over (Spec (.of k))} (g : Z ⟶ G) (x : Z ⟶ E) : g • x = (g • (1 : Z ⟶ E)) * x := by
    rw [hact g x, Hom.one_def, hη]
  exact ⟨groupExtensionOfGrpObj h fun Z ↦ hact', bundleClass_groupExtensionOfGrpObj h fun Z ↦ hact'⟩

omit [IsCommMonObj G] [LocallyOfFiniteType G.hom] [IsAlgClosed k] [IsProper A.hom] [Smooth A.hom]
  [ConnectedSpace A.left] in
/-- Isomorphism of extensions is an equivalence relation. -/
lemma GroupExtension.isIso_equivalence : Equivalence (GroupExtension.IsIso (A := A) (G := G)) where
  refl T := ⟨Iso.refl _, inferInstanceAs (IsMonHom (𝟙 T.E)), Category.id_comp _, Category.comp_id _⟩
  symm := by
    rintro T T' ⟨φ, hφ, hπ, hι⟩
    have : IsMonHom φ.hom := hφ
    refine ⟨φ.symm, inferInstanceAs (IsMonHom φ.inv), ?_, ?_⟩
    · rw [Iso.symm_hom, Iso.inv_comp_eq, hπ]
    · rw [Iso.symm_hom, ← hι, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  trans := by
    rintro T T' T'' ⟨φ, hφ, hπ, hι⟩ ⟨ψ, hψ, hπ', hι'⟩
    have : IsMonHom φ.hom := hφ
    have : IsMonHom ψ.hom := hψ
    refine ⟨φ ≪≫ ψ, inferInstanceAs (IsMonHom (φ.hom ≫ ψ.hom)), ?_, ?_⟩
    · rw [Iso.trans_hom, Category.assoc, hπ', hπ]
    · rw [Iso.trans_hom, ← Category.assoc, hι, hι']

/-- XI.2: `Ext(A, G)`, the set of isomorphism classes of commutative extensions of `A` by `G`. -/
def GroupExt (A G : Over (Spec (.of k))) [GrpObj A] [GrpObj G] : Type _ :=
  _root_.Quotient ⟨GroupExtension.IsIso (A := A) (G := G), GroupExtension.isIso_equivalence⟩

/-- The class of an extension in `Ext(A, G)`. -/
def GroupExt.mk {A G : Over (Spec (.of k))} [GrpObj A] [GrpObj G] (T : GroupExtension A G) : GroupExt A G :=
  _root_.Quotient.mk _ T

/-- XI.2: the canonical map `Ext(A, G) → H¹(A, G)`. -/
noncomputable def groupExtToH1 : GroupExt A G → BundleH1 (fpqc (Spec (.of k))) G A :=
  _root_.Quotient.lift GroupExtension.bundleClass fun T T' h ↦ (T.bundleClass_eq_iff T').2 h

@[simp]
lemma groupExtToH1_mk (T : GroupExtension A G) : groupExtToH1 (GroupExt.mk T) = T.bundleClass := rfl

/-- XI.2 (Serre): the map `Ext(A, G) → H¹(A, G)` is injective. -/
theorem injective_groupExtToH1 : Function.Injective (groupExtToH1 (A := A) (G := G)) := by
  rintro ⟨T⟩ ⟨T'⟩ h
  exact _root_.Quotient.sound ((T.bundleClass_eq_iff T').1 h)

/-- XI.2 (Serre): the image of `Ext(A, G) → H¹(A, G)` is the set of primitive classes of principal bundles. Here "principal
bundle" means an fpqc torsor that is a scheme, faithfully flat and quasi-compact over `A` (XI.4.2). -/
theorem range_groupExtToH1 : Set.range (groupExtToH1 (A := A) (G := G)) =
    {c | c ∈ primitiveClasses A G ∧ ∃ (E : Over (Spec (.of k))) (_ : ModObj G E) (π : E ⟶ A)
      (h : IsBundleOver (fpqc (Spec (.of k))) G π), Flat π.left ∧ Surjective π.left ∧ QuasiCompact π.left ∧
        h.class = c} := by
  ext c
  constructor
  · rintro ⟨⟨T⟩, rfl⟩
    exact ⟨T.bundleClass_primitive, T.E, _, T.π, T.isBundleOver, T.flat, T.surjective, T.quasiCompact, rfl⟩
  · rintro ⟨hc, E, _, π, h, _, _, _, rfl⟩
    obtain ⟨T, hT⟩ := exists_groupExtension_of_primitive h hc
    exact ⟨GroupExt.mk T, hT⟩

section Affine

variable [IsAffineHom G.hom]

/-- XI.2 (Serre), for `G` affine: the image of `Ext(A, G) → H¹(A, G)` is the set of primitive classes. -/
theorem range_groupExtToH1_of_isAffineHom :
    Set.range (groupExtToH1 (A := A) (G := G)) = primitiveClasses A G := by
  rw [range_groupExtToH1]
  ext c
  refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, ?_⟩⟩
  obtain ⟨E, hE, π, hπ, haff, hflat, hsurj, hc⟩ := exists_isBundleOver_of_isAffineHom c
  exact ⟨E, hE, π, hπ, hflat, hsurj, inferInstance, hc⟩

/-- XI.2 (Serre), for `G` affine: `Ext(A, G)` is in bijection with the primitive classes of `H¹(A, G)`. -/
noncomputable def groupExtEquiv : GroupExt A G ≃ primitiveClasses A G :=
  Equiv.ofBijective (fun x ↦ ⟨groupExtToH1 x, range_groupExtToH1_of_isAffineHom.le ⟨x, rfl⟩⟩)
    ⟨fun x y h ↦ injective_groupExtToH1 (congrArg Subtype.val h), fun ⟨c, hc⟩ ↦ by
      obtain ⟨x, hx⟩ := range_groupExtToH1_of_isAffineHom.ge hc
      exact ⟨x, Subtype.ext hx⟩⟩

/-- XI.2, for `G` affine: `Ext(A, G)` is a commutative group. -/
noncomputable instance : CommGroup (GroupExt A G) := groupExtEquiv.commGroup

/-- XI.2 (Serre), for `G` affine: `Ext(A, G)` is isomorphic to the group of primitive classes of `H¹(A, G)`. -/
noncomputable def groupExtMulEquiv : GroupExt A G ≃* primitiveClasses A G := groupExtEquiv.mulEquiv

@[simp]
lemma coe_groupExtMulEquiv (x : GroupExt A G) : (groupExtMulEquiv x : BundleH1 _ G A) = groupExtToH1 x := rfl

/-- XI.2: the law of `Ext(A, G)` is the Baer sum. -/
theorem GroupExt.mk_mul_mk_eq_iff (T T' T'' : GroupExtension A G) :
    GroupExt.mk T * GroupExt.mk T' = GroupExt.mk T'' ↔ T.IsBaerSum T' T'' := by
  rw [← T.mul_bundleClass_eq_iff T' T'', ← groupExtMulEquiv.injective.eq_iff, map_mul, Subtype.ext_iff]
  rfl

end Affine

end SGA.SGA1.ExposeXI
