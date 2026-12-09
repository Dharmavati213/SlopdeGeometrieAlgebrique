/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeVIB.MorphismsOverField
import SGA.SGA3.ExposeVIB.OpenProperties
import StacksFrontier.AlgebraicGeometry.Etale.FpqcDescentApplication.OpenImmersion
import StacksFrontier.AlgebraicGeometry.GroupScheme.Subgroups.Separation
import StacksFrontier.AlgebraicGeometry.Morphisms.FlatMorphisms.FibrewiseCriterion

/-!
# SGA 3, Exposé VI_B, 2.5–2.8: properties of homomorphisms on the fibres

Let `u : G ⟶ H` be a homomorphism of group schemes over `S`. For `s : S`, `fibreMap u s` is the
homomorphism `u_s : G_s ⟶ H_s` of group schemes over the residue field.

* 2.5 (i): suppose that `G` is flat and locally of finite presentation over `S`, and that `H` is
  locally of finite type. Then `u` is flat (smooth, étale) at a point over `s` iff `u_s` is flat
  (smooth, étale), and these `s` form an open subset.
* 2.5 (ii): suppose that `u` is locally of finite type. The same for "locally quasi-finite" and
  "unramified". (SGA also assumes that the fibres of `G` are locally of finite type.)
* 2.6: if `u` is universally injective, the same for "open immersion".
* 2.7: unramified group schemes.
* 2.8: "locally quasi-finite" and "unramified" in terms of the fibres and of the kernel.

"Unramified" means formally unramified and locally of finite type. (In EGA, and so in SGA, it means
formally unramified and locally of finite presentation.)

SGA's 2.5 also allows `G` and `H` to have these finiteness properties only near the unit section (then
the sets of points of `S` are still open). This part is not done here.
-/

set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.GroupScheme MonoidalCategory
open CartesianMonoidalCategory MonObj Topology

namespace SGA.SGA3.ExposeVIB

variable {S : Scheme.{u}}

/-- The fibre of an `S`-scheme at a point of `S`. -/
noncomputable abbrev fibre (X : Over S) (s : S) : Over (Spec (.of (S.residueField s))) :=
  (Over.pullback (S.fromSpecResidueField s)).obj X

/-- The projection of the fibre. -/
noncomputable abbrev fibreFst (X : Over S) (s : S) : (fibre X s).left ⟶ X.left :=
  pullback.fst X.hom (S.fromSpecResidueField s)

/-- The morphism on the fibres. -/
noncomputable abbrev fibreMap {X Y : Over S} (f : X ⟶ Y) (s : S) : fibre X s ⟶ fibre Y s :=
  (Over.pullback (S.fromSpecResidueField s)).map f

/-- The fibre of a group scheme is a group scheme. -/
noncomputable instance (G : Over S) [GrpObj G] (s : S) : GrpObj (fibre G s) :=
  GroupScheme.grpObjPullbackObj _ G

instance {G H : Over S} [GrpObj G] [GrpObj H] (u : G ⟶ H) [IsMonHom u] (s : S) :
    IsMonHom (fibreMap u s) :=
  GroupScheme.isMonHom_pullback_map _ u

lemma isPullback_fibreMap {X Y : Over S} (f : X ⟶ Y) (s : S) :
    IsPullback (fibreFst X s) (fibreMap f s).left f.left (fibreFst Y s) :=
  isPullback_pullback_map_left _ f

/-- Every point of `X` is in the image of its fibre. -/
lemma exists_fibreFst_eq (X : Over S) (x : X.left) :
    ∃ y : (fibre X (X.hom x)).left, fibreFst X (X.hom x) y = x := by
  obtain ⟨y, hy, -⟩ := AlgebraicGeometry.Scheme.Pullback.exists_preimage_pullback
    (f := X.hom) (g := S.fromSpecResidueField (X.hom x)) x
    (⊥ : PrimeSpectrum (S.residueField (X.hom x)))
    (S.fromSpecResidueField_apply _ _).symm
  exact ⟨y, hy⟩

lemma hom_fibreFst (X : Over S) (s : S) (y : (fibre X s).left) : X.hom (fibreFst X s y) = s := by
  have h : fibreFst X s ≫ X.hom = (fibre X s).hom ≫ S.fromSpecResidueField s := pullback.condition
  rw [← Scheme.Hom.comp_apply, h, Scheme.Hom.comp_apply]
  exact S.fromSpecResidueField_apply _ _

lemma locallyOfFiniteType_fibre (X : Over S) [LocallyOfFiniteType X.hom] (s : S) :
    LocallyOfFiniteType (fibre X s).hom :=
  inferInstanceAs (LocallyOfFiniteType (pullback.snd X.hom (S.fromSpecResidueField s)))

section Base

variable {X Y : Over S} (f : X ⟶ Y)

/-- The flat locus commutes with base change, if `X` is flat and locally of finite presentation over
`S` and `Y` is locally of finite type. -/
lemma flat_fibre_iff [Flat X.hom] [LocallyOfFinitePresentation X.hom] [LocallyOfFiniteType Y.hom]
    (s : S) (y : (fibre X s).left) :
    ((fibreMap f s).left.stalkMap y).hom.Flat ↔ (f.left.stalkMap (fibreFst X s y)).hom.Flat := by
  have h1 : LocallyOfFinitePresentation (f.left ≫ Y.hom) := by rw [Over.w]; infer_instance
  have h2 : Flat (f.left ≫ Y.hom) := by rw [Over.w]; infer_instance
  have h := setOf_isFlatAt_baseChange (f := f.left) (pY := Y.hom) (g := S.fromSpecResidueField s)
    (IsPullback.of_hasPullback Y.hom (S.fromSpecResidueField s)) (isPullback_fibreMap f s)
  exact Set.ext_iff.mp h y

lemma locallyOfFinitePresentation_left [LocallyOfFinitePresentation X.hom]
    [LocallyOfFiniteType Y.hom] : LocallyOfFinitePresentation f.left := by
  have h1 : LocallyOfFinitePresentation (f.left ≫ Y.hom) := by rw [Over.w]; infer_instance
  exact locallyOfFinitePresentation_of_comp f.left Y.hom

end Base

/-- "Smooth at a point" is compatible with base change, for a morphism which is flat at this point. -/
lemma holdsAt_smooth_iff_of_flat {X Y X' Y' : Scheme.{u}} {p : X' ⟶ X} {f' : X' ⟶ Y'} {f : X ⟶ Y}
    {q : Y' ⟶ Y} (h : IsPullback p f' f q) [LocallyOfFinitePresentation f] (x' : X')
    (hf : (f.stalkMap (p x')).hom.Flat) : HoldsAt @Smooth f' x' ↔ HoldsAt @Smooth f (p x') := by
  refine ⟨fun hx ↦ ?_, HoldsAt.of_isPullback h⟩
  let W : X.Opens := ⟨{z | IsFlatAt f.toLRSHom.toShHom z}, isOpen_setOf_isFlatAt f⟩
  have hxW : p x' ∈ W := hf
  have hW : Flat (W.ι ≫ f) := flat_of_subset_setOf_isFlatAt f _ fun _ hz ↦ hz
  have hsq := (isPullback_morphismRestrict p W).paste_vert h
  have hlfp : LocallyOfFinitePresentation ((p ⁻¹ᵁ W).ι ≫ f') :=
    MorphismProperty.of_isPullback hsq inferInstance
  have h1 : HoldsAt @Smooth ((p ⁻¹ᵁ W).ι ≫ f') ⟨x', hxW⟩ :=
    (HoldsAt.comp_ι_iff (p ⁻¹ᵁ W) ⟨x', hxW⟩).mpr hx
  rw [HoldsAt.smooth_iff_mem_smoothLocus,
    Scheme.Hom.smoothLocus_eq_preimage_of_isPullback hsq (Or.inl hW)] at h1
  have h2 := (HoldsAt.smooth_iff_mem_smoothLocus (f := W.ι ≫ f) ((p ∣_ W) ⟨x', hxW⟩)).mpr h1
  have h3 := (HoldsAt.comp_ι_iff (f := f) (P := @Smooth) W _).mp h2
  have h4 : ((p ∣_ W) ⟨x', hxW⟩).1 = p x' := by
    change W.ι ((p ∣_ W) ⟨x', hxW⟩) = p x'
    rw [← Scheme.Hom.comp_apply, morphismRestrict_ι]
    rfl
  rwa [h4] at h3

/-- "Étale at a point" is compatible with base change, for a morphism which is flat at this point. -/
lemma holdsAt_etale_iff_of_flat {X Y X' Y' : Scheme.{u}} {p : X' ⟶ X} {f' : X' ⟶ Y'} {f : X ⟶ Y}
    {q : Y' ⟶ Y} (h : IsPullback p f' f q) [LocallyOfFinitePresentation f] (x' : X')
    (hf : (f.stalkMap (p x')).hom.Flat) : HoldsAt @Etale f' x' ↔ HoldsAt @Etale f (p x') := by
  refine ⟨fun hx ↦ ?_, HoldsAt.of_isPullback h⟩
  let W : X.Opens := ⟨{z | IsFlatAt f.toLRSHom.toShHom z}, isOpen_setOf_isFlatAt f⟩
  have hxW : p x' ∈ W := hf
  have hW : Flat (W.ι ≫ f) := flat_of_subset_setOf_isFlatAt f _ fun _ hz ↦ hz
  have hsq := (isPullback_morphismRestrict p W).paste_vert h
  have h1 : HoldsAt @Etale ((p ⁻¹ᵁ W).ι ≫ f') ⟨x', hxW⟩ :=
    (HoldsAt.comp_ι_iff (p ⁻¹ᵁ W) ⟨x', hxW⟩).mpr hx
  rw [HoldsAt.etale_iff_etaleAt, ← etaleAt_iff_of_isPullback hsq (Or.inl hW),
    ← HoldsAt.etale_iff_etaleAt] at h1
  have h3 := (HoldsAt.comp_ι_iff (f := f) (P := @Etale) W _).mp h1
  have h4 : ((p ∣_ W) ⟨x', hxW⟩).1 = p x' := by
    change W.ι ((p ∣_ W) ⟨x', hxW⟩) = p x'
    rw [← Scheme.Hom.comp_apply, morphismRestrict_ι]
    rfl
  rwa [← h4]

variable {G H : Over S} [GrpObj G] [GrpObj H] (u : G ⟶ H) [IsMonHom u]

section Flat

variable [Flat G.hom] [LocallyOfFinitePresentation G.hom] [LocallyOfFiniteType H.hom]

/-- VI_B 2.5 (i), "flat": suppose that `G` is flat and locally of finite presentation over `S`, and that
`H` is locally of finite type. Then `u` is flat at the point `x` iff `u_s` is flat, where `s` is the
image of `x`. So the points where `u` is flat are the inverse image of a subset of `S`. -/
theorem flat_stalkMap_iff (x : G.left) :
    (u.left.stalkMap x).hom.Flat ↔ Flat (fibreMap u (G.hom x)).left := by
  obtain ⟨y, hy⟩ := exists_fibreFst_eq G x
  constructor
  · intro h
    refine flat_of_flat_stalkMap (fibreMap u (G.hom x)) (x := y) ?_
    rw [flat_fibre_iff, hy]
    exact h
  · intro h
    have h1 := (flat_fibre_iff u _ y).mp (Flat.stalkMap _ y)
    rwa [hy] at h1

/-- VI_B 2.5 (i), "smooth". -/
theorem holdsAt_smooth_iff (x : G.left) :
    HoldsAt @Smooth u.left x ↔ Smooth (fibreMap u (G.hom x)).left := by
  have hu := locallyOfFinitePresentation_left u
  have hG := locallyOfFiniteType_fibre G (G.hom x)
  obtain ⟨y, hy⟩ := exists_fibreFst_eq G x
  constructor
  · intro h
    refine smooth_of_holdsAt (fibreMap u (G.hom x)) (x := y) ?_
    exact HoldsAt.of_isPullback (isPullback_fibreMap u _) (by rwa [hy])
  · intro h
    have h1 := (flat_fibre_iff u _ y).mp (Flat.stalkMap _ y)
    have h2 := (holdsAt_smooth_iff_of_flat (isPullback_fibreMap u _) y h1).mp (HoldsAt.of_prop h y)
    rwa [hy] at h2

/-- VI_B 2.5 (i), "étale". -/
theorem holdsAt_etale_iff (x : G.left) :
    HoldsAt @Etale u.left x ↔ Etale (fibreMap u (G.hom x)).left := by
  have hu := locallyOfFinitePresentation_left u
  have hG := locallyOfFiniteType_fibre G (G.hom x)
  obtain ⟨y, hy⟩ := exists_fibreFst_eq G x
  constructor
  · intro h
    refine etale_of_holdsAt (fibreMap u (G.hom x)) (x := y) ?_
    exact HoldsAt.of_isPullback (isPullback_fibreMap u _) (by rwa [hy])
  · intro h
    have h1 := (flat_fibre_iff u _ y).mp (Flat.stalkMap _ y)
    have h2 := (holdsAt_etale_iff_of_flat (isPullback_fibreMap u _) y h1).mp (HoldsAt.of_prop h y)
    rwa [hy] at h2

omit [GrpObj H] [IsMonHom u] [Flat G.hom] [LocallyOfFinitePresentation G.hom]
  [LocallyOfFiniteType H.hom] in
lemma hom_one (s : S) : G.hom ((η[G] : 𝟙_ (Over S) ⟶ G).left s) = s := by
  rw [← Scheme.Hom.comp_apply, Over.w]
  rfl

/-- VI_B 2.5 (i): the points `s` of `S` such that `u_s` is flat form an open subset. -/
theorem isOpen_setOf_flat : IsOpen {s : S | Flat (fibreMap u s).left} := by
  have hu := locallyOfFinitePresentation_left u
  have h : {s : S | Flat (fibreMap u s).left} =
      (η[G] : 𝟙_ (Over S) ⟶ G).left ⁻¹' {x | (u.left.stalkMap x).hom.Flat} := by
    ext s
    change _ ↔ (u.left.stalkMap _).hom.Flat
    rw [flat_stalkMap_iff, hom_one]
    rfl
  rw [h]
  exact (isOpen_setOf_isFlatAt u.left).preimage (η[G] : 𝟙_ (Over S) ⟶ G).left.continuous

/-- VI_B 2.5 (i): the points `s` of `S` such that `u_s` is smooth form an open subset. -/
theorem isOpen_setOf_smooth : IsOpen {s : S | Smooth (fibreMap u s).left} := by
  have h : {s : S | Smooth (fibreMap u s).left} =
      (η[G] : 𝟙_ (Over S) ⟶ G).left ⁻¹' {x | HoldsAt @Smooth u.left x} := by
    ext s
    change _ ↔ HoldsAt @Smooth u.left _
    rw [holdsAt_smooth_iff, hom_one]
    rfl
  rw [h]
  exact HoldsAt.isOpen_setOf.preimage (η[G] : 𝟙_ (Over S) ⟶ G).left.continuous

/-- VI_B 2.5 (i): the points `s` of `S` such that `u_s` is étale form an open subset. -/
theorem isOpen_setOf_etale : IsOpen {s : S | Etale (fibreMap u s).left} := by
  have h : {s : S | Etale (fibreMap u s).left} =
      (η[G] : 𝟙_ (Over S) ⟶ G).left ⁻¹' {x | HoldsAt @Etale u.left x} := by
    ext s
    change _ ↔ HoldsAt @Etale u.left _
    rw [holdsAt_etale_iff, hom_one]
    rfl
  rw [h]
  exact HoldsAt.isOpen_setOf.preimage (η[G] : 𝟙_ (Over S) ⟶ G).left.continuous

omit [GrpObj G] [GrpObj H] [IsMonHom u] [Flat G.hom] [LocallyOfFinitePresentation G.hom]
  [LocallyOfFiniteType H.hom] in
/-- VI_B 2.6: suppose that `u` is universally injective (SGA: radicial). The points `s` such that `u_s`
is an open immersion are the points such that `u_s` is étale. -/
theorem isOpenImmersion_fibreMap_iff [UniversallyInjective u.left] (s : S) :
    IsOpenImmersion (fibreMap u s).left ↔ Etale (fibreMap u s).left := by
  have h : UniversallyInjective (fibreMap u s).left :=
    MorphismProperty.of_isPullback (P := @UniversallyInjective) (isPullback_fibreMap u s) ‹_›
  exact ⟨fun _ ↦ inferInstance, fun _ ↦ inferInstance⟩

/-- VI_B 2.6: suppose that `u` is universally injective (SGA: radicial), that `G` is flat and locally of
finite presentation over `S`, and that `H` is locally of finite type. The points `s` such that `u_s` is
an open immersion form an open subset. -/
theorem isOpen_setOf_isOpenImmersion [UniversallyInjective u.left] :
    IsOpen {s : S | IsOpenImmersion (fibreMap u s).left} := by
  simp_rw [isOpenImmersion_fibreMap_iff u]
  exact isOpen_setOf_etale u

/-- VI_B 2.6: over the open subset of the points `s` such that `u_s` is an open immersion, `u` is an
open immersion. -/
theorem isOpenImmersion_comp_ι [UniversallyInjective u.left] :
    IsOpenImmersion ((G.hom ⁻¹ᵁ ⟨_, isOpen_setOf_isOpenImmersion u⟩).ι ≫ u.left) := by
  have h : Etale ((G.hom ⁻¹ᵁ ⟨_, isOpen_setOf_isOpenImmersion u⟩).ι ≫ u.left) := by
    refine HoldsAt.forall_iff.mp fun x ↦ (HoldsAt.comp_ι_iff _ x).mpr ?_
    rw [holdsAt_etale_iff, ← isOpenImmersion_fibreMap_iff]
    exact x.2
  have h2 : UniversallyInjective ((G.hom ⁻¹ᵁ ⟨_, isOpen_setOf_isOpenImmersion u⟩).ι ≫ u.left) :=
    MorphismProperty.comp_mem @UniversallyInjective _ _ inferInstance ‹_›
  infer_instance

end Flat

section QuasiFinite

omit [GrpObj H] [IsMonHom u] in
lemma hom_one' (s : S) : G.hom ((η[G] : 𝟙_ (Over S) ⟶ G).left s) = s := by
  rw [← Scheme.Hom.comp_apply, Over.w]
  rfl

/-- Being quasi-finite at a point is the same as being locally quasi-finite near the point. -/
lemma holdsAt_locallyQuasiFinite_iff {X Y : Scheme.{u}} (f : X ⟶ Y) [LocallyOfFiniteType f] (x : X) :
    HoldsAt @LocallyQuasiFinite f x ↔ quasiFiniteAt f x := by
  refine ⟨fun ⟨U, hxU, hU⟩ ↦ ⟨finiteTypeAt_of_locallyOfFiniteType f x, ?_⟩,
    fun hx ↦ ⟨quasiFiniteLocus f, (mem_quasiFiniteLocus_iff f x).mpr hx, inferInstance⟩⟩
  have _ : LocallyQuasiFinite (U.ι ≫ f) := hU
  exact (Scheme.Hom.quasiFiniteAt_comp_iff_of_isOpenImmersion (f := U.ι) (g := f)
    (x := (⟨x, hxU⟩ : U.toScheme))).mp (Scheme.Hom.quasiFiniteAt (U.ι ≫ f) ⟨x, hxU⟩)

variable [LocallyOfFiniteType u.left]

omit [GrpObj G] [GrpObj H] [IsMonHom u] in
lemma locallyOfFiniteType_fibreMap (s : S) : LocallyOfFiniteType (fibreMap u s).left :=
  MorphismProperty.of_isPullback (P := @LocallyOfFiniteType) (isPullback_fibreMap u s) ‹_›

/-- Whether `u` is quasi-finite at `x` depends only on the image of `x` in `S`. -/
lemma quasiFiniteAt_of_hom_eq {x y : G.left} (h : G.hom x = G.hom y) (hx : quasiFiniteAt u.left x) :
    quasiFiniteAt u.left y :=
  mem_locus_of_hom_eq u ⊤ (fun f ↦ {x | quasiFiniteAt f x})
    (fun h _ x' ↦ quasiFiniteAt_iff_of_isPullback h x') trivial h hx

/-- Whether `u` is unramified at `x` depends only on the image of `x` in `S`. -/
lemma unramifiedAt_of_hom_eq {x y : G.left} (h : G.hom x = G.hom y) (hx : UnramifiedAt u.left x) :
    UnramifiedAt u.left y :=
  mem_locus_of_hom_eq u ⊤ (fun f ↦ {x | UnramifiedAt f x})
    (fun h _ x' ↦ (unramifiedAt_iff_of_isPullback h x').symm) trivial h hx

/-- VI_B 2.5 (ii), "quasi-finite": suppose that `u` is locally of finite type. Then `u` is quasi-finite
at the point `x` iff `u_s` is locally quasi-finite, where `s` is the image of `x`. -/
theorem quasiFiniteAt_iff (x : G.left) :
    quasiFiniteAt u.left x ↔ LocallyQuasiFinite (fibreMap u (G.hom x)).left := by
  have hft := locallyOfFiniteType_fibreMap u (G.hom x)
  constructor
  · intro h
    refine locallyQuasiFinite_of_forall _ fun y ↦ ?_
    rw [quasiFiniteAt_iff_of_isPullback (isPullback_fibreMap u _)]
    exact quasiFiniteAt_of_hom_eq u (hom_fibreFst G _ y).symm h
  · intro h
    obtain ⟨y, hy⟩ := exists_fibreFst_eq G x
    rw [← hy, ← quasiFiniteAt_iff_of_isPullback (isPullback_fibreMap u _)]
    exact ⟨finiteTypeAt_of_locallyOfFiniteType _ y, Scheme.Hom.quasiFiniteAt _ y⟩

/-- VI_B 2.5 (ii), "unramified": suppose that `u` is locally of finite type. Then `u` is unramified at
the point `x` iff `u_s` is unramified, where `s` is the image of `x`. -/
theorem unramifiedAt_iff (x : G.left) :
    UnramifiedAt u.left x ↔ Unramified (fibreMap u (G.hom x)).left := by
  constructor
  · intro h
    refine ⟨fun y ↦ ?_⟩
    refine (unramifiedAt_iff_of_isPullback (isPullback_fibreMap u _) y).mp ?_
    exact unramifiedAt_of_hom_eq u (hom_fibreFst G _ y).symm h
  · intro h
    obtain ⟨y, hy⟩ := exists_fibreFst_eq G x
    have h1 := (unramifiedAt_iff_of_isPullback (isPullback_fibreMap u _) y).mpr
      (Unramified.unramifiedAt y)
    rwa [show (fibreFst G (G.hom x)).base y = x from hy] at h1

/-- VI_B 2.5 (ii): the points `s` of `S` such that `u_s` is locally quasi-finite form an open
subset. -/
theorem isOpen_setOf_locallyQuasiFinite : IsOpen {s : S | LocallyQuasiFinite (fibreMap u s).left} := by
  have h : {s : S | LocallyQuasiFinite (fibreMap u s).left} =
      (η[G] : 𝟙_ (Over S) ⟶ G).left ⁻¹' (quasiFiniteLocus u.left : Set G.left) := by
    ext s
    change _ ↔ _ ∈ quasiFiniteLocus u.left
    rw [mem_quasiFiniteLocus_iff, quasiFiniteAt_iff, hom_one']
    rfl
  rw [h]
  exact (quasiFiniteLocus u.left).isOpen.preimage (η[G] : 𝟙_ (Over S) ⟶ G).left.continuous

/-- VI_B 2.5 (ii): the points `s` of `S` such that `u_s` is unramified form an open subset. -/
theorem isOpen_setOf_unramified : IsOpen {s : S | Unramified (fibreMap u s).left} := by
  have h : {s : S | Unramified (fibreMap u s).left} =
      (η[G] : 𝟙_ (Over S) ⟶ G).left ⁻¹' {x | UnramifiedAt u.left x} := by
    ext s
    change _ ↔ UnramifiedAt u.left _
    rw [unramifiedAt_iff, hom_one']
    rfl
  rw [h]
  exact (isOpen_setOf_unramifiedAt u.left).preimage (η[G] : 𝟙_ (Over S) ⟶ G).left.continuous

/-- IX 6.3, for a homomorphism (a case of VI_B 2.5 (ii)): if `u` is quasi-finite at the unit point
over `s`, it is quasi-finite at all the points over some open neighbourhood of `s`. -/
theorem exists_open_quasiFiniteAt (s : S)
    (h : quasiFiniteAt u.left ((η[G] : 𝟙_ (Over S) ⟶ G).left s)) :
    ∃ U : S.Opens, s ∈ U ∧ ∀ x : G.left, G.hom x ∈ U → quasiFiniteAt u.left x := by
  refine ⟨⟨_, isOpen_setOf_locallyQuasiFinite u⟩, ?_, fun x hx ↦ (quasiFiniteAt_iff u x).2 hx⟩
  have := (quasiFiniteAt_iff u _).1 h
  rwa [hom_one'] at this

variable {N : Over S} {i : N ⟶ G}

/-- VI_B 2.8 a), (i) ⇔ (ii) ⇔ (iii) ⇔ (iv): let `u` be locally of finite type, with kernel `N`.
Then `u` is locally quasi-finite iff its fibres are, iff its kernel is, iff the fibres of its
kernel are discrete. (SGA also assumes that the fibres of `G` are locally of finite type.) -/
theorem locallyQuasiFinite_tfae (hN : IsPullback i (toUnit N) u η[H]) :
    [LocallyQuasiFinite u.left, ∀ s, LocallyQuasiFinite (fibreMap u s).left,
      LocallyQuasiFinite N.hom, ∀ s, _root_.IsDiscrete (N.hom ⁻¹' {s})].TFAE := by
  tfae_have 1 ↔ 3 := GroupScheme.locallyQuasiFinite_iff_kernel hN
  tfae_have 1 → 2 := fun _ s ↦
    MorphismProperty.of_isPullback (P := @LocallyQuasiFinite) (isPullback_fibreMap u s) ‹_›
  tfae_have 2 → 1 := fun h ↦ locallyQuasiFinite_of_forall _ fun x ↦
    (quasiFiniteAt_iff u x).mpr (h _)
  tfae_have 3 ↔ 4 := by
    have : LocallyOfFiniteType N.hom := GroupScheme.kernel_of_prop @LocallyOfFiniteType hN ‹_›
    exact locallyQuasiFinite_iff_isDiscrete_preimage_singleton
  tfae_finish

end QuasiFinite

section Unramified

/-- A section of an unramified morphism is an open immersion. -/
lemma isOpenImmersion_of_section {X Y : Scheme.{u}} (p : X ⟶ Y) [FormallyUnramified p]
    [LocallyOfFiniteType p] (s : Y ⟶ X) (hs : s ≫ p = 𝟙 Y) : IsOpenImmersion s := by
  have h1 : Etale (s ≫ p) := by rw [hs]; infer_instance
  have h2 : Etale s := Etale.of_comp s p
  have h3 : IsSplitMono s := ⟨⟨p, hs⟩⟩
  infer_instance

variable (G) in
/-- VI_B 2.7, for `G` locally of finite type over `S`: the following conditions are equivalent.

* (i) `G` is unramified over `S` at the points of the unit section;
* (ii) the unit section is an open immersion;
* (iii) the fibres of `G` are unramified;
* (iv) `G` is unramified over `S`. -/
theorem unramified_tfae [LocallyOfFiniteType G.hom] :
    [∀ s, UnramifiedAt G.hom ((η[G] : 𝟙_ (Over S) ⟶ G).left s),
      IsOpenImmersion (η[G] : 𝟙_ (Over S) ⟶ G).left, ∀ s, Unramified (fibre G s).hom,
      Unramified G.hom].TFAE := by
  have := isMonHom_toUnit' G
  have e : (toUnit G).left = G.hom := toUnit_left_eq G
  have hft : LocallyOfFiniteType (toUnit G).left := e ▸ ‹_›
  tfae_have 4 → 1 := fun h s ↦ Unramified.unramifiedAt _
  tfae_have 1 → 4 := by
    refine fun h ↦ ⟨fun x ↦ ?_⟩
    have h1 := unramifiedAt_of_hom_eq (toUnit G) (hom_one' (G := G) (G.hom x))
      (by rw [e]; exact h (G.hom x))
    rwa [e] at h1
  tfae_have 4 → 3 := fun h s ↦ ⟨fun y ↦ (unramifiedAt_iff_of_isPullback
    (IsPullback.of_hasPullback G.hom (S.fromSpecResidueField s)) y).mp (Unramified.unramifiedAt _)⟩
  tfae_have 3 → 4 := by
    refine fun h ↦ ⟨fun x ↦ ?_⟩
    obtain ⟨y, hy⟩ := exists_fibreFst_eq G x
    have h1 := (unramifiedAt_iff_of_isPullback
      (IsPullback.of_hasPullback G.hom (S.fromSpecResidueField (G.hom x))) y).mpr
      ((h (G.hom x)).unramifiedAt y)
    rwa [show (pullback.fst G.hom (S.fromSpecResidueField (G.hom x))).base y = x from hy] at h1
  tfae_have 4 → 2 := by
    intro h
    obtain ⟨h1, h2⟩ := (unramified_iff_locallyOfFiniteType_and_formallyUnramified G.hom).mp h
    exact isOpenImmersion_of_section G.hom _ (Over.w η[G])
  tfae_have 2 → 4 := by
    intro h
    refine (unramified_iff_locallyOfFiniteType_and_formallyUnramified G.hom).mpr ⟨inferInstance, ?_⟩
    have h1 : IsPullback (lift (𝟙 G) (𝟙 G)).left (toUnit G).left _
        (η[G] : 𝟙_ (Over S) ⟶ G).left :=
      (GrpObj.diagonal_isPullback_inv_mul G).map (Over.forget S)
    have h2 : IsOpenImmersion (lift (𝟙 G) (𝟙 G)).left := MorphismProperty.of_isPullback h1.flip h
    have h3 : IsOpenImmersion (pullback.diagonal G.hom) := h2
    infer_instance
  tfae_finish

variable [LocallyOfFiniteType u.left] {N : Over S} {i : N ⟶ G}

/-- VI_B 2.8 b), (v) ⇔ (vi) ⇔ (vii): let `u` be locally of finite type, with kernel `N`. Then `u` is
unramified iff its fibres are, iff its kernel is. (SGA: `u` locally of finite presentation, and the
fibres of `G` locally of finite type.) -/
theorem unramified_kernel_tfae (hN : IsPullback i (toUnit N) u η[H]) :
    [Unramified u.left, ∀ s, Unramified (fibreMap u s).left, Unramified N.hom].TFAE := by
  tfae_have 1 ↔ 3 := GroupScheme.unramified_iff_kernel hN
  tfae_have 1 → 2 := fun _ s ↦ ⟨fun y ↦
    (unramifiedAt_iff_of_isPullback (isPullback_fibreMap u s) y).mp (Unramified.unramifiedAt _)⟩
  tfae_have 2 → 1 := fun h ↦ ⟨fun x ↦ (unramifiedAt_iff u x).mpr (h _)⟩
  tfae_finish

/-- VI_B 2.8 b), (vii) ⇔ (viii): the kernel `N` of `u` is unramified iff its unit section is an open
immersion. -/
theorem unramified_kernel_iff_isOpenImmersion [GrpObj N] [IsMonHom i]
    (hN : IsPullback i (toUnit N) u η[H]) :
    Unramified N.hom ↔ IsOpenImmersion (η[N] : 𝟙_ (Over S) ⟶ N).left := by
  have h : LocallyOfFiniteType N.hom := kernel_of_prop @LocallyOfFiniteType hN ‹_›
  exact (unramified_tfae N).out 4 2

/-- IX 6.3, for a homomorphism, the unramified case: if `u` is unramified at the unit point over
`s`, it is unramified at all the points over some open neighbourhood of `s`. -/
theorem exists_open_unramifiedAt (s : S)
    (h : UnramifiedAt u.left ((η[G] : 𝟙_ (Over S) ⟶ G).left s)) :
    ∃ U : S.Opens, s ∈ U ∧ ∀ x : G.left, G.hom x ∈ U → UnramifiedAt u.left x := by
  refine ⟨⟨_, isOpen_setOf_unramified u⟩, ?_, fun x hx ↦ (unramifiedAt_iff u x).2 hx⟩
  have := (unramifiedAt_iff u _).1 h
  rwa [hom_one'] at this

variable (G) in
/-- **IX 6.3**: let `K` be a group scheme locally of finite type over `S` (SGA: of finite
presentation) whose fibre over `s` is quasi-finite (resp. unramified) at the unit. Then `K` is
locally quasi-finite (resp. unramified) at every point over an open neighbourhood of `s`. -/
theorem exists_open_quasiFiniteAt_and_unramifiedAt_of_unit [LocallyOfFiniteType G.hom] (s : S) :
    (quasiFiniteAt G.hom ((η[G] : 𝟙_ (Over S) ⟶ G).left s) →
      ∃ U : S.Opens, s ∈ U ∧ ∀ x : G.left, G.hom x ∈ U → quasiFiniteAt G.hom x) ∧
    (UnramifiedAt G.hom ((η[G] : 𝟙_ (Over S) ⟶ G).left s) →
      ∃ U : S.Opens, s ∈ U ∧ ∀ x : G.left, G.hom x ∈ U → UnramifiedAt G.hom x) := by
  have := isMonHom_toUnit' G
  have e : (toUnit G).left = G.hom := toUnit_left_eq G
  have : LocallyOfFiniteType (toUnit G).left := e ▸ ‹_›
  constructor
  · intro h
    rw [← e] at h ⊢
    exact exists_open_quasiFiniteAt (toUnit G) s h
  · intro h
    rw [← e] at h ⊢
    exact exists_open_unramifiedAt (toUnit G) s h

end Unramified

end SGA.SGA3.ExposeVIB
