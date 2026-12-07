/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeIX.OverField
import SGA.SGA3.ExposeIX.RigiditySeparated
import SGA.SGA3.ExposeVIB.Sections

/-!
# SGA 3, Exposé IX, 6.5–6.7: monomorphisms of groups of multiplicative type

Let `u : H ⟶ G` be a homomorphism of group schemes over `S`, with `H` of multiplicative type and of finite type, and let `K ⊆ H` be a
subgroup scheme.

* `isIso_hom_of_powerTorsion`: if `K` has no points of order `n` for all `n > 0`, then `K` is trivial.
* `exists_opens_trivial_subgroup`: 6.5. If `K` is closed and `K_s` is trivial, then `K` is trivial over a neighbourhood of `s`.
* `exists_opens_monoOver`: 6.6. If `G` is separated and `u_s` is a monomorphism, so is `u` over a neighbourhood of `s`.
* `monoOver_of_forall_fibre`: 6.7. If all `u_s` are monomorphisms, so is `u`.

SGA assumes that `S` is locally noetherian or that `K` (or `G`) is of finite presentation. This is not needed. Our proof does not use 6.1–6.4:
the part of `K` killed by `n` is finite over `S`, so it is trivial near `s` if `K_s` is. Over the local ring of `s` this holds for all `n`
at the same time. A closed subgroup of `D(M)` over a field is some `D(N)`, so it is trivial if it has no points of finite order.
-/

set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open MonObj SGA.SGA3.ExposeVIII SGA.SGA3.ExposeX GroupScheme

namespace SGA.SGA3.ExposeIX

variable {S : Scheme.{u}} {H G K : Grp (Over S)}

/-- Over `P`, the group `K` has only the trivial point. -/
def IsTrivialOver (K : Grp (Over S)) (P : Over S) : Prop := ∀ ⦃T : Over S⦄ (_ : T ⟶ P) (x : T ⟶ K.X), x = 1

/-- Over `P`, the homomorphism `u` is a monomorphism: its kernel is trivial. -/
def MonoOver (u : H ⟶ G) (P : Over S) : Prop := ∀ ⦃T : Over S⦄ (_ : T ⟶ P) (x : T ⟶ H.X), x ≫ u.hom.hom = 1 → x = 1

/-- Over `P`, the group `K` has no points which are killed by some `n > 0`, except `1`. -/
def NoPowerTorsionOver (K : Grp (Over S)) (P : Over S) : Prop :=
  ∀ n : ℕ, 0 < n → ∀ ⦃T : Over S⦄ (_ : T ⟶ P) (x : T ⟶ K.X), x ^ n = 1 → x = 1

variable {P P' : Over S}

lemma IsTrivialOver.of_hom (h : IsTrivialOver K P) (f : P' ⟶ P) : IsTrivialOver K P' := fun _ t x ↦ h (t ≫ f) x

lemma MonoOver.of_hom {u : H ⟶ G} (h : MonoOver u P) (f : P' ⟶ P) : MonoOver u P' := fun _ t x ↦ h (t ≫ f) x

/-- A point of the base change is trivial if and only if the point of `K` is. -/
lemma isTrivialOver_baseChange_iff {S' : Scheme.{u}} (f : S' ⟶ S) :
    IsTrivialOver ((GroupScheme.baseChange f).obj K) (𝟙_ (Over S')) ↔ IsTrivialOver K (Over.mk f) := by
  constructor
  · intro h T t x
    have h1 := h (toUnit _) (leftPoints K t x)
    exact (leftPoints K t).injective (h1.trans (map_one (leftPoints K t)).symm)
  · intro h T _ x
    refine (GroupScheme.pointsMulEquiv f K.X T).injective ?_
    exact (h (Over.homMk T.hom rfl) _).trans (map_one (GroupScheme.pointsMulEquiv f K.X T)).symm

lemma IsTrivialOver.baseChange {S' : Scheme.{u}} (f : S' ⟶ S) {P : Over S'} (h : IsTrivialOver K ((Over.map f).obj P)) :
    IsTrivialOver ((GroupScheme.baseChange f).obj K) P := by
  intro T t x
  refine (GroupScheme.pointsMulEquiv f K.X T).injective ?_
  exact (h ((Over.map f).map t) _).trans (map_one (GroupScheme.pointsMulEquiv f K.X T)).symm

/-- A group is trivial if and only if its structure morphism is an isomorphism. -/
lemma isTrivialOver_unit_iff : IsTrivialOver K (𝟙_ (Over S)) ↔ IsIso K.X.hom := by
  constructor
  · intro h
    have h1 : 𝟙 K.X = toUnit K.X ≫ η[K.X] := h (toUnit _) (𝟙 K.X)
    have h2 : η[K.X] ≫ toUnit K.X = 𝟙 _ := toUnit_unique _ _
    have h3 : IsIso (toUnit K.X) := ⟨η[K.X], h1.symm, h2⟩
    have h4 : (toUnit K.X).left = K.X.hom := by simp
    rw [← h4]
    exact inferInstanceAs (IsIso ((Over.forget S).map (toUnit K.X)))
  · intro h T _ x
    have h4 : (toUnit K.X).left = K.X.hom := by simp
    have h5 : IsIso ((Over.forget S).map (toUnit K.X)) := by
      change IsIso (toUnit K.X).left
      rw [h4]
      exact h
    have h6 : IsIso (toUnit K.X) := isIso_of_reflects_iso _ (Over.forget S)
    exact (cancel_mono (toUnit K.X)).mp (toUnit_unique _ _)

/-- The monomorphisms are the homomorphisms with a trivial kernel. -/
lemma monoOver_iff_isTrivialOver {u : H ⟶ G} {i : K ⟶ H} (hi : IsKernel i u) : MonoOver u P ↔ IsTrivialOver K P := by
  have := hi.mono_hom
  constructor
  · intro h T t y
    rw [← cancel_mono i.hom.hom, h t _ (hi.comp_eq_one y), MonObj.one_comp]
  · intro h T t x hx
    obtain ⟨y, rfl⟩ := hi.exists_fac x hx
    rw [h t y, MonObj.one_comp]

/-- `u` is a monomorphism over `P` if and only if its base change to `P` is a monomorphism. -/
lemma monoOver_iff_mono {u : H ⟶ G} {P : Scheme.{u}} (f : P ⟶ S) :
    MonoOver u (Over.mk f) ↔ Mono ((GroupScheme.baseChange f).map u).hom.hom := by
  constructor
  · intro h
    refine ⟨fun {T} x y hxy ↦ ?_⟩
    have hxy' : (x * y⁻¹) ≫ ((GroupScheme.baseChange f).map u).hom.hom = 1 := by
      rw [MonObj.mul_comp, GrpObj.inv_comp, hxy, mul_inv_cancel]
    have h1 := h (Over.homMk T.hom rfl) (GroupScheme.pointsMulEquiv f H.X T (x * y⁻¹)) (by
      refine (GroupScheme.pointsMulEquiv_comp_map f u _).symm.trans ?_
      exact (congrArg (GroupScheme.pointsMulEquiv f G.X T) hxy').trans (map_one (GroupScheme.pointsMulEquiv f G.X T)))
    have h2 := (GroupScheme.pointsMulEquiv f H.X T).injective (h1.trans (map_one (GroupScheme.pointsMulEquiv f H.X T)).symm)
    exact mul_inv_eq_one.mp h2
  · intro h T t x hx
    refine (leftPoints H t).injective ?_
    refine (cancel_mono ((GroupScheme.baseChange f).map u).hom.hom).mp ?_
    refine (leftPoints_comp_map u t x).trans ?_
    rw [hx, map_one]
    refine Eq.trans ?_ (congrArg (· ≫ ((GroupScheme.baseChange f).map u).hom.hom) (map_one (leftPoints H t))).symm
    have : IsMonHom ((GroupScheme.baseChange f).map u).hom.hom := ((GroupScheme.baseChange f).map u).hom.isMonHom_hom
    exact (MonObj.one_comp ((GroupScheme.baseChange f).map u).hom.hom).symm

section Field

variable {k : Type u} [Field k] {N : Type u} [CommGroup N]

/-- Over a field, a diagonalizable group `D(N)` with `N` finitely generated, which has no points of finite order, is trivial. -/
lemma isTrivialOver_of_isSplitBy [Group.FG N] {K : Grp (Over (Spec (.of k)))} (hK : IsSplitBy K N)
    (h : NoPowerTorsionOver K (𝟙_ _)) : IsTrivialOver K (𝟙_ _) := by
  obtain ⟨e⟩ := hK
  have hN : Subsingleton N := by
    refine CommGroup.subsingleton_of_forall_range_pow fun n hn ↦ ?_
    let Q := N ⧸ (powMonoidHom n : N →* N).range
    let T : Over (Spec (.of k)) := Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k (MonoidAlgebra k Q))))
    let χ : N →* MonoidAlgebra k Q := (MonoidAlgebra.of k Q).comp (QuotientGroup.mk' _)
    let y : T ⟶ diagonalizableGroup (Spec (.of k)) N := (diagonalizableGroupPoints T).symm (specCharacter χ)
    have hy : y ^ n = 1 := by
      refine (diagonalizableGroupPoints T).injective ?_
      rw [map_pow, map_one, MulEquiv.apply_symm_apply]
      refine MonoidHom.ext fun m ↦ Units.ext ?_
      have h1 : (χ m) ^ n = 1 := by
        rw [← map_pow]
        exact (congrArg (MonoidAlgebra.of k Q) ((QuotientGroup.eq_one_iff (m ^ n)).mpr ⟨m, rfl⟩)).trans (map_one _)
      change ((Scheme.ΓSpecIso (.of (MonoidAlgebra k Q))).inv.hom (χ m)) ^ n = 1
      rw [← map_pow, h1, map_one]
    have hy' : y ≫ e.inv.hom.hom = 1 := h n hn (toUnit T) _ (by rw [← MonObj.pow_comp, hy, MonObj.one_comp])
    have hy1 : y = 1 := by
      have : Mono e.inv.hom.hom := inferInstanceAs (Mono ((Grp.forget _).mapIso e).inv)
      rw [← cancel_mono e.inv.hom.hom, hy', MonObj.one_comp]
    have hχ : specCharacter χ = 1 := by
      have := congrArg (diagonalizableGroupPoints T) hy1
      rwa [MulEquiv.apply_symm_apply, map_one] at this
    refine top_unique fun m _ ↦ ?_
    have h2 : (Scheme.ΓSpecIso (.of (MonoidAlgebra k Q))).inv.hom (χ m) = 1 := congrArg Units.val (DFunLike.congr_fun hχ m)
    have h3 : χ m = 1 := (Scheme.ΓSpecIso (.of (MonoidAlgebra k Q))).symm.commRingCatIsoToRingEquiv.injective
      (h2.trans (map_one (Scheme.ΓSpecIso (.of (MonoidAlgebra k Q))).inv.hom).symm)
    have h4 : (QuotientGroup.mk m : Q) = 1 := MonoidAlgebra.of_injective (R := k) (h3.trans (map_one (MonoidAlgebra.of k Q)).symm)
    exact (QuotientGroup.eq_one_iff m).mp h4
  intro T _ x
  have : Mono e.hom.hom.hom := inferInstanceAs (Mono ((Grp.forget _).mapIso e).hom)
  rw [← cancel_mono e.hom.hom.hom, MonObj.one_comp]
  refine (diagonalizableGroupPoints T).injective ?_
  refine MonoidHom.ext fun m ↦ ?_
  rw [Subsingleton.elim m 1, map_one, map_one]

end Field

section Torsion

variable (hH : IsMultiplicativeType H) [LocallyOfFiniteType H.X.hom] (i : K ⟶ H) [IsImmersion i.hom.hom.left]

include i in
lemma locallyOfFiniteType_of_isImmersion : LocallyOfFiniteType K.X.hom := by
  rw [← Over.w i.hom.hom]
  infer_instance

include hH i in
/-- Let `K` be a subgroup scheme of a group of multiplicative type and of finite type. If `K` has no points of finite order over the fibre
at `s`, then `K_s` is trivial. -/
lemma isIso_fibre_of_noPowerTorsion (s : S) (h : NoPowerTorsionOver K (fibreOver s)) :
    IsIso (pullback.snd K.X.hom (S.fromSpecResidueField s)) := by
  obtain ⟨M, _, k, _, x, ⟨p, hp⟩, hM⟩ := hH.exists_hasType s
  have hft := locallyOfFiniteType_of_isImmersion i
  let i' := (GroupScheme.baseChange x).map i
  have hi' : IsImmersion i'.hom.hom.left :=
    MorphismProperty.of_isPullback (P := @IsImmersion) (isPullback_pullback_map_left x i.hom.hom) ‹_›
  have hcl : IsClosedImmersion i'.hom.hom.left := ExposeVIA.isClosedImmersion_of_isImmersion i'
  obtain ⟨N, _, hN⟩ := isDiagonalizable_of_isClosedImmersion hM.isDiagonalizable i'
  have : Group.FG N := IsSplitBy.fg x hN
  obtain ⟨a, ha⟩ : ∃ a : Spec (.of k) ⟶ Spec (S.residueField s), a ≫ S.fromSpecResidueField s = x := by
    subst hp
    obtain rfl : p = IsLocalRing.closedPoint k := Subsingleton.elim (α := PrimeSpectrum k) _ _
    exact ⟨_, S.descResidueField_stalkClosedPointTo_fromSpecResidueField k x⟩
  have htr : IsTrivialOver ((GroupScheme.baseChange x).obj K) (𝟙_ _) := by
    refine isTrivialOver_of_isSplitBy hN fun n hn T _ z hz ↦ ?_
    refine (GroupScheme.pointsMulEquiv x K.X T).injective ?_
    refine Eq.trans ?_ (map_one (GroupScheme.pointsMulEquiv x K.X T)).symm
    refine h n hn (Over.homMk (T.hom ≫ a) ?_) _ ?_
    · change (T.hom ≫ a) ≫ S.fromSpecResidueField s = T.hom ≫ x
      rw [Category.assoc, ha]
    · exact (map_pow (GroupScheme.pointsMulEquiv x K.X T) z n).symm.trans
        ((congrArg (GroupScheme.pointsMulEquiv x K.X T) hz).trans (map_one (GroupScheme.pointsMulEquiv x K.X T)))
  have hiso : IsIso (pullback.snd K.X.hom x) := isTrivialOver_unit_iff.mp htr
  subst ha
  have h2 : IsPullback (pullback.lift (pullback.fst K.X.hom (a ≫ S.fromSpecResidueField s))
      (pullback.snd K.X.hom (a ≫ S.fromSpecResidueField s) ≫ a) (by rw [pullback.condition, Category.assoc]))
      (pullback.snd K.X.hom (a ≫ S.fromSpecResidueField s)) (pullback.snd K.X.hom (S.fromSpecResidueField s)) a := by
    refine IsPullback.of_right ?_ (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback K.X.hom (S.fromSpecResidueField s))
    rw [pullback.lift_fst]
    exact IsPullback.of_hasPullback _ _
  refine MorphismProperty.of_isPullback_of_descendsAlong (P := MorphismProperty.isomorphisms Scheme.{u})
    (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact) h2.flip ⟨⟨?_, ?_⟩, ?_⟩ hiso
  · exact ⟨fun y ↦ ⟨IsLocalRing.closedPoint k, Subsingleton.elim (α := PrimeSpectrum (S.residueField s)) _ _⟩⟩
  · obtain ⟨φ, rfl⟩ := Spec.map_surjective a
    let := φ.hom.toAlgebra
    exact Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr (inferInstance : Module.Flat (S.residueField s) k))
  · exact inferInstanceAs (QuasiCompact a)

include hH i in
/-- Let `K` be a subgroup scheme of a group of multiplicative type and of finite type. If `K` has no points of order `n` for all `n > 0`, then
`K` is trivial. -/
theorem isTrivialOver_of_noPowerTorsion (h : NoPowerTorsionOver K (𝟙_ (Over S))) : IsTrivialOver K (𝟙_ (Over S)) := by
  have := locallyOfFiniteType_of_isImmersion i
  refine isTrivialOver_unit_iff.mpr (ExposeVIB.isIso_hom_of_fibres K.X fun s ↦ ?_)
  exact isIso_fibre_of_noPowerTorsion hH i s fun n hn T _ x hx ↦ h n hn (toUnit T) x hx

end Torsion

section Spread

/-- A group which is affine and of finite type over `S`, and trivial over `Spec 𝒪_{S,s}`, is trivial over a neighbourhood of `s`. -/
lemma exists_opens_isTrivialOver_of_stalk [LocallyOfFiniteType K.X.hom] [QuasiCompact K.X.hom] [QuasiSeparated K.X.hom] (s : S)
    (h : IsTrivialOver K (Over.mk (S.fromSpecStalk s))) : ∃ U : S.Opens, s ∈ U ∧ IsTrivialOver K (Over.mk U.ι) := by
  let e : S ⟶ K.X.left := (η[K.X]).left
  have he : e ≫ K.X.hom = 𝟙 S := Over.w η[K.X]
  have : LocallyOfFinitePresentation (e ≫ K.X.hom) := by rw [he]; infer_instance
  have hlfp : LocallyOfFinitePresentation e := locallyOfFinitePresentation_of_comp e K.X.hom
  let T : Over S := Over.mk (pullback.snd K.X.hom (S.fromSpecStalk s) ≫ S.fromSpecStalk s)
  have hT := h (Over.homMk (pullback.snd _ _) rfl) (Over.homMk (pullback.fst _ _) pullback.condition : T ⟶ K.X)
  obtain ⟨U, l, hs, -, hl⟩ := Scheme.exists_lift_preimage K.X.hom e s (toUnit T).left congr(($hT).left).symm
  refine ⟨U, hs, fun T t x ↦ ?_⟩
  have hx : Set.range x.left ⊆ Set.range (K.X.hom ⁻¹ᵁ U).ι := by
    rintro _ ⟨z, rfl⟩
    rw [Scheme.Opens.range_ι]
    change K.X.hom (x.left z) ∈ U
    rw [← Scheme.Hom.comp_apply, Over.w x, ← Over.w t]
    exact (t.left z).2
  let x' : T.left ⟶ K.X.hom ⁻¹ᵁ U := IsOpenImmersion.lift (K.X.hom ⁻¹ᵁ U).ι x.left hx
  have hx' : x' ≫ (K.X.hom ⁻¹ᵁ U).ι = x.left := IsOpenImmersion.lift_fac _ _ _
  refine Over.OverMorphism.ext ?_
  have h1 : x.left = (x' ≫ l) ≫ e := by rw [Category.assoc, hl, hx']
  have h2 : x' ≫ l = T.hom := by
    have := Over.w x
    rw [h1, Category.assoc, he, Category.comp_id] at this
    exact this
  rw [h1, h2]
  change T.hom ≫ e = (toUnit T).left ≫ e
  congr 1

end Spread

section LocalRing

open IsLocalRing

variable {R : Type u} [CommRing R] [IsLocalRing R] {H K : Grp (Over (Spec (.of R)))}

/-- A finite group scheme over a local ring, with trivial closed fibre, is trivial. -/
lemma isTrivialOver_of_isFinite [IsFinite K.X.hom] (h : IsTrivialOver K (fibreOver (closedPoint R : Spec (.of R)))) :
    IsTrivialOver K (𝟙_ _) := by
  have h1 := isTrivialOver_unit_iff.mp ((isTrivialOver_baseChange_iff ((Spec (.of R)).fromSpecResidueField (closedPoint R))).mpr h)
  obtain ⟨U, hU, hiso⟩ := ExposeVIB.exists_isIso_morphismRestrict K.X.hom (η[K.X]).left (Over.w η[K.X]) K.X.hom.isClosedMap
    (closedPoint R) ⟨⊤, trivial, by
      rw [← Scheme.topIso_hom]
      infer_instance⟩ h1
  have hU' : U = ⊤ := top_unique fun x _ ↦ (specializes_closedPoint x).mem_open U.2 hU
  subst hU'
  refine isTrivialOver_unit_iff.mpr ?_
  exact (IsZariskiLocalAtTarget.iff_of_iSup_eq_top (P := MorphismProperty.isomorphisms Scheme.{u}) (fun _ : Unit ↦ (⊤ : (Spec (.of R)).Opens))
    (by simp)).mpr fun _ ↦ hiso

/-- IX.6.5 over a local ring: a closed subgroup of a group of multiplicative type and of finite type, whose closed fibre is trivial, is
trivial. -/
theorem isTrivialOver_of_closedPoint (hH : IsMultiplicativeType H) [LocallyOfFiniteType H.X.hom] (i : K ⟶ H)
    [IsClosedImmersion i.hom.hom.left] (h : IsTrivialOver K (fibreOver (closedPoint R : Spec (.of R)))) : IsTrivialOver K (𝟙_ _) := by
  have := hH.isCommMonObj
  have := hH.isAffineHom
  refine isTrivialOver_of_noPowerTorsion hH i fun n hn T t x hx ↦ ?_
  obtain ⟨N, j, hN⟩ := exists_isKernel (powHom H n)
  have hN' : IsPullback j.hom.hom (toUnit N.X) ((𝟙 H.X) ^ n) η[H.X] := by
    rw [← powHom_hom_hom]
    exact hN
  have hfin : IsFinite N.X.hom := hH.isFinite_of_isPullback_pow hn hN'
  -- the intersection of `K` and of the kernel `N` of `x ↦ x ^ n`
  let L : Grp (Over (Spec (.of R))) := pullback i j
  let a : L ⟶ K := pullback.fst i j
  let b : L ⟶ N := pullback.snd i j
  have hsq : IsPullback a.hom.hom b.hom.hom i.hom.hom j.hom.hom := (IsPullback.of_hasPullback i j).map (Grp.forget _)
  have hsql : IsPullback a.hom.hom.left b.hom.hom.left i.hom.hom.left j.hom.hom.left := hsq.map (Over.forget _)
  have hb : IsClosedImmersion b.hom.hom.left := MorphismProperty.of_isPullback (P := @IsClosedImmersion) hsql ‹_›
  have hfin' : IsFinite L.X.hom := by
    rw [← Over.w b.hom.hom]
    infer_instance
  have : Mono a.hom.hom := by
    have := hN.mono_hom
    refine ⟨fun {Z} y z hyz ↦ hsq.hom_ext hyz ?_⟩
    rw [← cancel_mono j.hom.hom, Category.assoc, Category.assoc, ← hsq.w, ← Category.assoc, hyz, Category.assoc]
  have hL : IsTrivialOver L (𝟙_ _) := isTrivialOver_of_isFinite fun T t y ↦ by
    exact (cancel_mono a.hom.hom).mp ((h t (y ≫ a.hom.hom)).trans (MonObj.one_comp a.hom.hom).symm)
  obtain ⟨y, hy⟩ := hN.exists_fac (x ≫ i.hom.hom) (by
    rw [powHom_hom_hom, MonObj.comp_pow, Category.comp_id, ← MonObj.pow_comp, hx, MonObj.one_comp])
  have h1 : hsq.lift x y hy.symm = 1 := hL t _
  rw [← hsq.lift_fst x y hy.symm, h1, MonObj.one_comp]

end LocalRing

section Global

/-- The fibre of `P` at `p` maps to the fibre of `S` at the image of `p`. -/
lemma nonempty_fibre_hom (P : Over S) (p : P.left) {s : S} (h : P.hom p = s) :
    Nonempty (Over.mk (P.left.fromSpecResidueField p ≫ P.hom) ⟶ fibreOver s) := by
  subst h
  exact ⟨Over.homMk (Spec.map (P.hom.residueFieldMap p)) (P.hom.SpecMap_residueFieldMap_fromSpecResidueField p)⟩

/-- The closed fibre of `Spec 𝒪_{S,s}` maps to the fibre of `S` at `s`. -/
lemma nonempty_closedFibre_hom (s : S) : Nonempty ((Over.map (S.fromSpecStalk s)).obj
    (fibreOver (IsLocalRing.closedPoint (S.presheaf.stalk s) : Spec (S.presheaf.stalk s))) ⟶ fibreOver s) :=
  nonempty_fibre_hom (Over.mk (S.fromSpecStalk s)) (IsLocalRing.closedPoint (S.presheaf.stalk s)) S.fromSpecStalk_closedPoint

/-- IX.6.5: let `K` be a closed subgroup of a group of multiplicative type and of finite type `H`. If `K_s` is trivial, then `K` is trivial
over a neighbourhood of `s`. (SGA: `K` is of finite presentation over `S`.) -/
theorem exists_opens_isTrivialOver (hH : IsMultiplicativeType H) [LocallyOfFiniteType H.X.hom] (i : K ⟶ H)
    [IsClosedImmersion i.hom.hom.left] (s : S) (h : IsTrivialOver K (fibreOver s)) :
    ∃ U : S.Opens, s ∈ U ∧ IsTrivialOver K (Over.mk U.ι) := by
  have := hH.isAffineHom
  have := locallyOfFiniteType_of_isImmersion i
  have haff : IsAffineHom K.X.hom := by
    rw [← Over.w i.hom.hom]
    infer_instance
  refine exists_opens_isTrivialOver_of_stalk s ?_
  let f : Spec (.of (S.presheaf.stalk s)) ⟶ S := S.fromSpecStalk s
  refine (isTrivialOver_baseChange_iff f).mp ?_
  have h1 : IsClosedImmersion ((GroupScheme.baseChange f).map i).hom.hom.left :=
    MorphismProperty.of_isPullback (P := @IsClosedImmersion) (isPullback_pullback_map_left f i.hom.hom) ‹_›
  have h2 : LocallyOfFiniteType ((GroupScheme.baseChange f).obj H).X.hom := inferInstanceAs (LocallyOfFiniteType (pullback.snd H.X.hom f))
  obtain ⟨c⟩ := nonempty_closedFibre_hom s
  exact isTrivialOver_of_closedPoint (hH.baseChange f) ((GroupScheme.baseChange f).map i) ((h.of_hom c).baseChange f)

variable {u : H ⟶ G}

/-- IX.6.6: let `u : H ⟶ G` be a homomorphism, with `H` of multiplicative type and of finite type and `G` separated. If `u_s` is a
monomorphism, then `u` is a monomorphism over a neighbourhood of `s`. (SGA: `S` is locally noetherian, or `G` is locally of finite
presentation.) -/
theorem exists_opens_monoOver (hH : IsMultiplicativeType H) [LocallyOfFiniteType H.X.hom] [IsSeparated G.X.hom] (s : S)
    (h : MonoOver u (fibreOver s)) : ∃ U : S.Opens, s ∈ U ∧ MonoOver u (Over.mk U.ι) := by
  obtain ⟨K, i, hi⟩ := exists_isKernel u
  have := isClosedImmersion_of_isKernel hi
  obtain ⟨U, hs, hU⟩ := exists_opens_isTrivialOver hH i s ((monoOver_iff_isTrivialOver hi).mp h)
  exact ⟨U, hs, (monoOver_iff_isTrivialOver hi).mpr hU⟩

/-- The kernel of a homomorphism is an immersion. -/
lemma isImmersion_of_isKernel {i : K ⟶ H} (hi : IsKernel i u) : IsImmersion i.hom.hom.left := by
  have h1 : IsImmersion (η[G.X]).left := by
    have : IsImmersion ((η[G.X]).left ≫ G.X.hom) := by
      rw [Over.w]
      exact inferInstanceAs (IsImmersion (𝟙 S))
    exact IsImmersion.of_comp _ G.X.hom
  exact MorphismProperty.of_isPullback (P := @IsImmersion) (hi.map (Over.forget S)).flip h1

/-- IX.6.7: let `u : H ⟶ G` be a homomorphism, with `H` locally of finite type. If all the `u_s` are monomorphisms, then `u` is a
monomorphism. (SGA: `H` is of multiplicative type and of finite type, and `S` is locally noetherian or `G` is locally of finite
presentation.) -/
theorem monoOver_of_forall_fibre [LocallyOfFiniteType H.X.hom] (h : ∀ s : S, MonoOver u (fibreOver s)) :
    MonoOver u (𝟙_ (Over S)) := by
  obtain ⟨K, i, hi⟩ := exists_isKernel u
  have := isImmersion_of_isKernel hi
  have := locallyOfFiniteType_of_isImmersion i
  refine (monoOver_iff_isTrivialOver hi).mpr (isTrivialOver_unit_iff.mpr (ExposeVIB.isIso_hom_of_fibres K.X fun s ↦ ?_))
  exact isTrivialOver_unit_iff.mp ((isTrivialOver_baseChange_iff _).mpr ((monoOver_iff_isTrivialOver hi).mp (h s)))

/-- A homomorphism from a group of multiplicative type and of finite type is a monomorphism if its kernel has no points of finite order.
(SGA uses this kind of argument in the proofs of 4.9 and 6.4.) -/
theorem monoOver_of_forall_pow (hH : IsMultiplicativeType H) [LocallyOfFiniteType H.X.hom]
    (h : ∀ n : ℕ, 0 < n → ∀ ⦃T : Over S⦄ (x : T ⟶ H.X), x ^ n = 1 → x ≫ u.hom.hom = 1 → x = 1) : MonoOver u (𝟙_ (Over S)) := by
  obtain ⟨K, i, hi⟩ := exists_isKernel u
  have := isImmersion_of_isKernel hi
  have := hi.mono_hom
  refine (monoOver_iff_isTrivialOver hi).mpr (isTrivialOver_of_noPowerTorsion hH i fun n hn T _ x hx ↦ ?_)
  rw [← cancel_mono i.hom.hom, MonObj.one_comp]
  exact h n hn _ (by rw [← MonObj.pow_comp, hx, MonObj.one_comp]) (hi.comp_eq_one x)

end Global

end SGA.SGA3.ExposeIX
