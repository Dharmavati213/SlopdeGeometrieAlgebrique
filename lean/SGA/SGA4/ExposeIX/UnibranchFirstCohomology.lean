/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA4.ExposeIX.ConstantSheafFirstCohomology
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ConstantSheafPushforwardNormal

/-!
# SGA 4, Exposé IX, 3.6 (ii): `H¹(X, ℤ) = 0`

Let `X` be irreducible, and suppose that every étale `X`-scheme is locally irreducible (for example, `X` is integral and
normal). If the group `A` has no torsion, then `H¹(X, A) = 0` for the constant sheaf `A`
(`subsingleton_sheafH_one_constantSheaf`).

The proof: an irreducible étale `X`-scheme has exactly one point over the generic point of `X`. So a locally constant
function on the generic fibre extends to exactly one locally constant function. Hence `A` is the direct image of the
constant sheaf `A` on the generic point, and part (i) applies.
-/

universe u

open CategoryTheory Limits CategoryTheory.Abelian AlgebraicGeometry Opposite

namespace SGA.SGA4.ExposeIX

section Topology

variable {X T : Scheme.{u}} [IrreducibleSpace X] (h : T ⟶ X) [Etale h]

/-- A non-empty open part of an étale `X`-scheme has a point over the generic point of the irreducible scheme `X`. -/
theorem exists_mem_eq_genericPoint (U : T.Opens) (hU : (U : Set T).Nonempty) :
    ∃ z ∈ U, h z = genericPoint X := by
  have hopen : IsOpen (h '' (U : Set T)) := h.isOpenMap _ U.isOpen
  obtain ⟨z, hz, hz'⟩ := ((genericPoint_spec X).mem_open_set_iff hopen).2
    (by simpa using hU.image h)
  exact ⟨z, hz, hz'⟩

/-- An irreducible open part of an étale `X`-scheme has at most one point over the generic point of the irreducible
scheme `X`. -/
theorem eq_of_eq_genericPoint (U : T.Opens) (hU : IsIrreducible (U : Set T)) {z z' : T} (hz : z ∈ U) (hz' : z' ∈ U)
    (e : h z = genericPoint X) (e' : h z' = genericPoint X) : z = z' := by
  have hqf : LocallyQuasiFinite h := inferInstance
  let ζ : T := hU.genericPoint
  have hζ : ∀ w ∈ U, ζ ⤳ w := fun w hw =>
    specializes_iff_mem_closure.2 (by
      have h1 : closure ({ζ} : Set T) = closure (U : Set T) := hU.isGenericPoint_genericPoint_closure
      rw [h1]
      exact subset_closure hw)
  have key : ∀ w ∈ U, h w = genericPoint X → ζ = w := by
    intro w hw hw'
    have h1 : h ζ = genericPoint X := by
      have h2 : h ζ ⤳ genericPoint X := by
        rw [← hw']
        exact (hζ w hw).map h.continuous
      exact (h2.antisymm ((genericPoint_spec X).specializes (Set.mem_univ _))).eq
    have hd := h.isDiscrete_preimage_singleton (genericPoint X)
    have hd' : DiscreteTopology (h ⁻¹' {genericPoint X}) := hd.to_subtype
    have h3 : (⟨ζ, h1⟩ : h ⁻¹' {genericPoint X}) ⤳ ⟨w, hw'⟩ := (subtype_specializes_iff _ _).2 (hζ w hw)
    exact congrArg Subtype.val h3.eq
  rw [← key z hz e, ← key z' hz' e']

end Topology

section Bijective

variable {X T : Scheme.{u}} [IrreducibleSpace X] (h : T ⟶ X) [Etale h] (A : Type (u + 1))

/-- Let `X` be irreducible with generic point `η`, and `T` an étale `X`-scheme in which every point has an irreducible open
neighbourhood. Then a locally constant function on the fibre `T_η` extends to exactly one locally constant function on
`T`. -/
theorem bijective_comap_fiber (hT : ∀ t : T, ∃ U : T.Opens, t ∈ U ∧ IsIrreducible (U : Set T)) :
    Function.Bijective (fun f : LocallyConstant T A =>
      f.comap (⟨(h.fiberι (genericPoint X)).base, (h.fiberι (genericPoint X)).continuous⟩ :
        C(h.fiber (genericPoint X), T))) := by
  choose U hU hUi using hT
  -- the point of the fibre in `U t`
  have hz : ∀ t, ∃ z : h.fiber (genericPoint X), h.fiberι (genericPoint X) z ∈ U t := by
    intro t
    obtain ⟨w, hw, hw'⟩ := exists_mem_eq_genericPoint h (U t) ⟨t, hU t⟩
    have : w ∈ Set.range (h.fiberι (genericPoint X)) := by
      rw [Scheme.Hom.range_fiberι]
      exact hw'
    obtain ⟨z, rfl⟩ := this
    exact ⟨z, hw⟩
  choose z hzU using hz
  have hgen : ∀ y : h.fiber (genericPoint X), h (h.fiberι (genericPoint X) y) = genericPoint X := by
    intro y
    have : h.fiberι (genericPoint X) y ∈ Set.range (h.fiberι (genericPoint X)) := ⟨y, rfl⟩
    rw [Scheme.Hom.range_fiberι] at this
    exact this
  have hinj : Function.Injective (h.fiberι (genericPoint X)) :=
    (Scheme.Hom.isEmbedding (h.fiberι (genericPoint X))).injective
  have huniq : ∀ t (y : h.fiber (genericPoint X)), h.fiberι (genericPoint X) y ∈ U t → y = z t := by
    intro t y hy
    exact hinj (eq_of_eq_genericPoint h (U t) (hUi t) hy (hzU t) (hgen y) (hgen _))
  constructor
  · intro f g hfg
    refine LocallyConstant.ext fun t => ?_
    have hf : f t = f (h.fiberι (genericPoint X) (z t)) :=
      f.isLocallyConstant.apply_eq_of_isPreconnected (hUi t).isPreirreducible.isPreconnected (hU t) (hzU t)
    have hg : g t = g (h.fiberι (genericPoint X) (z t)) :=
      g.isLocallyConstant.apply_eq_of_isPreconnected (hUi t).isPreirreducible.isPreconnected (hU t) (hzU t)
    rw [hf, hg]
    exact congrArg (fun k : LocallyConstant (h.fiber (genericPoint X)) A => k (z t)) hfg
  · intro s
    have hloc : IsLocallyConstant fun t => s (z t) := by
      rw [IsLocallyConstant.iff_exists_open]
      intro t
      refine ⟨U t, (U t).isOpen, hU t, fun t' ht' => ?_⟩
      -- a point of the fibre in `U t ∩ U t'`
      obtain ⟨w, hw, hw'⟩ := exists_mem_eq_genericPoint h (U t ⊓ U t') ⟨t', ht', hU t'⟩
      have : w ∈ Set.range (h.fiberι (genericPoint X)) := by
        rw [Scheme.Hom.range_fiberι]
        exact hw'
      obtain ⟨y, rfl⟩ := this
      rw [← huniq t y hw.1, ← huniq t' y hw.2]
    refine ⟨⟨fun t => s (z t), hloc⟩, LocallyConstant.ext fun y => ?_⟩
    exact congrArg s (huniq _ y (hU _)).symm

end Bijective

/-! ### The comparison with the direct image -/

section Comparison

variable (X : Scheme.{u}) [IrreducibleSpace X] (A : Type (u + 1)) [AddCommGroup A]

/-- The map from the constant sheaf `A` on `X` to the direct image of the constant sheaf `A` on the generic point. -/
noncomputable def toGenericPushforward : locallyConstantSheaf X A ⟶
    (Scheme.etalePushforwardAb (X.fromSpecResidueField (genericPoint X))).obj
      (locallyConstantSheaf (Spec (X.residueField (genericPoint X))) A) :=
  ⟨{ app := fun T => AddCommGrpCat.ofHom
      { toFun := fun f : LocallyConstant T.unop.left A =>
          f.comap (⟨(pullback.fst T.unop.hom (X.fromSpecResidueField (genericPoint X))).base,
            (pullback.fst T.unop.hom (X.fromSpecResidueField (genericPoint X))).continuous⟩ : C(_, _))
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
     naturality := fun T T' g => by
        ext f
        have h : ((Stacks.EtaleCohomology.smallEtaleBaseChange
            (X.fromSpecResidueField (genericPoint X))).map g.unop).left ≫
              pullback.fst T.unop.hom (X.fromSpecResidueField (genericPoint X)) =
            pullback.fst T'.unop.hom (X.fromSpecResidueField (genericPoint X)) ≫ g.unop.left :=
          pullback.lift_fst _ _ _
        let f' : LocallyConstant T.unop.left A := f
        refine LocallyConstant.ext fun y => congrArg f' ?_
        exact (congrArg (fun k => k.base y) h).symm }⟩

/-- If every étale `X`-scheme is locally irreducible, this map is an isomorphism. -/
theorem isIso_toGenericPushforward
    (hX : ∀ (T : X.Etale) (t : T.left), ∃ U : T.left.Opens, t ∈ U ∧ IsIrreducible (U : Set T.left)) :
    IsIso (toGenericPushforward X A) := by
  have h1 : IsIso (toGenericPushforward X A).hom := by
    rw [NatTrans.isIso_iff_isIso_app]
    intro T
    have hT : Etale T.unop.hom := T.unop.prop
    rw [ConcreteCategory.isIso_iff_bijective]
    exact bijective_comap_fiber (show T.unop.left ⟶ X from T.unop.hom) A (hX T.unop)
  exact @Functor.FullyFaithful.isIso_of_isIso_map _ _ _ _ _ (fullyFaithfulSheafToPresheaf _ _) _ _
    (toGenericPushforward X A) h1

variable {A} in
/-- IX.3.6 (ii): let `X` be an irreducible scheme such that every étale `X`-scheme is locally irreducible. If `A` has no
torsion, then `H¹(X, A) = 0` for the constant sheaf `A`. SGA prints `H^i` for `H¹`. SGA: `A = ℤ`, and the hypothesis is
that the strict localizations of `X` are irreducible. -/
theorem subsingleton_sheafH_one_constantSheaf
    (hX : ∀ (T : X.Etale) (t : T.left), ∃ U : T.left.Opens, t ∈ U ∧ IsIrreducible (U : Set T.left))
    (hA : ∀ n : ℕ, 0 < n → Function.Injective fun a : A => n • a) :
    Subsingleton (Sheaf.H.{u + 1} ((constantSheaf X.smallEtaleTopology
      AddCommGrpCat.{u + 1}).obj (AddCommGrpCat.of A)) 1) := by
  have h1 := subsingleton_sheafH_one_pushforward_constantSheaf X (genericPoint X) hA
  have h2 := isIso_toGenericPushforward X A hX
  let e : (constantSheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}).obj (AddCommGrpCat.of A) ≅
      (Scheme.etalePushforwardAb (X.fromSpecResidueField (genericPoint X))).obj
        ((constantSheaf (Spec (X.residueField (genericPoint X))).smallEtaleTopology
          AddCommGrpCat.{u + 1}).obj (AddCommGrpCat.of A)) :=
    constantSheafIsoLocallyConstant X A ≪≫ asIso (toGenericPushforward X A) ≪≫
      (Scheme.etalePushforwardAb (X.fromSpecResidueField (genericPoint X))).mapIso
        (constantSheafIsoLocallyConstant (Spec (X.residueField (genericPoint X))) A).symm
  refine subsingleton_of_forall_eq 0 fun x => ?_
  have h3 : x.comp (Ext.mk₀ e.hom) (add_zero 1) = 0 := h1.elim _ _
  have h4 : (x.comp (Ext.mk₀ e.hom) (add_zero 1)).comp (Ext.mk₀ e.inv) (add_zero 1) = x := by
    rw [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, Iso.hom_inv_id, Ext.comp_mk₀_id]
  rw [← h4, h3, Ext.zero_comp]

omit [IrreducibleSpace X] in
variable {A} in
/-- IX.3.6 (ii) for an integral normal scheme: `H¹(X, A) = 0` for the constant sheaf `A`, if `A` has no torsion. -/
theorem subsingleton_sheafH_one_constantSheaf_of_isNormal [IsIntegral X] [IsNormal X]
    (hA : ∀ n : ℕ, 0 < n → Function.Injective fun a : A => n • a) :
    Subsingleton (Sheaf.H.{u + 1} ((constantSheaf X.smallEtaleTopology
      AddCommGrpCat.{u + 1}).obj (AddCommGrpCat.of A)) 1) := by
  refine subsingleton_sheafH_one_constantSheaf X (fun T t => ?_) hA
  have hT : Etale T.hom := T.prop
  obtain ⟨W, g, hg, hW, w, hw⟩ := Stacks.EtaleCohomology.exists_isIntegral_open_of_etale (X := X) (Y := T.left) T.hom t
  refine ⟨g.opensRange, ⟨w, hw⟩, ?_⟩
  have h : IsIrreducible (Set.range g) := by
    rw [← Set.image_univ]
    exact (IrreducibleSpace.isIrreducible_univ W).image _ g.continuous.continuousOn
  exact h

end Comparison

end SGA.SGA4.ExposeIX
