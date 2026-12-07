/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA2.ExposeXIV.DimensionFunction
import StacksFrontier.RingTheory.Serre.LocalizationDepthCodimension

/-!
# SGA 2, Exposé XIV, 2.2: the function `δ_T` and flat base change

Let `f : X → S` be locally of finite type, `T` a subset of `S`, and `x` a point of `X` over `s`. Put
`δ_T(x) = deg.tr. k(x)/k(s) + codim(T ∩ Y, Y)`, where `Y` is the closure of `s` (`pointDeltaAlong`).

Let `X'` be the fibre product of `X` and a flat `S`-scheme `S'`, with `h : X' → X`. Let `x'` lie over `x` and `s'`.

* `ringKrullDim_fiber_add_pointTrdeg_eq`: the dimension at `x'` of the fibre of `h`, plus the transcendence degree
  of `x'` over `s'`, is the dimension at `s'` of the fibre of `g : S' → S`, plus the transcendence degree of `x`
  over `s`.
* `pointDeltaAlong_le` (XIV.2.2.1, corrected): `δ_T(x) ≤ δ_{T'}(x') + dim h⁻¹(x)`, if the part of `S'` over the closure of `s`
  satisfies a condition on dimensions at the points of `T'`.
* `pointDeltaAlong_le_of_equidimensional`: the condition holds if this part is catenary and equidimensional at these
  points.

SGA only asks that `S` and `S'` are catenary. Then the statement is false; see `notes/topics/sga2-open-items.md`.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry IsLocalRing
open scoped TensorProduct

namespace SGA.SGA2.ExposeXIV

/-! ### Dimensions of local rings and topology -/

section Topology

/-- The dimension of a local ring of `Y` only depends on the subspace `i(Y)` of `Z`, if `i : Y → Z` is an embedding. -/
theorem ringKrullDim_stalk_eq_of_isEmbedding {Y Y' Z : Scheme.{u}} (i : Y ⟶ Z) (j : Y' ⟶ Z)
    (hi : Topology.IsEmbedding i) (hj : Topology.IsEmbedding j) (hr : Set.range i = Set.range j) (y : Y) (y' : Y')
    (h : i y = j y') : ringKrullDim (Y.presheaf.stalk y) = ringKrullDim (Y'.presheaf.stalk y') := by
  rw [ringKrullDim_stalk_eq_coheight, ringKrullDim_stalk_eq_coheight]
  have hex (a : Y) : ∃ b : Y', j b = i a := by
    have : i a ∈ Set.range j := hr ▸ ⟨a, rfl⟩
    exact this
  have hex' (b : Y') : ∃ a : Y, i a = j b := by
    have : j b ∈ Set.range i := hr ▸ ⟨b, rfl⟩
    exact this
  choose p hp using hex
  choose q hq using hex'
  let e : Y ≃o Y' :=
    { toFun := p
      invFun := q
      left_inv := fun a ↦ hi.injective ((hq _).trans (hp a))
      right_inv := fun b ↦ hj.injective ((hp _).trans (hq b))
      map_rel_iff' := by
        intro a b
        change p b ⤳ p a ↔ b ⤳ a
        rw [← hj.isInducing.specializes_iff, hp, hp, hi.isInducing.specializes_iff] }
  have he : e y = y' := hj.injective ((hp y).trans h)
  rw [← he, Order.coheight_orderIso]

/-- The points of the fibre, as points of the source. -/
theorem range_fiberι_eq {Y Z : Scheme.{u}} (f : Y ⟶ Z) (z : Z) : Set.range (f.fiberι z) = f ⁻¹' {z} :=
  f.range_fiberι z

end Topology

/-! ### Dimensions of fibres -/

section Fibres

variable {X X' S S' : Scheme.{u}} {h : X' ⟶ X} {f' : X' ⟶ S'} {f : X ⟶ S} {g : S' ⟶ S}

theorem base_apply_eq (sq : IsPullback h f' f g) (x' : X') : f (h x') = g (f' x') := by
  rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, sq.w]

/-- The points of the fibre of the map `X'_{s'} → X_s`, as points of `X'`. -/
theorem range_fiber_fiberMap (sq : IsPullback h f' f g) (x' : X') :
    Set.range ((fiberMap f' h g f sq.w (f' x')).fiberι (fiberMap f' h g f sq.w (f' x') (f'.asFiber x')) ≫
      f'.fiberι (f' x')) = {z | f' z = f' x' ∧ h z = h x'} := by
  have hfib (z : f'.fiber (f' x')) : f.fiberι (g (f' x')) (fiberMap f' h g f sq.w (f' x') z) =
      h (f'.fiberι (f' x') z) := by
    rw [← Scheme.Hom.comp_apply, fiberMap_fiberι, Scheme.Hom.comp_apply]
  have hbase : f'.fiberι (f' x') (f'.asFiber x') = x' := f'.fiberι_asFiber x'
  ext z
  constructor
  · rintro ⟨w, rfl⟩
    rw [Scheme.Hom.comp_apply]
    let w' := (fiberMap f' h g f sq.w (f' x')).fiberι _ w
    have h₁ : fiberMap f' h g f sq.w (f' x') w' = fiberMap f' h g f sq.w (f' x') (f'.asFiber x') := by
      have : w' ∈ Set.range ((fiberMap f' h g f sq.w (f' x')).fiberι
        (fiberMap f' h g f sq.w (f' x') (f'.asFiber x'))) := ⟨w, rfl⟩
      rw [range_fiberι_eq] at this
      exact this
    refine ⟨?_, ?_⟩
    · have : f'.fiberι (f' x') w' ∈ Set.range (f'.fiberι (f' x')) := ⟨w', rfl⟩
      rw [range_fiberι_eq] at this
      exact this
    · rw [← hfib, h₁, hfib, hbase]
  · rintro ⟨h₁, h₂⟩
    have : z ∈ Set.range (f'.fiberι (f' x')) := by
      rw [range_fiberι_eq]
      exact h₁
    obtain ⟨w, rfl⟩ := this
    have h₃ : w ∈ Set.range ((fiberMap f' h g f sq.w (f' x')).fiberι
        (fiberMap f' h g f sq.w (f' x') (f'.asFiber x'))) := by
      rw [range_fiberι_eq]
      refine (f.fiberι (g (f' x'))).isEmbedding.injective ?_
      rw [hfib, hfib, hbase, h₂]
    obtain ⟨v, rfl⟩ := h₃
    exact ⟨v, Scheme.Hom.comp_apply _ _ _⟩

/-- The fibre of `X'_{s'} → X_s` at `x` and the fibre of `X'_x → S'_s` at `s'` have the same dimension at `x'`: they
have the same points. -/
theorem ringKrullDim_double_fiber_eq (sq : IsPullback h f' f g) (x' : X') :
    ringKrullDim (((fiberMap f' h g f sq.w (f' x')).fiber
        (fiberMap f' h g f sq.w (f' x') (f'.asFiber x'))).presheaf.stalk
          ((fiberMap f' h g f sq.w (f' x')).asFiber (f'.asFiber x'))) =
      ringKrullDim (((fiberMap h f' f g sq.w.symm (h x')).fiber
        (fiberMap h f' f g sq.w.symm (h x') (h.asFiber x'))).presheaf.stalk
          ((fiberMap h f' f g sq.w.symm (h x')).asFiber (h.asFiber x'))) := by
  refine ringKrullDim_stalk_eq_of_isEmbedding
    ((fiberMap f' h g f sq.w (f' x')).fiberι _ ≫ f'.fiberι (f' x'))
    ((fiberMap h f' f g sq.w.symm (h x')).fiberι _ ≫ h.fiberι (h x')) ?_ ?_ ?_ _ _ ?_
  · rw [Scheme.Hom.comp_base, TopCat.coe_comp]
    exact (Scheme.Hom.isEmbedding _).comp (Scheme.Hom.isEmbedding _)
  · rw [Scheme.Hom.comp_base, TopCat.coe_comp]
    exact (Scheme.Hom.isEmbedding _).comp (Scheme.Hom.isEmbedding _)
  · rw [range_fiber_fiberMap sq, range_fiber_fiberMap sq.flip]
    ext z
    exact and_comm
  · rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, Scheme.Hom.fiberι_asFiber, Scheme.Hom.fiberι_asFiber,
      Scheme.Hom.fiberι_asFiber, Scheme.Hom.fiberι_asFiber]

/-- The local rings of the fibres of a locally noetherian scheme are noetherian. -/
theorem isNoetherianRing_stalk_fiber {Y Z : Scheme.{u}} [IsLocallyNoetherian Y] (f : Y ⟶ Z) (y : Y) :
    IsNoetherianRing ((f.fiber (f y)).presheaf.stalk (f.asFiber y)) :=
  isNoetherianRing_of_ringEquiv _ (quotientStalkEquivFiberStalk f y)

/-- Let `x'` lie over `x` and `s'`, and let `s` be the image of `x`. The dimension at `x'` of the fibre of `X' → X` is the dimension at
`s'` of the fibre of `S' → S`, plus the dimension at `x'` of the fibre of `X'_{s'} → X_s`. -/
theorem ringKrullDim_fiber_eq_add (sq : IsPullback h f' f g) [IsLocallyNoetherian S'] [LocallyOfFiniteType f]
    (x' : X') :
    ringKrullDim ((h.fiber (h x')).presheaf.stalk (h.asFiber x')) =
      ringKrullDim ((g.fiber (g (f' x'))).presheaf.stalk (g.asFiber (f' x'))) +
        ringKrullDim (((fiberMap f' h g f sq.w (f' x')).fiber
          (fiberMap f' h g f sq.w (f' x') (f'.asFiber x'))).presheaf.stalk
            ((fiberMap f' h g f sq.w (f' x')).asFiber (f'.asFiber x'))) := by
  have : LocallyOfFiniteType f' := MorphismProperty.of_isPullback sq inferInstance
  have : IsLocallyNoetherian X' := LocallyOfFiniteType.isLocallyNoetherian f'
  let φ := fiberMap h f' f g sq.w.symm (h x')
  have hflat : Flat φ := by
    have hfib := isPullback_fiberToSpecResidueField_of_isPullback sq.flip (h x')
    have hSpec : Flat (Spec.map (f.residueFieldMap (h x'))) :=
      Flat.SpecMap_iff.mpr (RingHom.Flat.of_isField (Field.toIsField _) _)
    exact MorphismProperty.of_isPullback hfib.flip hSpec
  -- the dimension of the fibre of `S' → S`
  have hbase : g (f' x') = f (h x') := (base_apply_eq sq x').symm
  have hpt : φ (h.asFiber x') = (g.fiberHomeo (f (h x'))).symm ⟨f' x', hbase⟩ :=
    fiberMap_asFiber_eq sq.flip x' hbase
  have hdim : ringKrullDim ((g.fiber (f (h x'))).presheaf.stalk (φ (h.asFiber x'))) =
      ringKrullDim ((g.fiber (g (f' x'))).presheaf.stalk (g.asFiber (f' x'))) := by
    rw [hpt]
    exact ringKrullDim_stalk_fiberHomeo_symm g (f' x') (f (h x')) hbase
  -- the dimension formula for a flat local homomorphism
  let R := (g.fiber (f (h x'))).presheaf.stalk (φ (h.asFiber x'))
  let A := (h.fiber (h x')).presheaf.stalk (h.asFiber x')
  have hR : IsNoetherianRing R := by
    obtain ⟨y, hy⟩ : ∃ y : g.fiber (f (h x')), y = φ (h.asFiber x') := ⟨_, rfl⟩
    have h₁ : IsNoetherianRing ((g.fiber (f (h x'))).presheaf.stalk
        ((g.fiberHomeo (f (h x'))).symm ⟨f' x', hbase⟩)) := by
      have key : ∀ (s : S) (hs : g (f' x') = s), IsNoetherianRing
          ((g.fiber s).presheaf.stalk ((g.fiberHomeo s).symm ⟨f' x', hs⟩)) := by
        rintro _ rfl
        exact isNoetherianRing_stalk_fiber g (f' x')
      exact key _ hbase
    change IsNoetherianRing ((g.fiber (f (h x'))).presheaf.stalk (φ (h.asFiber x')))
    rw [hpt]
    exact h₁
  have hA : IsNoetherianRing A := isNoetherianRing_stalk_fiber h x'
  let _ : Algebra R A := (φ.stalkMap (h.asFiber x')).hom.toAlgebra
  have hfl : Module.Flat R A := by
    change (φ.stalkMap (h.asFiber x')).hom.Flat
    exact Flat.stalkMap φ _
  have hloc : IsLocalHom (algebraMap R A) := by
    change IsLocalHom (φ.stalkMap (h.asFiber x')).hom
    infer_instance
  have h₁ : ringKrullDim (ClosedFibre R A) =
      ringKrullDim ((φ.fiber (φ (h.asFiber x'))).presheaf.stalk (φ.asFiber (h.asFiber x'))) :=
    ringKrullDim_eq_of_ringEquiv (quotientStalkEquivFiberStalk φ (h.asFiber x'))
  rw [ringKrullDim_double_fiber_eq sq x', ← hdim, ← h₁]
  exact ringKrullDim_eq_add_ringKrullDim_closedFibre R A hfl

/-- Let `x'` lie over `x` and `s'`, and let `s` be the image of `x`. The dimension at `x'` of the fibre of `X' → X`,
plus `deg.tr. k(x')/k(s')`, is the dimension at `s'` of the fibre of `S' → S`, plus `deg.tr. k(x)/k(s)`. This is the
last step of the proof of XIV.2.2.1. -/
theorem ringKrullDim_fiber_add_pointTrdeg_eq (sq : IsPullback h f' f g) [IsLocallyNoetherian S']
    [LocallyOfFiniteType f] (x' : X') :
    ringKrullDim ((h.fiber (h x')).presheaf.stalk (h.asFiber x')) + (pointTrdeg f' x' : WithBot ℕ∞) =
      ringKrullDim ((g.fiber (g (f' x'))).presheaf.stalk (g.asFiber (f' x'))) +
        (pointTrdeg f (h x') : WithBot ℕ∞) := by
  rw [ringKrullDim_fiber_eq_add sq x', add_assoc]
  exact congrArg (_ + ·) (fiberMap_ringKrullDim_stalk_add_trdeg_eq sq x')

end Fibres

/-! ### The function `δ_T` -/

section Delta

/-- If `s` specializes to `t`, the prime ideal of the local ring at `t` that corresponds to `s`. -/
def specializationPrime {S : Scheme.{u}} {s t : S} (hst : s ⤳ t) : Ideal (S.presheaf.stalk t) :=
  (maximalIdeal (S.presheaf.stalk s)).comap (S.presheaf.stalkSpecializes hst).hom

instance {S : Scheme.{u}} {s t : S} (hst : s ⤳ t) : (specializationPrime hst).IsPrime :=
  Ideal.comap_isPrime _ _

/-- The codimension of `t` in the closure of `s`: the dimension of the local ring at `t` of this closure. -/
def closureCodim {S : Scheme.{u}} {s t : S} (hst : s ⤳ t) : WithBot ℕ∞ :=
  ringKrullDim (S.presheaf.stalk t ⧸ specializationPrime hst)

/-- **XIV.2.2**: `δ_T(x) = deg.tr. k(x)/k(s) + codim(T ∩ Y, Y)`, where `Y` is the closure of `s = f(x)`. The codimension is the
infimum of the codimensions in `Y` of the points of `T ∩ Y`; it is infinite if `T` and `Y` do not meet. -/
def pointDeltaAlong {X S : Scheme.{u}} (f : X ⟶ S) (T : Set S) (x : X) : WithBot ℕ∞ :=
  ⨅ (t : S) (_ : t ∈ T) (hst : f x ⤳ t), (pointTrdeg f x : WithBot ℕ∞) + closureCodim hst

variable {X X' S S' : Scheme.{u}} {h : X' ⟶ X} {f' : X' ⟶ S'} {f : X ⟶ S} {g : S' ⟶ S}

/-- The codimension of `g(t')` in the closure of `s` is at most the codimension of `t'` in the part of `S'` over this
closure. -/
theorem closureCodim_le [IsLocallyNoetherian S] [IsLocallyNoetherian S'] [Flat g] {s : S} {t' : S'}
    (hst : s ⤳ g t') : closureCodim hst ≤
      ringKrullDim (S'.presheaf.stalk t' ⧸ (specializationPrime hst).map (g.stalkMap t').hom) := by
  let A := S.presheaf.stalk (g t')
  let B := S'.presheaf.stalk t'
  let p : Ideal A := specializationPrime hst
  let _ : Algebra A B := (g.stalkMap t').hom.toAlgebra
  have hfl : Module.Flat A B := by
    change (g.stalkMap t').hom.Flat
    exact Flat.stalkMap g _
  have hloc : IsLocalHom (algebraMap A B) := by
    change IsLocalHom (g.stalkMap t').hom
    infer_instance
  have hff : Module.FaithfullyFlat A B := .of_flat_of_isLocalHom
  change ringKrullDim (A ⧸ p) ≤ ringKrullDim (B ⧸ p.map (algebraMap A B))
  have h₁ : ringKrullDim (B ⧸ p.map (algebraMap A B)) = ringKrullDim ((A ⧸ p) ⊗[A] B) :=
    ringKrullDim_eq_of_ringEquiv ((Algebra.TensorProduct.quotIdealMapEquivTensorQuot B p).toRingEquiv.trans
      (Algebra.TensorProduct.comm A B (A ⧸ p)).toRingEquiv)
  rw [h₁]
  exact ringKrullDim_le_of_faithfullyFlat (A ⧸ p) ((A ⧸ p) ⊗[A] B)

theorem closureCodim_congr {s s₁ t : S} (e : s = s₁) (hst : s ⤳ t) (hst₁ : s₁ ⤳ t) :
    closureCodim hst = closureCodim hst₁ := by
  subst e
  rfl

theorem specializationPrime_congr {s s₁ t : S} (e : s = s₁) (hst : s ⤳ t) (hst₁ : s₁ ⤳ t) :
    specializationPrime hst = specializationPrime hst₁ := by
  subst e
  rfl

/-- The condition of XIV.2.2.1 that SGA does not state, at a point `t'` in the closure of `s'`. Let `Y` be the inverse image in
`S'` of the closure of `g(s')`. Then `codim(t', Y) ≤ codim(t', Z) + codim(Z, Y)`, where `Z` is the closure of `s'`. (The last term is the
dimension at `s'` of the fibre of `g`.) -/
def CodimAddCondition (g : S' ⟶ S) {s' t' : S'} (hst : s' ⤳ t') : Prop :=
  ringKrullDim (S'.presheaf.stalk t' ⧸
      (specializationPrime (hst.map g.continuous)).map (g.stalkMap t').hom) ≤
    closureCodim hst + ringKrullDim ((g.fiber (g s')).presheaf.stalk (g.asFiber s'))

/-- **XIV.2.2.1**, for one point `t'`: let `x'` lie over `x` and `s'`, and let `t'` be a point in the closure of `s'`. Under the condition
`CodimAddCondition`, `δ_t(x) ≤ δ_{t'}(x') + dim h⁻¹(x)` for `t = g(t')`. -/
theorem pointTrdeg_add_closureCodim_le (sq : IsPullback h f' f g) [LocallyOfFiniteType f] [IsLocallyNoetherian S]
    [IsLocallyNoetherian S'] [Flat g] (x' : X') {t' : S'} (hst' : f' x' ⤳ t') (hc : CodimAddCondition g hst')
    (hst : f (h x') ⤳ g t') :
    (pointTrdeg f (h x') : WithBot ℕ∞) + closureCodim hst ≤
      (pointTrdeg f' x' + closureCodim hst') +
        ringKrullDim ((h.fiber (h x')).presheaf.stalk (h.asFiber x')) := by
  have h₁ : closureCodim hst ≤ closureCodim hst' +
      ringKrullDim ((g.fiber (g (f' x'))).presheaf.stalk (g.asFiber (f' x'))) :=
    (closureCodim_congr (base_apply_eq sq x') hst (hst'.map g.continuous)).trans_le ((closureCodim_le _).trans hc)
  refine (add_le_add le_rfl h₁).trans (le_of_eq ?_)
  have h₂ := ringKrullDim_fiber_add_pointTrdeg_eq sq x'
  calc _ = closureCodim hst' + (ringKrullDim ((g.fiber (g (f' x'))).presheaf.stalk (g.asFiber (f' x'))) +
          (pointTrdeg f (h x') : WithBot ℕ∞)) := by
        rw [add_comm, add_assoc]
    _ = _ := by
        rw [← h₂, add_comm (ringKrullDim _) (pointTrdeg f' x' : WithBot ℕ∞), ← add_assoc,
          add_comm (closureCodim hst')]

/-- **XIV.2.2.1**, corrected: let `S` and `S'` be locally noetherian, `f : X → S` locally of finite type, `g : S' → S` flat, `T` and `T'`
subsets with `g(T') ⊆ T`, and `x'` a point of `X'` over `x`. Then `δ_T(x) ≤ δ_{T'}(x') + dim h⁻¹(x)`, where the dimension is
taken at `x'`.

SGA supposes that `S` and `S'` are catenary. This is not enough. Here the condition is `CodimAddCondition`, at the points of `T'` in
the closure of `f'(x')`. (SGA takes `g` surjective, and `T`, `T'` closed; this is not needed.) -/
theorem pointDeltaAlong_le (sq : IsPullback h f' f g) [LocallyOfFiniteType f] [IsLocallyNoetherian S]
    [IsLocallyNoetherian S'] [Flat g] {T : Set S} {T' : Set S'} (hT : Set.MapsTo g T' T) (x' : X')
    (hc : ∀ t' ∈ T', ∀ hst' : f' x' ⤳ t', CodimAddCondition g hst') :
    pointDeltaAlong f T (h x') ≤
      pointDeltaAlong f' T' x' + ringKrullDim ((h.fiber (h x')).presheaf.stalk (h.asFiber x')) := by
  let d : WithBot ℕ∞ := ringKrullDim ((h.fiber (h x')).presheaf.stalk (h.asFiber x'))
  by_cases hne : ∃ t' ∈ T', f' x' ⤳ t'
  · -- the infimum on the right is attained
    let E : Set (WithBot ℕ∞) := {a | ∃ t' ∈ T', ∃ hst' : f' x' ⤳ t',
      a = (pointTrdeg f' x' : WithBot ℕ∞) + closureCodim hst'}
    have hE : E.Nonempty := by
      obtain ⟨t', ht', hst'⟩ := hne
      exact ⟨_, t', ht', hst', rfl⟩
    obtain ⟨_, ⟨t', ht', hst', rfl⟩, hmin⟩ := WellFounded.has_min (wellFounded_lt (α := WithBot ℕ∞)) E hE
    have h₁ : pointDeltaAlong f' T' x' = (pointTrdeg f' x' : WithBot ℕ∞) + closureCodim hst' := by
      refine le_antisymm (iInf_le_of_le t' (iInf_le_of_le ht' (iInf_le _ hst'))) ?_
      exact le_iInf fun t'' ↦ le_iInf fun ht'' ↦ le_iInf fun hst'' ↦
        not_lt.1 (hmin _ ⟨t'', ht'', hst'', rfl⟩)
    rw [h₁]
    have hst : f (h x') ⤳ g t' := by
      rw [base_apply_eq sq]
      exact hst'.map g.continuous
    exact (iInf_le_of_le (g t') (iInf_le_of_le (hT ht') (iInf_le _ hst))).trans
      (pointTrdeg_add_closureCodim_le sq x' hst' (hc t' ht' hst') hst)
  · have h₁ : pointDeltaAlong f' T' x' = ⊤ := by
      refine top_le_iff.1 (le_iInf fun t' ↦ le_iInf fun ht' ↦ le_iInf fun hst' ↦ ?_)
      exact absurd ⟨t', ht', hst'⟩ hne
    have h₂ : (0 : WithBot ℕ∞) ≤ d := ringKrullDim_nonneg_of_nontrivial
    rw [h₁]
    exact le_top.trans ((add_zero _).symm.le.trans (add_le_add le_rfl h₂))

/-! ### The condition on dimensions -/

/-- The point of the local scheme at `t` that corresponds to `s`. -/
theorem fromSpecStalk_specializationPrime {s t : S} (hst : s ⤳ t) (P : PrimeSpectrum (S.presheaf.stalk t))
    (hP : P.asIdeal = specializationPrime hst) : S.fromSpecStalk t P = s := by
  have h₁ : P = Spec.map (S.presheaf.stalkSpecializes hst) (closedPoint (S.presheaf.stalk s)) :=
    PrimeSpectrum.ext hP
  have h₂ : (Spec.map (S.presheaf.stalkSpecializes hst) ≫ S.fromSpecStalk t) (closedPoint (S.presheaf.stalk s)) = s := by
    rw [Scheme.SpecMap_stalkSpecializes_fromSpecStalk]
    exact Scheme.fromSpecStalk_closedPoint
  rw [h₁]
  exact (Scheme.Hom.comp_apply _ _ _).symm.trans h₂

/-- The prime ideals for `s'` and for its image. -/
theorem specializationPrime_map_le (g : S' ⟶ S) {s' t' : S'} (hst : s' ⤳ t') :
    (specializationPrime (hst.map g.continuous)).map (g.stalkMap t').hom ≤ specializationPrime hst := by
  refine Ideal.map_le_iff_le_comap.2 fun a ha ↦ ?_
  have h₁ := Scheme.Hom.stalkSpecializes_stalkMap_apply g s' t' hst a
  change S'.presheaf.stalkSpecializes hst (g.stalkMap t' a) ∈ maximalIdeal (S'.presheaf.stalk s')
  rw [← h₁]
  exact map_nonunit (g.stalkMap s').hom _ ha

/-- Let `R` be the local ring at `t'` of the part of `S'` over the closure of `g(s')`. The height of the prime ideal of `R` that corresponds
to `s'` is at most the dimension at `s'` of the fibre of `g`. -/
theorem height_specializationPrime_le (g : S' ⟶ S) {s' t' : S'} (hst : s' ⤳ t')
    [((specializationPrime hst).map (Ideal.Quotient.mk
      ((specializationPrime (hst.map g.continuous)).map (g.stalkMap t').hom))).IsPrime] :
    (((specializationPrime hst).map (Ideal.Quotient.mk
      ((specializationPrime (hst.map g.continuous)).map (g.stalkMap t').hom))).height : WithBot ℕ∞) ≤
        ringKrullDim ((g.fiber (g s')).presheaf.stalk (g.asFiber s')) := by
  let B := S'.presheaf.stalk t'
  let p := specializationPrime (hst.map g.continuous)
  let I := p.map (g.stalkMap t').hom
  let q := specializationPrime hst
  let Q := q.map (Ideal.Quotient.mk I)
  have hQp : Q.IsPrime := ‹_›
  have hIq : I ≤ q := specializationPrime_map_le g hst
  have hcomap : Q.comap (Ideal.Quotient.mk I) = q := by
    rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot, Ideal.mk_ker]
    exact sup_eq_left.2 hIq
  -- the points of `S'` given by the prime ideals of `R`
  let z (P : PrimeSpectrum (B ⧸ I)) : S' :=
    S'.fromSpecStalk t' (PrimeSpectrum.comap (Ideal.Quotient.mk I) P)
  have hz (P P' : PrimeSpectrum (B ⧸ I)) : z P ⤳ z P' ↔ P ≤ P' := by
    have h₁ : z P ⤳ z P' ↔ PrimeSpectrum.comap (Ideal.Quotient.mk I) P ⤳ PrimeSpectrum.comap (Ideal.Quotient.mk I) P' :=
      (S'.fromSpecStalk t').isEmbedding.isInducing.specializes_iff
    rw [h₁, (PrimeSpectrum.isClosedEmbedding_comap_of_surjective _ _
      Ideal.Quotient.mk_surjective).isInducing.specializes_iff, ← PrimeSpectrum.le_iff_specializes]
  -- the point given by `Q` is `s'`
  let Qpt : PrimeSpectrum (B ⧸ I) := ⟨Q, hQp⟩
  have hzQ : z Qpt = s' := fromSpecStalk_specializationPrime hst _ hcomap
  -- the points given by smaller prime ideals lie in the fibre
  have hzg (P : PrimeSpectrum (B ⧸ I)) (hP : P ≤ Qpt) : g (z P) = g s' := by
    have h₁ : g (z P) ⤳ g s' := by
      have := ((hz P Qpt).2 hP).map g.continuous
      rwa [hzQ] at this
    have h₂ : g s' ⤳ g (z P) := by
      let P₀ : PrimeSpectrum (S.presheaf.stalk (g t')) :=
        PrimeSpectrum.comap (g.stalkMap t').hom (PrimeSpectrum.comap (Ideal.Quotient.mk I) P)
      have h₃ : S.fromSpecStalk (g t') P₀ = g (z P) := by
        have h₄ := congr($(Scheme.SpecMap_stalkMap_fromSpecStalk (f := g) (x := t'))
          (PrimeSpectrum.comap (Ideal.Quotient.mk I) P))
        exact (Scheme.Hom.comp_apply _ _ _).symm.trans (h₄.trans (Scheme.Hom.comp_apply _ _ _))
      let p₀ : PrimeSpectrum (S.presheaf.stalk (g t')) := ⟨p, inferInstance⟩
      have h₄ : S.fromSpecStalk (g t') p₀ = g s' := fromSpecStalk_specializationPrime _ _ rfl
      have h₅ : p₀ ≤ P₀ := by
        refine Ideal.map_le_iff_le_comap.1 ?_
        change I ≤ P.asIdeal.comap (Ideal.Quotient.mk I)
        intro b hb
        rw [Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.2 hb]
        exact zero_mem _
      have h₆ : p₀ ⤳ P₀ := (PrimeSpectrum.le_iff_specializes _ _).1 h₅
      have h₇ : S.fromSpecStalk (g t') p₀ ⤳ S.fromSpecStalk (g t') P₀ := h₆.map (S.fromSpecStalk (g t')).continuous
      rwa [h₃, h₄] at h₇
    exact (h₁.antisymm h₂).eq
  -- the chain of points of the fibre
  have hheight : Q.height = Order.height Qpt := PrimeSpectrum.height_eq_orderHeight Qpt
  rw [ringKrullDim_stalk_eq_coheight, hheight, WithBot.coe_le_coe]
  refine Order.height_le_iff.2 fun c hc ↦ ?_
  have hcQ (i) : c i ≤ Qpt := (LTSeries.monotone c (Fin.le_last i)).trans hc
  let w (i : Fin (c.length + 1)) : g.fiber (g s') := (g.fiberHomeo (g s')).symm ⟨z (c i), hzg _ (hcQ i)⟩
  have hw (i) : g.fiberι (g s') (w i) = z (c i) := Scheme.Hom.fiberι_fiberHomeo_symm _ _ _
  have hwle (i j) : w j ≤ w i ↔ c i ≤ c j := by
    change w i ⤳ w j ↔ _
    rw [← (g.fiberι (g s')).isEmbedding.isInducing.specializes_iff, hw, hw, hz]
  let c' : LTSeries (g.fiber (g s'))ᵒᵈ :=
    { length := c.length
      toFun := fun i ↦ OrderDual.toDual (w i)
      step := fun i ↦ by
        have h₁ : c i.castSucc < c i.succ := c.step i
        rw [lt_iff_le_not_ge] at h₁
        have h₂ : w i.succ < w i.castSucc := by
          rw [lt_iff_le_not_ge, hwle, hwle]
          exact h₁
        exact h₂ }
  have hlast : c'.last ≤ OrderDual.toDual (g.asFiber s') := by
    change g.asFiber s' ≤ w (Fin.last _)
    change w (Fin.last _) ⤳ g.asFiber s'
    rw [← (g.fiberι (g s')).isEmbedding.isInducing.specializes_iff, hw, Scheme.Hom.fiberι_asFiber, ← hzQ, hz]
    exact hc
  exact Order.length_le_height hlast

/-- `CodimAddCondition` holds if the local ring at `t'` of the part of `S'` over the closure of `g(s')` is catenary and equidimensional.
This is what SGA's proof of XIV.2.2.1 uses (EGA 0_IV 14.3.2 b)). -/
theorem codimAddCondition_of_equidimensional [IsLocallyNoetherian S'] (g : S' ⟶ S) {s' t' : S'} (hst : s' ⤳ t')
    (hcat : Ring.IsCatenary (S'.presheaf.stalk t' ⧸
      (specializationPrime (hst.map g.continuous)).map (g.stalkMap t').hom))
    (hequi : TopologicalSpace.Equidimensional (PrimeSpectrum (S'.presheaf.stalk t' ⧸
      (specializationPrime (hst.map g.continuous)).map (g.stalkMap t').hom))) :
    CodimAddCondition g hst := by
  let B := S'.presheaf.stalk t'
  let I : Ideal B := (specializationPrime (hst.map g.continuous)).map (g.stalkMap t').hom
  let q : Ideal B := specializationPrime hst
  have hIq : I ≤ q := specializationPrime_map_le g hst
  let Q := q.map (Ideal.Quotient.mk I)
  have hQ : Q.IsPrime :=
    Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by rw [Ideal.mk_ker]; exact hIq)
  have : Nontrivial (B ⧸ I) := Ideal.Quotient.nontrivial_iff.2 fun h ↦
    (inferInstance : q.IsPrime).ne_top (top_le_iff.1 (h ▸ hIq))
  have : IsLocalRing (B ⧸ I) := .of_surjective' _ Ideal.Quotient.mk_surjective
  have h₁ : ringKrullDim (B ⧸ I) = (Q.height : WithBot ℕ∞) + ringKrullDim ((B ⧸ I) ⧸ Q) :=
    Stacks.Serre.LocalizationDepth.ringKrullDim_eq_height_add_ringKrullDim_quotient_of_equidimensional _ hcat hequi Q
  have h₂ : ringKrullDim ((B ⧸ I) ⧸ Q) = closureCodim hst :=
    ringKrullDim_eq_of_ringEquiv (DoubleQuot.quotQuotEquivQuotOfLE hIq)
  have h₃ := height_specializationPrime_le g hst
  change ringKrullDim (B ⧸ I) ≤ _
  rw [h₁, h₂, add_comm]
  exact add_le_add le_rfl h₃

/-- **XIV.2.2.1**, corrected: the statement of SGA with the extra condition that the inverse image in `S'` of the closure of `f(x)` is catenary
and equidimensional at the points of `T'` in the closure of `f'(x')`. (If `S'` is catenary, only "equidimensional" is new.) -/
theorem pointDeltaAlong_le_of_equidimensional (sq : IsPullback h f' f g) [LocallyOfFiniteType f]
    [IsLocallyNoetherian S] [IsLocallyNoetherian S'] [Flat g] {T : Set S} {T' : Set S'} (hT : Set.MapsTo g T' T)
    (x' : X')
    (hcat : ∀ t' ∈ T', ∀ hst' : f' x' ⤳ t', Ring.IsCatenary (S'.presheaf.stalk t' ⧸
      (specializationPrime (hst'.map g.continuous)).map (g.stalkMap t').hom))
    (hequi : ∀ t' ∈ T', ∀ hst' : f' x' ⤳ t', TopologicalSpace.Equidimensional (PrimeSpectrum
      (S'.presheaf.stalk t' ⧸ (specializationPrime (hst'.map g.continuous)).map (g.stalkMap t').hom))) :
    pointDeltaAlong f T (h x') ≤
      pointDeltaAlong f' T' x' + ringKrullDim ((h.fiber (h x')).presheaf.stalk (h.asFiber x')) :=
  pointDeltaAlong_le sq hT x' fun t' ht' hst' ↦
    codimAddCondition_of_equidimensional g hst' (hcat t' ht' hst') (hequi t' ht' hst')

end Delta

end SGA.SGA2.ExposeXIV
