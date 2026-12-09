/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA4.ExposeI.CardinalFiltrations
import SGA.SGA4.ExposeI.AccessibleLimits
import Mathlib.SetTheory.Cardinal.Regular
import Mathlib.CategoryTheory.Retract

/-!
# SGA 4, Exposé I, 9.16–9.17: cardinal filtrations and accessible objects

Let `E` have a cardinal filtration whose objects of `Filt^{π₀}(E)` are accessible.

* `exists_isAccessibleObject_filt`: they are all `π₁`-accessible for one `π₁ ≥ π₀`.
* `accessibleObjects_le_filt_and_filt_le`: (9.16.1), `E_π ⊆ Filt^π(E) ⊆ E_{(π^{π₀})}` for
  `π ≥ π₁`, `π > π₀`. The second inclusion is 9.9 (`isAccessibleObject_colimit`); the first uses
  9.16.2.
* `filt_two_power_eq_accessibleObjects`: 9.17, `Filt^π(E) = E_π` for `π = 2^c`, `c ≥ π₁`.
* `filt_of_retract`: 9.16.2, for `π > π₀`: a retract `X` of `Y` is the colimit of `Y → Y → ⋯`
  with the projector as transition maps (`isColimitProjectorCocone`), indexed by the ordinal
  `succ π₀`, which is large compared to `π₀`, has no greatest element and has cardinality at most
  `π`.

For `π = π₀` SGA's argument for 9.16.2 fails: an ordered set large compared to `π₀` of cardinality
at most `π₀` is bounded, so it has a greatest element, and the colimit is then `Y`, not `X`.
Whether 9.16.2 holds for `π = π₀` is not settled here.
-/

universe w u

open CategoryTheory Limits Cardinal Opposite

namespace SGA.SGA4.ExposeI

/-- Accessibility of an object only depends on its isomorphism class. -/
theorem IsAccessibleObject.of_iso {C : Type u} [Category.{w} C] {X Y : C} (e : X ≅ Y)
    {κ : Cardinal.{w}} (h : IsAccessibleObject X κ) : IsAccessibleObject Y κ :=
  IsAccessibleFor.of_iso (coyoneda.mapIso e.symm.op) h

/-- An ordered set has at most `#I * #I` arrows. -/
theorem mk_arrows_le_of_preorder (I : Type w) [Preorder I] :
    #(Σ (a b : I), a ⟶ b) ≤ #I * #I := by
  refine (mk_le_of_injective (f := fun p : Σ (a b : I), a ⟶ b ↦ (p.1, p.2.1)) ?_).trans
    (mul_def I I).symm.le
  rintro ⟨a, b, f⟩ ⟨a', b', f'⟩ h
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  rw [Subsingleton.elim f f']

namespace CardinalFiltration

variable {E : Type u} [Category.{w} E] (F : CardinalFiltration E)

/-- **I.9.16**, first sentence: if the objects of `Filt^{π₀}(E)` are accessible, they are all
`π₁`-accessible for one `π₁ ≥ π₀`. -/
theorem exists_isAccessibleObject_filt (h : ∀ X, F.filt F.π₀ X → ∃ κ, IsAccessibleObject X κ) :
    ∃ π₁, F.π₀ ≤ π₁ ∧ ∀ X, F.filt F.π₀ X → IsAccessibleObject X π₁ := by
  have := F.essentiallySmall le_rfl
  obtain ⟨Q, _, hQ₁, hQ₂⟩ := ObjectProperty.EssentiallySmall.exists_small_le (F.filt F.π₀)
  have h' : ∀ Y : Subtype Q, ∃ κ, IsAccessibleObject Y.1 κ := fun Y ↦ h _ (hQ₁ _ Y.2)
  choose κ hκ using h'
  have hbdd : BddAbove (Set.range κ) := bddAbove_of_small
  refine ⟨max F.π₀ (⨆ Y, κ Y), le_max_left _ _, fun X hX ↦ ?_⟩
  obtain ⟨Y, hY, ⟨e⟩⟩ := hQ₂ X hX
  exact IsAccessibleObject.of_iso e.symm
    ((hκ ⟨Y, hY⟩).mono ((le_ciSup hbdd ⟨Y, hY⟩).trans (le_max_right _ _)))

/-- **I.9.16**, second inclusion of (9.16.1): if the objects of `Filt^{π₀}(E)` are
`π₁`-accessible, then `Filt^π(E) ⊆ E_{(π^{π₀})}` for every `π ≥ π₁`. -/
theorem isAccessibleObject_of_filt {π₁ : Cardinal.{w}} (hπ₁ : F.π₀ ≤ π₁)
    (h : ∀ X, F.filt F.π₀ X → IsAccessibleObject X π₁) {π : Cardinal.{w}} (hπ : π₁ ≤ π) (X : E)
    (hX : F.filt π X) : IsAccessibleObject X (π ^ F.π₀) := by
  have h1 : (1 : Cardinal.{w}) ≤ F.π₀ := one_le_aleph0.trans F.aleph0_le
  have hππ : π ≤ π ^ F.π₀ := self_le_power _ h1
  have hκ : ℵ₀ ≤ π ^ F.π₀ := F.aleph0_le.trans (hπ₁.trans (hπ.trans hππ))
  obtain ⟨I, _, D, c, hI, hcard, hD, ⟨hc⟩, ⟨e⟩⟩ :=
    F.exists_isColimit_card le_rfl (hπ₁.trans hπ) X hX
  have : HasColimit D := ⟨⟨c, hc⟩⟩
  have hacc := isAccessibleObject_colimit D (F.satisfiesL.mono (hπ₁.trans (hπ.trans hππ)))
    (fun i ↦ (h _ (hD i)).mono (hπ.trans hππ))
    ((mk_arrows_le_of_preorder I).trans ((mul_le_mul' hcard hcard).trans (mul_eq_self hκ).le))
  exact IsAccessibleObject.of_iso ((colimit.isColimit D).coconePointUniqueUpToIso hc ≪≫ e) hacc

end CardinalFiltration

section Retracts

variable {E : Type u} [Category.{w} E]

/-- The diagram `Y → Y → ⋯` over a linearly ordered set, with transition maps a projector `p`
(the identity on each object). -/
def projectorDiagram (I : Type w) [LinearOrder I] {Y : E} (p : Y ⟶ Y) (hp : p ≫ p = p) :
    I ⥤ E where
  obj _ := Y
  map {i j} _ := if i = j then 𝟙 Y else p
  map_id i := by simp
  map_comp {i j k} f g := by
    by_cases hij : i = j
    · subst hij; simp
    · by_cases hjk : j = k
      · subst hjk; simp [hij]
      · have hik : i ≠ k := fun h ↦ hij (le_antisymm (leOfHom f) (h ▸ leOfHom g))
        simp [hij, hjk, hik, hp]

/-- A retract `X` of `Y` is the colimit of the diagram `Y → Y → ⋯` given by the projector of `Y`
onto `X`, over a linearly ordered set without greatest element. -/
def projectorCocone (I : Type w) [LinearOrder I] {X Y : E} (h : Retract X Y) :
    Cocone (projectorDiagram I (h.r ≫ h.i) (by simp)) where
  pt := X
  ι :=
    { app _ := h.r
      naturality i j f := by
        by_cases hij : i = j
        · simp [projectorDiagram, hij]
        · simp [projectorDiagram, hij] }

/-- Over a linearly ordered set without greatest element, the components of a cocone on the
projector diagram are all `p ≫ s(j)`, for any fixed `j`. -/
theorem projectorDiagram_cocone_app (I : Type w) [LinearOrder I] [NoMaxOrder I] {Y : E}
    (p : Y ⟶ Y) (hp : p ≫ p = p) (s : Cocone (projectorDiagram I p hp)) (j k : I) :
    s.ι.app k = p ≫ s.ι.app j := by
  have hlt : ∀ a b : I, a < b → s.ι.app a = p ≫ s.ι.app b := fun a b hab ↦ by
    have := s.w (homOfLE hab.le)
    simp only [projectorDiagram, hab.ne, ite_false] at this
    exact this.symm
  obtain ⟨n, hn⟩ := exists_gt (max k j)
  rw [hlt k n ((le_max_left _ _).trans_lt hn), hlt j n ((le_max_right _ _).trans_lt hn)]
  exact ((Category.assoc p p (s.ι.app n)).symm.trans (congrArg (· ≫ s.ι.app n) hp)).symm

/-- The cocone `projectorCocone` is a colimit if `I` is nonempty without greatest element. -/
noncomputable def isColimitProjectorCocone (I : Type w) [LinearOrder I] [Nonempty I]
    [NoMaxOrder I] {X Y : E} (h : Retract X Y) : IsColimit (projectorCocone I h) := by
  let j₀ := Classical.arbitrary I
  exact
    { desc s := h.i ≫ s.ι.app j₀
      fac s k := by
        change h.r ≫ h.i ≫ s.ι.app j₀ = s.ι.app k
        exact (Category.assoc _ _ _).symm.trans
          (projectorDiagram_cocone_app I _ (by simp) s j₀ k).symm
      uniq s m hm := by
        have := hm j₀
        change h.r ≫ m = s.ι.app j₀ at this
        exact (Category.id_comp m).symm.trans ((congrArg (· ≫ m) h.retract.symm).trans
          ((Category.assoc _ _ _).trans (congrArg (h.i ≫ ·) this))) }

end Retracts

/-- For `π ≥ ℵ₀`, the well-ordered set `succ π` (as an ordinal) is large compared to `π`. -/
theorem isLargeComparedTo_succ_ord_toType {π : Cardinal.{w}} (hπ : ℵ₀ ≤ π) :
    IsLargeComparedTo (Order.succ π).ord.ToType π := by
  have hcof : Order.cof (Order.succ π).ord.ToType = Order.succ π := by
    rw [Ordinal.cof_toType, (isRegular_succ hπ).cof_ord]
  have hne : Nonempty (Order.succ π).ord.ToType := by
    rw [← Order.cof_ne_zero_iff, hcof]
    exact (zero_lt_one.trans_le (one_le_aleph0.trans (hπ.trans (Order.le_succ π)))).ne'
  refine ⟨⟨hne, inferInstance⟩, fun s hs ↦ ?_⟩
  by_contra hb
  have hcofinal : IsCofinal s := fun x ↦ by
    obtain ⟨y, hy, hxy⟩ := not_bddAbove_iff.1 hb x
    exact ⟨y, hy, hxy.le⟩
  have := (Order.cof_le hcofinal).trans hs
  rw [hcof] at this
  exact (Order.lt_succ π).not_ge this

/-- For `π ≥ ℵ₀`, the well-ordered set `succ π` has no greatest element. -/
theorem noMaxOrder_succ_ord_toType {π : Cardinal.{w}} (hπ : ℵ₀ ≤ π) :
    NoMaxOrder (Order.succ π).ord.ToType := by
  have hcof : Order.cof (Order.succ π).ord.ToType = Order.succ π := by
    rw [Ordinal.cof_toType, (isRegular_succ hπ).cof_ord]
  have : NoTopOrder (Order.succ π).ord.ToType := by
    rw [← Order.cof_ne_one_iff, hcof]
    exact (one_lt_aleph0.trans_le (hπ.trans (Order.le_succ π))).ne'
  exact NoTopOrder.to_noMaxOrder _

namespace CardinalFiltration

variable {E : Type u} [Category.{w} E] (F : CardinalFiltration E)

/-- **I.9.16.2**, for `π > π₀`: a direct factor (retract) of an object of `Filt^π(E)` is in
`Filt^π(E)`. It is the colimit of `Y → Y → ⋯` with the projector as transition maps, over the
ordered set `succ π₀`, which is large compared to `π₀`, has no greatest element and has
cardinality at most `π`. (For `π = π₀` SGA's argument fails: an ordered set large compared to `π₀`
with at most `π₀` elements has a greatest element, and then the colimit is `Y`.) -/
theorem filt_of_retract {π : Cardinal.{w}} (hπ : F.π₀ < π) {X Y : E} (h : Retract X Y)
    (hY : F.filt π Y) : F.filt π X := by
  have hI := isLargeComparedTo_succ_ord_toType F.aleph0_le
  have := noMaxOrder_succ_ord_toType F.aleph0_le
  have : Nonempty (Order.succ F.π₀).ord.ToType := hI.1.1
  have hc := isColimitProjectorCocone (Order.succ F.π₀).ord.ToType h
  have : HasColimit (projectorDiagram (Order.succ F.π₀).ord.ToType (h.r ≫ h.i) (by simp)) :=
    ⟨⟨_, hc⟩⟩
  have hmem := F.colimit_mem hπ.le _ hI ((mk_ord_toType _).le.trans (Order.succ_le_of_lt hπ))
    (projectorDiagram (Order.succ F.π₀).ord.ToType (h.r ≫ h.i) _) fun _ ↦ hY
  have := F.isClosedUnderIsomorphisms π
  exact (F.filt π).prop_of_iso ((colimit.isColimit _).coconePointUniqueUpToIso hc) hmem

/-- **I.9.16**, first inclusion of (9.16.1), for `π > π₀`: `E_π ⊆ Filt^π(E)`. A `π`-accessible
object `X` is a colimit of objects of `Filt^π(E)` over an ordered set large compared to `π`, so
the identity of `X` factors through one of them: `X` is a retract of it. -/
theorem filt_of_isAccessibleObject {π : Cardinal.{w}} (hπ : F.π₀ < π) (X : E)
    (hX : IsAccessibleObject X π) : F.filt π X := by
  obtain ⟨I, _, D, c, hI, hD, ⟨hc⟩, ⟨e⟩⟩ := F.exists_isColimit hπ.le X
  have := hX.2 I hI
  have hc' := isColimitOfPreserves (coyoneda.obj (op X)) hc
  obtain ⟨j, g, hg⟩ := Types.jointly_surjective_of_isColimit hc' (e.inv : X ⟶ c.pt)
  have hg' : g ≫ c.ι.app j = e.inv := hg
  exact F.filt_of_retract hπ ⟨g, c.ι.app j ≫ e.hom, by rw [← Category.assoc, hg', e.inv_hom_id]⟩
    (hD j)

/-- **I.9.16**, (9.16.1): if the objects of `Filt^{π₀}(E)` are `π₁`-accessible, then
`E_π ⊆ Filt^π(E) ⊆ E_{(π^{π₀})}` for every `π ≥ π₁` with `π > π₀` (the first inclusion needs
`π > π₀`, see `filt_of_retract`). -/
theorem accessibleObjects_le_filt_and_filt_le {π₁ : Cardinal.{w}} (hπ₁ : F.π₀ ≤ π₁)
    (h : ∀ X, F.filt F.π₀ X → IsAccessibleObject X π₁) {π : Cardinal.{w}} (hπ : π₁ ≤ π)
    (hπ₀ : F.π₀ < π) :
    accessibleObjects E π ≤ F.filt π ∧ F.filt π ≤ accessibleObjects E (π ^ F.π₀) :=
  ⟨fun X hX ↦ F.filt_of_isAccessibleObject hπ₀ X hX,
    fun X hX ↦ F.isAccessibleObject_of_filt hπ₁ h hπ X hX⟩


/-- **I.9.17**: under the conditions of 9.16, `Filt^π(E) = E_π` for `π = 2^c`, `c ≥ π₁`. -/
theorem filt_two_power_eq_accessibleObjects {π₁ : Cardinal.{w}} (hπ₁ : F.π₀ ≤ π₁)
    (h : ∀ X, F.filt F.π₀ X → IsAccessibleObject X π₁) {c : Cardinal.{w}} (hc : π₁ ≤ c) :
    F.filt (2 ^ c) = accessibleObjects E (2 ^ c) := by
  have hc₀ : F.π₀ ≤ c := hπ₁.trans hc
  have hc0 : ℵ₀ ≤ c := F.aleph0_le.trans hc₀
  have hlt : F.π₀ < 2 ^ c := hc₀.trans_lt (cantor c)
  obtain ⟨h₁, h₂⟩ := F.accessibleObjects_le_filt_and_filt_le hπ₁ h (hc.trans (cantor c).le) hlt
  have hpow : ((2 : Cardinal.{w}) ^ c) ^ F.π₀ = 2 ^ c := by
    rw [← power_mul, mul_eq_left hc0 hc₀ (aleph0_pos.trans_le F.aleph0_le).ne']
  rw [hpow] at h₂
  exact le_antisymm h₂ h₁

end CardinalFiltration

end SGA.SGA4.ExposeI
