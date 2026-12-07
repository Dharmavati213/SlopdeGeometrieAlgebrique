/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA4.ExposeV.FlasqueSheaves

/-!
# SGA 4 V 6.3–6.6: cohomology with support in a closed part

`(C, J)` is a small site, and `E` is the topos of sheaves of sets on it. Coefficients are abelian
sheaves.

Let `Z` be the closed subtopos with open complement `U ⊂ 1`. For an object `X`, put `Y = X × U`, a
subobject of `X`. Then `H^q_Z(X, F) = Ext^q(ℤ[X]/ℤ[Y], F)` (6.3.3, 6.3.7; `ℤ[X]/ℤ[Y]` is the
restriction of `ℤ[X]` to `Z`). Only the pair `Y ⊂ X` matters here. So the results below are stated
for any monomorphism `i : Y → X`.

* `cohomologySupported`: the groups `H^q_Z(X, F)`.
* `sectionsSupported_equiv`: in degree `0` these are the sections over `X` that vanish on `Y`.
* `supported_exact₁`, `supported_exact₂`, `supported_exact₃`: the long exact sequence 6.5.4.
* `subsingleton_cohomologySupported`: 6.6 (1), flasque sheaves.
* `closedPart`: the same for `Y = X × U`.

Not here: the sheaves `ℋ^q_Z` (6.4, 6.5.1) and modules over a sheaf of rings.
-/

universe w w₂

open CategoryTheory Limits Opposite Abelian Stacks.Cohomology

namespace SGA.SGA4.ExposeV

variable {C : Type w} [SmallCategory C] {J : GrothendieckTopology C}

section

variable {X Y : Sheaf J (Type w)} (i : Y ⟶ X)

/-- The sheaf `ℤ[X]/ℤ[Y]`. -/
noncomputable abbrev freeSheafQuotient : Sheaf J AddCommGrpCat.{w} :=
  cokernel ((freeSheaf J).map i)

/-- The exact sequence `0 → ℤ[Y] → ℤ[X] → ℤ[X]/ℤ[Y] → 0` (6.5.5). -/
noncomputable abbrev supportSequence : ShortComplex (Sheaf J AddCommGrpCat.{w}) :=
  ShortComplex.mk ((freeSheaf J).map i) (cokernel.π _) (cokernel.condition _)

theorem supportSequence_shortExact [Mono i] : (supportSequence i).ShortExact :=
  { exact := ShortComplex.exact_cokernel _
    mono_f := mono_freeSheaf_map J i
    epi_g := inferInstanceAs (Epi (cokernel.π ((freeSheaf J).map i))) }

variable [HasExt.{w₂} (Sheaf J AddCommGrpCat.{w})] (F : Sheaf J AddCommGrpCat.{w})

/-- V.6.3 (6.3.3, 6.3.7): the cohomology of `X` with support outside the subobject `Y`:
`Ext^q(ℤ[X]/ℤ[Y], F)`. -/
abbrev cohomologySupported (q : ℕ) : Type w₂ :=
  Ext.{w₂} (freeSheafQuotient i) F q

/-- V.6.3.1: in degree `0`, the group `H^0_Z(X, F)` is the group of the sections of `F` over `X`
that vanish on `Y`. Sections over `X` are written as maps `ℤ[X] → F`. -/
noncomputable def sectionsSupported_equiv :
    cohomologySupported.{w, w₂} i F 0 ≃
      {s : (freeSheaf J).obj X ⟶ F // (freeSheaf J).map i ≫ s = 0} where
  toFun c := ⟨cokernel.π _ ≫ Ext.homEquiv₀ c, by rw [cokernel.condition_assoc, zero_comp]⟩
  invFun s := Ext.homEquiv₀.symm (cokernel.desc _ s.1 s.2)
  left_inv c := by
    apply Ext.homEquiv₀.injective
    rw [Equiv.apply_symm_apply]
    exact (cancel_epi (cokernel.π ((freeSheaf J).map i))).1 (cokernel.π_desc _ _ _)
  right_inv s := by
    apply Subtype.ext
    change cokernel.π _ ≫ Ext.homEquiv₀ (Ext.homEquiv₀.symm _) = s.1
    rw [Equiv.apply_symm_apply, cokernel.π_desc]

/-- The map `H^q_Z(X, F) → H^q(X, F)` of 6.5.4. -/
noncomputable def supportedToCohomology {q : ℕ} (c : cohomologySupported.{w, w₂} i F q) :
    cohomologyOverSheaf.{w₂} J X F q :=
  (Ext.mk₀ (supportSequence i).g).comp c (zero_add q)

/-- The restriction `H^q(X, F) → H^q(Y, F)` of 6.5.4. -/
noncomputable def cohomologyRestrict {q : ℕ} (c : cohomologyOverSheaf.{w₂} J X F q) :
    cohomologyOverSheaf.{w₂} J Y F q :=
  (Ext.mk₀ (supportSequence i).f).comp c (zero_add q)

variable [Mono i]

/-- The connecting map `H^q(Y, F) → H^{q+1}_Z(X, F)` of 6.5.4. -/
noncomputable def supportedConnecting {q : ℕ} (c : cohomologyOverSheaf.{w₂} J Y F q) :
    cohomologySupported.{w, w₂} i F (q + 1) :=
  (supportSequence_shortExact i).extClass.comp c (add_comm 1 q)

/-- V.6.5.4, exactness at `H^q(X, F)`: a class comes from `H^q_Z(X, F)` if and only if its
restriction to `Y` is zero. -/
theorem supported_exact₁ {q : ℕ} (c : cohomologyOverSheaf.{w₂} J X F q) :
    cohomologyRestrict i F c = 0 ↔ ∃ b, supportedToCohomology.{w, w₂} i F b = c := by
  constructor
  · intro h
    exact Ext.contravariant_sequence_exact₂ (supportSequence_shortExact i) F c h
  · rintro ⟨b, rfl⟩
    rw [cohomologyRestrict, supportedToCohomology, ← Ext.comp_assoc_of_second_deg_zero,
      Ext.mk₀_comp_mk₀, (supportSequence i).zero, Ext.mk₀_zero, Ext.zero_comp]
    rfl

/-- V.6.5.4, exactness at `H^q(Y, F)`: a class extends to `X` if and only if its image in
`H^{q+1}_Z(X, F)` is zero. -/
theorem supported_exact₂ {q : ℕ} (c : cohomologyOverSheaf.{w₂} J Y F q) :
    supportedConnecting i F c = 0 ↔ ∃ b, cohomologyRestrict.{w, w₂} i F b = c := by
  constructor
  · intro h
    exact Ext.contravariant_sequence_exact₁ (supportSequence_shortExact i) F c (add_comm 1 q) h
  · rintro ⟨b, rfl⟩
    exact (supportSequence_shortExact i).extClass_comp_assoc b

/-- V.6.5.4, exactness at `H^{q+1}_Z(X, F)`. -/
theorem supported_exact₃ {q : ℕ} (c : cohomologySupported.{w, w₂} i F (q + 1)) :
    supportedToCohomology i F c = 0 ↔ ∃ b, supportedConnecting.{w, w₂} i F b = c := by
  constructor
  · intro h
    exact Ext.contravariant_sequence_exact₃ (supportSequence_shortExact i) F c h (add_comm 1 q)
  · rintro ⟨b, rfl⟩
    exact (supportSequence_shortExact i).comp_extClass_assoc b _

/-- V.6.6 (1): flasque sheaves are acyclic for the functor `H^0_Z(X, -)`. -/
theorem subsingleton_cohomologySupported {F : Sheaf J AddCommGrpCat.{w}}
    (hF : IsTotallyAcyclic.{w₂} J F) (q : ℕ) (hq : 1 ≤ q) :
    Subsingleton (cohomologySupported.{w, w₂} i F q) := by
  obtain ⟨q, rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by lia⟩
  refine subsingleton_of_forall_eq 0 fun c ↦ ?_
  have := hF X (q + 1) hq
  obtain ⟨b, rfl⟩ := (supported_exact₃ i F c).1 (Subsingleton.elim _ _)
  rw [supported_exact₂]
  obtain _ | q := q
  · obtain ⟨s, rfl⟩ := (Ext.mk₀_bijective _ _).2 b
    obtain ⟨t, ht⟩ := exists_extension_of_isTotallyAcyclic J hF i s
    exact ⟨Ext.mk₀ t, (Ext.mk₀_comp_mk₀ ((freeSheaf J).map i) t).trans (congrArg Ext.mk₀ ht)⟩
  · have := hF Y (q + 1) (by lia)
    exact ⟨0, Subsingleton.elim _ _⟩

end

/-- V.6.3: for an open `U` of the topos (a subobject of the final object) and an object `X`, the
subobject `X × U` of `X`. The groups `H^q_Z(X, F)` of SGA are `cohomologySupported (closedPart X U)
F q`, with `Z` the closed complement of `U`. -/
noncomputable abbrev closedPart (X U : Sheaf J (Type w)) : X ⨯ U ⟶ X := prod.fst

/-- The map `X × U → X` is a monomorphism for an open `U`. -/
instance mono_closedPart (X U : Sheaf J (Type w)) [Mono (terminal.from U)] :
    Mono (closedPart X U) := ⟨fun {T} a b h ↦ by
  refine Limits.prod.hom_ext h ?_
  rw [← cancel_mono (terminal.from U)]
  exact Subsingleton.elim _ _⟩

end SGA.SGA4.ExposeV
