/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeXI.SubgroupRigidity

/-!
# SGA 3, Exposé IX, 5.3 bis: the locus where two subgroups of multiplicative type agree

Let `H₁`, `H₂` be subgroups of multiplicative type and of finite type of a group `G` of finite
presentation over `S`, and `U` the set of points `s` with `H₁_s = H₂_s` (`sameLocus`), with `H₁`
central over these points.

* `isOpen_sameLocus`, `includedOver_sameLocus`: **5.3 bis**, `U` is open and `H₁|U = H₂|U`. The
  first is 5.1 bis; for the second the equality over the opens of 5.1 bis glues
  (`includedOver_of_forall`), since `H₂` is a sheaf.

Missing: "`U` is closed" (SGA: `G` separated; for `S` locally noetherian, specialize a point).
-/

set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open MonObj SGA.SGA3.ExposeVIII SGA.SGA3.ExposeIX SGA.SGA3.ExposeX GroupScheme

namespace SGA.SGA3.ExposeXI

variable {S : Scheme.{u}} {H₁ H₂ G : Grp (Over S)}

variable (i₁ : H₁ ⟶ G) (i₂ : H₂ ⟶ G) in
/-- The set of points `s` where `H₁` and `H₂` agree over `s`. -/
def sameLocus : Set S :=
  {s | IncludedOver i₁ i₂ (fibreOver s) ∧ IncludedOver i₂ i₁ (fibreOver s)}

variable {i₁ : H₁ ⟶ G} {i₂ : H₂ ⟶ G}

/-- A map to `S` with values in an open `U` gives a map to `U`, over `S`. -/
private noncomputable def toOpen {T : Over S} (U : S.Opens) (h : Set.range T.hom ⊆ U) :
    T ⟶ Over.mk U.ι :=
  Over.homMk (IsOpenImmersion.lift U.ι T.hom (by rwa [Scheme.Opens.range_ι]))
    (IsOpenImmersion.lift_fac _ _ _)

/-- If `H₁ ⊂ H₂` over each open of a family, then over the union. -/
lemma includedOver_of_forall [Mono i₂.hom.hom] (U : S.Opens)
    (h : ∀ s ∈ U, ∃ V : S.Opens, s ∈ V ∧ V ≤ U ∧ IncludedOver i₁ i₂ (Over.mk V.ι)) :
    IncludedOver i₁ i₂ (Over.mk U.ι) := by
  choose V hsV hVU hV using h
  intro T t x
  have hT (τ : T.left) : T.hom τ ∈ U := by
    rw [← Over.w t]
    exact (t.left τ).2
  let W (τ : T.left) : T.left.Opens := T.hom ⁻¹ᵁ V _ (hT τ)
  let Z (τ : T.left) : Over S := Over.mk ((W τ).ι ≫ T.hom)
  let pZ (τ : T.left) : Z τ ⟶ T := Over.homMk (W τ).ι
  have : ∀ τ, IsOpenImmersion (pZ τ).left := fun τ ↦ inferInstanceAs (IsOpenImmersion (W τ).ι)
  refine exists_fac_of_sieve i₂.hom.hom (Sieve.generate (Presieve.ofArrows Z pZ))
    (SGA.SGA1.ExposeXI.generate_ofArrows_mem_fpqc pZ fun y ↦ ⟨y, ⟨y, hsV _ (hT y)⟩, rfl⟩)
    (x ≫ i₁.hom.hom) fun Y₀ k hk ↦ ?_
  obtain ⟨Y', g, f, hf, rfl⟩ := hk
  obtain ⟨τ⟩ := hf
  have hr : Set.range Y₀.hom ⊆ V _ (hT τ) := by
    rintro _ ⟨y, rfl⟩
    rw [← Over.w (g ≫ pZ τ), Scheme.Hom.comp_apply]
    change T.hom ((W τ).ι (g.left y)) ∈ V _ (hT τ)
    exact (g.left y).2
  obtain ⟨a, ha⟩ := hV _ (hT τ) (toOpen _ hr) ((g ≫ pZ τ) ≫ x)
  exact ⟨a, by rw [ha, Category.assoc]⟩

variable (hH₁ : IsMultiplicativeType H₁) [LocallyOfFiniteType H₁.X.hom]
  (hH₂ : IsMultiplicativeType H₂) [LocallyOfFiniteType H₂.X.hom]
  [LocallyOfFinitePresentation G.X.hom] [QuasiCompact G.X.hom] [QuasiSeparated G.X.hom]
  [Mono i₁.hom.hom] [Mono i₂.hom.hom]

include hH₁ hH₂ in
/-- Around a point where `H₁ = H₂`, they are equal on an open set (5.1 bis). -/
lemma exists_opens_subset_sameLocus
    (hc : ∀ s ∈ sameLocus i₁ i₂, CentralOver i₁ (fibreOver s)) {s : S}
    (hs : s ∈ sameLocus i₁ i₂) :
    ∃ V : S.Opens, s ∈ V ∧ (V : Set S) ⊆ sameLocus i₁ i₂ ∧ IncludedOver i₁ i₂ (Over.mk V.ι) ∧
      IncludedOver i₂ i₁ (Over.mk V.ι) := by
  obtain ⟨V, hsV, h₁, h₂⟩ := exists_opens_sameOver hH₁ hH₂ s (hc s hs) hs.1 hs.2
  have hr {t : S} (ht : t ∈ V) : Set.range (fibreOver t).hom ⊆ V := by
    change Set.range (S.fromSpecResidueField t) ⊆ V
    rw [Scheme.range_fromSpecResidueField]
    exact Set.singleton_subset_iff.mpr ht
  exact ⟨V, hsV, fun t ht ↦ ⟨h₁.of_hom (toOpen V (hr ht)), h₂.of_hom (toOpen V (hr ht))⟩, h₁, h₂⟩

include hH₁ hH₂ in
/-- IX 5.3 bis: the set of points where `H₁` and `H₂` agree is open. -/
theorem isOpen_sameLocus (hc : ∀ s ∈ sameLocus i₁ i₂, CentralOver i₁ (fibreOver s)) :
    IsOpen (sameLocus i₁ i₂) :=
  isOpen_iff_forall_mem_open.mpr fun _ hs ↦
    let ⟨V, hsV, hV, _⟩ := exists_opens_subset_sameLocus hH₁ hH₂ hc hs
    ⟨V, hV, V.2, hsV⟩

include hH₁ hH₂ in
/-- The open set of points where `H₁` and `H₂` agree. -/
abbrev sameLocusOpens (hc : ∀ s ∈ sameLocus i₁ i₂, CentralOver i₁ (fibreOver s)) : S.Opens :=
  ⟨sameLocus i₁ i₂, isOpen_sameLocus hH₁ hH₂ hc⟩

include hH₁ hH₂ in
/-- **IX 5.3 bis**, without "closed": let `H₁`, `H₂` be subgroups of multiplicative type and of
finite type of a group `G` of finite presentation, and `U` the set of points `s` where
`H₁_s = H₂_s` (with `H₁` central there). Then `U` is open and `H₁|U = H₂|U`. -/
theorem includedOver_sameLocus (hc : ∀ s ∈ sameLocus i₁ i₂, CentralOver i₁ (fibreOver s)) :
    IncludedOver i₁ i₂ (Over.mk (sameLocusOpens hH₁ hH₂ hc).ι) ∧
      IncludedOver i₂ i₁ (Over.mk (sameLocusOpens hH₁ hH₂ hc).ι) := by
  constructor <;> refine includedOver_of_forall _ fun s hs ↦ ?_ <;>
  · obtain ⟨V, hsV, hV, h₁, h₂⟩ := exists_opens_subset_sameLocus hH₁ hH₂ hc hs
    first
    | exact ⟨V, hsV, hV, h₁⟩
    | exact ⟨V, hsV, hV, h₂⟩

end SGA.SGA3.ExposeXI
