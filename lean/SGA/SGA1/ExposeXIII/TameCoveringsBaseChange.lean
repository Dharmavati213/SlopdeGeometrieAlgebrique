/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.TameComparison

/-!
# SGA 1, Exposé XIII, 2.4: the tame coverings of `Ū` do not change under a change of base

Notation of `SGA.SGA1.ExposeXIII.TameComparison`: `q : Ū' ⟶ Ū` is the map between the complements of the
divisors in the strict localizations of `X'` and `X`.

* `isTamelyRamifiedCovering_iff_tameKernel`: an étale covering of `Ū` is tamely ramified if and only if the
  kernel of `π₁(Ū) → π₁^tame(Ū)` fixes the points of its fibre.
* `existsUnique_map_eq_of_isTamelyRamifiedCovering`: for tamely ramified coverings `E₁`, `E₂` of `Ū`, every
  morphism between their inverse images on `Ū'` comes from exactly one morphism `E₁ ⟶ E₂`.
* `exists_iso_of_isTamelyRamifiedCovering`: every tamely ramified covering of `Ū'` is the inverse image of a
  tamely ramified covering of `Ū`.

So the inverse image by `q` is an equivalence between the tamely ramified coverings. This is the main
point of XIII 2.4 1) for sheaves of groups.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry IsLocalRing TopologicalSpace PreGaloisCategory

namespace SGA.SGA1.ExposeXIII

open SGA.SGA1.ExposeV SGA.SGA1.ExposeIX

section Kernel

variable {X S : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω] (ξ : Spec (.of Ω) ⟶ X)
  {ι : Type} [Finite ι] {f : ι → Γ(X, ⊤)} {Ω' : Type u} [Field Ω'] [IsSepClosed Ω']
  (η : Spec (.of Ω') ⟶ (complementOpens ξ f : Scheme.{u}))
  {p : X ⟶ S} (hf : IsStrictNormalCrossings p f) (hξ : ξ.imagePoint ∈ ⋃ i, X.zeroLocus {f i})

/-- An étale covering of `Ū` is tamely ramified, as in XIII 2.1.1. -/
abbrev IsTameOnComplement (p : X ⟶ S) (E : FEt (complementOpens ξ f : Scheme.{u})) : Prop :=
  haveI : Etale E.hom := E.prop.2
  IsTamelyRamifiedCovering (ξ.fromSpecStrictLocalization ≫ p)
    (ξ.fromSpecStrictLocalization ⁻¹' ⋃ i, X.zeroLocus {f i}) (complementOpens ξ f)
    (Scheme.Etale.mk E.hom)

variable [ConnectedSpace (complementOpens ξ f : Scheme.{u})]

omit [IsSepClosed Ω] [Finite ι] [ConnectedSpace (complementOpens ξ f : Scheme.{u})] in
/-- The kernel of `π₁(Ū) → π₁^tame(Ū)` is closed. -/
lemma isClosed_tameKernel :
    IsClosed (tameKernel (ξ.fromSpecStrictLocalization ≫ p) (complementOpens ξ f) η :
      Set (etaleFundamentalGroup Ω' η)) := by
  simp only [tameKernel, Subgroup.coe_iInf]
  refine isClosed_iInter fun E ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun s ↦ ?_
  exact (isClosed_discrete {s}).preimage (continuous_id.smul continuous_const)

include hf hξ

/-- An open subgroup which contains the kernel of `π₁(Ū) → π₁^tame(Ū)` contains the elements which act
trivially on the fibre of some Kummer covering. -/
lemma exists_kummer_le_of_isOpen (V : Subgroup (etaleFundamentalGroup Ω' η))
    (hV : IsOpen (V : Set (etaleFundamentalGroup Ω' η)))
    (hle : tameKernel (ξ.fromSpecStrictLocalization ≫ p) (complementOpens ξ f) η ≤ V) :
    ∃ n : {n : ℕ // IsUnit (n : ξ.strictLocalization)}, ∀ σ : etaleFundamentalGroup Ω' η,
      (∀ i, (tameCharacter ξ η hf hξ σ i).1 n = 1) → σ ∈ V := by
  let N := {n : ℕ // IsUnit (n : ξ.strictLocalization)}
  let C (n : N) : Set (etaleFundamentalGroup Ω' η) :=
    {σ | ∀ i, (tameCharacter ξ η hf hξ σ i).1 n = 1} ∩ (V : Set (etaleFundamentalGroup Ω' η))ᶜ
  by_contra! hcon
  have hclosed (n : N) : IsClosed (C n) := by
    refine IsClosed.inter ?_ hV.isClosed_compl
    have : {σ | ∀ i, (tameCharacter ξ η hf hξ σ i).1 n = 1} =
        ⋂ i, {σ | (tameCharacter ξ η hf hξ σ i).1 n = 1} := by
      ext σ
      simp
    rw [this]
    refine isClosed_iInter fun i ↦ ?_
    have h₁ := (PrimeToResidueTateModule.continuous_iff.mp
      ((continuous_apply i).comp (continuous_tameCharacter ξ η hf hξ))) n
    exact h₁.isClosed_fiber 1
  have hne (n : N) : (C n).Nonempty := by
    obtain ⟨σ, hσ, hσV⟩ := hcon n
    exact ⟨σ, hσ, hσV⟩
  have hdir : Directed (· ⊇ ·) C := by
    intro n m
    have hnm : IsUnit ((n.1 * m.1 : ℕ) : ξ.strictLocalization) := by
      rw [Nat.cast_mul]
      exact n.2.mul m.2
    refine ⟨⟨n.1 * m.1, hnm⟩, fun σ hσ ↦ ⟨fun i ↦ ?_, hσ.2⟩, fun σ hσ ↦ ⟨fun i ↦ ?_, hσ.2⟩⟩
    · rw [← Subtype.val_inj, ← (tameCharacter ξ η hf hξ σ i).2 n ⟨n.1 * m.1, hnm⟩ (dvd_mul_right _ _),
        hσ.1 i]
      exact one_pow _
    · rw [← Subtype.val_inj, ← (tameCharacter ξ η hf hξ σ i).2 m ⟨n.1 * m.1, hnm⟩ (dvd_mul_left _ _),
        hσ.1 i]
      exact one_pow _
  have hN : Nonempty N := ⟨⟨1, by simp⟩⟩
  obtain ⟨σ, hσ⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed C hdir hne
    (fun n ↦ (hclosed n).isCompact) hclosed
  rw [Set.mem_iInter] at hσ
  refine (hσ ⟨1, by simp⟩).2 (hle ?_)
  rw [← ker_tameCharacter ξ η hf hξ, MonoidHom.mem_ker]
  exact funext fun i ↦ PrimeToResidueTateModule.ext' fun n ↦ (hσ n).1 i

/-- An étale covering of `Ū` is tamely ramified if and only if the kernel of `π₁(Ū) → π₁^tame(Ū)` fixes the
points of its fibre. -/
theorem isTamelyRamifiedCovering_iff_tameKernel (E : FEt (complementOpens ξ f : Scheme.{u})) :
    IsTameOnComplement ξ p E ↔
      ∀ σ ∈ tameKernel (ξ.fromSpecStrictLocalization ≫ p) (complementOpens ξ f) η,
        ∀ x : (FEt.fiber Ω' η).obj E, σ • x = x := by
  constructor
  · intro hE σ hσ x
    have h₁ := tameKernel_le_stabilizer (ξ.fromSpecStrictLocalization ≫ p) (complementOpens ξ f) η E
      (by rw [coe_complementOpens_compl ξ]; exact hE) x hσ
    exact h₁
  · intro h
    let V : Subgroup (etaleFundamentalGroup Ω' η) :=
      ⨅ x : (FEt.fiber Ω' η).obj E, MulAction.stabilizer (etaleFundamentalGroup Ω' η) x
    have hV : IsOpen (V : Set (etaleFundamentalGroup Ω' η)) := by
      rw [Subgroup.coe_iInf]
      exact isOpen_iInter_of_finite fun x ↦ stabilizer_isOpen (etaleFundamentalGroup Ω' η) x
    have hle : tameKernel (ξ.fromSpecStrictLocalization ≫ p) (complementOpens ξ f) η ≤ V :=
      le_iInf fun x σ hσ ↦ h σ hσ x
    obtain ⟨n, hn⟩ := exists_kummer_le_of_isOpen ξ η hf hξ V hV hle
    let n' : {i | ξ.imagePoint ∈ X.zeroLocus {f i}} → ℕ := fun _ ↦ n.1
    have hn' : ∀ i, IsUnit (n' i : ξ.strictLocalization) := fun _ ↦ n.2
    refine (isTamelyRamifiedCovering_iff_exists_kummer ξ hf hξ E).mpr
      ⟨n', fun i ↦ Nat.pos_of_ne_zero (IsStrictlyHenselian.natCast_ne_zero (hn' i)), hn', ?_⟩
    have hconn : ConnectedSpace (kummerOpen ξ n') := connectedSpace_kummer_complement ξ n' hf hξ
      (fun i ↦ Nat.pos_of_ne_zero (IsStrictlyHenselian.natCast_ne_zero (hn' i))) hn'
    have hfe : finiteEtaleHom (kummerRestrict ξ n') := (kummerFEt ξ f n' hn').prop
    -- a point of the Kummer covering over `η`
    obtain ⟨x⟩ := nonempty_fiber_kummerFEt ξ η hf hξ hn'
    obtain ⟨y, hy⟩ : ∃ y : Spec (.of Ω') ⟶ kummerOpen ξ n', y ≫ kummerRestrict ξ n' = η :=
      ⟨_, kummerFiberPoint_comp ξ η hn' x⟩
    clear x
    subst hy
    have hdec : ExposeIX.IsCompletelyDecomposed ((FEt.pullback (kummerRestrict ξ n')).obj E) := by
      rw [ExposeIX.isCompletelyDecomposed_iff (FEt.fiber Ω' y)]
      intro τ z
      let i := FEt.pullbackFiberIso Ω' (kummerRestrict ξ n') y
      have hinj : Function.Injective (i.hom.app E) := fun a b hab ↦ by
        have := congrArg (i.inv.app E) hab
        simpa using this
      apply hinj
      have h₁ : etaleFundamentalGroup.map Ω' (kummerRestrict ξ n') y τ ∈ V := by
        refine hn _ fun j ↦ ?_
        -- it fixes the point `y` of the Kummer covering
        let x₀ : (FEt.fiber Ω' (y ≫ kummerRestrict ξ n')).obj (kummerFEt ξ f n' hn') :=
          FEt.coveringPoint Ω' (kummerRestrict ξ n') hfe y
        have hstab := (etaleFundamentalGroup.injective_map_and_range_eq_stabilizer Ω'
          (kummerRestrict ξ n') hfe y).2
        have hx₀ : etaleFundamentalGroup.map Ω' (kummerRestrict ξ n') y τ • x₀ = x₀ := by
          have hmem := hstab.le (MonoidHom.mem_range.mpr ⟨τ, rfl⟩)
          exact hmem
        exact kummerCharacter_eq_of_kummerCoord ξ _ hf hξ hn' _ x₀ j 1 (by rw [hx₀]; simp)
      have h₂ : etaleFundamentalGroup.map Ω' (kummerRestrict ξ n') y τ • i.hom.app E z =
          i.hom.app E z := by
        have := Subgroup.mem_iInf.mp h₁ (i.hom.app E z)
        exact this
      exact (autMap_smul_iso i τ z).symm.trans h₂
    exact hasSections_of_isCompletelyDecomposed _ hdec

end Kernel

section BaseChange

variable {X X' S S' : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω] (g : X' ⟶ X)
  (ξ' : Spec (.of Ω) ⟶ X') {ι : Type} [Finite ι] {f : ι → Γ(X, ⊤)} {p : X ⟶ S} {p' : X' ⟶ S'}
  (hf : IsStrictNormalCrossings p f) (hf' : IsStrictNormalCrossings p' (pullbackFunctions g f))
  (hξ : (ξ' ≫ g).imagePoint ∈ ⋃ i, X.zeroLocus {f i})

include hf hf' hξ

/-- XIII 2.4, on strict localizations: a morphism between the inverse images on `Ū'` of two tamely ramified
coverings of `Ū` comes from exactly one morphism between these coverings. -/
theorem existsUnique_map_eq_of_isTamelyRamifiedCovering
    {E₁ E₂ : FEt (complementOpens (ξ' ≫ g) f : Scheme.{u})}
    (h₁ : IsTameOnComplement (ξ' ≫ g) p E₁) (h₂ : IsTameOnComplement (ξ' ≫ g) p E₂)
    (φ : (FEt.pullback (complementMap g ξ' f)).obj E₁ ⟶ (FEt.pullback (complementMap g ξ' f)).obj E₂) :
    ∃! ψ : E₁ ⟶ E₂, (FEt.pullback (complementMap g ξ' f)).map ψ = φ := by
  have hξ' := mem_iUnion_zeroLocus_pullbackFunctions g ξ' f hξ
  have hc := connectedSpace_complementOpens (ξ' ≫ g) hf hξ
  have hc' := connectedSpace_complementOpens ξ' hf' hξ'
  obtain ⟨z⟩ : Nonempty (complementOpens ξ' (pullbackFunctions g f) : Scheme.{u}) := inferInstance
  let η' := geometricPointAt _ z
  rw [isTamelyRamifiedCovering_iff_tameKernel (ξ' ≫ g) (η' ≫ complementMap g ξ' f) hf hξ] at h₁ h₂
  obtain ⟨ψ, hψ⟩ := exists_map_eq_of_quotient (FEt.pullbackFiberIso _ (complementMap g ξ' f) η')
    (exists_map_mem_tameKernel g ξ' η' hf hf' hξ) h₁ h₂ φ
  refine ⟨ψ, hψ, fun ψ' hψ' ↦ ?_⟩
  refine (FEt.fiber _ (η' ≫ complementMap g ξ' f)).map_injective ?_
  let e := FEt.pullbackFiberIso _ (complementMap g ξ' f) η'
  have key (θ : E₁ ⟶ E₂) : (FEt.fiber _ (η' ≫ complementMap g ξ' f)).map θ =
      e.inv.app E₁ ≫ (FEt.fiber _ η').map ((FEt.pullback (complementMap g ξ' f)).map θ) ≫
        e.hom.app E₂ := by
    have h := e.hom.naturality θ
    change (FEt.fiber _ η').map ((FEt.pullback (complementMap g ξ' f)).map θ) ≫ e.hom.app E₂ =
      e.hom.app E₁ ≫ (FEt.fiber _ (η' ≫ complementMap g ξ' f)).map θ at h
    rw [h, Iso.inv_hom_id_app_assoc]
  rw [key, key, hψ, hψ']

/-- XIII 2.4, on strict localizations: every tamely ramified covering of `Ū'` is the inverse image of a
tamely ramified covering of `Ū`. -/
theorem exists_iso_of_isTamelyRamifiedCovering
    (E' : FEt (complementOpens ξ' (pullbackFunctions g f) : Scheme.{u}))
    (h : IsTameOnComplement ξ' p' E') :
    ∃ E : FEt (complementOpens (ξ' ≫ g) f : Scheme.{u}), IsTameOnComplement (ξ' ≫ g) p E ∧
      Nonempty ((FEt.pullback (complementMap g ξ' f)).obj E ≅ E') := by
  have hξ' := mem_iUnion_zeroLocus_pullbackFunctions g ξ' f hξ
  have hc := connectedSpace_complementOpens (ξ' ≫ g) hf hξ
  have hc' := connectedSpace_complementOpens ξ' hf' hξ'
  obtain ⟨z⟩ : Nonempty (complementOpens ξ' (pullbackFunctions g f) : Scheme.{u}) := inferInstance
  let η' := geometricPointAt _ z
  rw [isTamelyRamifiedCovering_iff_tameKernel ξ' η' hf' hξ'] at h
  have := normal_tameKernel (ξ' ≫ g) (η' ≫ complementMap g ξ' f) hf hξ
  obtain ⟨E, hE, hN⟩ := exists_obj_iso_of_quotient
    (FEt.pullbackFiberIso _ (complementMap g ξ' f) η')
    (isClosed_tameKernel (ξ' ≫ g) (η' ≫ complementMap g ξ' f) (p := p))
    (exists_map_mem_tameKernel g ξ' η' hf hf' hξ) E' fun σ hσ x ↦
      h σ ((map_mem_tameKernel_iff g ξ' η' hf hf' hξ σ).mp hσ) x
  exact ⟨E, (isTamelyRamifiedCovering_iff_tameKernel (ξ' ≫ g) (η' ≫ complementMap g ξ' f) hf hξ E).mpr hN,
    hE⟩

/-- The inverse image on `Ū'` of a tamely ramified covering of `Ū` is tamely ramified (XIII 2.1.5). -/
theorem isTameOnComplement_pullback (E : FEt (complementOpens (ξ' ≫ g) f : Scheme.{u}))
    (h : IsTameOnComplement (ξ' ≫ g) p E) :
    IsTameOnComplement ξ' p' ((FEt.pullback (complementMap g ξ' f)).obj E) := by
  have hξ' := mem_iUnion_zeroLocus_pullbackFunctions g ξ' f hξ
  have hc := connectedSpace_complementOpens (ξ' ≫ g) hf hξ
  have hc' := connectedSpace_complementOpens ξ' hf' hξ'
  obtain ⟨z⟩ : Nonempty (complementOpens ξ' (pullbackFunctions g f) : Scheme.{u}) := inferInstance
  let η' := geometricPointAt _ z
  rw [isTamelyRamifiedCovering_iff_tameKernel (ξ' ≫ g) (η' ≫ complementMap g ξ' f) hf hξ] at h
  rw [isTamelyRamifiedCovering_iff_tameKernel ξ' η' hf' hξ']
  intro σ hσ x
  let e := FEt.pullbackFiberIso _ (complementMap g ξ' f) η'
  have hinj : Function.Injective (e.hom.app E) := fun a b hab ↦ by
    have := congrArg (e.inv.app E) hab
    simpa using this
  apply hinj
  exact (autMap_smul_iso e σ x).symm.trans
    (h _ ((map_mem_tameKernel_iff g ξ' η' hf hf' hξ σ).mpr hσ) _)

end BaseChange

end SGA.SGA1.ExposeXIII
