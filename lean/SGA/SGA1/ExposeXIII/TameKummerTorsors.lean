/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.TameBaseChange
import SGA.SGA1.ExposeXIII.TameKummerSections

/-!
# SGA 1, Exposé XIII, 2.4.3, case a): torsors with a section over a Kummer covering

Notation of `SGA.SGA1.ExposeXIII.TameKummerSections`: `Ū' ⟶ Ū` over `S' ⟶ S`. Let `G` be a sheaf of groups on `S`, `F` its inverse image
on `Ū` and `F'` the one on `Ū'`. SGA says that tame torsors under `F` and under `F'` are the same, if `G` is constructible. It shows
first (XIII 5.7) that a tame torsor becomes trivial on the limit of the Kummer coverings. Here the second step is proved, for every `G`:

* `exists_torsor_of_kummer`: a torsor under `F'` with a section over a Kummer covering of `Ū'` comes from a torsor under `F` with a
  section over the Kummer covering of `Ū` of the same level.
* `nonempty_iso_of_kummer`: this torsor under `F` is unique.

So XIII 5.7 for constructible groups is the only missing step of XIII 2.4.3 in case a).
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite IsLocalRing TopologicalSpace
open AlgebraicGeometry.Scheme (SectionMap)

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA1.ExposeXIII

variable {X X' S S' : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω] {g : X' ⟶ X} {t : S' ⟶ S} {p : X ⟶ S} {p' : X' ⟶ S'}
  (w : g ≫ p = p' ≫ t) (ξ' : Spec (.of Ω) ⟶ X') {ι : Type} [Finite ι] {f : ι → Γ(X, ⊤)} (hf : IsStrictNormalCrossings p f)
  (hf' : IsStrictNormalCrossings p' (pullbackFunctions g f)) (hξ : (ξ' ≫ g).imagePoint ∈ ⋃ i, X.zeroLocus {f i})
  {n : ℕ} (hn : IsUnit (n : (ξ' ≫ g).strictLocalization)) (hn' : IsUnit (n : ξ'.strictLocalization))

omit [Finite ι] [IsSepClosed Ω] in
/-- A Kummer covering of `Ū` is surjective. -/
lemma surjective_kummerRestrict (ξ : Spec (.of Ω) ⟶ X) {m : {i | ξ.imagePoint ∈ X.zeroLocus {f i}} → ℕ} (hm : ∀ i, 0 < m i) [Finite ι] :
    Surjective (kummerRestrict ξ (f := f) m) :=
  MorphismProperty.of_isPullback (P := @Surjective) (isPullback_morphismRestrict (kummerMap ξ m) (complementOpens ξ f)).flip
    (surjective_specMap_kummerAlgebra hm)

section Torsors

variable {G : S.Etaleᵒᵖ ⥤ GrpCat.{u}} (hG : Presieve.IsSheaf S.smallEtaleTopology (G ⋙ forget GrpCat))
  {F : (complementOpens (ξ' ≫ g) f : Scheme.{u}).Etaleᵒᵖ ⥤ GrpCat.{u}}
  (hF : Presieve.IsSheaf (complementOpens (ξ' ≫ g) f : Scheme.{u}).smallEtaleTopology (F ⋙ forget GrpCat))
  {F' : (complementOpens ξ' (pullbackFunctions g f) : Scheme.{u}).Etaleᵒᵖ ⥤ GrpCat.{u}}
  (hF' : Presieve.IsSheaf (complementOpens ξ' (pullbackFunctions g f) : Scheme.{u}).smallEtaleTopology (F' ⋙ forget GrpCat))
  {Φ : SectionMap ((complementOpens (ξ' ≫ g) f).ι ≫ (ξ' ≫ g).fromSpecStrictLocalization ≫ p) (G ⋙ forget GrpCat) (F ⋙ forget GrpCat)}
  (HΦ : Φ.IsInverseImage) {Θ : SectionMap (complementMap g ξ' f) (F ⋙ forget GrpCat) (F' ⋙ forget GrpCat)} (HΘ : Θ.IsInverseImage)
  (hΘ : Θ.IsGroupMap)

include w hf hf' hξ hG hF hF' HΦ HΘ

/-- The sections of the group over the Kummer covering `K` do not change. -/
lemma bijective_family_kummer_group : Function.Bijective (Θ.family (kummerEtale (ξ' ≫ g) f (fun _ ↦ n) fun _ ↦ hn)) :=
  bijective_family_kummer w ξ' hf hf' hξ hn (G := PresheafOfGroups.toSheaf G hG) (A := PresheafOfGroups.toSheaf F hF)
    (A' := PresheafOfGroups.toSheaf F' hF') HΦ HΘ

/-- The sections of the group over `K ×_Ū K` do not change. -/
lemma bijective_family_kummer_fibreProd : Function.Bijective (Θ.family (Scheme.Etale.fibreProd
    (kummerEtale (ξ' ≫ g) f (fun _ ↦ n) fun _ ↦ hn) (kummerEtale (ξ' ≫ g) f (fun _ ↦ n) fun _ ↦ hn))) := by
  let K := kummerEtale (ξ' ≫ g) f (fun _ ↦ n) fun _ ↦ hn
  have hKs : IsSeparated K.hom := by
    have h₁ : IsFinite (kummerFEt (ξ' ≫ g) f (fun _ ↦ n) fun _ ↦ hn).hom := (kummerFEt (ξ' ≫ g) f (fun _ ↦ n) fun _ ↦ hn).prop.1
    have h₂ : IsSeparated (kummerFEt (ξ' ≫ g) f (fun _ ↦ n) fun _ ↦ hn).hom := inferInstance
    exact h₂
  have hKKs : IsSeparated (Scheme.Etale.fibreProd K K).hom := by
    have h₂ : IsSeparated (pullback.fst K.hom K.hom ≫ K.hom) := inferInstance
    exact h₂
  exact Θ.bijective_family_of_isCoveredBy hF hF' (bijective_family_kummer_group w ξ' hf hf' hξ hn hG hF hF' HΦ HΘ)
    (isCoveredBy_kummer_fibreProd (ξ' ≫ g) fun _ ↦ hn) fun a b ↦ isCoveredBy_kummer_fibreOver (ξ' ≫ g) (fun _ ↦ hn) hf hξ a b

include hΘ

/-- **XIII 2.4.3, case a), for the torsors that Kummer coverings make trivial, existence**: a torsor under `F'` with a section over the
Kummer covering of `Ū'` of level `n` comes from a torsor under `F` with a section over the Kummer covering of `Ū` of level `n`. -/
theorem exists_torsor_of_kummer (P' : Torsor (complementOpens ξ' (pullbackFunctions g f) : Scheme.{u}).smallEtaleTopology F')
    (x' : P'.obj.obj (op (kummerEtale ξ' (pullbackFunctions g f) (fun _ ↦ n) fun _ ↦ hn'))) :
    ∃ (P : Torsor (complementOpens (ξ' ≫ g) f : Scheme.{u}).smallEtaleTopology F) (Λ : SectionMap (complementMap g ξ' f) P.obj P'.obj),
      Θ.IsEquivariant Λ ∧ Nonempty (P.obj.obj (op (kummerEtale (ξ' ≫ g) f (fun _ ↦ n) fun _ ↦ hn))) := by
  let K := kummerEtale (ξ' ≫ g) f (fun _ ↦ n) fun _ ↦ hn
  have hKsurj : Surjective K.hom :=
    surjective_kummerRestrict (ξ' ≫ g) fun _ ↦ Nat.pos_of_ne_zero (IsStrictlyHenselian.natCast_ne_zero hn)
  have hKK := isCoveredBy_kummer_fibreProd (ξ' ≫ g) (f := f) (n := fun _ ↦ n) fun _ ↦ hn
  have hK₃ : Function.Injective (Θ.family (Scheme.Etale.fibreProd (Scheme.Etale.fibreProd K K) K)) :=
    Θ.injective_family_of_isCoveredBy hF (bijective_family_kummer_group w ξ' hf hf' hξ hn hG hF hF' HΦ HΘ).1
      (hKK.fibreProd (fun v ↦ ⟨𝟙 K, v, rfl⟩) hKK)
  let sq := isPullback_kummerComparison g ξ' f n
  let c : (Scheme.Etale.pullback (complementMap g ξ' f)).obj K ⟶ kummerEtale ξ' (pullbackFunctions g f) (fun _ ↦ n) fun _ ↦ hn' :=
    MorphismProperty.Over.homMk sq.isoPullback.inv sq.isoPullback_inv_snd
  exact SectionMap.exists_torsor_of_section hΘ hF hF' HΘ hKsurj
    (bijective_family_kummer_fibreProd w ξ' hf hf' hξ hn hG hF hF' HΦ HΘ) hK₃ P' (P'.obj.map c.op x')

omit hΘ in
/-- **XIII 2.4.3, case a), for the torsors that Kummer coverings make trivial, uniqueness**: two torsors under `F` with sections over the
Kummer covering of `Ū` of level `n` are isomorphic if their inverse images on `Ū'` are. -/
theorem nonempty_iso_of_kummer {P Q : Torsor (complementOpens (ξ' ≫ g) f : Scheme.{u}).smallEtaleTopology F}
    (x : P.obj.obj (op (kummerEtale (ξ' ≫ g) f (fun _ ↦ n) fun _ ↦ hn)))
    (y : Q.obj.obj (op (kummerEtale (ξ' ≫ g) f (fun _ ↦ n) fun _ ↦ hn)))
    {P' : Torsor (complementOpens ξ' (pullbackFunctions g f) : Scheme.{u}).smallEtaleTopology F'}
    {Λ : SectionMap (complementMap g ξ' f) P.obj P'.obj} (hΛ : Θ.IsEquivariant Λ)
    {Λ₁ : SectionMap (complementMap g ξ' f) Q.obj P'.obj} (hΛ₁ : Θ.IsEquivariant Λ₁) : Nonempty (P ≅ Q) :=
  SectionMap.nonempty_iso_of_sections
    (surjective_kummerRestrict (ξ' ≫ g) fun _ ↦ Nat.pos_of_ne_zero (IsStrictlyHenselian.natCast_ne_zero hn))
    (bijective_family_kummer_group w ξ' hf hf' hξ hn hG hF hF' HΦ HΘ).2
    (bijective_family_kummer_fibreProd w ξ' hf hf' hξ hn hG hF hF' HΦ HΘ).1 x y hΛ hΛ₁

end Torsors

end SGA.SGA1.ExposeXIII
