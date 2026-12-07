/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Etale.TorsorLocallyConstant
import SGA.SGA1.ExposeXIII.TameKummerTower

/-!
# SGA 1, Exposé XIII, 5.7: tame torsors on `Ū` under a finite constant group

Notation of `SGA.SGA1.ExposeXIII.TameStrictlyLocal`. XIII 5.7 says that a torsor `P` on `Ū`, under the
inverse image of a constructible sheaf of groups on the base, is tamely ramified if and only if it becomes
trivial on the limit `Ũ` of the Kummer coverings of `Ū`.

* `isTamelyRamifiedSheaf_torsor_iff_kummer`: this holds for a finite constant group. Instead of `Ũ` we use
  the Kummer coverings themselves: `P` is tamely ramified if and only if it has a section over one of them.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite IsLocalRing TopologicalSpace
open AlgebraicGeometry.Scheme (etalePullback)

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA1.ExposeXIII

open SGA.SGA1.ExposeV

/-- A finite étale covering with a section through every point stays so along an isomorphism of étale
schemes. -/
lemma hasSections_of_etale_iso {T : Scheme.{u}} {V W : T.Etale} (e : V ≅ W) (h : HasSections W.hom) :
    HasSections V.hom :=
  h.of_iso ((MorphismProperty.Over.forget _ _ _ ⋙ Over.forget _).mapIso e)
    (Over.w ((MorphismProperty.Over.forget _ _ _).map e.hom))

/-- A constant scheme has a section through every point. -/
lemma hasSections_constantSchemeHom (T : Scheme.{u}) (E : Type u) :
    HasSections (Scheme.constantSchemeHom T E) := fun v ↦ by
  obtain ⟨e, y, hy⟩ := Scheme.constantSchemeι_surjective T E v
  exact ⟨Scheme.constantSchemeι T E e, Scheme.constantSchemeι_hom T E e, y, hy⟩

variable {X S : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω] (ξ : Spec (.of Ω) ⟶ X)
  {ι : Type} [Finite ι] {f : ι → Γ(X, ⊤)}

variable (f) in
/-- The Kummer covering of `Ū`, as an object of the étale site of `Ū`. -/
noncomputable abbrev kummerEtale (n : {i | ξ.imagePoint ∈ X.zeroLocus {f i}} → ℕ)
    (hn : ∀ i, IsUnit (n i : ξ.strictLocalization)) : (complementOpens ξ f : Scheme.{u}).Etale :=
  haveI := etale_kummerMap_restrict ξ n hn
  Scheme.Etale.mk (kummerRestrict ξ n)

variable {p : X ⟶ S} (hf : IsStrictNormalCrossings p f) (hξ : ξ.imagePoint ∈ ⋃ i, X.zeroLocus {f i})
  {G : (complementOpens ξ f : Scheme.{u}).Etaleᵒᵖ ⥤ GrpCat.{u}}
  (hG : Presieve.IsSheaf (complementOpens ξ f : Scheme.{u}).smallEtaleTopology (G ⋙ forget GrpCat))

include hf hξ in
/-- XIII 5.7, for a finite constant group: let `P` be a torsor on `Ū` under a sheaf of groups `G` which is
constant with finite value. Then `P` is tamely ramified relative to `S` if and only if there are `nᵢ`
invertible in `𝒪^{sh}_{X,x̄}` such that `P` has a section over the Kummer covering
`Ū[Tᵢ]/(Tᵢ^{nᵢ} - fᵢ)`, i.e. is trivial there.

SGA states this for `G` the inverse image of a constructible sheaf of groups on the strict localization of
`S`, and over the limit `Ũ` of the Kummer coverings. Only the underlying sheaf of sets of `G` has to be
constant here. -/
theorem isTamelyRamifiedSheaf_torsor_iff_kummer {E : Type u} [Finite E]
    (c : groupSheaf hG ≅
      (constantSheaf (complementOpens ξ f : Scheme.{u}).smallEtaleTopology (Type u)).obj E)
    (P : Torsor (complementOpens ξ f : Scheme.{u}).smallEtaleTopology G) :
    IsTamelyRamifiedSheaf (ξ.fromSpecStrictLocalization ≫ p)
        (ξ.fromSpecStrictLocalization ⁻¹' ⋃ i, X.zeroLocus {f i}) (complementOpens ξ f) P.toSheaf ↔
      ∃ (n : {i | ξ.imagePoint ∈ X.zeroLocus {f i}} → ℕ)
        (hn : ∀ i, IsUnit (n i : ξ.strictLocalization)),
        Nonempty (P.obj.obj (op (kummerEtale ξ f n hn))) := by
  have hlc : Scheme.IsLocallyConstantFiniteSheaf (groupSheaf hG) :=
    (Scheme.isLocallyConstantFiniteSheaf_constantSheaf _ E).of_iso c.symm
  obtain ⟨V, hV, ⟨e⟩⟩ :=
    exists_etaleYoneda_iso (Scheme.isLocallyConstantFiniteSheaf_torsor hG hlc P)
  have hVet : Etale V.hom := V.prop
  let V₁ : FEt (complementOpens ξ f : Scheme.{u}) := MorphismProperty.Over.mk ⊤ V.hom ⟨hV, hVet⟩
  have key := isTamelyRamifiedCovering_iff_exists_kummer ξ hf hξ V₁
  have hV₁ : Scheme.Etale.mk V₁.hom ≅ V := MorphismProperty.Over.isoMk (Iso.refl _) (by simp; rfl)
  rw [isTamelyRamifiedSheaf_iff_isTamelyRamifiedCovering
    ((Scheme.etaleYoneda _).mapIso hV₁ ≪≫ e), key]
  constructor
  · rintro ⟨n, hn0, hn, hsec⟩
    refine ⟨n, hn, ?_⟩
    have : Etale (kummerRestrict ξ n) := etale_kummerMap_restrict ξ n hn
    have hconn : ConnectedSpace (kummerOpen ξ n) := connectedSpace_kummer_complement ξ n hf hξ hn0 hn
    obtain ⟨z⟩ : Nonempty (kummerOpen ξ n) := inferInstance
    -- `V` has a point over the image of `z`
    obtain ⟨W, g, x, hW, hx⟩ := (Scheme.mem_smallEtaleTopology_iff _ _).1
      (P.nonemptySieve_mem (Scheme.Etale.top _)) (kummerRestrict ξ n z)
    obtain ⟨w⟩ : Nonempty (W ⟶ V) := hW.map (e.inv.hom.app (op W))
    have hgx : V.hom (w.left x) = kummerRestrict ξ n z := by
      have h₁ : w.left ≫ V.hom = g.left :=
        (MorphismProperty.Over.w w).trans ((MorphismProperty.Over.w g).symm.trans (Category.comp_id _))
      exact ((Scheme.Hom.comp_apply w.left V.hom x).symm.trans congr($h₁ x)).trans hx
    obtain ⟨y, -, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := V₁.hom) (g := kummerRestrict ξ n)
      (w.left x) z hgx
    obtain ⟨t, ht, -⟩ := hsec y
    let τ : kummerEtale ξ f n hn ⟶ V := MorphismProperty.Over.homMk (t ≫ pullback.fst _ _) (by
      have h₂ : (t ≫ pullback.fst V₁.hom (kummerRestrict ξ n)) ≫ V₁.hom = kummerRestrict ξ n := by
        rw [Category.assoc, pullback.condition, reassoc_of% ht]
      exact h₂)
    exact ⟨e.hom.hom.app (op (kummerEtale ξ f n hn)) τ⟩
  · rintro ⟨n, hn, hP⟩
    refine ⟨n, fun i ↦ Nat.pos_of_ne_zero (IsStrictlyHenselian.natCast_ne_zero (hn i)), hn, ?_⟩
    have : Etale (kummerRestrict ξ n) := etale_kummerMap_restrict ξ n hn
    obtain ⟨j⟩ := Scheme.nonempty_etalePullback_torsor_iso hG P (kummerRestrict ξ n) hP
    let i : (Scheme.etaleYoneda _).obj ((Scheme.Etale.pullback (kummerRestrict ξ n)).obj V) ≅
        (Scheme.etaleYoneda _).obj (Scheme.Etale.constant (kummerOpen ξ n) E) :=
      (Scheme.etalePullbackYonedaIso (kummerRestrict ξ n) V).symm ≪≫ (etalePullback _).mapIso e ≪≫ j ≪≫
        (etalePullback _).mapIso c ≪≫ (Scheme.etalePullbackConstantSheafIso (kummerRestrict ξ n)).app E ≪≫
        Scheme.constantSheafIsoYoneda (kummerOpen ξ n) E
    exact hasSections_of_etale_iso ((Scheme.etaleYonedaFullyFaithful _).preimageIso i)
      (hasSections_constantSchemeHom _ E)

end SGA.SGA1.ExposeXIII
