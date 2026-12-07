/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA2.ExposeXI.ParafactorialPair

/-!
# SGA 2, Exposé XI, 3.3: parafactoriality is local

SGA 2 XI.3.3: for a locally noetherian scheme `X` and a closed subset `Z`, the pair `(X, Z)` is
parafactorial if and only if `𝒪_{X,z}` is parafactorial for every `z ∈ Z`. "⇐" is
`isParafactorialPair_of_forall_isParafactorial` (`SGA.SGA2.ExposeXI.ParafactorialPair`). This file
proves "⇒": an invertible module on the punctured spectrum of `𝒪_{X,z}`, the limit of the
`W ∖ {z}‾` for `W` an affine open neighbourhood of `z`, comes from some `W ∖ {z}‾`
([Stacks, Tag 0B8W]), hence from `W` (`IsParafactorialPair.exists_pullback_homOfLE_iso`), hence from
`Spec 𝒪_{X,z}`, where it is trivial.

* `isParafactorial_stalk_of_isParafactorialPair`: XI.3.3, "⇒";
* `parafactorialPairStatement`: XI.3.3.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry IsLocalRing Opposite TopologicalSpace

namespace SGA.SGA2.ExposeXI

variable {X : Scheme.{u}}

/-- A functor bijective on the morphisms between two objects (both ways) and injective on their
endomorphisms reflects isomorphisms between them. -/
private lemma nonempty_iso_of_bijective_map' {C D : Type*} [Category C] [Category D] (F : C ⥤ D)
    {L M : C} (hLM : Function.Bijective (fun f : L ⟶ M ↦ F.map f))
    (hML : Function.Bijective (fun f : M ⟶ L ↦ F.map f))
    (hLL : Function.Injective (fun f : L ⟶ L ↦ F.map f))
    (hMM : Function.Injective (fun f : M ⟶ M ↦ F.map f)) (e : F.obj L ≅ F.obj M) :
    Nonempty (L ≅ M) := by
  obtain ⟨f, hf⟩ := hLM.2 e.hom
  obtain ⟨g, hg⟩ := hML.2 e.inv
  simp only at hf hg
  refine ⟨⟨f, g, hLL ?_, hMM ?_⟩⟩
  · simp only [F.map_comp, F.map_id, hf, hg, e.hom_inv_id]
  · simp only [F.map_comp, F.map_id, hf, hg, e.inv_hom_id]

/-- If the pair `(X, Z)` is parafactorial and `V' ⊆ V` are opens with `V ∖ Z ⊆ V'`, every invertible
module on `V'` is the restriction of an invertible module on `V`. (This is the formal part of
"`(X, Z')` is parafactorial for every closed `Z' ⊆ Z`".) -/
theorem IsParafactorialPair.exists_pullback_homOfLE_iso {Z : Closeds X}
    (h : IsParafactorialPair X Z) {V V' : X.Opens} (hV : V' ≤ V) (hZ : V ⊓ Z.compl ≤ V')
    (N : V'.toScheme.Modules) [Stacks.Ample.IsInvertibleModule V' N] :
    ∃ (L : V.toScheme.Modules) (_ : Stacks.Ample.IsInvertibleModule V L),
      Nonempty ((Scheme.Modules.pullback (X.homOfLE hV)).obj L ≅ N) := by
  let N' := (Scheme.Modules.pullback (X.homOfLE hZ)).obj N
  have hN' : Stacks.Ample.IsInvertibleModule (V ⊓ Z.compl).toScheme N' :=
    isInvertibleModule_pullback _ _
  obtain ⟨L, hL, ⟨e⟩⟩ := (h V).2 N'
  refine ⟨L, hL, ?_⟩
  let L' := (Scheme.Modules.pullback (X.homOfLE hV)).obj L
  have hL' : Stacks.Ample.IsInvertibleModule V' L' := isInvertibleModule_pullback _ _
  -- `L'` and `N` agree on `V' ∖ Z = V ∖ Z`
  have hVZ : V' ⊓ Z.compl ≤ V ⊓ Z.compl := inf_le_inf_right _ hV
  have h1 : X.homOfLE (inf_le_left : V' ⊓ Z.compl ≤ V') ≫ X.homOfLE hV =
      X.homOfLE hVZ ≫ X.homOfLE (inf_le_left : V ⊓ Z.compl ≤ V) := by
    rw [Scheme.homOfLE_homOfLE, Scheme.homOfLE_homOfLE]
  have h2 : X.homOfLE hVZ ≫ X.homOfLE hZ = X.homOfLE (inf_le_left : V' ⊓ Z.compl ≤ V') := by
    rw [Scheme.homOfLE_homOfLE]
  refine nonempty_iso_of_bijective_map'
    (Scheme.Modules.pullback (X.homOfLE (inf_le_left : V' ⊓ Z.compl ≤ V')))
    ((h V').1 L' N) ((h V').1 N L') ((h V').1 L' L').1 ((h V').1 N N).1 ?_
  exact (Scheme.Modules.pullbackComp _ _).app L ≪≫ (Scheme.Modules.pullbackCongr h1).app L ≪≫
    (Scheme.Modules.pullbackComp _ _).symm.app L ≪≫
    (Scheme.Modules.pullback (X.homOfLE hVZ)).mapIso e ≪≫
    (Scheme.Modules.pullbackComp _ _).app N ≪≫ (Scheme.Modules.pullbackCongr h2).app N

/-- An open of an affine open of a locally noetherian scheme is quasi-compact. -/
private lemma compactSpace_opens_of_isAffineOpen' [IsLocallyNoetherian X] (W : X.Opens)
    (hW : IsAffineOpen W) (V : W.toScheme.Opens) : CompactSpace V.toScheme := by
  have : IsAffine W.toScheme := hW
  exact QuasiCompact.compactSpace_of_compactSpace V.ι

/-- **SGA 2 XI.3.3, "⇒"**: if `X` is locally noetherian and the pair `(X, Z)` is parafactorial, the
local ring `𝒪_{X,z}` is parafactorial for every `z ∈ Z`. -/
theorem isParafactorial_stalk_of_isParafactorialPair [IsLocallyNoetherian X] {Z : Closeds X}
    (h : IsParafactorialPair X Z) {z : X} (hz : z ∈ Z) : IsParafactorial (X.presheaf.stalk z) := by
  refine isParafactorial_of_depth _ (h.two_le_depth_stalk hz) ?_
  let C : X.Opens := ⟨(closure {z})ᶜ, isClosed_closure.isOpen_compl⟩
  have hZC : Z.compl ≤ C := fun x hx hxc ↦
    hx (closure_minimal (Set.singleton_subset_iff.mpr hz) Z.isClosed hxc)
  let D := affineOpenNhdsDiagram X z
  let c := specStalkCone X z
  have hc : IsLimit c := isLimitSpecStalkCone X z
  let N₀ : AffineOpenNhds X z := Classical.arbitrary _
  let V₀ : (D.obj N₀).Opens := Scheme.Opens.ι (X := X) N₀.obj.1 ⁻¹ᵁ C
  let P := c.π.app N₀ ⁻¹ᵁ V₀
  have hP : P = Stacks.puncturedSpectrum (X.presheaf.stalk z) :=
    (specStalkCone_π_preimage X z N₀ C).trans
      (SGA.SGA2.ExposeX.fromSpecStalk_preimage_compl_closure X z)
  refine subsingleton_picardGroup_of_eq hP ?_
  let D₂ := opensDiagram D N₀ V₀
  let c₂ := opensCone D c N₀ V₀
  have hc₂ : IsLimit c₂ := isLimitOpensCone D c hc N₀ V₀
  have : ∀ {k k' : Over N₀} (u : k ⟶ k'), IsAffineHom (D₂.map u) := fun u ↦
    inferInstanceAs (IsAffineHom ((opensDiagram D N₀ V₀).map u))
  have : ∀ k : Over N₀, CompactSpace (D₂.obj k) := fun k ↦
    compactSpace_opens_of_isAffineOpen' k.left.obj.1 k.left.property (D.map k.hom ⁻¹ᵁ V₀)
  have hln : ∀ k : Over N₀, IsLocallyNoetherian (D.obj k.left) := fun k ↦
    inferInstanceAs (IsLocallyNoetherian (Scheme.Opens.toScheme (X := X) k.left.obj.1))
  have : ∀ k : Over N₀, QuasiSeparatedSpace (D₂.obj k) := fun k ↦ by
    have := hln k
    exact inferInstanceAs (QuasiSeparatedSpace (D.map k.hom ⁻¹ᵁ V₀).toScheme)
  let ι₂ := opensDiagramι D N₀ V₀
  have hD : ∀ {k k' : AffineOpenNhds X z} (f : k ⟶ k'),
      D.map f ≫ Scheme.Opens.ι (X := X) k'.obj.1 = Scheme.Opens.ι (X := X) k.obj.1 := by
    intro k k' f
    rw [affineOpenNhdsDiagram_map]
    exact Scheme.homOfLE_ι _ _
  change Subsingleton c₂.pt.picardGroup
  refine Scheme.subsingleton_picardGroup _ fun L hL ↦ ?_
  have hL' : AlgebraicGeometry.SheafOfModules.IsInvertible c₂.pt.sheaf.obj
      c₂.pt.ringCatSheaf.property L :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ L).1 hL
  -- `L` comes from a module on some `W ∖ {z}‾`
  obtain ⟨k, Lk, hLk, ⟨a⟩⟩ := open Stacks.AlgebraicGeometry.ModuleLimits in
    exists_isInvertible_pullback_iso_of_isLimit D₂ c₂ hc₂ L hL'
  let W : X.Opens := k.left.obj.1
  let V' : X.Opens := W ⊓ C
  let V₁ : W.toScheme.Opens := D.map k.hom ⁻¹ᵁ V₀
  have hV₁ : ∀ y : W.toScheme, y ∈ V₁ ↔ W.ι y ∈ C := fun y ↦ by
    change (D.map k.hom ≫ Scheme.Opens.ι (X := X) N₀.obj.1) y ∈ C ↔ _
    rw [hD]
    exact Iff.rfl
  have hrange : Set.range (X.homOfLE (inf_le_left : V' ≤ W)) = Set.range V₁.ι := by
    ext y
    constructor
    · rintro ⟨w, rfl⟩
      refine ⟨⟨X.homOfLE (inf_le_left : V' ≤ W) w, (hV₁ _).2 ?_⟩, rfl⟩
      change (X.homOfLE (inf_le_left : V' ≤ W) ≫ W.ι) w ∈ C
      rw [Scheme.homOfLE_ι]
      exact w.2.2
    · rintro ⟨w, rfl⟩
      refine ⟨⟨W.ι w.1, w.1.2, (hV₁ _).1 w.2⟩, ?_⟩
      apply W.ι.isOpenEmbedding.injective
      change (X.homOfLE (inf_le_left : V' ≤ W) ≫ W.ι) _ = _
      rw [Scheme.homOfLE_ι]
      rfl
  let e := IsOpenImmersion.isoOfRangeEq (X.homOfLE (inf_le_left : V' ≤ W)) V₁.ι hrange
  have he : e.hom ≫ V₁.ι = X.homOfLE (inf_le_left : V' ≤ W) :=
    IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _
  have he' : e.inv ≫ X.homOfLE (inf_le_left : V' ≤ W) = V₁.ι := by
    rw [← he, Iso.inv_hom_id_assoc]
  -- it extends to `W`
  let Lk' : V₁.toScheme.Modules := Lk
  have hLk' : Stacks.Ample.IsInvertibleModule V₁ Lk' := hLk
  let N := (Scheme.Modules.pullback e.hom).obj Lk'
  have hN : Stacks.Ample.IsInvertibleModule V' N := isInvertibleModule_pullback _ _
  obtain ⟨Q, hQ, ⟨q⟩⟩ := h.exists_pullback_homOfLE_iso (inf_le_left : V' ≤ W)
    (inf_le_inf_left W hZC) N
  -- so it comes from `Spec 𝒪_{X,z}`
  have hLkQ : Nonempty (Lk' ≅ (Scheme.Modules.pullback V₁.ι).obj Q) :=
    ⟨((Scheme.Modules.pullbackId _).app Lk').symm ≪≫
      (Scheme.Modules.pullbackCongr e.inv_hom_id.symm).app Lk' ≪≫
      (Scheme.Modules.pullbackComp e.inv e.hom).symm.app Lk' ≪≫
      (Scheme.Modules.pullback e.inv).mapIso q.symm ≪≫
      (Scheme.Modules.pullbackComp _ _).app Q ≪≫ (Scheme.Modules.pullbackCongr he').app Q⟩
  obtain ⟨b⟩ := hLkQ
  let π : c₂.pt ⟶ V₁.toScheme := c₂.π.app k
  let g : Spec (X.presheaf.stalk z) ⟶ W.toScheme := c.π.app k.left
  have hπ : π ≫ V₁.ι = P.ι ≫ g := Scheme.Hom.resLE_comp_ι _ _
  have hspec := subsingleton_picardGroup_spec (X.presheaf.stalk z)
  have hgQ : Stacks.Ample.IsInvertibleModule (Spec (X.presheaf.stalk z))
      ((Scheme.Modules.pullback g).obj Q) := isInvertibleModule_pullback _ _
  have hspec' : Subsingleton (Spec (X.presheaf.stalk z)).picardGroup := hspec
  obtain ⟨t⟩ := nonempty_iso_unitModule_of_subsingleton ((Scheme.Modules.pullback g).obj Q)
  exact ⟨a ≪≫ (Scheme.Modules.pullback π).mapIso b ≪≫
    (Scheme.Modules.pullbackComp π V₁.ι).app Q ≪≫ (Scheme.Modules.pullbackCongr hπ).app Q ≪≫
    (Scheme.Modules.pullbackComp P.ι g).symm.app Q ≪≫
    (Scheme.Modules.pullback P.ι).mapIso t ≪≫ Scheme.Modules.pullbackUnitIso P.ι⟩

/-- **SGA 2 XI.3.3**: for a locally noetherian scheme `X` and a closed subset `Z`, the pair `(X, Z)`
is parafactorial if and only if the local ring `𝒪_{X,z}` is parafactorial for every `z ∈ Z`. As
stated in SGA. -/
theorem parafactorialPairStatement : ParafactorialPairStatement.{u} := fun _ _ Z ↦
  ⟨fun h _ hz ↦ isParafactorial_stalk_of_isParafactorialPair h hz,
    isParafactorialPair_of_forall_isParafactorial Z⟩

end SGA.SGA2.ExposeXI
