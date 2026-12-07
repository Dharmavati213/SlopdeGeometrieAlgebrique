/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeIX.FreeQuotients
import SGA.SGA3.ExposeIX.Loci
import SGA.SGA3.ExposeXI.SubgroupGluing
import SGA.SGA3.ExposeXIX.ClosedImmersionFibres
import SGA.SGA3.ExposeXIX.TorusCentralizerBase

/-!
# SGA 3, Exposé XIX, 2.8 for a maximal torus: the centralizer of a maximal torus is the torus

Let `G` be a reductive group over a scheme `S`, and `K` a maximal torus of `G`. Then the centralizer of `K` is `K`
(`IsReductive.centralizerSections_eq_self`): every point of `G` that commutes with `K` is a point of `K`.

The proof follows SGA: 2.2 and 1.6.2 (ii).

* The centralizer is a closed subgroup `c : C ⟶ G` (XI 5.3, `exists_centralizerScheme`). The torus is `h : H ⟶ G`, and `h` factors as
  `k ≫ c`, because a torus commutes with itself.
* `k : H ⟶ C` is a monomorphism from a group of multiplicative type to an affine group, so it is a closed immersion (IX 2.5).
* Over an algebraically closed field `Ω`, 1.6.2 (ii) says that the centralizer of the maximal torus `K_Ω` is `K_Ω`. So `C_Ω` and `H_Ω` have
  the same points, and `k_Ω` is an isomorphism (`isIso_baseChange_of_isMaximalTorus`).
* So `k` is an isomorphism on every fibre (an isomorphism descends along `Spec Ω ⟶ Spec κ(s)`). `H` is flat and of finite presentation over
  `S`, so the closed immersion `k` is an isomorphism (`isIso_of_isClosedImmersion_of_isIso_fiberMap`, a form of EGA IV 17.9.5).
-/

set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open MonObj SGA.SGA3.ExposeVIII SGA.SGA3.ExposeIX SGA.SGA3.ExposeXI SGA.SGA3.ExposeXII

namespace SGA.SGA3.ExposeXIX

/-- Let `k ≫ b = a`, where `a` and `b` are monomorphisms of group schemes. If every point of `G'` that comes from `B` comes from `A`, then
`k` is an isomorphism. -/
lemma isIso_of_rangeSections_le {S' : Scheme.{u}} {A B G' : Grp (Over S')} (k : A ⟶ B) (b : B ⟶ G') (a : A ⟶ G')
    (hab : k ≫ b = a) [Mono b.hom.hom] [Mono a.hom.hom]
    (hr : rangeSections b (Over.mk (𝟙 S')) ≤ rangeSections a (Over.mk (𝟙 S'))) : IsIso k.hom.hom.left := by
  let f : B.X ⟶ Over.mk (𝟙 S') := Over.homMk B.X.hom (Category.comp_id _)
  have hb : b.hom.hom ∈ (rangeSections b (Over.mk (𝟙 S'))).carrier f :=
    (mem_rangeSections (c := b) (T := Over.mk (𝟙 S')) f _).mpr ⟨𝟙 _, Category.id_comp _⟩
  obtain ⟨y, hy⟩ := (mem_rangeSections (c := a) (T := Over.mk (𝟙 S')) f _).mp (hr f hb)
  have hkb : k.hom.hom ≫ b.hom.hom = a.hom.hom := congr(($hab).hom.hom)
  have h1 : y ≫ k.hom.hom = 𝟙 _ := (cancel_mono b.hom.hom).mp (by rw [Category.assoc, hkb, hy, Category.id_comp])
  have h2 : k.hom.hom ≫ y = 𝟙 _ := (cancel_mono a.hom.hom).mp (by rw [Category.assoc, hy, hkb, Category.id_comp])
  have : IsIso k.hom.hom := ⟨y, h2, h1⟩
  exact inferInstanceAs (IsIso ((Over.forget S').map k.hom.hom))

variable {S : Scheme.{u}} {G : Grp (Over S)}

/-- The geometric fibres in the proof of XIX 2.8. Let `G` be reductive and `K` a maximal torus of `G`, the image of `h : H ⟶ G`. Let `c : C ⟶ G`
be a subgroup whose points are the points of `G` that centralize `K`, and `k : H ⟶ C` with `k ≫ c = h`. Then `k` becomes an isomorphism over
every algebraically closed field (by 1.6.2 (ii)). -/
lemma isIso_baseChange_of_isMaximalTorus (hG : IsReductive G) {K : SubgroupSections G (Over.mk (𝟙 S))} (hK : IsMaximalTorus K)
    {H C : Grp (Over S)} (h : H ⟶ (GroupScheme.baseChange (𝟙 S)).obj G) (c : C ⟶ (GroupScheme.baseChange (𝟙 S)).obj G)
    [Mono h.hom.hom] [Mono c.hom.hom] (himg : SubgroupSections.image (T := Over.mk (𝟙 S)) h = K)
    (e : SubgroupSections.image (T := Over.mk (𝟙 S)) c = centralizerSections K) (k : H ⟶ C) (hk : k ≫ c = h)
    (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (q : Spec (.of Ω) ⟶ S) :
    IsIso ((GroupScheme.baseChange q).map k).hom.hom.left := by
  have := hG.isAffineHom
  have := hG.smooth
  let eG := (GroupScheme.baseChangeId G).hom
  have : IsIso eG.hom.hom := inferInstanceAs (IsIso ((Grp.forget _).mapIso (GroupScheme.baseChangeId G)).hom)
  have : Mono (c ≫ eG).hom.hom := inferInstanceAs (Mono (c.hom.hom ≫ eG.hom.hom))
  have : Mono (h ≫ eG).hom.hom := inferInstanceAs (Mono (h.hom.hom ≫ eG.hom.hom))
  have : Mono ((GroupScheme.baseChange q).map (c ≫ eG)).hom.hom :=
    inferInstanceAs (Mono ((Over.pullback q).map (c ≫ eG).hom.hom))
  have : Mono ((GroupScheme.baseChange q).map (h ≫ eG)).hom.hom :=
    inferInstanceAs (Mono ((Over.pullback q).map (h ≫ eG).hom.hom))
  let d : (Over.map q).obj (Over.mk (𝟙 (Spec (.of Ω)))) ⟶ Over.mk (𝟙 S) := Over.homMk q (by simp)
  let L := pushSubgroup q d K
  have hL : pullSubgroup q L = K.res d := pullSubgroup_pushSubgroup q d K
  -- `L` is a maximal torus of `G_Ω`
  have hLt : IsMaximalTorus L := (isMaximalTorus_pullSubgroup_iff q).mp (hL ▸ hK.res d)
  have hLmax : Maximal IsTorusSubgroup L := by
    have h0 := hLt.2 Ω (𝟙 _) (𝟙 _)
    rwa [SubgroupSections.res_id] at h0
  -- the points of `C_Ω` are the points of `G_Ω` that centralize `L`
  have hc : rangeSections ((GroupScheme.baseChange q).map (c ≫ eG)) (Over.mk (𝟙 _)) = centralizerSections L := by
    refine pullSubgroup_injective q ?_
    rw [pullSubgroup_centralizerSections, hL, rangeSections_baseChange_map q (c ≫ eG) d, pullSubgroup_pushSubgroup,
      ← image_eq_rangeSections, e, res_centralizerSections]
  -- the points of `H_Ω` are the points of `L`
  have hh : rangeSections ((GroupScheme.baseChange q).map (h ≫ eG)) (Over.mk (𝟙 _)) = L := by
    rw [rangeSections_baseChange_map q (h ≫ eG) d, ← image_eq_rangeSections, himg]
  -- 1.6.2 (ii) for `G_Ω`
  have h3 : centralizerSections L = L := (hG.geometricFibre Ω q).centralizer_eq hLmax
  refine isIso_of_rangeSections_le ((GroupScheme.baseChange q).map k) ((GroupScheme.baseChange q).map (c ≫ eG))
    ((GroupScheme.baseChange q).map (h ≫ eG)) ?_ ?_
  · rw [← Functor.map_comp, ← Category.assoc, hk]
  · rw [hc, h3, hh]

/-- XIX 2.8, for a maximal torus: let `G` be a reductive group over `S` and `K` a maximal torus of `G`. Then the centralizer of `K` is `K`:
every point of `G` that commutes with `K` is a point of `K`. With `IsReductive.exists_centralizer` (2.8 for a torus), the centralizer is the
closed subgroup scheme `K`. (SGA's maximal tori are maximal on the geometric fibres at the algebraic closures of the residue fields; here, at all
algebraically closed fields; the two agree, XII `isMaximalTorus_iff`. The last sentence of 2.8, that a torus lies étale-locally in a maximal
torus, needs 2.5 and is not proved here.) -/
theorem IsReductive.centralizerSections_eq_self (hG : IsReductive G) {K : SubgroupSections G (Over.mk (𝟙 S))} (hK : IsMaximalTorus K) :
    centralizerSections K = K := by
  have := hG.isAffineHom
  have := hG.smooth
  obtain ⟨H, h, hmult, hlft, hmono, himg⟩ := hK.1.1
  obtain ⟨C, c, hcc, hs, e⟩ := exists_centralizerScheme hK.1.1
  have : Mono c.hom.hom := (Over.forget S).mono_of_mono_map (inferInstanceAs (Mono c.hom.hom.left))
  -- `h` factors through the centralizer
  have hle : ∀ ⦃Z : Over S⦄ (f : Z ⟶ Over.mk (𝟙 S)) (x : Z ⟶ G.X),
      x ∈ (SubgroupSections.image h).carrier f → x ∈ (SubgroupSections.image c).carrier f := by
    intro Z f x hx
    rw [e]
    rw [himg] at hx
    exact le_centralizerSections hK.1.1 f hx
  obtain ⟨k, hk⟩ := exists_hom_of_image_le (T := Over.mk (𝟙 S)) h c hle
  have hkm : Mono k.hom.hom := by
    have : Mono (k.hom.hom ≫ c.hom.hom) := by
      rw [show k.hom.hom ≫ c.hom.hom = h.hom.hom from congr(($hk).hom.hom)]
      infer_instance
    exact mono_of_mono _ c.hom.hom
  -- `k` is a closed immersion (IX 2.5)
  have hGS : IsAffineHom ((GroupScheme.baseChange (𝟙 S)).obj G).X.hom :=
    MorphismProperty.pullback_snd (P := @IsAffineHom) G.X.hom (𝟙 S) inferInstance
  have hCa : IsAffineHom C.X.hom := by
    rw [← Over.w c.hom.hom]
    infer_instance
  have hkc : IsClosedImmersion k.hom.hom.left := (exists_quotient_of_mono_affine hmult k).1
  have := hmult.flat
  have := hmult.locallyOfFinitePresentation
  -- `k` is an isomorphism on the fibres
  have hfib : ∀ s, IsIso (SGA1.ExposeI.fiberMap H.X.hom C.X.hom k.hom.hom.left (Over.w k.hom.hom) s) := by
    intro s
    let g := Spec.map (CommRingCat.ofHom (algebraMap (S.residueField s) (AlgebraicClosure (S.residueField s))))
    have : Surjective g := ⟨fun x ↦ ⟨IsLocalRing.closedPoint _, Subsingleton.elim (α := PrimeSpectrum _) _ _⟩⟩
    have : Flat g := Flat.SpecMap_iff.mpr (RingHom.Flat.of_isField (Field.toIsField _) _)
    have h1 : IsIso ((GroupScheme.baseChange (geomPointOver s)).map k).hom.hom.left :=
      isIso_baseChange_of_isMaximalTorus hG hK h c himg e k hk _ (geomPointOver s)
    have h2 : MorphismProperty.isomorphisms Scheme.{u} (fibreMap k s).hom.hom.left :=
      (baseChange_left_iff (P := MorphismProperty.isomorphisms Scheme.{u}) (fibreMap k s) g).mp
        ((baseChange_comp_iff (P := MorphismProperty.isomorphisms Scheme.{u}) k (S.fromSpecResidueField s) g rfl).mp h1)
    exact h2
  have hkl : IsIso k.hom.hom.left :=
    isIso_of_isClosedImmersion_of_isIso_fiberMap H.X.hom C.X.hom k.hom.hom.left (Over.w k.hom.hom) hfib
  have hki : IsIso k.hom.hom := by
    have : IsIso ((Over.forget S).map k.hom.hom) := hkl
    exact isIso_of_reflects_iso k.hom.hom (Over.forget S)
  -- so the centralizer is `K`
  let eG := (GroupScheme.baseChangeId G).hom
  have hrange : rangeSections (c ≫ eG) (Over.mk (𝟙 S)) ≤ rangeSections (h ≫ eG) (Over.mk (𝟙 S)) := by
    rintro Z f x ⟨y, rfl⟩
    refine ⟨y ≫ inv k.hom.hom, ?_⟩
    rw [← hk]
    change (y ≫ inv k.hom.hom) ≫ k.hom.hom ≫ c.hom.hom ≫ eG.hom.hom = y ≫ c.hom.hom ≫ eG.hom.hom
    simp
  refine le_antisymm ?_ (le_centralizerSections hK.1.1)
  rw [← e, image_eq_rangeSections, ← himg, image_eq_rangeSections]
  exact hrange

end SGA.SGA3.ExposeXIX
