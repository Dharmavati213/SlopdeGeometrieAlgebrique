/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import StacksFrontier.AlgebraicGeometry.FundamentalGroup.PurityRamification.ResolutionSpreadOutProjective
import SGA.SGA1.ExposeVIII.SpreadingOutProperties

/-!
# SGA 1, VIII.6.5: the case "projective"

VIII.6.5 says: `X` is finite (resp. quasi-affine, resp. …) over a neighbourhood of `y` if and only if
`X ×_Y Spec 𝒪_{Y,y}` is finite (resp. quasi-affine, resp. …) over `Spec 𝒪_{Y,y}`. Here is the case
"projective": `X` is a closed subscheme of a projective space `ℙⁿ` over the base
(`IsProjectiveMorphism` of the Stacks library).
-/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace SGA.SGA1.ExposeVIII

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- If `t : T ⟶ Y` factors through an open subset `U`, the base change of `f` along `t` is the base
change of `f ∣_ U`. -/
lemma exists_iso_pullback_morphismRestrict {T : Scheme.{u}} (U : Y.Opens) (k : T ⟶ U) {t : T ⟶ Y}
    (hk : k ≫ U.ι = t) :
    ∃ e : pullback (f ∣_ U) k ≅ pullback f t, e.hom ≫ pullback.snd f t = pullback.snd (f ∣_ U) k := by
  subst hk
  have H := (IsPullback.of_hasPullback (f ∣_ U) k).paste_horiz (isPullback_morphismRestrict f U).flip
  exact ⟨H.isoPullback, H.isoPullback_hom_snd⟩

variable [LocallyOfFinitePresentation f] [QuasiCompact f] [QuasiSeparated f]

/-- VIII.6.5 for "projective": let `Y` be locally noetherian, `X` of finite type over `Y`, and
`y ∈ Y`. Then `X` is projective over a neighbourhood of `y` if and only if
`X ×_Y Spec 𝒪_{Y,y}` is projective over `Spec 𝒪_{Y,y}`. -/
theorem exists_isProjectiveMorphism_morphismRestrict_iff [IsLocallyNoetherian Y] (y : Y) :
    (∃ U : Y.Opens, y ∈ U ∧ IsProjectiveMorphism (f ∣_ U)) ↔
      IsProjectiveMorphism (pullback.snd f (Y.fromSpecStalk y)) := by
  refine ⟨fun ⟨U, hy, hU⟩ ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨e, he⟩ := exists_iso_pullback_morphismRestrict f U
      (U.fromSpecStalkOfMem y hy) (U.fromSpecStalkOfMem_ι y hy)
    have h1 := (hU.baseChange (U.fromSpecStalkOfMem y hy)).iso_comp e.symm
    rwa [← he, Iso.symm_hom, Iso.inv_hom_id_assoc] at h1
  · obtain ⟨V, -⟩ := exists_affineOpenNhds_le Y y ⟨⊤, trivial⟩
    let U : Y.Opens := V.obj.1
    let π : Spec (Y.presheaf.stalk y) ⟶ U := U.fromSpecStalkOfMem y V.obj.2
    obtain ⟨e, he⟩ := exists_iso_pullback_morphismRestrict f U π
      (U.fromSpecStalkOfMem_ι y V.obj.2)
    let Z : Over ((affineOpenNhdsDiagram Y y).obj V) := Over.mk (f ∣_ U)
    let e' : Over.mk (pullback.snd f (Y.fromSpecStalk y)) ≅
        (Over.pullback ((specStalkCone Y y).π.app V)).obj Z :=
      Over.isoMk e.symm (by
        change e.inv ≫ pullback.snd (f ∣_ U) π = pullback.snd f (Y.fromSpecStalk y)
        rw [← he, Iso.inv_hom_id_assoc])
    have hZ : FinitePresentation Z.hom :=
      ⟨inferInstanceAs (LocallyOfFinitePresentation (f ∣_ U)),
        inferInstanceAs (QuasiCompact (f ∣_ U)), inferInstanceAs (QuasiSeparated (f ∣_ U))⟩
    obtain ⟨W, g, hW⟩ := exists_hom_isProjectiveMorphism_model Y y _ h Z hZ e'
    let U' : Y.Opens := W.obj.1
    let t : U'.toScheme ⟶ U.toScheme := (affineOpenNhdsDiagram Y y).map g
    have hk : t ≫ U.ι = U'.ι := Y.homOfLE_ι (leOfHom g.hom)
    have hW' : IsProjectiveMorphism (pullback.snd (f ∣_ U) t) := hW
    obtain ⟨e₁, he₁⟩ := exists_iso_pullback_morphismRestrict f U t hk
    let e₂ := (isPullback_morphismRestrict f U').flip.isoPullback
    have he₂ : e₂.hom ≫ pullback.snd f U'.ι = f ∣_ U' := IsPullback.isoPullback_hom_snd _
    refine ⟨U', W.obj.2, ?_⟩
    have h1 := hW'.iso_comp (e₂ ≪≫ e₁.symm)
    rwa [Iso.trans_hom, Iso.symm_hom, Category.assoc, ← he₁, Iso.inv_hom_id_assoc, he₂] at h1

end SGA.SGA1.ExposeVIII
