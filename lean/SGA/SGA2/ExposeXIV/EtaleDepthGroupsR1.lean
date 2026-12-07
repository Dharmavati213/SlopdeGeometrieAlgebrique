/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA2.ExposeXIV.EtaleDepthGroups
import SGA.SGA1.ExposeXIII.DirectImageR1Sheaf
import SGA.SGA1.ExposeXIII.ProperComposition

/-!
# SGA 2, XIV.1.1 2°: the condition on the sheaf `R¹i_*`

Let `U` be open in `X`, with inclusion `i`, and let `F` be an étale sheaf of groups on `X`.

* `subsingleton_directImageR1_iff`: for any `f : X ⟶ S`, the sheaf `R¹f_* F` has only one section over each étale scheme if and only
  if all torsors on the schemes `X ×_S W` are trivial locally on `W`.
* `hasEtaleDepthGroup_three_iff_directImageR1` (XIV.1.1 2°, (i) ⇔ (ii), `n = 3`): `F` has étale depth `≥ 3` along the
  complement of `U` if and only if `F → i_* i^* F` is bijective and `R¹i_*(i^* F)` is trivial.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry AlgebraicGeometry.Scheme
open SGA.SGA1.ExposeXIII

namespace SGA.SGA2.ExposeXIV

-- As in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

/-! ### Torsors and sections -/

section Sections

variable {T : Scheme.{u}} {G : T.Etaleᵒᵖ ⥤ GrpCat.{u}}
  (hG : Presieve.IsSheaf T.smallEtaleTopology (G ⋙ CategoryTheory.forget GrpCat))

/-- A torsor with a section over `T` is trivial. -/
theorem nonempty_iso_trivial_of_top (P : Torsor T.smallEtaleTopology G) (x : P.obj.obj (op (Etale.top T))) :
    Nonempty (P ≅ Torsor.trivial T.smallEtaleTopology G hG) :=
  (Torsor.nonempty_iso_trivial_iff hG P).2
    ⟨(Functor.sectionsEquivOfIsTerminal (Etale.isTerminalTop T) P.obj).symm x⟩

/-- A section over `r : T' ⟶ T` is a global section of the restriction to `T'`. -/
theorem etaleRestrictTorsor_nonempty {T' : Scheme.{u}} (r : T' ⟶ T) [Etale r] (P : Torsor T.smallEtaleTopology G)
    (x : P.obj.obj (op (Etale.mk r))) : Nonempty ((etaleRestrictTorsor r P).obj.obj (op (Etale.top T'))) := by
  let b : (Etale.map r).obj (Etale.top T') ⟶ Etale.mk r := MorphismProperty.Over.homMk (𝟙 T') rfl
  exact ⟨P.obj.map b.op x⟩

/-- A global section of the restriction to `T'` is a section over `r : T' ⟶ T`. -/
theorem nonempty_of_etaleRestrictTorsor {T' : Scheme.{u}} (r : T' ⟶ T) [Etale r] (P : Torsor T.smallEtaleTopology G)
    (x : (etaleRestrictTorsor r P).obj.obj (op (Etale.top T'))) : Nonempty (P.obj.obj (op (Etale.mk r))) := by
  let b : Etale.mk r ⟶ (Etale.map r).obj (Etale.top T') :=
    MorphismProperty.Over.homMk (𝟙 T') ((Category.id_comp _).trans (Category.id_comp _))
  exact ⟨P.obj.map b.op x⟩

end Sections

/-! ### When `R¹f_* F` is trivial -/

section General

variable {X S : Scheme.{u}} (f : X ⟶ S) {F : X.Etaleᵒᵖ ⥤ GrpCat.{u}}
  (hF : Presieve.IsSheaf X.smallEtaleTopology (F ⋙ CategoryTheory.forget GrpCat))

/-- The sheaf `R¹f_* F` has only one section over each étale scheme `W` if and only if every torsor on `X ×_S W` is trivial
locally on `W`. -/
theorem subsingleton_directImageR1_iff :
    (∀ W : S.Etale, Subsingleton ((directImageR1 f hF).obj.obj (op W))) ↔
      ∀ (W : S.Etale) (P : R1Torsor f F W) (w : W.left), ∃ (V : Scheme.{u}) (v : V ⟶ W.left) (_ : Etale v),
        w ∈ Set.range v ∧ Nonempty (P.obj.obj (op (Etale.mk (pullback.fst (overBase f W) v)))) := by
  have hA := isDirectImageR1_directImageR1 f hF
  constructor
  · intro h W P w
    let t : R1Torsor f F W := Torsor.trivial _ _ (isSheaf_restrictGroup hF (overProj f W))
    obtain ⟨V, v, hv, hw, ⟨e⟩⟩ := hA.eq_local W P t ((h W).elim _ _) w
    refine ⟨V, v, hv, hw, nonempty_of_etaleRestrictTorsor _ P (e.inv.hom.app _ ?_)⟩
    exact (1 : (restrictGroup (restrictGroup F (overProj f W)) (pullback.fst (overBase f W) v)).obj (op (Etale.top _)))
  · intro h W
    -- all torsors have the class of the trivial torsor
    have key (Z : S.Etale) (Q : R1Torsor f F Z) : directImageR1Class f hF Z Q =
        directImageR1Class f hF Z (Torsor.trivial _ _ (isSheaf_restrictGroup hF (overProj f Z))) := by
      refine (hA.class_eq_iff (hF := hF)).2 fun z ↦ ?_
      obtain ⟨V, v, hv, hz, ⟨x⟩⟩ := h Z Q z
      obtain ⟨y⟩ := etaleRestrictTorsor_nonempty (pullback.fst (overBase f Z) v) Q x
      have hS := isSheaf_restrictGroup (isSheaf_restrictGroup hF (overProj f Z)) (pullback.fst (overBase f Z) v)
      obtain ⟨e⟩ := nonempty_iso_trivial_of_top hS _ y
      obtain ⟨e'⟩ := nonempty_iso_trivial_of_top hS (etaleRestrictTorsor (pullback.fst (overBase f Z) v)
        (Torsor.trivial _ _ (isSheaf_restrictGroup hF (overProj f Z))))
        (1 : (restrictGroup (restrictGroup F (overProj f Z)) (pullback.fst (overBase f Z) v)).obj (op (Etale.top _)))
      exact ⟨V, v, hv, hz, ⟨e ≪≫ e'.symm⟩⟩
    refine ⟨fun x y ↦ eq_of_etaleAgreementLocus_eq_univ fun w ↦ ?_⟩
    obtain ⟨V₁, a₁, P₁, ⟨v₁, hv₁⟩, h₁⟩ := hA.exists_local W x w
    obtain ⟨V₂, a₂, P₂, ⟨v₂, hv₂⟩, h₂⟩ := hA.exists_local W y w
    obtain ⟨Z, p, q, z, hpq, hp, -⟩ := Etale.exists_fibreProd_of_left_eq a₁ a₂ v₁ v₂ (hv₁.trans hv₂.symm)
    obtain ⟨Q₁, hQ₁⟩ := exists_isRestriction hF p P₁
    obtain ⟨Q₂, hQ₂⟩ := exists_isRestriction hF q P₂
    refine ⟨Z, p ≫ a₁, z, ?_, ?_⟩
    · have e₁ : (directImageR1 f hF).obj.map (p ≫ a₁).op x = directImageR1Class f hF Z Q₁ := by
        rw [op_comp, Functor.map_comp_apply, h₁]
        exact hA.map_eq p P₁ Q₁ hQ₁
      have e₂ : (directImageR1 f hF).obj.map (p ≫ a₁).op y = directImageR1Class f hF Z Q₂ := by
        rw [hpq, op_comp, Functor.map_comp_apply, h₂]
        exact hA.map_eq q P₂ Q₂ hQ₂
      rw [e₁, e₂, key Z Q₁, key Z Q₂]
    · have h₃ : (p ≫ a₁).left z = a₁.left (p.left z) := Scheme.Hom.comp_apply _ _ _
      rw [h₃, hp, hv₁]

end General

/-! ### Open immersions -/

section Open

/-- The restriction of a torsor along an étale map, if the groups are identified. -/
def pullTorsor {T₁ T₂ : Scheme.{u}} (k : T₁ ⟶ T₂) [Etale k] {G₁ : T₁.Etaleᵒᵖ ⥤ GrpCat.{u}} {G₂ : T₂.Etaleᵒᵖ ⥤ GrpCat.{u}}
    (e : G₁ ≅ (Etale.map k).op ⋙ G₂) (P : Torsor T₂.smallEtaleTopology G₂) : Torsor T₁.smallEtaleTopology G₁ :=
  P.pushforward (Etale.map k) e fun M ↦ (P.restrict T₁.smallEtaleTopology (Etale.map k)).nonemptySieve_mem M

variable {X : Scheme.{u}} (U : X.Opens) (F : X.Etaleᵒᵖ ⥤ GrpCat.{u}) (W : X.Etale)

instance etale_hom_of_etale : Etale W.hom := W.prop

/-- The part of `W` over `U`, as an open subscheme and as a fibre product. -/
def openPartIso : (W.hom ⁻¹ᵁ U).toScheme ≅ overEtale U.ι W :=
  (isPullback_morphismRestrict W.hom U).flip.isoPullback

theorem openPartIso_hom_base : (openPartIso U W).hom ≫ overBase U.ι W = (W.hom ⁻¹ᵁ U).ι :=
  (isPullback_morphismRestrict W.hom U).flip.isoPullback_hom_fst

theorem openPartIso_inv_ι : (openPartIso U W).inv ≫ (W.hom ⁻¹ᵁ U).ι = overBase U.ι W :=
  (isPullback_morphismRestrict W.hom U).flip.isoPullback_inv_fst

theorem openPartIso_hom_proj : (openPartIso U W).hom ≫ overProj U.ι W ≫ U.ι = (W.hom ⁻¹ᵁ U).ι ≫ W.hom := by
  rw [← pullback.condition, ← Category.assoc, openPartIso_hom_base]

theorem openPartIso_inv_proj : (openPartIso U W).inv ≫ (W.hom ⁻¹ᵁ U).ι ≫ W.hom = overProj U.ι W ≫ U.ι := by
  rw [← openPartIso_hom_proj, Iso.inv_hom_id_assoc]

/-- The two restrictions of the group `F` to the part of `W` over `U`. -/
def openPartGroupIso : restrictGroup (restrictGroup F W.hom) (W.hom ⁻¹ᵁ U).ι ≅
    (Etale.map (openPartIso U W).hom).op ⋙ restrictGroup (restrictGroup F U.ι) (overProj U.ι W) :=
  (restrictGroupTwice F (ρ := (W.hom ⁻¹ᵁ U).ι) (e := W.hom) rfl).symm ≪≫
    restrictGroupTwice F (ρ := (openPartIso U W).hom) (e := overProj U.ι W ≫ U.ι) (openPartIso_hom_proj U W) ≪≫
      Functor.isoWhiskerLeft (Etale.map (openPartIso U W).hom).op
        (restrictGroupTwice F (ρ := overProj U.ι W) (e := U.ι) rfl)

/-- The same in the other direction. -/
def openPartGroupIso' : restrictGroup (restrictGroup F U.ι) (overProj U.ι W) ≅
    (Etale.map (openPartIso U W).inv).op ⋙ restrictGroup (restrictGroup F W.hom) (W.hom ⁻¹ᵁ U).ι :=
  (restrictGroupTwice F (ρ := overProj U.ι W) (e := U.ι) rfl).symm ≪≫
    restrictGroupTwice F (ρ := (openPartIso U W).inv) (e := (W.hom ⁻¹ᵁ U).ι ≫ W.hom) (openPartIso_inv_proj U W) ≪≫
      Functor.isoWhiskerLeft (Etale.map (openPartIso U W).inv).op
        (restrictGroupTwice F (ρ := (W.hom ⁻¹ᵁ U).ι) (e := W.hom) rfl)

/-- For `v : V ⟶ W` étale, a map from `(X ×_S W) ×_W V` to the part of `V` over `U`. -/
def pullbackToOpenPart {V : Scheme.{u}} (v : V ⟶ W.left) [Etale v] (N : W.left.Etale) (a : V ⟶ N.left) (ha : a ≫ N.hom = v) :
    Etale.mk (pullback.fst (overBase U.ι W) v) ⟶
      (Etale.map (openPartIso U W).hom).obj ((Etale.pullback (W.hom ⁻¹ᵁ U).ι).obj N) :=
  MorphismProperty.Over.homMk
    (pullback.lift (pullback.snd (overBase U.ι W) v ≫ a) (pullback.fst (overBase U.ι W) v ≫ (openPartIso U W).inv) (by
      rw [Category.assoc, ha, Category.assoc, openPartIso_inv_ι, pullback.condition])) (by
    change pullback.lift _ _ _ ≫ pullback.snd N.hom (W.hom ⁻¹ᵁ U).ι ≫ (openPartIso U W).hom = _
    rw [pullback.lift_snd_assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rfl)

/-- For `v : V ⟶ W` étale and `M` étale over `W` with a map to `V`, a map from the part of `M` over `U` to `(X ×_S W) ×_W V`. -/
def openPartToPullback {V : Scheme.{u}} (v : V ⟶ W.left) [Etale v] (M : W.left.Etale) (a : M.left ⟶ V) (ha : a ≫ v = M.hom) :
    (Etale.pullback (W.hom ⁻¹ᵁ U).ι).obj M ⟶
      (Etale.map (openPartIso U W).inv).obj (Etale.mk (pullback.fst (overBase U.ι W) v)) :=
  MorphismProperty.Over.homMk
    (pullback.lift (pullback.snd M.hom (W.hom ⁻¹ᵁ U).ι ≫ (openPartIso U W).hom) (pullback.fst M.hom (W.hom ⁻¹ᵁ U).ι ≫ a) (by
      rw [Category.assoc, openPartIso_hom_base, Category.assoc, ha, pullback.condition])) (by
    change pullback.lift _ _ _ ≫ pullback.fst (overBase U.ι W) v ≫ (openPartIso U W).inv = _
    rw [pullback.lift_fst_assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rfl)

/-- Torsors on the part of `W` over `U` are trivial locally on `W`: the two forms of this condition. -/
theorem forall_isLocallyTrivialAlong_iff :
    (∀ R : Torsor (W.hom ⁻¹ᵁ U).toScheme.smallEtaleTopology (restrictGroup (restrictGroup F W.hom) (W.hom ⁻¹ᵁ U).ι),
      R.IsLocallyTrivialAlong W.left.smallEtaleTopology (Etale.pullback (W.hom ⁻¹ᵁ U).ι)) ↔
    ∀ (P : R1Torsor U.ι (restrictGroup F U.ι) W) (w : W.left), ∃ (V : Scheme.{u}) (v : V ⟶ W.left) (_ : Etale v),
      w ∈ Set.range v ∧ Nonempty (P.obj.obj (op (Etale.mk (pullback.fst (overBase U.ι W) v)))) := by
  constructor
  · intro h P w
    obtain ⟨N, a, n, ⟨x⟩, hn⟩ := (mem_smallEtaleTopology_iff _ _).1
      (h (pullTorsor (openPartIso U W).hom (openPartGroupIso U F W) P) (Etale.top W.left)) w
    have hN : Etale N.hom := N.prop
    have ha : a.left = N.hom := (Category.comp_id _).symm.trans (MorphismProperty.Over.w a)
    exact ⟨N.left, N.hom, hN, ⟨n, by rw [← ha]; exact hn⟩,
      ⟨P.obj.map (pullbackToOpenPart U W N.hom N (𝟙 _) (Category.id_comp _)).op x⟩⟩
  · intro h R N
    refine (mem_smallEtaleTopology_iff _ _).2 fun n ↦ ?_
    have hN : Etale N.hom := N.prop
    obtain ⟨V, v, hv, ⟨y, hy⟩, ⟨x⟩⟩ := h (pullTorsor (openPartIso U W).inv (openPartGroupIso' U F W) R) (N.hom n)
    obtain ⟨z, hz, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := N.hom) (g := v) n y hy.symm
    let M : W.left.Etale := Etale.mk (pullback.fst N.hom v ≫ N.hom)
    exact ⟨M, MorphismProperty.Over.homMk (pullback.fst N.hom v) rfl, z,
      ⟨R.obj.map (openPartToPullback U W v M (pullback.snd N.hom v) pullback.condition.symm).op x⟩, hz⟩

variable {F}
variable (hF : Presieve.IsSheaf X.smallEtaleTopology (F ⋙ CategoryTheory.forget GrpCat))

/-- **XIV.1.1 2°, (i) ⇔ (ii)** for `n = 3`: `F` has étale `Y`-depth `≥ 3` if and only if `F → i_* i^* F` is bijective (this is
`HasEtaleDepth U F 2`, see `hasEtaleDepth_two_iff`) and the sheaf `R¹i_*(i^* F)` is trivial: it has only one section over each étale
scheme. -/
theorem hasEtaleDepthGroup_three_iff_directImageR1 : HasEtaleDepthGroup U F hF 3 ↔
    HasEtaleDepth U (PresheafOfGroups.toSheaf F hF) 2 ∧
      ∀ W : X.Etale, Subsingleton ((directImageR1 U.ι (isSheaf_restrictGroup hF U.ι)).obj.obj (op W)) := by
  rw [hasEtaleDepthGroup_iff_locallyTrivial, subsingleton_directImageR1_iff]
  have h₀ : HasEtaleDepth U (PresheafOfGroups.toSheaf F hF) 3 ↔ HasEtaleDepth U (PresheafOfGroups.toSheaf F hF) 2 :=
    ⟨fun h ↦ h.mono U _ (by lia), fun h W W' i hi ↦ ⟨fun _ ↦ (h i hi).1 one_le_two, fun _ ↦ (h i hi).2 le_rfl⟩⟩
  rw [h₀]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · intro h W
    exact (forall_isLocallyTrivialAlong_iff U F W).1 (h le_rfl W)
  · intro h _ W
    exact (forall_isLocallyTrivialAlong_iff U F W).2 (h W)

end Open

end SGA.SGA2.ExposeXIV
