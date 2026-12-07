/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.DirectImageR1Etale
import SGA.SGA1.ExposeXIII.StrataCharts
import SGA.SGA1.ExposeXIII.TameR1Comparison

/-!
# SGA 1, Exposé XIII, 2.1.2: `R¹_tame i_* F` as a sheaf of small sets

* `IsTameTorsor`: a torsor on `U ×_X W` is tame.
* `tameR1Sheaf`: the subsheaf of `R¹i_* F` whose sections are locally the classes of tame torsors.
* `nonempty_tameR1_iso`: it is the sheaf `R¹_tame i_* F` of XIII 2.1.2 (`tameR1`), which is defined with large sets.
* `nonempty_etalePullback_tameR1Sheaf_iso`: its inverse image on a scheme `W` étale over `X` is the sheaf `R¹_tame` for `U ×_X W ⟶ W`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite TopologicalSpace
open AlgebraicGeometry.Scheme (SectionMap etalePullback)

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace SGA.SGA1.ExposeXIII

section Def

variable {X S U : Scheme.{u}} (p : X ⟶ S) (Y : Set X) {i : U ⟶ X} [IsOpenImmersion i] {F : U.Etaleᵒᵖ ⥤ GrpCat.{u}}

/-- A torsor on `U ×_X W` is tame along the divisor, relative to `S`. -/
def IsTameTorsor {W : X.Etale} (P : R1Torsor i F W) : Prop :=
  haveI : IsOpenImmersion (overBase i W) := inferInstanceAs (IsOpenImmersion (pullback.fst W.hom i))
  IsTameOn (W.hom ≫ p) (W.hom ⁻¹' Y) (overBase i W) P.toSheaf

variable {p Y}

/-- Isomorphic torsors have isomorphic sheaves. -/
def torsorToSheafIso {Z : Scheme.{u}} {G : Z.Etaleᵒᵖ ⥤ GrpCat.{u}} {P Q : Torsor Z.smallEtaleTopology G} (j : P ≅ Q) : P.toSheaf ≅ Q.toSheaf :=
  ObjectProperty.isoMk _ ((sheafToPresheaf _ _).mapIso (Torsor.forget.mapIso j))

lemma IsTameTorsor.of_iso {W : X.Etale} {P Q : R1Torsor i F W} (h : IsTameTorsor p Y P) (j : P ≅ Q) : IsTameTorsor p Y Q :=
  IsTameOn.of_iso (torsorToSheafIso j) h

variable (hY : IsNormalCrossingsSupport p Y) (hF : Presieve.IsSheaf U.smallEtaleTopology (F ⋙ forget GrpCat))

include hY hF in
/-- The restriction of a tame torsor is tame. -/
lemma IsTameTorsor.restrict {W W' : X.Etale} {a : W' ⟶ W} {P : R1Torsor i F W} {Q : R1Torsor i F W'} (hP : IsTameTorsor p Y P)
    (h : IsRestriction a P Q) : IsTameTorsor p Y Q := by
  obtain ⟨⟨Q', hQ', hQt⟩, -⟩ := tameR1_map_class hY hF h ⟨P, rfl, hP⟩
  obtain ⟨j⟩ := (Torsor.class_eq_class_iff _ _).1 hQ'
  exact IsTameTorsor.of_iso (P := Q') hQt j

/-- The sections of `R¹i_* F` that are locally the classes of tame torsors. -/
def tameR1Subfunctor : Subfunctor (directImageR1 i hF).obj where
  obj W := {z | ∀ w : W.unop.left, ∃ (W' : X.Etale) (a : W' ⟶ W.unop) (P : R1Torsor i F W'), w ∈ Set.range a.left ∧ IsTameTorsor p Y P ∧
    (directImageR1 i hF).obj.map a.op z = directImageR1Class i hF W' P}
  map {W W₁} b z hz w₁ := by
    obtain ⟨W', a, P, ⟨w', hw'⟩, hP, hz'⟩ := hz (b.unop.left w₁)
    obtain ⟨x, hx₁, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := b.unop.left) (g := a.left) w₁ w' hw'.symm
    let p₁ := Scheme.Etale.fibreOverFst b.unop a
    let p₂ := Scheme.Etale.fibreOverSnd b.unop a
    have hp : p₁ ≫ b.unop = p₂ ≫ a := Scheme.Etale.fibreOver_condition b.unop a
    obtain ⟨Q, hQ⟩ := exists_isRestriction hF p₂ P
    refine ⟨_, p₁, Q, ⟨x, hx₁⟩, hP.restrict hY hF hQ, ?_⟩
    rw [← (isDirectImageR1_directImageR1 i hF).map_eq p₂ P Q hQ, ← hz', ← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← hp]
    rfl

/-- XIII 2.1.2: the sheaf `R¹_tame i_* F`, as a sheaf of small sets. It is a subsheaf of `R¹i_* F`. -/
def tameR1Sheaf : Sheaf X.smallEtaleTopology (Type u) :=
  ⟨(tameR1Subfunctor hY hF (i := i)).toFunctor, (isSheaf_iff_isSheaf_of_type _ _).2 <|
    (Subfunctor.isSheaf_iff _ ((isSheaf_iff_isSheaf_of_type _ _).1 (directImageR1 i hF).property)).2 fun W z hz w ↦ by
      obtain ⟨W', a, w', ha, hw'⟩ := (Scheme.mem_smallEtaleTopology_iff _ _).1 hz w
      obtain ⟨W'', b, P, ⟨w'', hw''⟩, hP, h⟩ := ha w'
      refine ⟨W'', b ≫ a, P, ⟨w'', ?_⟩, hP, ?_⟩
      · exact (Scheme.Hom.comp_apply _ _ _).trans ((congrArg a.left hw'').trans hw')
      · rw [op_comp, Functor.map_comp_apply]
        exact h⟩

/-- The class of a tame torsor. -/
def tameR1SheafClass {W : X.Etale} (P : R1Torsor i F W) (hP : IsTameTorsor p Y P) : (tameR1Sheaf hY hF (i := i)).obj.obj (op W) :=
  ⟨directImageR1Class i hF W P, fun w ↦ by
    obtain ⟨Q, hQ⟩ := exists_isRestriction hF (𝟙 W) P
    exact ⟨W, 𝟙 W, Q, ⟨w, rfl⟩, hP.restrict hY hF hQ, (isDirectImageR1_directImageR1 i hF).map_eq (𝟙 W) P Q hQ⟩⟩

/-- **XIII 2.1.2**: `tameR1Sheaf` is the sheaf `R¹_tame i_* F` of XIII 2.1.2. (The second one is defined with large sets.) -/
theorem nonempty_tameR1_iso : Nonempty (tameR1 hY hF (i := i) ≅ (tameR1Sheaf hY hF (i := i)).obj ⋙ uliftFunctor.{u + 1}) := by
  let A := directImageR1 i hF
  have hA := isDirectImageR1_directImageR1 i hF
  let τ := tameR1ToDirectImageR1 hY hF hA
  have hmem (W : X.Etaleᵒᵖ) (x : (tameR1 hY hF (i := i)).obj W) : (τ.app W x).down ∈ (tameR1Subfunctor hY hF (i := i)).obj W := by
    have h₁ : ULift.up (τ.app W x).down ∈ Set.range (τ.app (op W.unop)) := ⟨x, rfl⟩
    exact (mem_range_tameR1ToDirectImageR1_iff hY hF hA W.unop _).1 h₁
  let φ (W : X.Etaleᵒᵖ) (x : (tameR1 hY hF (i := i)).obj W) : ULift.{u + 1} ((tameR1Subfunctor hY hF (i := i)).obj W) := ⟨⟨(τ.app W x).down, hmem W x⟩⟩
  have hφ (W : X.Etaleᵒᵖ) : Function.Bijective (φ W) := by
    refine ⟨fun x y h ↦ ?_, fun z ↦ ?_⟩
    · refine injective_tameR1ToDirectImageR1 hY hF hA W.unop (ULift.ext _ _ ?_)
      exact congrArg (fun q : ULift.{u + 1} ((tameR1Subfunctor hY hF (i := i)).obj W) ↦ q.down.1) h
    · obtain ⟨x, hx⟩ := (mem_range_tameR1ToDirectImageR1_iff hY hF hA W.unop z.down.1).2 z.down.2
      exact ⟨x, ULift.ext _ _ (Subtype.ext (congrArg ULift.down hx))⟩
  refine ⟨NatIso.ofComponents (fun W ↦ (Equiv.ofBijective _ (hφ W)).toIso) fun {W W'} a ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_⟩
  refine ULift.ext _ _ (Subtype.ext ?_)
  exact congrArg ULift.down (NatTrans.naturality_apply τ a x)

end Def

section Etale

variable {X S U X' U' : Scheme.{u}} {p : X ⟶ S} {Y : Set X} {i : U ⟶ X} [IsOpenImmersion i] {i' : U' ⟶ X'} [IsOpenImmersion i'] {g : X' ⟶ X}
  {h : U' ⟶ U} [Etale g] [Etale h] (hX : IsPullback h i' i g) {F : U.Etaleᵒᵖ ⥤ GrpCat.{u}}
  (hF : Presieve.IsSheaf U.smallEtaleTopology (F ⋙ forget GrpCat)) (hY : IsNormalCrossingsSupport p Y)

include hF hY in
/-- A torsor on `U ×_X T` is tame if and only if the same torsor, seen on `U' ×_{X'} T`, is tame. -/
lemma isTameTorsor_iff_of_isR1Inverse {T : X'.Etale} (hFl : Scheme.IsLocallyConstantFiniteSheaf (groupSheaf hF))
    {P : R1Torsor i F (etaleImage (g := g) T)} {P' : R1Torsor i' (restrictGroup F h) T}
    (hP : IsR1Inverse hX.w (𝟙 T.left) (etaleImage_w T) (idOn F h) P P') : IsTameTorsor p Y P ↔ IsTameTorsor (g ≫ p) (g ⁻¹' Y) P' := by
  have hT : Etale T.hom := T.prop
  let W := etaleImage (g := g) T
  have hF' : Presieve.IsSheaf U'.smallEtaleTopology (restrictGroup F h ⋙ forget GrpCat) := isSheaf_restrictGroup hF h
  let ε := etaleChange hX T
  obtain ⟨Θ, hΘ⟩ := hP
  have HΘ : Θ.IsInverseImage := Scheme.isInverseImage_of_isEquivariant (G := restrictGroup F (overProj i W))
    (G' := restrictGroup (restrictGroup F h) (overProj i' T)) (isInverseImage_r1ChangeMap (isInverseImage_idOn h))
      (isGroupMap_r1ChangeMap (isGroupMap_idOn h)) hΘ
  let j : (etalePullback ε).obj P.toSheaf ≅ P'.toSheaf := asIso (Scheme.IsInverseImageMap.toHom (A := P.toSheaf) (A' := P'.toSheaf) HΘ.isInverseImageMap)
  have hPl : Scheme.IsLocallyConstantFiniteSheaf P.toSheaf := Scheme.isLocallyConstantFiniteSheaf_torsor (isSheaf_restrictGroup hF _)
    ((hFl.etalePullback (overProj i W)).of_iso ((Scheme.etalePullbackIsoRestrict (overProj i W)).app _)) P
  have hε : ε ≫ overBase i W = overBase i' T := (overChange_base _ _ _).trans (Category.comp_id _)
  have hY' : IsNormalCrossingsSupport (W.hom ≫ p) (W.hom ⁻¹' Y) := hY.comp_etale W.hom
  constructor
  · intro hPt
    have h₁ := IsTameOn.of_weaklyEtale hY' hPl hPt (𝟙 W.left) (overBase i' T) ε (hε.trans (Category.comp_id _).symm)
    refine IsTameOn.of_iso j ?_
    exact IsTamelyRamifiedSheaf.congr (by rw [Category.id_comp]; exact Category.assoc _ _ _) rfl h₁
  · intro hPt
    have hP'l : Scheme.IsLocallyConstantFiniteSheaf P'.toSheaf := (hPl.etalePullback ε).of_iso j
    have hY'' : IsNormalCrossingsSupport (T.hom ≫ g ≫ p) (T.hom ⁻¹' (g ⁻¹' Y)) := (hY.comp_etale g).comp_etale T.hom
    have hε' : etaleChangeInv hX T ≫ overBase i' T = overBase i W := etaleChangeInv_base hX T
    have h₁ := IsTameOn.of_weaklyEtale hY'' hP'l hPt (𝟙 T.left) (overBase i W) (etaleChangeInv hX T) (hε'.trans (Category.comp_id _).symm)
    let j' : (etalePullback (etaleChangeInv hX T)).obj P'.toSheaf ≅ P.toSheaf :=
      (etalePullback (etaleChangeInv hX T)).mapIso j.symm ≪≫ (Scheme.etalePullbackComp (etaleChangeInv hX T) ε).app _ ≪≫
        eqToIso (by rw [etaleChangeInv_change]) ≪≫ etalePullbackIdIso P.toSheaf
    refine IsTameOn.of_iso j' ?_
    exact IsTamelyRamifiedSheaf.congr (by rw [Category.id_comp]; exact (Category.assoc _ _ _).symm) rfl h₁

/-- The map from a scheme étale over `W₁`, seen over `X`. -/
abbrev etaleImageHom {W₁ : X.Etale} {T₁ : X'.Etale} (k₁ : T₁.left ⟶ W₁.left) (hk₁ : k₁ ≫ W₁.hom = T₁.hom ≫ g) : etaleImage (g := g) T₁ ⟶ W₁ :=
  MorphismProperty.Over.homMk k₁ hk₁

omit [IsOpenImmersion i] [IsOpenImmersion i'] in
include hF in
/-- Restrictions are compatible with the change of scheme. -/
lemma IsR1Inverse.restrict_etaleImage {T₁ T₂ : X'.Etale} (d : T₂ ⟶ T₁) (d' : etaleImage (g := g) T₂ ⟶ etaleImage (g := g) T₁) (hd : d'.left = d.left)
    {A : R1Torsor i F (etaleImage (g := g) T₁)}
    {A' : R1Torsor i' (restrictGroup F h) T₁} {A₂ : R1Torsor i F (etaleImage (g := g) T₂)} {A₂' : R1Torsor i' (restrictGroup F h) T₂}
    (hA₁ : IsR1Inverse hX.w (𝟙 T₁.left) (etaleImage_w T₁) (idOn F h) A A') (hA₂ : IsRestriction d' A A₂)
    (hA₂' : IsRestriction d A' A₂') : IsR1Inverse hX.w (𝟙 T₂.left) (etaleImage_w T₂) (idOn F h) A₂ A₂' := by
  have hF' : Presieve.IsSheaf U'.smallEtaleTopology (restrictGroup F h ⋙ forget GrpCat) := isSheaf_restrictGroup hF h
  obtain ⟨B, hB⟩ := exists_isR1Inverse (w := hX.w) (k := 𝟙 T₂.left) (hk := etaleImage_w T₂) hF hF' (isInverseImage_idOn h) (isGroupMap_idOn h) A₂
  have hkk : d.left ≫ (etaleImage (g := g) T₁).hom = T₂.hom ≫ g := by
    have e₁ : d.left ≫ T₁.hom = T₂.hom := MorphismProperty.Over.w d
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ g) e₁)
  have h₁ : IsR1Inverse hX.w d.left hkk (idOn F h) A A₂' := hA₁.restrict hA₂' (Category.comp_id d.left)
  have h₂ : IsR1Inverse hX.w d.left hkk (idOn F h) A B := hB.of_isRestriction hA₂ ((Category.id_comp d'.left).trans hd)
  obtain ⟨j⟩ := IsR1Inverse.nonempty_iso (isInverseImage_idOn h) (isGroupMap_idOn h) h₂ h₁
  exact hB.of_iso (Iso.refl _) j

/-- The map of sections `Ψ` sends the class of a torsor on `X ×_S T` to the class of the same torsor on `X' ×_{S'} T`. -/
def IsEtaleClassMap (Ψ : SectionMap g (directImageR1 i hF).obj (directImageR1 i' (isSheaf_restrictGroup hF h)).obj) : Prop :=
  ∀ (T : X'.Etale) (P : R1Torsor i F (etaleImage (g := g) T)) (P' : R1Torsor i' (restrictGroup F h) T),
    IsR1Inverse hX.w (𝟙 T.left) (etaleImage_w T) (idOn F h) P P' → Ψ.app (𝟙 T.left) (etaleImage_w T) (directImageR1Class i hF _ P) =
      directImageR1Class i' (isSheaf_restrictGroup hF h) T P'

omit [IsOpenImmersion i] [IsOpenImmersion i'] in
/-- The map of sections from `R¹i_* F` to `R¹i'_* F'` exists. -/
lemma exists_isEtaleClassMap : ∃ Ψ, IsEtaleClassMap hX hF Ψ := by
  have hF' : Presieve.IsSheaf U'.smallEtaleTopology (restrictGroup F h ⋙ forget GrpCat) := isSheaf_restrictGroup hF h
  have H := IsDirectImageR1.existsUnique_baseChange (f := i) (f' := i') (g := g) (w := hX.w) (F := F) (F' := restrictGroup F h) (Φ := idOn F h) hF hF'
    (isInverseImage_idOn h) (isGroupMap_idOn h) (isDirectImageR1_directImageR1 i hF) (isDirectImageR1_directImageR1 i' hF')
  obtain ⟨Ψ, hΨ⟩ := H.exists
  refine ⟨Ψ, ?_⟩
  intro T P P' hP
  exact hΨ (U := etaleImage (g := g) T) (V := T) (𝟙 T.left) (etaleImage_w T) P P' hP

variable {Ψ : SectionMap g (directImageR1 i hF).obj (directImageR1 i' (isSheaf_restrictGroup hF h)).obj} (hΨ : IsEtaleClassMap hX hF Ψ)

include hΨ in
/-- The map of sections sends the classes of tame torsors to the classes of tame torsors. -/
lemma app_mem_tameR1Subfunctor (hFl : Scheme.IsLocallyConstantFiniteSheaf (groupSheaf hF)) ⦃W : X.Etale⦄ ⦃T : X'.Etale⦄ (k : T.left ⟶ W.left)
    (hk : k ≫ W.hom = T.hom ≫ g) {z : (directImageR1 i hF).obj.obj (op W)} (hz : z ∈ (tameR1Subfunctor hY hF (i := i)).obj (op W)) :
    Ψ.app k hk z ∈ (tameR1Subfunctor (hY.comp_etale g) (isSheaf_restrictGroup hF h) (i := i')).obj (op T) := fun t ↦ by
  have hF' : Presieve.IsSheaf U'.smallEtaleTopology (restrictGroup F h ⋙ forget GrpCat) := isSheaf_restrictGroup hF h
  obtain ⟨W₁, a, P, ⟨w₁, hw₁⟩, hP, hzP⟩ := hz (k t)
  obtain ⟨T₁, b, k₁, t₁, hk₁, hka, ht₁, hkt⟩ := exists_lift_over k hk a t w₁ hw₁
  let c := etaleImageHom k₁ hk₁
  obtain ⟨Q, hQ⟩ := exists_isRestriction hF c P
  obtain ⟨Q', hQ'⟩ := exists_isR1Inverse (w := hX.w) (k := 𝟙 T₁.left) (hk := etaleImage_w T₁) hF hF' (isInverseImage_idOn h) (isGroupMap_idOn h) Q
  refine ⟨T₁, b, Q', ⟨t₁, ht₁⟩, (isTameTorsor_iff_of_isR1Inverse hX hF hY hFl hQ').1 (hP.restrict hY hF hQ), ?_⟩
  have hkb : (b.left ≫ k) ≫ W.hom = T₁.hom ≫ g := by rw [Category.assoc, hk, ← Category.assoc, MorphismProperty.Over.w b]
  refine (Ψ.map_app k hk b (b.left ≫ k) hkb rfl z).trans ((Ψ.app_map k₁ hk₁ a (b.left ≫ k) hkb hka z).symm.trans ?_)
  refine (Ψ.app_map (𝟙 T₁.left) (etaleImage_w T₁) c k₁ hk₁ (Category.id_comp k₁) ((directImageR1 i hF).obj.map a.op z)).symm.trans ?_
  rw [hzP, (isDirectImageR1_directImageR1 i hF).map_eq c P Q hQ]
  exact hΨ T₁ Q Q' hQ'

omit [IsOpenImmersion i] [IsOpenImmersion i'] in
include hΨ in
/-- Two classes of torsors on `X ×_S T` with the same image are equal near each point. -/
lemma exists_map_eq_of_app_eq {T : X'.Etale} {R R₁ : R1Torsor i F (etaleImage (g := g) T)}
    (he : Ψ.app (𝟙 T.left) (etaleImage_w T) (directImageR1Class i hF _ R) = Ψ.app (𝟙 T.left) (etaleImage_w T) (directImageR1Class i hF _ R₁)) (t : T.left) :
    ∃ (T₂ : X'.Etale) (d : T₂ ⟶ T), t ∈ Set.range d.left ∧ (directImageR1 i hF).obj.map ((Scheme.Etale.map g).map d).op (directImageR1Class i hF _ R) =
      (directImageR1 i hF).obj.map ((Scheme.Etale.map g).map d).op (directImageR1Class i hF _ R₁) := by
  have hF' : Presieve.IsSheaf U'.smallEtaleTopology (restrictGroup F h ⋙ forget GrpCat) := isSheaf_restrictGroup hF h
  have hA := isDirectImageR1_directImageR1 i hF
  obtain ⟨R', hR'⟩ := exists_isR1Inverse (w := hX.w) (k := 𝟙 T.left) (hk := etaleImage_w T) hF hF' (isInverseImage_idOn h) (isGroupMap_idOn h) R
  obtain ⟨R₁', hR₁'⟩ := exists_isR1Inverse (w := hX.w) (k := 𝟙 T.left) (hk := etaleImage_w T) hF hF' (isInverseImage_idOn h) (isGroupMap_idOn h) R₁
  rw [hΨ T R R' hR', hΨ T R₁ R₁' hR₁'] at he
  obtain ⟨V₀, v, hv, ⟨v₀, hv₀⟩, ⟨φ⟩⟩ := (isDirectImageR1_directImageR1 i' hF').eq_local T R' R₁' he t
  let d : etaleOver T v ⟶ T := etaleOverHom T v
  obtain ⟨R'₂, hR'₂⟩ := exists_isRestriction hF' d R'
  obtain ⟨R₁'₂, hR₁'₂⟩ := exists_isRestriction hF' d R₁'
  obtain ⟨θ⟩ := hR'₂.nonempty_iso_of_etaleRestrictTorsor hR₁'₂ φ
  obtain ⟨R₂, hR₂⟩ := exists_isRestriction hF ((Scheme.Etale.map g).map d) R
  obtain ⟨R₁₂, hR₁₂⟩ := exists_isRestriction hF ((Scheme.Etale.map g).map d) R₁
  obtain ⟨θ'⟩ := nonempty_iso_of_isR1Inverse hX hF (hR'.restrict_etaleImage hX hF d _ rfl hR₂ hR'₂) (hR₁'.restrict_etaleImage hX hF d _ rfl hR₁₂ hR₁'₂) θ
  refine ⟨etaleOver T v, d, ⟨v₀, hv₀⟩, ?_⟩
  rw [hA.map_eq _ R R₂ hR₂, hA.map_eq _ R₁ R₁₂ hR₁₂]
  exact hA.eq_of_iso (hF := hF) θ'

omit [IsOpenImmersion i] [IsOpenImmersion i'] in
include hΨ in
/-- Two sections of `R¹i_* F` with the same image are equal near each point. -/
lemma exists_map_eq_of_app_eq' {W : X.Etale} {z y : (directImageR1 i hF).obj.obj (op W)} {T : X'.Etale} (k : T.left ⟶ W.left)
    (hk : k ≫ W.hom = T.hom ≫ g) (hzy : Ψ.app k hk z = Ψ.app k hk y) (t : T.left) :
    ∃ (W' : X.Etale) (b : W' ⟶ W) (w : W'.left), b.left w = k t ∧ (directImageR1 i hF).obj.map b.op z = (directImageR1 i hF).obj.map b.op y := by
  have hA := isDirectImageR1_directImageR1 i hF
  obtain ⟨W₁, a₁, P₁, ⟨w₁, hw₁⟩, hz⟩ := hA.exists_local W z (k t)
  obtain ⟨W₂, a₂, Q, ⟨w₂, hw₂⟩, hy⟩ := hA.exists_local W₁ ((directImageR1 i hF).obj.map a₁.op y) w₁
  obtain ⟨P, hP⟩ := exists_isRestriction hF a₂ P₁
  have hwt : (a₂ ≫ a₁).left w₂ = k t := (Scheme.Hom.comp_apply _ _ _).trans ((congrArg a₁.left hw₂).trans hw₁)
  obtain ⟨T₁, b, k₁, t₁, hk₁, hka, ht₁, hkt⟩ := exists_lift_over k hk (a₂ ≫ a₁) t w₂ hwt
  let c := etaleImageHom k₁ hk₁
  obtain ⟨R, hR⟩ := exists_isRestriction hF c P
  obtain ⟨R₁, hR₁⟩ := exists_isRestriction hF c Q
  have hzR : (directImageR1 i hF).obj.map (c ≫ a₂ ≫ a₁).op z = directImageR1Class i hF _ R := by
    rw [op_comp, op_comp, Functor.map_comp_apply, Functor.map_comp_apply, hz, hA.map_eq a₂ P₁ P hP, hA.map_eq c P R hR]
  have hyR : (directImageR1 i hF).obj.map (c ≫ a₂ ≫ a₁).op y = directImageR1Class i hF _ R₁ := by
    rw [op_comp, op_comp, Functor.map_comp_apply, Functor.map_comp_apply, hy, hA.map_eq c Q R₁ hR₁]
  have hkb : (b.left ≫ k) ≫ W.hom = T₁.hom ≫ g := by rw [Category.assoc, hk, ← Category.assoc, MorphismProperty.Over.w b]
  have hcomp (x : (directImageR1 i hF).obj.obj (op W)) : (directImageR1 i' (isSheaf_restrictGroup hF h)).obj.map b.op (Ψ.app k hk x) =
      Ψ.app (𝟙 T₁.left) (etaleImage_w T₁) ((directImageR1 i hF).obj.map (c ≫ a₂ ≫ a₁).op x) := by
    refine (Ψ.map_app k hk b (b.left ≫ k) hkb rfl x).trans (Ψ.app_map (𝟙 T₁.left) (etaleImage_w T₁) (c ≫ a₂ ≫ a₁) (b.left ≫ k) hkb ?_ x).symm
    exact (Category.id_comp _).trans hka
  obtain ⟨T₂, d, ⟨t₂, ht₂⟩, hd⟩ := exists_map_eq_of_app_eq hX hF hΨ (R := R) (R₁ := R₁) (by rw [← hzR, ← hyR, ← hcomp, ← hcomp, hzy]) t₁
  refine ⟨etaleImage (g := g) T₂, (Scheme.Etale.map g).map d ≫ c ≫ a₂ ≫ a₁, t₂, ?_, ?_⟩
  · have e₁ : ((Scheme.Etale.map g).map d ≫ c ≫ a₂ ≫ a₁).left t₂ = (c ≫ a₂ ≫ a₁).left (d.left t₂) := Scheme.Hom.comp_apply _ _ _
    have e₂ : (c ≫ a₂ ≫ a₁).left t₁ = (a₂ ≫ a₁).left (k₁ t₁) := Scheme.Hom.comp_apply _ _ _
    rw [e₁, ht₂, e₂, hkt, hwt]
  · rw [op_comp, Functor.map_comp_apply, Functor.map_comp_apply, hzR, hyR]
    exact hd

/-- The map of sections from `R¹_tame i_* F` to `R¹_tame i'_* F'`. -/
def tameSectionMap (hFl : Scheme.IsLocallyConstantFiniteSheaf (groupSheaf hF)) :
    SectionMap g (tameR1Subfunctor hY hF (i := i)).toFunctor
      (tameR1Subfunctor (hY.comp_etale g) (isSheaf_restrictGroup hF h) (i := i')).toFunctor where
  app k hk z := ⟨Ψ.app k hk z.1, app_mem_tameR1Subfunctor hX hF hY hΨ hFl k hk z.2⟩
  map_app k hk a k' hk' hkk z := Subtype.ext (Ψ.map_app k hk a k' hk' hkk z.1)
  app_map k hk b k' hk' hkk z := Subtype.ext (Ψ.app_map k hk b k' hk' hkk z.1)

lemma isInverseImage_tameSectionMap (hFl : Scheme.IsLocallyConstantFiniteSheaf (groupSheaf hF)) :
    (tameSectionMap hX hF hY hΨ hFl).IsInverseImage where
  exists_local T z' t := by
    obtain ⟨T₁, b, P', ht, hP', hz'⟩ := z'.2 t
    obtain ⟨P, hP⟩ := exists_isR1Inverse_of_etale hX hF P'
    have hPt : IsTameTorsor p Y P := (isTameTorsor_iff_of_isR1Inverse hX hF hY hFl hP).2 hP'
    exact ⟨T₁, b, etaleImage (g := g) T₁, 𝟙 T₁.left, etaleImage_w T₁, tameR1SheafClass hY hF P hPt, ht,
      Subtype.ext (Eq.trans hz' (hΨ T₁ P P' hP).symm)⟩
  eq_local W z y T k hk hzy t := by
    obtain ⟨W', b, w, hw, e⟩ := exists_map_eq_of_app_eq' hX hF hΨ k hk (congrArg Subtype.val hzy) t
    exact ⟨W', b, w, hw, Subtype.ext e⟩

include hX in
/-- The inverse image of `R¹_tame i_* F` on a scheme étale over `X`. -/
theorem nonempty_etalePullback_tameR1Sheaf_iso (hFl : Scheme.IsLocallyConstantFiniteSheaf (groupSheaf hF)) :
    Nonempty ((etalePullback g).obj (tameR1Sheaf hY hF (i := i)) ≅
      tameR1Sheaf (hY.comp_etale g) (isSheaf_restrictGroup hF h) (i := i')) := by
  obtain ⟨Ψ, hΨ⟩ := exists_isEtaleClassMap hX hF
  have H := isInverseImage_tameSectionMap hX hF hY hΨ hFl
  exact ⟨asIso (Scheme.IsInverseImageMap.toHom (A := tameR1Sheaf hY hF (i := i))
    (A' := tameR1Sheaf (hY.comp_etale g) (isSheaf_restrictGroup hF h) (i := i')) H.isInverseImageMap)⟩

end Etale

end SGA.SGA1.ExposeXIII
