/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Etale.TorsorSubgroupSection
import SGA.SGA1.ExposeXIII.IndFiniteGroupProper
import SGA.SGA1.ExposeXIII.TameKummerIntegral

/-!
# SGA 1, Exposé XIII, 5.7: tame torsors become trivial on a Kummer covering

Notation of `SGA.SGA1.ExposeXIII.TameStrictlyLocal`. Let `S̄` be the strict localization of `S`, `G` a sheaf of groups on `S̄`, `F`
its inverse image on `Ū`, and `P` a torsor under `F`.

* `isStrictlyLocalOver_kummer`: the sections over a Kummer covering `K` of `Ū` of the inverse image of a sheaf of sets on `S̄` come from
  sections near the closed point.
* `exists_nonempty_kummer_of_embedsInConstant`: suppose that `G` embeds in the direct image of a finite constant group, by an integral
  morphism. If `P` is tame, it has a section over some Kummer covering of `Ū`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite IsLocalRing TopologicalSpace
open AlgebraicGeometry.Scheme (etalePullback etaleUnitApp SectionMap ConstantGroup RestrictsBijectively IsInverseImageMap
  isInverseImageMap_unit)

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA1.ExposeXIII

/-- The map of sections from a sheaf of sets to its inverse image. -/
noncomputable def unitSectionMap {T T' : Scheme.{u}} (m : T' ⟶ T) (A : Sheaf T.smallEtaleTopology (Type u)) :
    SectionMap m A.obj ((etalePullback m).obj A).obj :=
  SectionMap.ofFamily (etaleUnitApp m A) (isInverseImageMap_unit m A).naturality

lemma isInverseImage_unitSectionMap {T T' : Scheme.{u}} (m : T' ⟶ T) (A : Sheaf T.smallEtaleTopology (Type u)) :
    (unitSectionMap m A).IsInverseImage :=
  SectionMap.isInverseImage_ofFamily (isInverseImageMap_unit m A)

/-- A global section of an inverse image, on a strictly local scheme, comes from a section over an étale scheme through which the strictly
local scheme factors. -/
lemma exists_app_eq_of_isStrictlyHenselian {A₀ : CommRingCat.{u}} [IsStrictlyHenselian A₀] {T : Scheme.{u}} {s : Spec A₀ ⟶ T}
    {A : T.Etaleᵒᵖ ⥤ Type u} {A₁ : (Spec A₀).Etaleᵒᵖ ⥤ Type u} {Υ₁ : SectionMap s A A₁} (H : Υ₁.IsInverseImage)
    (z : A₁.obj (op (Scheme.Etale.top (Spec A₀)))) :
    ∃ (W : T.Etale) (τ : Spec A₀ ⟶ W.left) (hτ : τ ≫ W.hom = (Scheme.Etale.top (Spec A₀)).hom ≫ s) (a₀ : A.obj (op W)),
      z = Υ₁.app (W := W) (V := Scheme.Etale.top (Spec A₀)) τ hτ a₀ := by
  let Tp := Scheme.Etale.top (Spec A₀)
  obtain ⟨V, a, W, k, hk, a₀, ⟨v, hv⟩, ha₀⟩ := H.exists_local Tp z (closedPoint A₀)
  have hVe : Etale V.hom := V.prop
  have haV : a.left = V.hom := (Category.comp_id _).symm.trans (MorphismProperty.Over.w a)
  let Ω := ResidueField A₀
  let α : A₀ ⟶ .of Ω := CommRingCat.ofHom (IsLocalRing.residue A₀)
  have hαl : IsLocalHom α.hom := inferInstanceAs (IsLocalHom (IsLocalRing.residue A₀))
  have hcl : Spec.map α (closedPoint Ω) = closedPoint A₀ := Spec_closedPoint
  obtain ⟨l, hl, -⟩ := Scheme.exists_fac_of_etale_of_isSepClosed V.hom (Spec.map α) v
    ((congr($haV.symm v).trans hv).trans (hcl.symm.trans (congrArg _ (Subsingleton.elim _ _))))
  obtain ⟨σ, hσ, hσl⟩ := Scheme.exists_lift_of_isStrictlyHenselian α (𝟙 (Spec A₀)) V.hom l (by rw [hl, Category.comp_id])
  let s' : Tp ⟶ V := MorphismProperty.Over.homMk σ hσ
  have hs' : s' ≫ a = 𝟙 _ := (Scheme.Etale.isTerminalTop (Spec A₀)).hom_ext _ _
  have hτ : (σ ≫ k) ≫ W.hom = Tp.hom ≫ s := by
    rw [Category.assoc, hk, reassoc_of% hσ]
    exact (Category.id_comp _).symm
  refine ⟨W, σ ≫ k, hτ, a₀, ?_⟩
  have h₁ := congrArg (A₁.map s'.op) ha₀
  rw [← Functor.map_comp_apply, ← op_comp, hs', op_id, Functor.map_id_apply] at h₁
  exact h₁.trans (Υ₁.map_app k hk s' _ hτ rfl a₀)

/-- A map from a strictly local scheme to an étale scheme factors through a member of each covering. -/
lemma exists_factor_of_isStrictlyHenselian {A₀ : CommRingCat.{u}} [IsStrictlyHenselian A₀] {T : Scheme.{u}} {W : T.Etale}
    (τ : Spec A₀ ⟶ W.left) {R : Sieve W} (hR : R ∈ T.smallEtaleTopology W) :
    ∃ (W' : T.Etale) (b : W' ⟶ W) (τ' : Spec A₀ ⟶ W'.left), R b ∧ τ' ≫ b.left = τ := by
  let Ω := ResidueField A₀
  let α : A₀ ⟶ .of Ω := CommRingCat.ofHom (IsLocalRing.residue A₀)
  have hαl : IsLocalHom α.hom := inferInstanceAs (IsLocalHom (IsLocalRing.residue A₀))
  have hcl : Spec.map α (closedPoint Ω) = closedPoint A₀ := Spec_closedPoint
  obtain ⟨W', b, w, hbR, hw⟩ := (Scheme.mem_smallEtaleTopology_iff _ _).1 hR (τ (closedPoint A₀))
  have hWe : Etale W.hom := W.prop
  have hW'e : Etale W'.hom := W'.prop
  have hbe : Etale b.left := by
    have h₁ : Etale (b.left ≫ W.hom) := by rw [MorphismProperty.Over.w b]; exact hW'e
    exact Etale.of_comp b.left W.hom
  obtain ⟨l', hl', -⟩ := Scheme.exists_fac_of_etale_of_isSepClosed b.left (Spec.map α ≫ τ) w (by
    refine hw.trans ?_
    rw [Scheme.Hom.comp_apply (Spec.map α), Subsingleton.elim (default : Spec (.of Ω)) (closedPoint Ω), hcl])
  obtain ⟨τ', hτ', -⟩ := Scheme.exists_lift_of_isStrictlyHenselian α τ b.left l' hl'
  exact ⟨W', b, τ', hbR, hτ'⟩

/-- A section over `K` of an inverse image along `q = u ≫ s`, with `T'` in the middle: it is enough to know the sections of sheaves on
`T'`. -/
lemma exists_app_eq_of_restrictsBijectively {T T' T'' : Scheme.{u}} {u : T'' ⟶ T'} {s : T' ⟶ T} {q : T'' ⟶ T} (hq : u ≫ s = q)
    {A : Sheaf T.smallEtaleTopology (Type u)} {A₁ : Sheaf T'.smallEtaleTopology (Type u)} {A₂ A' : Sheaf T''.smallEtaleTopology (Type u)}
    {Υ₁ : SectionMap s A.obj A₁.obj} (h₁ : Υ₁.IsInverseImage) {Υ₂ : SectionMap u A₁.obj A₂.obj} (h₂ : Υ₂.IsInverseImage)
    {Υ : SectionMap q A.obj A'.obj} (h' : Υ.IsInverseImage) {K : T''.Etale} (κ : K.left ⟶ T')
    (hκ : κ ≫ (Scheme.Etale.top T').hom = K.hom ≫ u)
    (h : ∀ G : Sheaf T'.smallEtaleTopology (Type u), RestrictsBijectively κ G) (x : A'.obj.obj (op K)) :
    ∃ z : A₁.obj.obj (op (Scheme.Etale.top T')), ∀ (W : T.Etale) (τ : T' ⟶ W.left)
      (hτ : τ ≫ W.hom = (Scheme.Etale.top T').hom ≫ s) (a : A.obj.obj (op W)),
      z = Υ₁.app (W := W) (V := Scheme.Etale.top T') τ hτ a →
        ∀ hj : (κ ≫ τ) ≫ W.hom = K.hom ≫ q, x = Υ.app (κ ≫ τ) hj a := by
  have H := h₁.comp h₂ q hq
  let H₁ := H.isInverseImageMap
  let H₂ := h'.isInverseImageMap
  let ψ : A₂ ⟶ A' := inv H₁.toHom ≫ H₂.toHom
  have hψi : IsIso ψ := inferInstance
  have hψ (W : T.Etale) (a : A.obj.obj (op W)) : ψ.hom.app _ ((Υ₁.comp Υ₂ q hq).family W a) = Υ.family W a := by
    have e := Sheaf.hom_app_congr _ (IsIso.hom_inv_id_assoc H₁.toHom H₂.toHom) (op ((Scheme.Etale.pullback q).obj W)) (etaleUnitApp q A W a)
    rw [← H₁.toHom_unit, ← H₂.toHom_unit]
    exact e
  have hKe : Etale K.hom := K.prop
  have hTe : Etale (Scheme.Etale.top T').hom := (Scheme.Etale.top T').prop
  obtain ⟨y, rfl⟩ := (Torsor.bijective_hom_app_of_isIso ψ (op K)).2 x
  have hb : Function.Bijective (Υ₂.app (W := Scheme.Etale.top T') (V := K) κ hκ) := 
    (SectionMap.bijective_app_iff (W := Scheme.Etale.top T') (V := K) h₂ κ hκ).2 (h _)
  obtain ⟨z, rfl⟩ := hb.2 y
  refine ⟨z, fun W τ hτ a hz hj ↦ ?_⟩
  subst hz
  let k := Scheme.Etale.toPullback (m := q) (W := W) (V := K) (κ ≫ τ) hj
  have hk := Scheme.Etale.toPullback_left_fst (m := q) (W := W) (V := K) (κ ≫ τ) hj
  have e₁ : Υ₂.app (W := Scheme.Etale.top T') (V := K) κ hκ (Υ₁.app (W := W) (V := Scheme.Etale.top T') τ hτ a) =
      A₂.obj.map k.op ((Υ₁.comp Υ₂ q hq).family W a) := by
    refine (Υ₁.comp_app Υ₂ q hq (V := Scheme.Etale.top T') τ hτ κ hκ (κ ≫ τ) hj rfl a).symm.trans ?_
    exact (SectionMap.map_family _ k _ hj hk a).symm
  have e₂ : Υ.app (κ ≫ τ) hj a = A'.obj.map k.op (Υ.family W a) := (Υ.map_family k _ hj hk a).symm
  rw [e₂, ← hψ, ← NatTrans.naturality_apply]
  exact congrArg (ψ.hom.app (op K)) e₁

/-- Let `u : T'' ⟶ T'` and `s : T' ⟶ T`, with `T'` strictly local, and let `K` be étale over `T''`. Suppose that the sections of sheaves of
sets on `T'` and of their inverse images on `K` are the same. Then `K` is strictly local over `T`. -/
lemma isStrictlyLocalOver_of_restrictsBijectively {A₀ : CommRingCat.{u}} [IsStrictlyHenselian A₀] {T T'' : Scheme.{u}}
    {u : T'' ⟶ Spec A₀} {s : Spec A₀ ⟶ T} {q : T'' ⟶ T} (hq : u ≫ s = q) {K : T''.Etale} (κ : K.left ⟶ Spec A₀)
    (hκ : κ = K.hom ≫ u) (h : ∀ G : Sheaf (Spec A₀).smallEtaleTopology (Type u), RestrictsBijectively κ G) :
    Scheme.Etale.IsStrictlyLocalOver q K := by
  intro A x
  have hκ' : κ ≫ (Scheme.Etale.top (Spec A₀)).hom = K.hom ≫ u := (Category.comp_id κ).trans hκ
  obtain ⟨z, hz⟩ := exists_app_eq_of_restrictsBijectively hq (isInverseImage_unitSectionMap s A)
    (isInverseImage_unitSectionMap u ((etalePullback s).obj A)) (isInverseImage_unitSectionMap q A) κ hκ' h x
  obtain ⟨W, τ, hτ, a₀, ha₀⟩ := exists_app_eq_of_isStrictlyHenselian (isInverseImage_unitSectionMap s A) z
  have hj : (κ ≫ τ) ≫ W.hom = K.hom ≫ q := by
    rw [Category.assoc, hτ, ← Category.assoc, hκ', Category.assoc, hq]
  refine ⟨W, Scheme.Etale.toPullback (κ ≫ τ) hj, a₀, ?_, fun R hR ↦ ?_⟩
  · rw [hz W τ hτ a₀ ha₀ hj]
    rfl
  · obtain ⟨W', b, τ', hb, hτ'⟩ := exists_factor_of_isStrictlyHenselian τ hR
    have hj' : (κ ≫ τ') ≫ W'.hom = K.hom ≫ q := by
      rw [← hj, ← hτ', ← MorphismProperty.Over.w b]
      simp only [Category.assoc]
    refine ⟨W', b, Scheme.Etale.toPullback (κ ≫ τ') hj', hb, Scheme.Etale.toPullback_hom_ext ?_⟩
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Scheme.Etale.pullback_map_left_fst q b)).trans ?_)
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ b.left) (Scheme.Etale.toPullback_left_fst _ _)).trans ?_)
    rw [Category.assoc, hτ']
    exact (Scheme.Etale.toPullback_left_fst _ _).symm

section Main

variable {X S : Scheme.{u}} {p : X ⟶ S} {Ω : Type u} [Field Ω] (ξ : Spec (.of Ω) ⟶ X) {ι : Type} [Finite ι]
  {f : ι → Γ(X, ⊤)} (hf : IsStrictNormalCrossings p f) (hξ : ξ.imagePoint ∈ ⋃ i, X.zeroLocus {f i})

include hf hξ in
/-- XIII 5.7, the morphism `Ũ ⟶ S̄` is `0`-acyclic, at a finite level: the sections over a Kummer covering of `Ū` of the inverse image of a
sheaf of sets on the strict localization `S̄` come from sections near the closed point of `S̄`. -/
theorem isStrictlyLocalOver_kummer [IsSepClosed Ω] {n : {i | ξ.imagePoint ∈ X.zeroLocus {f i}} → ℕ}
    (hn : ∀ i, IsUnit (n i : ξ.strictLocalization)) :
    Scheme.Etale.IsStrictlyLocalOver (complementToStrict ξ f p) (kummerEtale ξ f n hn) := by
  refine isStrictlyLocalOver_of_restrictsBijectively (u := complementToStrict ξ f p) (s := 𝟙 _) (Category.comp_id _) (kummerToBase ξ p n) ?_
    fun G ↦ restrictsBijectively_kummerToBase ξ hf hξ hn G
  change kummerToBase ξ p n = (kummerMap ξ n ∣_ complementOpens ξ f) ≫ (complementOpens ξ f).ι ≫ p.strictLocalizationMap ξ
  rw [← Category.assoc (kummerMap ξ n ∣_ _), morphismRestrict_ι, Category.assoc]

variable [IsAlgClosed Ω]
  {G : (Spec (ξ ≫ p).strictLocalization).Etaleᵒᵖ ⥤ GrpCat.{u}}
  (hG : Presieve.IsSheaf (Spec (ξ ≫ p).strictLocalization).smallEtaleTopology (G ⋙ forget GrpCat))
  {F : (complementOpens ξ f : Scheme.{u}).Etaleᵒᵖ ⥤ GrpCat.{u}}
  (hF : Presieve.IsSheaf (complementOpens ξ f : Scheme.{u}).smallEtaleTopology (F ⋙ forget GrpCat))
  {Φ : SectionMap (complementToStrict ξ f p) (G ⋙ forget GrpCat) (F ⋙ forget GrpCat)} (HΦ : Φ.IsInverseImage) (hΦ : Φ.IsGroupMap)

include hf hξ hG hF HΦ hΦ in
/-- XIII 5.7, one direction: let `G` be a sheaf of groups on the strict localization `S̄` that embeds in the direct image, by an integral
morphism, of a finite constant group (SGA: `G` constructible). Let `F` be its inverse image on `Ū`, and `P` a torsor under `F`. If
`P` is tamely ramified, then it has a section over some Kummer covering of `Ū`. (SGA: `P` is trivial on the limit `Ũ` of the Kummer
coverings.) -/
theorem exists_nonempty_kummer_of_embedsInConstant (hemb : EmbedsInConstant G)
    {P : Torsor (complementOpens ξ f : Scheme.{u}).smallEtaleTopology F}
    (hP : IsTamelyRamifiedSheaf (ξ.fromSpecStrictLocalization ≫ p) (ξ.fromSpecStrictLocalization ⁻¹' ⋃ i, X.zeroLocus {f i})
      (complementOpens ξ f) P.toSheaf) :
    ∃ (k : ℕ) (hk : IsUnit (k : ξ.strictLocalization)), 0 < k ∧ Nonempty (P.obj.obj (op (kummerEtale ξ f (fun _ ↦ k) fun _ ↦ hk))) := by
  obtain ⟨Z, n, _, K, hK, C, _, _, φ, ⟨γ⟩, hφ⟩ := hemb
  let q := complementToStrict ξ f p
  let U₁ := pullback q n
  let r : U₁ ⟶ (complementOpens ξ f : Scheme.{u}) := pullback.fst q n
  let q₁ : U₁ ⟶ Z := pullback.snd q n
  have hsq : IsPullback (𝟙 U₁ ≫ q₁) r n q := by
    rw [Category.id_comp]
    exact (IsPullback.of_hasPullback q n).flip
  -- the constant group on `U₁`
  let K₁ := restrictGroup (Scheme.etalePullbackGroup q₁ hK) (𝟙 U₁)
  have hK₁ : Presieve.IsSheaf U₁.smallEtaleTopology (K₁ ⋙ forget GrpCat) :=
    isSheaf_restrictGroup (Scheme.isSheaf_etalePullbackGroup q₁ hK) (𝟙 U₁)
  let γ₁ : ConstantGroup K₁ C := γ.inverseImage (isInverseImageMap_restrictUnitGroupMap (h := q₁) hK (𝟙 U₁))
  let H := pushforwardGroup r K₁
  have hH : Presieve.IsSheaf (complementOpens ξ f : Scheme.{u}).smallEtaleTopology (H ⋙ forget GrpCat) := isSheaf_pushforwardGroup hK₁ r
  have hN : Presieve.IsSheaf (Spec (ξ ≫ p).strictLocalization).smallEtaleTopology (pushforwardGroup n K ⋙ forget GrpCat) := isSheaf_pushforwardGroup hK n
  have HK := isInverseImageMap_pushforwardUnitGroupMap hK (𝟙 U₁) hsq.w (Scheme.isIso_etaleBaseChangeMap_of_isIntegralHom hsq _)
  let Ψ : SectionMap q (pushforwardGroup n K ⋙ forget GrpCat) (H ⋙ forget GrpCat) :=
    SectionMap.ofFamily (fun V g ↦ pushforwardUnitGroupMap hK (𝟙 U₁) hsq.w V g) HK.naturality
  have HΨ : Ψ.IsInverseImage := SectionMap.isInverseImage_ofFamily HK
  have hΨ : Ψ.IsGroupMap := SectionMap.isGroupMap_ofFamily HK.naturality
  -- the map `F ⟶ H`
  obtain ⟨φ', hφ'⟩ := IsInverseImageMap.exists_groupHom hG hF hH (HΦ.isInverseImageMap_hom hΦ)
    (fun W ↦ (hΨ.hom W).comp (φ.app (op W)).hom) fun W W' a x ↦ by
      refine (Ψ.family_naturality a (φ.app (op W) x)).trans ?_
      exact congrArg (Ψ.family W') (NatTrans.naturality_apply φ a.op x).symm
  have hφ'i := IsInverseImageMap.groupHom_injective hF (HΦ.isInverseImageMap_hom hΦ) (HΨ.isInverseImageMap_hom hΨ) hφ hφ'
  -- the torsor `Q` under `H`, and the torsor `R` on `U₁`
  let Q := P.changeGroup φ' hH
  let j := P.toChangeGroup φ' hH
  obtain ⟨U, hU, hQ⟩ := Scheme.exists_etale_trivialization Q
  obtain ⟨R, hR, ⟨i⟩⟩ := Torsor.exists_pushforward_iso (Scheme.Etale.pullback r) (Iso.refl (pushforwardGroup r K₁)) hK₁ Q hU
    (fun y ↦ (hQ y).some) (Scheme.coversTop_etalePullback hU r)
  let θ (W : (complementOpens ξ f : Scheme.{u}).Etale) (x : P.obj.obj (op W)) : R.obj.obj (op ((Scheme.Etale.pullback r).obj W)) :=
    i.inv.hom.app (op W) (j.hom.app (op W) x)
  have hθ ⦃W W' : (complementOpens ξ f : Scheme.{u}).Etale⦄ (a : W' ⟶ W) (x : P.obj.obj (op W)) :
      R.obj.map ((Scheme.Etale.pullback r).map a).op (θ W x) = θ W' (P.obj.map a.op x) := by
    simp only [θ]
    rw [NatTrans.naturality_apply, NatTrans.naturality_apply]
    rfl
  let Θ : SectionMap r P.obj R.obj := SectionMap.ofFamily θ hθ
  obtain ⟨k, hk, hk0, ⟨x⟩⟩ := exists_nonempty_kummer_of_sectionMap ξ hf hξ hK₁ γ₁ Θ hP
  refine ⟨k, hk, hk0, ?_⟩
  let y : Q.obj.obj (op (kummerEtale ξ f (fun _ ↦ k) fun _ ↦ hk)) := i.hom.hom.app _ x
  exact SectionMap.nonempty_section_of_homOver hG hN hF hH hφ hφ'i HΦ hΦ HΨ hΨ hφ' j
    (isStrictlyLocalOver_kummer ξ hf hξ fun _ ↦ hk) y

end Main

end SGA.SGA1.ExposeXIII
