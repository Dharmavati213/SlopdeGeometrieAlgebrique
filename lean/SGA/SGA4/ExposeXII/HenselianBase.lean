/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Etale.SectionsHenselian
import SGA.SGA4.ExposeXII.TorsorsProperMorphism

/-!
# SGA 4, Exposé XII, 5.1, 5.2, 5.4 and 5.5 for sheaves of sets and of groups

Let `f : X ⟶ Y` be proper.

* 5.1 (ii), for ind-finite groups: `bijective_baseChange_of_isProper`, in terms of torsors, as in SGA 1 XIII 1.3. (For any group the
  base change map is injective: `injective_baseChange_of_isProper` in `SetsAndGroups`.)
* 5.2 (ii): let `ξ` be a geometric point of `Y`. Torsors on `X_ξ` come from `X ×_Y V`, for an étale neighbourhood `V` of `ξ`, if the
  group is ind-finite (`exists_torsor_neighbourhood`). Two torsors on `X` that are isomorphic on `X_ξ` are so on some `X ×_Y V`
  (`exists_iso_neighbourhood`, any sheaf of groups). Together: the stalk of `R¹f_* G` at `ξ` is `H¹(X_ξ, G)`.
* 5.4 (i), (ii): for separably closed fields `k ⊂ K` and `X` proper over `k`, the groups `H⁰` (sets) and `H¹` (ind-finite groups; for
  any group the map is injective) of `X` and `X_K` agree. This is proved for a local map of strictly henselian rings.
* 5.5 (i), (ii): the same for `X` proper over a henselian local ring and its closed fibre.

SGA speaks of `H¹` as a set of classes; `Scheme.H1` is that set. There is no noetherian hypothesis.
-/

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry IsLocalRing
open AlgebraicGeometry.Scheme (RestrictsBijectively SectionMap etalePullback etalePullbackGroup etalePullbackTorsor
  isSheaf_etalePullbackGroup etaleRestrictTorsor IsIndFiniteGroup)
open SGA.SGA1.ExposeXIII

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA4.ExposeXII

/-- XII.5.1 (ii), for `f : X ⟶ Y` proper and an ind-finite sheaf of groups `G` on `X`, in the form of SGA 1 XIII.1.3 (dimension `≤ 1`):
after any change of base, the base change map on `R¹f_* G` is injective and surjective. This is said on stalks, for torsors over
étale neighbourhoods. -/
theorem bijective_baseChange_of_isProper {X Y : Scheme.{u}} (f : X ⟶ Y) [IsProper f] {G : X.Etaleᵒᵖ ⥤ GrpCat.{u}}
    (hG : Presieve.IsSheaf X.smallEtaleTopology (G ⋙ CategoryTheory.forget GrpCat)) (hfin : IsIndFiniteGroup G) :
    IsCohomologicallyProperLEOneGroup (𝟙 Y) f hG :=
  isCohomologicallyProperLEOneGroup_of_isProper (𝟙 Y) f hG hfin

section General

variable {X Y X' Y' : Scheme.{u}} {f : X ⟶ Y} {g : Y' ⟶ Y} {h : X' ⟶ X} {f' : X' ⟶ Y'} (hsq : IsPullback h f' f g)
  {G : X.Etaleᵒᵖ ⥤ GrpCat.{u}} (hG : Presieve.IsSheaf X.smallEtaleTopology (G ⋙ CategoryTheory.forget GrpCat))

include hsq in
/-- If sections restrict bijectively, and the group is ind-finite, then `H¹(X, G) → H¹(X', h^* G)` is bijective. -/
theorem bijective_H1_etalePullback [IsProper f] (hfin : IsIndFiniteGroup G) (y' : Y')
    (H : ∀ A : Sheaf X.smallEtaleTopology (Type u), RestrictsBijectively h A) (HL : HasFiniteEtaleLifts g y') :
    Function.Bijective (Scheme.H1.etalePullback h hG) := by
  refine ⟨injective_H1_etalePullback h hG H, fun c ↦ ?_⟩
  obtain ⟨P₀, rfl⟩ := H1.mk_surjective c
  obtain ⟨P, ⟨e⟩⟩ := exists_torsor_of_isProper hsq hG hfin y' (fun A ↦ (H A).2) HL P₀
  refine ⟨P.class, ?_⟩
  change (etalePullbackTorsor h hG P).class = _
  exact (Torsor.class_eq_class_iff _ _).2 ⟨e⟩

end General

section StrictlyHenselian

variable {A A' : CommRingCat.{u}} [IsStrictlyHenselian A] [IsStrictlyHenselian A'] (φ : A ⟶ A') [IsLocalHom φ.hom]
  {X X' : Scheme.{u}} {f : X ⟶ Spec A} {h : X' ⟶ X} {f' : X' ⟶ Spec A'} (hsq : IsPullback h f' f (Spec.map φ))

include hsq in
/-- XII.5.4 (i), for a local map `A → A'` of strictly henselian local rings (SGA: separably closed fields): if `X` is proper over
`A`, a sheaf of sets on `X` has the same sections on `X` and on `X_{A'}`. -/
theorem restrictsBijectively_of_isLocalHom [IsProper f] (F : Sheaf X.smallEtaleTopology (Type u)) : RestrictsBijectively h F :=
  have : IsIso ((Scheme.etaleBaseChangeMap hsq.w).app F) := Scheme.isIso_etaleBaseChangeMap_of_isProper hsq F
  RestrictsBijectively.of_isIso_etaleBaseChangeMap hsq.w F (RestrictsBijectively.of_isLocalHom φ _)

variable {G : X.Etaleᵒᵖ ⥤ GrpCat.{u}} (hG : Presieve.IsSheaf X.smallEtaleTopology (G ⋙ CategoryTheory.forget GrpCat))

include hsq in
/-- XII.5.4 (ii), injectivity, for a local map of strictly henselian local rings. -/
theorem injective_H1_of_isLocalHom [IsProper f] : Function.Injective (Scheme.H1.etalePullback h hG) :=
  injective_H1_etalePullback h hG (restrictsBijectively_of_isLocalHom φ hsq)

include hsq in
/-- XII.5.4 (ii), bijectivity for an ind-finite sheaf of groups, for a local map of strictly henselian local rings. -/
theorem bijective_H1_of_isLocalHom [IsProper f] (hfin : IsIndFiniteGroup G) :
    Function.Bijective (Scheme.H1.etalePullback h hG) :=
  bijective_H1_etalePullback hsq hG hfin (closedPoint A') (restrictsBijectively_of_isLocalHom φ hsq)
    (hasFiniteEtaleLifts_of_isLocalHom φ)

end StrictlyHenselian

section Henselian

variable (A : Type u) [CommRing A] [HenselianLocalRing A] {X X₀ : Scheme.{u}} {f : X ⟶ Spec (.of A)} {i : X₀ ⟶ X}
  {f₀ : X₀ ⟶ Spec (.of (ResidueField A))}
  (hsq : IsPullback i f₀ f (Spec.map (CommRingCat.ofHom (algebraMap A (ResidueField A)))))

include hsq in
/-- XII.5.5 (i): let `X` be proper over a henselian local ring and `X₀` its closed fibre. Then `Γ(X, F) → Γ(X₀, F|X₀)` is bijective
for every sheaf of sets `F` on `X`. -/
theorem restrictsBijectively_closedFibre [IsProper f] (F : Sheaf X.smallEtaleTopology (Type u)) : RestrictsBijectively i F :=
  RestrictsBijectively.closedFibre (A := .of A) f hsq F

variable {G : X.Etaleᵒᵖ ⥤ GrpCat.{u}} (hG : Presieve.IsSheaf X.smallEtaleTopology (G ⋙ CategoryTheory.forget GrpCat))

include hsq in
/-- XII.5.5 (ii), injectivity: let `X` be proper over a henselian local ring and `X₀` its closed fibre. Then
`H¹(X, G) → H¹(X₀, G|X₀)` is injective for every sheaf of groups `G` on `X`. -/
theorem injective_H1_closedFibre [IsProper f] : Function.Injective (Scheme.H1.etalePullback i hG) :=
  injective_H1_etalePullback i hG (restrictsBijectively_closedFibre A hsq)

include hsq in
/-- XII.5.5 (ii), bijectivity: let `X` be proper over a henselian local ring and `X₀` its closed fibre. Then
`H¹(X, G) → H¹(X₀, G|X₀)` is bijective for every ind-finite sheaf of groups `G` on `X`. -/
theorem bijective_H1_closedFibre [IsProper f] (hfin : IsIndFiniteGroup G) :
    Function.Bijective (Scheme.H1.etalePullback i hG) :=
  bijective_H1_etalePullback hsq hG hfin (closedPoint (ResidueField A)) (restrictsBijectively_closedFibre A hsq)
    (hasFiniteEtaleLifts_residue A _)

end Henselian

section GeometricPoint

variable {X Y X' : Scheme.{u}} {f : X ⟶ Y} {Ω : Type u} [Field Ω] [IsSepClosed Ω] {ξ : Spec (.of Ω) ⟶ Y} {h : X' ⟶ X}
  {f' : X' ⟶ Spec (.of Ω)} (hsq : IsPullback h f' f ξ) {G : X.Etaleᵒᵖ ⥤ GrpCat.{u}}
  (hG : Presieve.IsSheaf X.smallEtaleTopology (G ⋙ CategoryTheory.forget GrpCat))

/-- An étale scheme over a separably closed field, with a point, has a section. -/
lemma exists_section_of_etale {N : Scheme.{u}} (a : N ⟶ Spec (.of Ω)) [Etale a] (x : N) :
    ∃ σ : Spec (.of Ω) ⟶ N, σ ≫ a = 𝟙 _ := by
  obtain ⟨σ, hσ, -⟩ := Scheme.exists_fac_of_etale_of_isSepClosed a (𝟙 (Spec (.of Ω))) x (Subsingleton.elim _ _)
  exact ⟨σ, hσ⟩

include hsq in
/-- XII.5.2 (ii), injectivity: let `f : X ⟶ Y` be proper, `G` a sheaf of groups on `X`, and `ξ` a geometric point of `Y`. If two
`G`-torsors on `X` are isomorphic on the fibre `X_ξ`, they are isomorphic on `X ×_Y V` for an étale neighbourhood `V` of `ξ`. (So
the map from the stalk of `R¹f_* G` at `ξ` to `H¹(X_ξ, G)` is injective: apply this to the schemes `X ×_Y V`.) -/
theorem exists_iso_neighbourhood [IsProper f] (P Q : Torsor X.smallEtaleTopology G)
    (e : etalePullbackTorsor h hG P ≅ etalePullbackTorsor h hG Q) :
    ∃ (V : Y.Etale) (ξ₁ : Spec (.of Ω) ⟶ V.left), ξ₁ ≫ V.hom = ξ ∧
      Nonempty (etaleRestrictTorsor ((Scheme.Etale.pullback f).obj V).hom P ≅
        etaleRestrictTorsor ((Scheme.Etale.pullback f).obj V).hom Q) := by
  have : IsIso ((Scheme.etaleBaseChangeMap hsq.w).app (Torsor.homSheaf P Q)) :=
    Scheme.isIso_etaleBaseChangeMap_of_isProper hsq _
  obtain ⟨σ⟩ := Torsor.exists_section_map_homSheaf P Q (etalePullback h) hG
    (Torsor.overIso e ((Scheme.Etale.pullback f').obj (Scheme.Etale.top _))).hom
  obtain ⟨N, c, V, l, x, ⟨n, -⟩, -⟩ := exists_section_of_isIso_baseChangeMap hsq.w (Torsor.homSheaf P Q) (Scheme.Etale.top _) σ
    (closedPoint Ω)
  have hN : Etale N.hom := N.prop
  obtain ⟨τ, hτ⟩ := exists_section_of_etale N.hom n
  refine ⟨V, τ ≫ l.left ≫ pullback.fst V.hom ξ, ?_, ⟨asIso (Scheme.restrictHomOfOver _ (Torsor.homSheafEquiv P Q _ x))⟩⟩
  have hl : l.left ≫ pullback.snd V.hom ξ = N.hom := MorphismProperty.Over.w l
  rw [Category.assoc, Category.assoc, pullback.condition, reassoc_of% hl, reassoc_of% hτ]

include hsq in
/-- XII.5.2 (ii), surjectivity: let `f : X ⟶ Y` be proper, `G` an ind-finite sheaf of groups on `X`, and `ξ` a geometric point of `Y`.
Every torsor on the fibre `X_ξ` under the inverse image of `G` comes from a torsor on `X₁ = X ×_Y Y₁`, for an étale neighbourhood
`Y₁` of `ξ`. (So the map from the stalk of `R¹f_* G` at `ξ` to `H¹(X_ξ, G)` is surjective.) -/
theorem exists_torsor_neighbourhood [IsProper f] (hfin : IsIndFiniteGroup G)
    (P₀ : Torsor X'.smallEtaleTopology (etalePullbackGroup h hG)) :
    ∃ (Y₁ X₁ : Scheme.{u}) (e : Y₁ ⟶ Y) (_ : Etale e) (e' : X₁ ⟶ X) (_ : Etale e') (f₁ : X₁ ⟶ Y₁)
      (_ : IsPullback e' f₁ f e) (ξ₁ : Spec (.of Ω) ⟶ Y₁) (_ : ξ₁ ≫ e = ξ) (m : X' ⟶ X₁) (hm : m ≫ e' = h)
      (_ : m ≫ f₁ = f' ≫ ξ₁) (P : Torsor X₁.smallEtaleTopology (restrictGroup G e')) (Ψ : SectionMap m P.obj P₀.obj),
      SectionMap.IsEquivariant (G := restrictGroup G e') ((SectionMap.unitGroup h hG).restrictSource e' m hm) Ψ := by
  obtain ⟨Y₁, X₁, e, _, e', _, f₁, hsq₁, P, Y₂, X₂, a, _, b, hb, a', _, f₂, hsq₂, b', hb', w, ⟨y₂, -⟩, ⟨Ξ⟩⟩ :=
    isSurjectiveBaseChangeR1_of_isProper (𝟙 Y) f hG hfin ξ (𝟙 _) ξ h f' (IsPullback.of_vert_isIso ⟨by simp⟩) hsq
      (𝟙 _) (𝟙 X') f' (IsPullback.of_horiz_isIso ⟨by simp⟩) (etaleRestrictTorsor (𝟙 X') P₀) (closedPoint Ω)
  have hb₁ : b ≫ e = a ≫ ξ := by simpa using hb
  have w₁ : b' ≫ e' = a' ≫ h := by simpa using w
  obtain ⟨σ, hσ⟩ := exists_section_of_etale a y₂
  let r : X' ⟶ X₂ := hsq₂.lift (𝟙 X') (f' ≫ σ) (by rw [Category.assoc, hσ, Category.id_comp, Category.comp_id])
  have hr₁ : r ≫ a' = 𝟙 X' := hsq₂.lift_fst _ _ _
  have hr₂ : r ≫ f₂ = f' ≫ σ := hsq₂.lift_snd _ _ _
  have hrV (V : X'.Etale) : (V.hom ≫ r) ≫ a' = V.hom := by
    rw [Category.assoc, hr₁]
    exact Category.comp_id _
  have hk' {W : X₁.Etale} {V : X'.Etale} (k : V.left ⟶ W.left) (hk : k ≫ W.hom = V.hom ≫ r ≫ b') :
      k ≫ W.hom = (V.hom ≫ r) ≫ b' := hk.trans (Category.assoc _ _ _).symm
  refine ⟨Y₁, X₁, e, inferInstance, e', inferInstance, f₁, hsq₁, σ ≫ b, ?_, r ≫ b', ?_, ?_, P,
    { app := fun {W V} k hk x ↦ sectionApp hG Ξ (V.hom ≫ r) (hrV V) k (hk' k hk) x
      map_app := fun {W V V'} k hk q k' hk₁ hkk x ↦ map_sectionApp hG Ξ _ (hrV V) k (hk' k hk) q _ (hrV V') k' (hk' k' hk₁)
        (by rw [← Category.assoc, MorphismProperty.Over.w q]) hkk x
      app_map := fun {W W' V} k hk q k' hk₁ hkk x ↦ sectionApp_map hG Ξ _ (hrV V) k (hk' k hk) q k' (hk' k' hk₁) hkk x },
    fun W V k hk γ x ↦ sectionApp_smul hG Ξ _ (hrV V) k (hk' k hk) ?_ γ x⟩
  · rw [Category.assoc, hb₁, reassoc_of% hσ]
  · rw [Category.assoc, w₁, reassoc_of% hr₁]
  · rw [Category.assoc, hb', reassoc_of% hr₂]
  · change k ≫ W.hom ≫ e' = V.hom ≫ h
    rw [reassoc_of% hk, w₁, reassoc_of% hr₁]

end GeometricPoint

end SGA.SGA4.ExposeXII
