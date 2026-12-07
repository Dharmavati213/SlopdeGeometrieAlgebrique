/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Etale.IntegralBaseChange
import SGA.Foundations.Etale.LocalAcyclicityMilnorOfBaseChange

/-!
# Bijectivity of the restriction of sections of an étale sheaf

For `b : T' ⟶ T` and a sheaf `G` on `T`, `RestrictsBijectively b G` says that `Γ(T, G) ⟶ Γ(T', b^*
G)` is bijective. It is invariant under isomorphisms, behaves well under composition, and holds

* for flat quasi-compact morphisms with geometrically connected fibres
  (`RestrictsBijectively.of_geometricallyConnected`), in particular for isomorphisms;
* for the morphism `Spec 𝒪^{sh}_{X',x̄'} ⟶ Spec 𝒪^{sh}_{X,x̄}` and the inverse image of a sheaf on
  `X` (`restrictsBijectively_strictLocalizationMap`): both sides are the stalk at `x̄`.
-/

universe u

open CategoryTheory Limits Opposite

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace AlgebraicGeometry.Scheme

variable {T T' T'' : Scheme.{u}}

/-- The restriction of sections `Γ(T, G) ⟶ Γ(T', b^* G)` is bijective. -/
def RestrictsBijectively (b : T' ⟶ T) (G : Sheaf T.smallEtaleTopology (Type u)) : Prop :=
  Function.Bijective (etaleSectionsRestrict b G)

namespace RestrictsBijectively

lemma bijective_hom_app {A B : Sheaf T.smallEtaleTopology (Type u)} (e : A ≅ B) (U : T.Etaleᵒᵖ) :
    Function.Bijective (e.hom.hom.app U) := by
  have : IsIso e.hom.hom := (inferInstance : IsIso ((sheafToPresheaf _ (Type u)).map e.hom))
  exact (isIso_iff_bijective _).1 inferInstance

lemma comp_iff (c : T'' ⟶ T') (b : T' ⟶ T) (G : Sheaf T.smallEtaleTopology (Type u)) :
    RestrictsBijectively (c ≫ b) G ↔ Function.Bijective
      (etaleSectionsRestrict c ((etalePullback b).obj G) ∘ etaleSectionsRestrict b G) := by
  have h : etaleSectionsRestrict (c ≫ b) G =
      ((etalePullbackComp c b).hom.app G).hom.app (op (Etale.top T'')) ∘
        (etaleSectionsRestrict c ((etalePullback b).obj G) ∘ etaleSectionsRestrict b G) :=
    funext fun x ↦
      (etalePullbackComp_hom_app_etaleSectionsRestrict_etaleSectionsRestrict c b G x).symm
  rw [RestrictsBijectively, h]
  exact Function.Bijective.of_comp_iff' (bijective_hom_app ((etalePullbackComp c b).app G) _) _

/-- If `b` restricts sections of `G` bijectively, then `c ≫ b` does if and only if `c` does, for
`b^* G`. -/
lemma comp_iff_left {c : T'' ⟶ T'} {b : T' ⟶ T} {G : Sheaf T.smallEtaleTopology (Type u)}
    (hb : RestrictsBijectively b G) :
    RestrictsBijectively (c ≫ b) G ↔ RestrictsBijectively c ((etalePullback b).obj G) := by
  rw [comp_iff]
  exact Function.Bijective.of_comp_iff _ hb

/-- If `c` restricts sections of `b^* G` bijectively, then `c ≫ b` does if and only if `b` does, for
`G`. -/
lemma comp_iff_right {c : T'' ⟶ T'} {b : T' ⟶ T} {G : Sheaf T.smallEtaleTopology (Type u)}
    (hc : RestrictsBijectively c ((etalePullback b).obj G)) :
    RestrictsBijectively (c ≫ b) G ↔ RestrictsBijectively b G := by
  rw [comp_iff]
  exact Function.Bijective.of_comp_iff' hc _

/-- Bijectivity of the restriction depends only on the sheaf up to isomorphism. -/
lemma of_iso {b : T' ⟶ T} {G G' : Sheaf T.smallEtaleTopology (Type u)} (e : G ≅ G')
    (h : RestrictsBijectively b G) : RestrictsBijectively b G' := by
  have hnat : ∀ x, etaleSectionsRestrict b G' (e.hom.hom.app _ x) =
      ((etalePullback b).map e.hom).hom.app _ (etaleSectionsRestrict b G x) := by
    intro x
    rw [etaleSectionsRestrict_eq, etaleSectionsRestrict_eq]
    have h₁ := congr_arg (fun m ↦ m.hom.app (op (Etale.top T)) x)
      ((etaleAdjunction b).unit.naturality e.hom)
    have h₂ := NatTrans.naturality_apply ((etalePullback b).map e.hom).hom
      (Etale.pullbackTopIso b).inv.op
      (((etaleAdjunction b).unit.app G).hom.app (op (Etale.top T)) x)
    exact (congr_arg _ h₁).trans h₂.symm
  have h₁ : etaleSectionsRestrict b G' ∘ (e.hom.hom.app (op (Etale.top T))) =
      ((etalePullback b).mapIso e).hom.hom.app (op (Etale.top T')) ∘ etaleSectionsRestrict b G :=
    funext hnat
  have h₂ : Function.Bijective (etaleSectionsRestrict b G' ∘ e.hom.hom.app (op (Etale.top T))) := by
    rw [h₁]
    exact (bijective_hom_app ((etalePullback b).mapIso e) _).comp h
  exact (Function.Bijective.of_comp_iff _ (bijective_hom_app e _)).1 h₂

lemma of_eq {b b' : T' ⟶ T} (e : b = b') {G : Sheaf T.smallEtaleTopology (Type u)}
    (h : RestrictsBijectively b G) : RestrictsBijectively b' G :=
  e ▸ h

/-- Flat quasi-compact morphisms with geometrically connected fibres restrict sections
bijectively. -/
lemma of_geometricallyConnected (b : T' ⟶ T) [Flat b] [QuasiCompact b] [GeometricallyConnected b]
    (G : Sheaf T.smallEtaleTopology (Type u)) : RestrictsBijectively b G :=
  bijective_etaleSectionsRestrict_of_geometricallyConnected b G

lemma of_isIso (b : T' ⟶ T) [IsIso b] (G : Sheaf T.smallEtaleTopology (Type u)) :
    RestrictsBijectively b G := by
  have : GeometricallyConnected b := by
    refine ⟨geometrically_iff_of_isClosedUnderIsomorphisms.mpr fun K _ t ↦ ?_⟩
    have : IsIso (pullback.snd b t) := inferInstance
    have hK : ConnectedSpace (Spec (.of K)) := inferInstanceAs (ConnectedSpace (PrimeSpectrum K))
    exact (asIso (pullback.snd b t)).hom.homeomorph.connectedSpace_iff.2 hK
  exact of_geometricallyConnected b G

/-- The isomorphism `c^* b^* G ≅ (c ≫ b)^* G` as a change of sheaf. -/
lemma comp_sheaf_iff {P : Scheme.{u}} (q : P ⟶ T'') (c : T'' ⟶ T') (b : T' ⟶ T)
    (G : Sheaf T.smallEtaleTopology (Type u)) :
    RestrictsBijectively q ((etalePullback c).obj ((etalePullback b).obj G)) ↔
      RestrictsBijectively q ((etalePullback (c ≫ b)).obj G) :=
  ⟨fun h ↦ h.of_iso ((etalePullbackComp c b).app G),
    fun h ↦ h.of_iso ((etalePullbackComp c b).app G).symm⟩

end RestrictsBijectively

/-- `etaleSquareRestrict` is bijective if and only if the restriction along `q` is. -/
lemma bijective_etaleSquareRestrict_iff {X P P' X' : Scheme.{u}}
    (F : Sheaf X.smallEtaleTopology (Type u)) (p : P ⟶ X) (p' : P' ⟶ X')
    (h : X' ⟶ X) (q : P' ⟶ P) (e : q ≫ p = p' ≫ h) :
    Function.Bijective (etaleSquareRestrict F p p' h q e) ↔
      RestrictsBijectively q ((etalePullback p).obj F) := by
  refine ⟨fun H ↦ ?_, fun H ↦ bijective_etaleSquareRestrict F p p' h q e H⟩
  rw [etaleSquareRestrict_eq] at H
  have h₁ := RestrictsBijectively.bijective_hom_app ((etalePullbackComp p' h).app F).symm
    (op (Etale.top P'))
  have h₂ := RestrictsBijectively.bijective_hom_app (etalePullbackCongr F e) (op (Etale.top P'))
  have h₃ := RestrictsBijectively.bijective_hom_app ((etalePullbackComp q p).app F)
    (op (Etale.top P'))
  have H' := (Function.Bijective.of_comp_iff' h₁ _).1 H
  have H'' := (Function.Bijective.of_comp_iff' h₂ _).1 H'
  exact (Function.Bijective.of_comp_iff' h₃ _).1 H''

/-- For `g : X' ⟶ X`, a geometric point `y` of `X'` and a sheaf `H` on `X`, the sections of `H` over
`Spec 𝒪^{sh}_{X,g(y)}` and of its inverse image over `Spec 𝒪^{sh}_{X',y}` agree: both are the stalk
of `H` at `g(y)`. -/
theorem restrictsBijectively_strictLocalizationMap {X X' : Scheme.{u}} (g : X' ⟶ X) {Ω : Type u}
    [Field Ω] [IsSepClosed Ω] (y : Spec (.of Ω) ⟶ X') (H : Sheaf X.smallEtaleTopology (Type u)) :
    RestrictsBijectively (g.strictLocalizationMap y)
      ((etalePullback (y ≫ g).fromSpecStrictLocalization).obj H) := by
  -- the base change morphism for the identity is an isomorphism
  have hsq : IsPullback g (𝟙 X') (𝟙 X) g := IsPullback.of_vert_isIso ⟨by simp⟩
  have hi : IsIso ((etaleBaseChangeMap hsq.w).app H) :=
    isIso_etaleBaseChangeMap_of_isIntegralHom hsq H
  have hb : Function.Bijective ((pointSmallEtale y).sheafFiber.map
      ((etaleBaseChangeMap hsq.w).app H)) := by
    rw [← isIso_iff_bijective]
    infer_instance
  have h₁ := (bijective_etaleSquareRestrict_iff _ _ _ _ _ _).1
    (bijective_etaleSquareRestrict_of_bijective_sheafFiber hsq.w H y hb)
  let ι₀ := (y ≫ g).fromSpecStrictLocalization
  let a : pullback ι₀ (𝟙 X) ⟶ Spec (y ≫ g).strictLocalization := pullback.fst _ _
  let a' : pullback y.fromSpecStrictLocalization (𝟙 X') ⟶ Spec y.strictLocalization :=
    pullback.fst _ _
  let q := strictLocalizationPullbackMap hsq.w y
  have ha : pullback.snd ι₀ (𝟙 X) = a ≫ ι₀ := by rw [pullback.condition, Category.comp_id]
  have h₂ : RestrictsBijectively q ((etalePullback a).obj ((etalePullback ι₀).obj H)) := by
    rw [RestrictsBijectively.comp_sheaf_iff, ← ha]
    exact h₁
  have h₃ : RestrictsBijectively (q ≫ a) ((etalePullback ι₀).obj H) :=
    (RestrictsBijectively.of_isIso a _).comp_iff_left.2 h₂
  have hq : q ≫ a = a' ≫ g.strictLocalizationMap y := strictLocalizationPullbackMap_fst hsq.w y
  exact (RestrictsBijectively.of_isIso a' _).comp_iff_right.1 (h₃.of_eq hq)

end AlgebraicGeometry.Scheme
