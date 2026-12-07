/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXII.GAGASerre
import SGA.SGA1.ExposeXII.MorphismComparisonOpenImmersion
import SGA.Foundations.Analytic.ModulesOpenImmersionCohomology
import SGA.Foundations.Analytic.ModulesTwistPullbackIso
import StacksFrontier.AlgebraicGeometry.Modules.TildeExactness

/-!
# SGA 1, Exposé XII, §4: Theorem B for `F^an` on algebraic boxes

Let `X` be a separated `ℂ`-scheme locally of finite type, `V ⊆ X` an affine open and
`f_t ∈ Γ(X, V)` finitely many functions. The *algebraic box* `analyticBox V f κ` is the open set of
the points `x ∈ φ⁻¹(V)` of `X^an` at which each `f_t` takes a value in the domain `κ t` (an open
disc, an open rectangle, `ℂ` or `ℂ*`). For a coherent `𝒪_X`-module `F`, the cohomology of `F^an`
over a box vanishes in positive degrees (`subsingleton_H'_analyticBox`; Theorem B of Cartan for the
sheaves `F^an`).

Proof: adding generators of `Γ(X, V)` with the domain `ℂ`, the `f_t` define a closed immersion
`i : V → 𝔸^τ`, and the box is the preimage of `∏ κ t ⊆ ℂ^τ`. As `(i_* F)^an ≅ i^an_* F^an`, this
reduces to coherent sheaves on `𝔸^τ`, which have finite resolutions by direct factors of free
modules (`ℂ[x_t]` has finite global dimension); for `𝒪` this is
`AnalyticGeometry.H'_holomorphicAbSheaf_pi_subsingleton`.

Boxes give Leray covers of `X^an` (`SGA.SGA1.ExposeXII.GAGAProperFiniteness`).
-/

noncomputable section

open CategoryTheory Limits TopologicalSpace Topology AlgebraicGeometry AnalyticGeometry

namespace SGA.SGA1.ExposeXII

/-! ### Exact functors and finite global dimension -/

section Functor

variable {R : Type} [CommRing R] {T : TopCat.{0}}
  (Φ : ModuleCat.{0} R ⥤ CategoryTheory.Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{0})
  [Φ.Additive] (hΦ : ∀ S : ShortComplex (ModuleCat.{0} R), S.ShortExact → (S.map Φ).ShortExact)
  (W : Opens T) (hR : ∀ q : ℕ, Subsingleton ((Φ.obj (ModuleCat.of R R)).H' (q + 1) W))

include hR in
/-- If `Φ(R)` is acyclic over `W`, so is `Φ(Rᵏ)`. -/
lemma subsingleton_H'_obj_pi (k q : ℕ) :
    Subsingleton ((Φ.obj (ModuleCat.of R (Fin k → R))).H' (q + 1) W) := by
  let p : ∀ j : Fin k, ModuleCat.of R (Fin k → R) ⟶ ModuleCat.of R R := fun j ↦
    ModuleCat.ofHom (LinearMap.proj j)
  let i : ∀ j : Fin k, ModuleCat.of R R ⟶ ModuleCat.of R (Fin k → R) := fun j ↦
    ModuleCat.ofHom (LinearMap.single R (fun _ : Fin k ↦ R) j)
  have h : ∑ j, p j ≫ i j = 𝟙 _ := by
    ext1
    rw [ModuleCat.hom_sum]
    refine LinearMap.ext fun x ↦ ?_
    rw [LinearMap.sum_apply]
    exact (Finset.univ_sum_single x)
  refine TopCat.Sheaf.subsingleton_H'_of_sum_comp_eq_id (fun j ↦ Φ.map (p j)) (fun j ↦ Φ.map (i j))
    ?_ fun j ↦ hR q
  rw [← Φ.map_id, ← h, Φ.map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ (Φ.map_comp _ _).symm

include hΦ hR in
/-- If `Φ` is exact and `Φ(R)` is acyclic over `W`, then `Φ(M)` is acyclic over `W` for every
finitely generated `M` of finite projective dimension, `R` noetherian. -/
theorem subsingleton_H'_obj_of_hasProjectiveDimensionLE [IsNoetherianRing R] (n : ℕ) :
    ∀ (M : ModuleCat.{0} R) [Module.Finite R M], HasProjectiveDimensionLE M n →
      ∀ q : ℕ, Subsingleton ((Φ.obj M).H' (q + 1) W) := by
  induction n with
  | zero =>
    intro M _ hpd q
    obtain ⟨k, g, hg⟩ := Module.Finite.exists_fin' R M
    have : Epi (ModuleCat.ofHom g) := (ModuleCat.epi_iff_surjective _).mpr hg
    have : Projective M := (projective_iff_hasProjectiveDimensionLE_zero _).mpr hpd
    refine TopCat.Sheaf.subsingleton_H'_of_retract
      (Φ.map (Projective.factorThru (𝟙 M) (ModuleCat.ofHom g))) (Φ.map (ModuleCat.ofHom g)) ?_
      (subsingleton_H'_obj_pi Φ W hR k q)
    rw [← Φ.map_comp]
    exact (congrArg Φ.map (Projective.factorThru_comp _ _)).trans (Φ.map_id M)
  | succ n ih =>
    intro M _ hpd q
    obtain ⟨k, g, hg⟩ := Module.Finite.exists_fin' R M
    have hepi : Epi (ModuleCat.ofHom g) := (ModuleCat.epi_iff_surjective _).mpr hg
    let S : ShortComplex (ModuleCat.{0} R) :=
      ShortComplex.mk (ModuleCat.ofHom (LinearMap.ker g).subtype) (ModuleCat.ofHom g) (by
        ext x
        exact x.2)
    have hS : S.ShortExact :=
      { exact := (ShortComplex.moduleCat_exact_iff S).mpr fun x hx ↦ ⟨⟨x, hx⟩, rfl⟩
        mono_f := (ModuleCat.mono_iff_injective _).mpr Subtype.val_injective
        epi_g := hepi }
    have hP : Projective S.X₂ := inferInstanceAs (Projective (ModuleCat.of R (Fin k → R)))
    have hK : HasProjectiveDimensionLE S.X₁ n :=
      hS.hasProjectiveDimensionLT_X₁ (n + 1)
        (hasProjectiveDimensionLT_of_ge _ 1 (n + 1) (by omega)) hpd
    have : Module.Finite R S.X₁ := inferInstanceAs (Module.Finite R (LinearMap.ker g))
    exact TopCat.Sheaf.subsingleton_H'_of_shortExact_of_acyclic (hΦ S hS) W
      (fun q' ↦ subsingleton_H'_obj_pi Φ W hR k q') (ih S.X₁ hK) q

end Functor

/-! ### Coherent sheaves on affine space -/

namespace AnalyticGluing

open SchemePoints AffineAnalytification LocallyRingedSpace.Modules

attribute [local instance] specOver sectionsAlgebra finitePresentation_sections

section AffineSpace

variable (τ : Type) [Fintype τ]

/-- The ring `ℂ[x_t, t ∈ τ]`. -/
abbrev polyRing : CommRingCat.{0} := .of (MvPolynomial τ ℂ)

instance : LocallyOfFiniteType (Spec (polyRing τ) ↘ Spec (.of ℂ)) := by
  change LocallyOfFiniteType (Spec.map _)
  rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
  exact (RingHom.finiteType_algebraMap (A := ℂ) (B := MvPolynomial τ ℂ)).mpr inferInstance

instance : IsSeparated (Spec (polyRing τ) ↘ Spec (.of ℂ)) := by
  change IsSeparated (Spec.map _)
  infer_instance

/-- The affine open `𝔸^τ` of `𝔸^τ = Spec ℂ[x_t]`. -/
abbrev affineSpaceTop : (Spec (polyRing τ)).affineOpens := ⟨⊤, isAffineOpen_top _⟩

/-- The coordinates of `𝔸^τ`. -/
def affineSpaceCoord : MvPolynomial τ ℂ ≃ₐ[ℂ] Γ(Spec (polyRing τ), affineSpaceTop τ) :=
  (ΓSpecAlgEquiv (K := ℂ) (MvPolynomial τ ℂ)).symm

/-- `ℂ^τ → (𝔸^τ)^an`. -/
abbrev affineSpaceChart : modelSpace ℂ (τ → ℂ) ⟶ analyticSpace (Spec (polyRing τ)) :=
  affineChart (affineSpaceTop τ) (affineSpaceCoord τ)

/-- `M ↦ (M^~)^an`, from `ℂ[x_t]`-modules to abelian sheaves on `(𝔸^τ)^an`. -/
def tildeAnalytification : ModuleCat.{0} (polyRing τ) ⥤
    CategoryTheory.Sheaf (Opens.grothendieckTopology
      (analyticSpace (Spec (polyRing τ))).toTopCat) AddCommGrpCat.{0} :=
  tilde.functor (polyRing τ) ⋙ analytification (Spec (polyRing τ)) ⋙
    toAbFunctor (analyticSpace (Spec (polyRing τ)))

instance : (tildeAnalytification τ).Additive := by
  refine ⟨fun {M N f g} ↦ ?_⟩
  have h₁ : (tilde.functor (polyRing τ)).map (f + g) =
    (tilde.functor (polyRing τ)).map f + (tilde.functor (polyRing τ)).map g := tilde.map_add f g
  have h₂ := (inferInstance : (analytification (Spec (polyRing τ))).Additive).map_add
    (f := (tilde.functor (polyRing τ)).map f) (g := (tilde.functor (polyRing τ)).map g)
  exact ((congrArg (fun k ↦ (toAbFunctor _).map ((analytification _).map k)) h₁).trans
    (congrArg (fun k ↦ (toAbFunctor _).map k) h₂)).trans (Functor.map_add _)

lemma shortExact_map_tildeAnalytification (S : ShortComplex (ModuleCat.{0} (polyRing τ)))
    (hS : S.ShortExact) : (S.map (tildeAnalytification τ)).ShortExact := by
  have := tilde.preservesFiniteLimits (polyRing τ)
  have : PreservesColimits (tilde.functor (polyRing τ)) :=
    tilde.adjunction.leftAdjoint_preservesColimits
  have h₁ : (S.map (tilde.functor (polyRing τ))).ShortExact := hS.map_of_exact _
  exact shortExact_map_toAbFunctor (shortExact_analytification _ h₁)

variable {τ} in
/-- Theorem B for `F^an` on products of discs, rectangles, `ℂ` and `ℂ*` in `(𝔸^τ)^an ≅ ℂ^τ`, `F`
coherent on `𝔸^τ`. -/
theorem subsingleton_H'_analytification_affineSpace (G : (Spec (polyRing τ)).Modules)
    [G.IsCoherent] (κ : τ → FactorKind) (D : Opens (analyticSpace (Spec (polyRing τ))))
    (hD : (D : Set (analyticSpace (Spec (polyRing τ)))) =
      (affineSpaceChart τ).base '' Set.univ.pi fun t ↦ (κ t).domain) (q : ℕ) :
    Subsingleton (((analytification _).obj G).toAbSheaf.H' (q + 1) D) := by
  have : G.IsQuasicoherent := Scheme.Modules.IsCoherent.isQuasicoherent
  have : G.IsFiniteType := Scheme.Modules.IsCoherent.isFiniteType
  let M : ModuleCat.{0} (polyRing τ) := moduleSpecΓFunctor.obj G
  have hG : IsIso G.fromTildeΓ := Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent G
  let e : (tilde.functor (polyRing τ)).obj M ≅ G :=
    @asIso _ _ _ _ G.fromTildeΓ hG
  have hM : Module.Finite (polyRing τ) M := by
    have h := CohomologyAux.finite_sections_of_isFiniteType G (isAffineOpen_top _)
    exact CohomologyAux.finite_compHom_of_surjective (M := Γ(G, ⊤))
      (Scheme.ΓSpecIso (polyRing τ)).inv.hom
        (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (polyRing τ)).inv).2
  have hE : ∀ q : ℕ, Subsingleton (((tildeAnalytification τ).obj
      (ModuleCat.of (polyRing τ) (polyRing τ))).H' (q + 1) D) := by
    intro q
    let e₁ : tilde (ModuleCat.of (polyRing τ) (polyRing τ)) ≅
        SheafOfModules.unit (Spec (polyRing τ)).ringCatSheaf := tildeSelf
    let e₂ := (toAbFunctor _).mapIso ((analytification _).mapIso e₁ ≪≫
      pullbackObjUnitIso (toScheme (Spec (polyRing τ))))
    exact TopCat.Sheaf.subsingleton_H'_of_retract e₂.hom e₂.inv e₂.hom_inv_id
      (subsingleton_H'_unit_of_isOpenImmersion (affineSpaceChart τ) κ D hD q)
  have hpd : HasProjectiveDimensionLE M (Nat.card τ) :=
    (projectiveDimension_le_iff M _).mp
      ((le_iSup (fun N : ModuleCat.{0} (polyRing τ) ↦ projectiveDimension N) M).trans
        (MvPolynomial.isRegularRing_and_iSup_projectiveDimension_eq_and_isRegularLocalRing_localization.{0,
          0, 0} ℂ τ).2.1.le)
  have h := subsingleton_H'_obj_of_hasProjectiveDimensionLE (tildeAnalytification τ)
    (shortExact_map_tildeAnalytification τ) D hE (Nat.card τ) M hpd q
  let e' := (toAbFunctor _).mapIso ((analytification _).mapIso e)
  exact TopCat.Sheaf.subsingleton_H'_of_retract e'.inv e'.hom e'.inv_hom_id h

end AffineSpace

/-! ### Boxes -/

section Box

variable {X : Scheme.{0}} [X.Over (Spec (.of ℂ))] [LocallyOfFiniteType (X ↘ Spec (.of ℂ))]
  [IsSeparated (X ↘ Spec (.of ℂ))] (V : X.affineOpens) {τ : Type} (f : τ → Γ(X, V))
  (κ : τ → FactorKind)

/-- The set of points `x ∈ φ⁻¹(V)` of `X^an` where each `f_t` takes a value in the domain `κ t`. -/
def analyticBoxSet : Set (analyticSpace X) :=
  {x | ∃ h : (pointsHomeomorph X x).pt ∈ (V : X.Opens),
    ∀ t, SchemePoints.value (f t) (pointsHomeomorph X x) h ∈ (κ t).domain}

/-- Adding functions with the domain `ℂ` does not change the box. -/
lemma analyticBoxSet_sumElim {τ' : Type} (f' : τ' → Γ(X, V)) :
    analyticBoxSet V (Sum.elim f f') (Sum.elim κ fun _ ↦ .plane) = analyticBoxSet V f κ := by
  ext x
  constructor
  · rintro ⟨h, hx⟩
    exact ⟨h, fun t ↦ hx (Sum.inl t)⟩
  · rintro ⟨h, hx⟩
    refine ⟨h, fun t ↦ ?_⟩
    cases t with
    | inl t => exact hx t
    | inr t => exact Set.mem_univ _

section Chart

variable {P : Scheme.{0}} [P.Over (Spec (.of ℂ))] [LocallyOfFiniteType (P ↘ Spec (.of ℂ))]
  [IsSeparated (P ↘ Spec (.of ℂ))] [Fintype τ] (U : P.affineOpens)
  (E : MvPolynomial τ ℂ ≃ₐ[ℂ] Γ(P, U))

/-- The value of the coordinate `x_t` at the point `w` of `U^an ≅ ℂ^τ`. -/
lemma value_affineChart (w : τ → ℂ) (t : τ)
    (h : (toPoints P ((affineChart U E).base w)).pt ∈ (U : P.Opens)) :
    SchemePoints.value (E (MvPolynomial.X t)) (toPoints P ((affineChart U E).base w)) h = w t := by
  have key : ∀ (q : SchemePoints ℂ P) (hq : q.pt ∈ (U : P.Opens)),
      q = SchemePoints.chart (isAffineOpen U) (affineSpacePoint E w) →
      SchemePoints.value (E (MvPolynomial.X t)) q hq = w t := by
    rintro q hq rfl
    have h₁ := SchemePoints.value_chart (isAffineOpen U) (le_refl (U : P.Opens))
      (E (MvPolynomial.X t)) (affineSpacePoint E w)
    have h₂ : P.presheaf.map (homOfLE (le_refl (U : P.Opens))).op (E (MvPolynomial.X t)) =
        E (MvPolynomial.X t) :=
      ConcreteCategory.congr_hom (P.presheaf.map_id (Opposite.op (U : P.Opens))) _
    rw [h₁, h₂, affineSpacePoint_apply, E.symm_apply_apply, MvPolynomial.eval_X]
  exact key _ h (toPoints_affineChart_base U E w)

/-- The open `∏ κ t` of `U^an ≅ ℂ^τ`. -/
def affineBox : Opens (analyticSpace P) :=
  ⟨(affineChart U E).base '' Set.univ.pi fun t ↦ (κ t).domain,
    (isOpenEmbedding_affineChart_base _ _).isOpenMap _
      (isOpen_set_pi Set.finite_univ fun t _ ↦ (κ t).isOpen_domain)⟩

lemma mem_affineBox_iff (y : analyticSpace P) (hy : (pointsHomeomorph P y).pt ∈ (U : P.Opens)) :
    y ∈ affineBox κ U E ↔ ∀ t, SchemePoints.value (E (MvPolynomial.X t))
      (pointsHomeomorph P y) hy ∈ (κ t).domain := by
  obtain ⟨w, rfl⟩ := exists_affineChart_base_eq U E y (by rwa [pt_pointsHomeomorph] at hy)
  have key : ∀ t, SchemePoints.value (E (MvPolynomial.X t))
      (pointsHomeomorph P ((affineChart U E).base w)) hy = w t :=
    fun t ↦ value_affineChart U E w t hy
  constructor
  · rintro ⟨w', hw', e⟩ t
    rw [key, ← (isOpenEmbedding_affineChart_base _ _).injective e]
    exact hw' t (Set.mem_univ t)
  · intro h
    exact ⟨w, fun t _ ↦ (key t) ▸ h t, rfl⟩

variable {S : Scheme.{0}} [S.Over (Spec (.of ℂ))] [LocallyOfFiniteType (S ↘ Spec (.of ℂ))]
  [IsSeparated (S ↘ Spec (.of ℂ))] (j : S ⟶ X) [j.IsOver (Spec (.of ℂ))] (i : S ⟶ P)
  [i.IsOver (Spec (.of ℂ))] (hj : ∀ p : SchemePoints ℂ S, (SchemePoints.map j p).pt ∈ (V : X.Opens))
  (hi : ∀ p : SchemePoints ℂ S, (SchemePoints.map i p).pt ∈ (U : P.Opens))
  (hval : ∀ (p : SchemePoints ℂ S) (t : τ),
    SchemePoints.value (E (MvPolynomial.X t)) (SchemePoints.map i p) (hi p) =
      SchemePoints.value (f t) (SchemePoints.map j p) (hj p))

include hval in
/-- For morphisms `j : S → V ⊆ X` and `i : S → U ≅ 𝔸^τ` such that the coordinates of `i` are the
functions `f_t`, the preimage in `S^an` of the box of `X^an` is the preimage of `∏ κ t`. -/
lemma analyticMap_mem_analyticBoxSet_iff (y : analyticSpace S) :
    (analyticMap j).base y ∈ analyticBoxSet V f κ ↔ (analyticMap i).base y ∈ affineBox κ U E := by
  have e₁ := pointsHomeomorph_analyticMap j y
  have e₂ := pointsHomeomorph_analyticMap i y
  rw [mem_affineBox_iff κ U E _ (e₂ ▸ hi _)]
  constructor
  · rintro ⟨h', hx⟩ t
    rw [schemePointsValue_congr _ e₂, hval _ t]
    have := hx t
    rwa [schemePointsValue_congr _ e₁] at this
  · intro hx
    refine ⟨e₁ ▸ hj _, fun t ↦ ?_⟩
    have := hx t
    rw [schemePointsValue_congr _ e₂, hval _ t] at this
    rwa [schemePointsValue_congr _ e₁]

variable [IsClosedImmersion i]

/-- `H^q(i^an⁻¹(D), F^an) = H^q(D, (i_* F)^an)` for a closed immersion `i`: the vanishing. -/
lemma subsingleton_H'_analytification_of_isClosedImmersion (F : S.Modules)
    (D : Opens (analyticSpace P)) (q : ℕ)
    (h : Subsingleton (((analytification P).obj
      ((Scheme.Modules.pushforward i).obj F)).toAbSheaf.H' q D)) :
    Subsingleton (((analytification S).obj F).toAbSheaf.H' q
      ((Opens.map (analyticMap i).base).obj D)) := by
  have := isIso_baseChangeMap_analyticMap i F
  let e := (toAbFunctor (analyticSpace P)).mapIso (asIso (baseChangeMap (analyticMap_toScheme i) F))
  have h' : Subsingleton (((toAbFunctor (analyticSpace P)).obj
      ((pushforward (analyticMap i)).obj ((analytification S).obj F))).H' q D) :=
    TopCat.Sheaf.subsingleton_H'_of_retract e.inv e.hom e.inv_hom_id h
  have h'' : Subsingleton (((TopCat.Sheaf.abPushforward (analyticMap i).base).obj
    ((analytification S).obj F).toAbSheaf).H' q D) := h'
  exact (TopCat.Sheaf.closedEmbeddingH'AddEquiv (isClosedEmbedding_analyticMap_base i)
    ((analytification S).obj F).toAbSheaf q D).symm.toEquiv.subsingleton

variable [IsOpenImmersion j]

/-- `(j^* F)^an ≅ j^an^* F^an`. -/
def analytificationPullbackIso (F : X.Modules) :
    (LocallyRingedSpace.Modules.pullback (analyticMap j)).obj ((analytification X).obj F) ≅
      (analytification S).obj ((Scheme.Modules.pullback j).obj F) :=
  (pullbackComp (analyticMap j) (toScheme X)).app F ≪≫
    (eqToIso (congrArg LocallyRingedSpace.Modules.pullback (analyticMap_toScheme j))).app F ≪≫
      ((pullbackComp (toScheme S) j.toLRSHom).app F).symm

include hval in
/-- Theorem B for `F^an` on a box, given the two charts `j` and `i`. -/
theorem subsingleton_H'_analyticBoxSet_of_charts (F : X.Modules)
    (hr : analyticBoxSet V f κ ⊆ Set.range (analyticMap j).base) (q : ℕ)
    (h : Subsingleton (((analytification P).obj ((Scheme.Modules.pushforward i).obj
      ((Scheme.Modules.pullback j).obj F))).toAbSheaf.H' q (affineBox κ U E))) :
    ∃ hW : IsOpen (analyticBoxSet V f κ),
      Subsingleton (((analytification X).obj F).toAbSheaf.H' q ⟨analyticBoxSet V f κ, hW⟩) := by
  have := isOpenImmersion_analyticMap j
  have hpre : (analyticMap j).base ⁻¹' (analyticBoxSet V f κ) =
      (analyticMap i).base ⁻¹' (affineBox κ U E : Set (analyticSpace P)) :=
    Set.ext fun y ↦ analyticMap_mem_analyticBoxSet_iff V f κ U E j i hj hi hval y
  have ho : IsOpenEmbedding (analyticMap j).base :=
    (inferInstance : LocallyRingedSpace.IsOpenImmersion (analyticMap j)).base_open
  have himg : analyticBoxSet V f κ =
      (analyticMap j).base '' ((analyticMap i).base ⁻¹' (affineBox κ U E : Set (analyticSpace P))) := by
    rw [← hpre, Set.image_preimage_eq_of_subset hr]
  have hW : IsOpen (analyticBoxSet V f κ) := by
    rw [himg]
    exact ho.isOpenMap _ ((affineBox κ U E).isOpen.preimage (analyticMap i).base.hom.continuous)
  refine ⟨hW, subsingleton_H'_of_isOpenImmersion (analyticMap j) _ q _ hr ?_⟩
  have h₁ := subsingleton_H'_analytification_of_isClosedImmersion i _ _ q h
  have h₂ : (Opens.map (analyticMap j).base).obj ⟨analyticBoxSet V f κ, hW⟩ =
      (Opens.map (analyticMap i).base).obj (affineBox κ U E) := Opens.ext hpre
  rw [h₂]
  let e := (toAbFunctor (analyticSpace S)).mapIso (analytificationPullbackIso j F)
  exact TopCat.Sheaf.subsingleton_H'_of_retract e.hom e.inv e.hom_inv_id h₁

end Chart

/-! ### The charts of an affine open -/

section SpecCharts

variable {R A : Type} [CommRing R] [Algebra ℂ R] [CommRing A] [Algebra ℂ A]

lemma appTop_SpecMap_ΓSpecIso_inv (g : R →ₐ[ℂ] A) (b : R) :
    (Spec.map (CommRingCat.ofHom g.toRingHom)).app ⊤ ((Scheme.ΓSpecIso (.of R)).inv b) =
      (Scheme.ΓSpecIso (.of A)).inv (g b) :=
  (ConcreteCategory.congr_hom
    (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom g.toRingHom)) b).symm

instance locallyOfFiniteType_specOver [Algebra.FiniteType ℂ R] :
    LocallyOfFiniteType (Spec (.of R) ↘ Spec (.of ℂ)) := by
  change LocallyOfFiniteType (Spec.map _)
  rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
  exact (RingHom.finiteType_algebraMap (A := ℂ) (B := R)).mpr inferInstance

instance isSeparated_specOver : IsSeparated (Spec (.of R) ↘ Spec (.of ℂ)) := by
  change IsSeparated (Spec.map _)
  infer_instance

/-- The morphism `Spec A → Spec R` of an algebra map is a `ℂ`-morphism. -/
lemma isOver_SpecMap (g : R →ₐ[ℂ] A) :
    (Spec.map (CommRingCat.ofHom g.toRingHom)).IsOver (Spec (.of ℂ)) := ⟨by
  change Spec.map _ ≫ Spec.map _ = Spec.map _
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  exact congrArg (fun g ↦ Spec.map (CommRingCat.ofHom g)) g.comp_algebraMap⟩

/-- The value of a function `b ∈ R` at the image of a point of `Spec A` in `Spec R`. -/
lemma value_map_SpecMap (g : R →ₐ[ℂ] A) (p : SchemePoints ℂ (Spec (.of A))) (b : R) :
    letI := isOver_SpecMap g
    SchemePoints.value ((ΓSpecAlgEquiv (K := ℂ) R).symm b)
        (SchemePoints.map (Spec.map (CommRingCat.ofHom g.toRingHom)) p)
        (show _ ∈ (⊤ : (Spec (.of R)).Opens) from trivial) =
      SchemePoints.value ((Scheme.ΓSpecIso (.of A)).inv (g b)) p
        (show _ ∈ (⊤ : (Spec (.of A)).Opens) from trivial) := by
  let := isOver_SpecMap g
  have h : (ΓSpecAlgEquiv (K := ℂ) R).symm b = (Scheme.ΓSpecIso (.of R)).inv b := by
    rw [AlgEquiv.symm_apply_eq]
    exact (ConcreteCategory.congr_hom (Scheme.ΓSpecIso (.of R)).inv_hom_id b).symm
  rw [h]
  refine (SchemePoints.value_map (Spec.map (CommRingCat.ofHom g.toRingHom)) _ p _).trans ?_
  exact congrArg (fun a ↦ SchemePoints.value a p
    (show p.pt ∈ (⊤ : (Spec (.of A)).Opens) from trivial)) (appTop_SpecMap_ΓSpecIso_inv g b)

omit [LocallyOfFiniteType (X ↘ Spec (.of ℂ))] [IsSeparated (X ↘ Spec (.of ℂ))] in
/-- The points of `Spec Γ(X, V) → X` lie in `V`. -/
lemma pt_map_fromSpec_mem (p : SchemePoints ℂ (Spec (.of Γ(X, V)))) :
    letI : (V.2.fromSpec).IsOver (Spec (.of ℂ)) := ⟨fromSpec_over (K := ℂ) V.2⟩
    (SchemePoints.map (X := Spec (.of Γ(X, V))) V.2.fromSpec p).pt ∈ (V : X.Opens) := by
  let : (V.2.fromSpec).IsOver (Spec (.of ℂ)) := ⟨fromSpec_over (K := ℂ) V.2⟩
  have : IsOpenImmersion V.2.fromSpec := V.2.isOpenImmersion_fromSpec
  rw [SchemePoints.pt_map]
  have hm : (isAffineOpen V).fromSpec.base p.pt ∈ (isAffineOpen V).fromSpec.opensRange :=
    ⟨_, rfl⟩
  rw [IsAffineOpen.opensRange_fromSpec] at hm
  exact hm

/-- The value of a function `a ∈ Γ(X, V)` at the image of a point of `Spec Γ(X, V)` in `X`. -/
lemma value_map_fromSpec (p : SchemePoints ℂ (Spec (.of Γ(X, V)))) (a : Γ(X, V)) :
    letI : (V.2.fromSpec).IsOver (Spec (.of ℂ)) := ⟨fromSpec_over (K := ℂ) V.2⟩
    SchemePoints.value a (SchemePoints.map (X := Spec (.of Γ(X, V))) V.2.fromSpec p)
        (pt_map_fromSpec_mem V p) =
      SchemePoints.value ((Scheme.ΓSpecIso (.of Γ(X, V))).inv a) p
        (show _ ∈ (⊤ : (Spec (.of Γ(X, V))).Opens) from trivial) := by
  let : (V.2.fromSpec).IsOver (Spec (.of ℂ)) := ⟨fromSpec_over (K := ℂ) V.2⟩
  have h₂ : V.2.fromSpec.app V a = (Spec (.of Γ(X, V))).presheaf.map (homOfLE le_top).op
      ((Scheme.ΓSpecIso (.of Γ(X, V))).inv a) :=
    ConcreteCategory.congr_hom (IsAffineOpen.fromSpec_app_self V.2) a
  refine (SchemePoints.value_map (Y := X) V.2.fromSpec a p _).trans ?_
  exact (congrArg (fun b ↦ SchemePoints.value b p (pt_map_fromSpec_mem V p)) h₂).trans
    (SchemePoints.value_res _ _ p _)

/-- The image of `(Spec Γ(X, V))^an → X^an` contains the boxes in `V`. -/
lemma analyticBoxSet_subset_range :
    letI : (V.2.fromSpec).IsOver (Spec (.of ℂ)) := ⟨fromSpec_over (K := ℂ) V.2⟩
    analyticBoxSet V f κ ⊆ Set.range (analyticMap (X := Spec (.of Γ(X, V))) V.2.fromSpec).base := by
  let : (V.2.fromSpec).IsOver (Spec (.of ℂ)) := ⟨fromSpec_over (K := ℂ) V.2⟩
  rintro x ⟨h, -⟩
  obtain ⟨χ, hχ⟩ := SchemePoints.exists_chart_eq (K := ℂ) V.2 (pointsHomeomorph X x) h
  refine ⟨(pointsHomeomorph _).symm (specPoint Γ(X, V) χ), (pointsHomeomorph X).injective ?_⟩
  rw [pointsHomeomorph_analyticMap, Homeomorph.apply_symm_apply, ← hχ]
  rfl

variable {V} in
/-- The box theorem, for functions generating `Γ(X, V)`. -/
theorem subsingleton_H'_analyticBoxSet_of_surjective {τ : Type} [Fintype τ] (f : τ → Γ(X, V))
    (hf : Function.Surjective (MvPolynomial.aeval (R := ℂ) f)) (κ : τ → FactorKind)
    (F : X.Modules) [F.IsCoherent] (q : ℕ) :
    ∃ hW : IsOpen (analyticBoxSet V f κ),
      Subsingleton (((analytification X).obj F).toAbSheaf.H' (q + 1)
        ⟨analyticBoxSet V f κ, hW⟩) := by
  let g : MvPolynomial τ ℂ →ₐ[ℂ] Γ(X, V) := MvPolynomial.aeval f
  let i : Spec (.of Γ(X, V)) ⟶ Spec (polyRing τ) := Spec.map (CommRingCat.ofHom g.toRingHom)
  let j : Spec (.of Γ(X, V)) ⟶ X := V.2.fromSpec
  have hjo : j.IsOver (Spec (.of ℂ)) := ⟨fromSpec_over (K := ℂ) V.2⟩
  have hio : i.IsOver (Spec (.of ℂ)) := isOver_SpecMap g
  have : IsClosedImmersion i := IsClosedImmersion.spec_of_surjective _ hf
  have : IsOpenImmersion j := V.2.isOpenImmersion_fromSpec
  have : F.IsQuasicoherent := Scheme.Modules.IsCoherent.isQuasicoherent
  have : F.IsFiniteType := Scheme.Modules.IsCoherent.isFiniteType
  have : ((Scheme.Modules.pullback j).obj F).IsCoherent := ⟨inferInstance, inferInstance⟩
  have : ((Scheme.Modules.pushforward i).obj ((Scheme.Modules.pullback j).obj F)).IsCoherent :=
    CohomologyAux.isCoherent_pushforward_of_isClosedImmersion i _
  refine subsingleton_H'_analyticBoxSet_of_charts V f κ (affineSpaceTop τ) (affineSpaceCoord τ) j i
    (pt_map_fromSpec_mem V) (fun _ ↦ trivial) (fun p t ↦ ?_) F
    (analyticBoxSet_subset_range V f κ) (q + 1)
    (subsingleton_H'_analytification_affineSpace _ κ _ rfl q)
  refine (value_map_SpecMap g p (MvPolynomial.X t)).trans ?_
  refine Eq.trans ?_ (value_map_fromSpec V p (f t)).symm
  exact congrArg (fun a ↦ SchemePoints.value ((Scheme.ΓSpecIso (.of Γ(X, V))).inv a) p
    (show p.pt ∈ (⊤ : (Spec (.of Γ(X, V))).Opens) from trivial)) (MvPolynomial.aeval_X f t)

variable {V} in
/-- **Theorem B for `F^an` on boxes** (with the openness of the box): for `X` a separated `ℂ`-scheme
locally of finite type, `F` coherent, `V` affine, `f_t ∈ Γ(X, V)` finitely many functions and
`κ t` a disc, a rectangle, `ℂ` or `ℂ*`. -/
theorem subsingleton_H'_analyticBoxSet {τ : Type} [Finite τ] (f : τ → Γ(X, V))
    (κ : τ → FactorKind) (F : X.Modules) [F.IsCoherent] (q : ℕ) :
    ∃ hW : IsOpen (analyticBoxSet V f κ),
      Subsingleton (((analytification X).obj F).toAbSheaf.H' (q + 1)
        ⟨analyticBoxSet V f κ, hW⟩) := by
  have := Fintype.ofFinite τ
  obtain ⟨m, g, hg⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp
    (inferInstance : Algebra.FiniteType ℂ Γ(X, V))
  let s : Fin m → Γ(X, V) := fun k ↦ g (MvPolynomial.X k)
  have hs : MvPolynomial.aeval s = g := by
    ext k
    simp [s]
  have hsurj : Function.Surjective (MvPolynomial.aeval (R := ℂ) (Sum.elim f s)) := by
    intro a
    obtain ⟨b, rfl⟩ := hg a
    refine ⟨MvPolynomial.rename Sum.inr b, ?_⟩
    rw [MvPolynomial.aeval_rename, Sum.elim_comp_inr, hs]
  obtain ⟨hW, h⟩ := subsingleton_H'_analyticBoxSet_of_surjective (Sum.elim f s) hsurj
    (Sum.elim κ fun _ ↦ .plane) F q
  revert hW
  rw [analyticBoxSet_sumElim]
  exact fun hW h ↦ ⟨hW, h⟩

variable {V} in
/-- Boxes are open. -/
lemma isOpen_analyticBoxSet {τ : Type} [Finite τ] (f : τ → Γ(X, V)) (κ : τ → FactorKind) :
    IsOpen (analyticBoxSet V f κ) :=
  (subsingleton_H'_analyticBoxSet f κ (CohomologyAux.unitModule X) 0).choose

/-- The box of `X^an` defined by an affine open `V ⊆ X`, functions `f_t ∈ Γ(X, V)` and domains
`κ t`: the points of `φ⁻¹(V)` where `f_t` takes a value in `κ t` for all `t`. -/
def analyticBox {τ : Type} [Finite τ] (f : τ → Γ(X, V)) (κ : τ → FactorKind) :
    Opens (analyticSpace X) :=
  ⟨analyticBoxSet V f κ, isOpen_analyticBoxSet f κ⟩

variable {V} in
lemma mem_analyticBox_iff {τ : Type} [Finite τ] (f : τ → Γ(X, V)) (κ : τ → FactorKind)
    (x : analyticSpace X) : x ∈ analyticBox V f κ ↔
      ∃ h : (pointsHomeomorph X x).pt ∈ (V : X.Opens),
        ∀ t, SchemePoints.value (f t) (pointsHomeomorph X x) h ∈ (κ t).domain :=
  Iff.rfl

variable {V} in
/-- **Theorem B for `F^an` on boxes**: `H^q(W, F^an) = 0` for `q > 0`, `F` coherent and `W` a box. -/
theorem subsingleton_H'_analyticBox {τ : Type} [Finite τ] (f : τ → Γ(X, V))
    (κ : τ → FactorKind) (F : X.Modules) [F.IsCoherent] (q : ℕ) :
    Subsingleton (((analytification X).obj F).toAbSheaf.H' (q + 1) (analyticBox V f κ)) :=
  (subsingleton_H'_analyticBoxSet f κ F q).choose_spec

end SpecCharts

end Box

end AnalyticGluing

end SGA.SGA1.ExposeXII
