/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXII.GAGAProperAlgebraic
import SGA.Foundations.Analytic.ClosedRestriction
import StacksFrontier.AlgebraicGeometry.Morphisms.Support.SchemeTheoretic

/-!
# SGA 1, Exposé XII, 4.4: analytic sheaves killed by an ideal

Let `X` be proper over `ℂ` and `ι : Z → X` a closed immersion. Suppose that every coherent analytic
sheaf on `Z^an` is algebraic (`AllAlgebraic Z`). Then:

* for every coherent `𝓕` on `X^an`, its restriction `i_* i^* 𝓕` to `Z^an`, `i = ι^an`, is algebraic
  (`isAlgebraic_closedRestriction`);
* if `𝓕` is killed by the functions which vanish on `Z`, then `𝓕` is algebraic
  (`isAlgebraic_of_kills`).

If this holds for all `Z ≠ X`, then `𝓕` is algebraic as soon as it is killed by the image of a
non-zero map `E → 𝒪_X`, `E` coherent (`isAlgebraic_of_killedBy`).
-/

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace AlgebraicGeometry CohomologyAux

namespace SGA.SGA1.ExposeXII

namespace AnalyticGluing

open LocallyRingedSpace

section Def

variable {X : Scheme.{0}} [X.Over (Spec (.of ℂ))] [LocallyOfFiniteType (X ↘ Spec (.of ℂ))]
  [IsSeparated (X ↘ Spec (.of ℂ))]

variable (X) in
/-- Every coherent analytic sheaf on `X^an` is algebraic. -/
def AllAlgebraic : Prop := ∀ 𝓕 : (analyticSpace X).Modules, 𝓕.IsFinitePresentation → IsAlgebraic 𝓕

/-- The germ at `x ∈ X^an` of a function on an open of `X`. -/
def anGerm {V : X.Opens} (a : Γ(X, V)) (x : analyticSpace X) (hx : (toScheme X).base x ∈ V) :
    (analyticSpace X).presheaf.stalk x :=
  ((toScheme X).stalkMap x).hom (X.presheaf.germ V _ hx a)

lemma anGerm_map {V W : X.Opens} (h : W ≤ V) (a : Γ(X, V)) (x : analyticSpace X)
    (hx : (toScheme X).base x ∈ W) :
    anGerm (X.presheaf.map (homOfLE h).op a) x hx = anGerm a x (h hx) :=
  congrArg ((toScheme X).stalkMap x).hom (TopCat.Presheaf.germ_res_apply _ _ _ _ _)

/-- The function `a` on `V` kills `𝓕`. -/
def Kills {V : X.Opens} (a : Γ(X, V)) (𝓕 : (analyticSpace X).Modules) : Prop :=
  ∀ (x : analyticSpace X) (hx : (toScheme X).base x ∈ V) (t : 𝓕.presheaf.stalk x),
    anGerm a x hx • t = 0

/-- `𝓕` is killed by the functions in the image of `w : E → 𝒪_X`. -/
def KilledBy {E : X.Modules} (w : E ⟶ unitModule X) (𝓕 : (analyticSpace X).Modules) : Prop :=
  ∀ (V : X.Opens) (e : Γ(E, V)), Kills (show Γ(X, V) from w.app V e) 𝓕

end Def

variable {X : Scheme.{0}} [X.Over (Spec (.of ℂ))] [IsProper (X ↘ Spec (.of ℂ))]
  {Z : Scheme.{0}} [Z.Over (Spec (.of ℂ))] [IsProper (Z ↘ Spec (.of ℂ))] (ι : Z ⟶ X)
  [ι.IsOver (Spec (.of ℂ))] [IsClosedImmersion ι]

/-- If every coherent analytic sheaf on `Z^an` is algebraic, the restriction to `Z^an` of a coherent
analytic sheaf on `X^an` is algebraic. -/
theorem isAlgebraic_closedRestriction (hZ : AllAlgebraic Z) (𝓕 : (analyticSpace X).Modules)
    [𝓕.IsFinitePresentation] : IsAlgebraic ((Modules.pushforward (analyticMap ι)).obj
      ((Modules.pullback (analyticMap ι)).obj 𝓕)) := by
  have : IsNoetherian X := isNoetherian_of_isProper
  obtain ⟨G, hG, ⟨e⟩⟩ := hZ _ (Modules.isFinitePresentation_pullback (analyticMap ι) 𝓕)
  have : G.IsQuasicoherent := Scheme.Modules.IsCoherent.isQuasicoherent
  have : G.IsFiniteType := Scheme.Modules.IsCoherent.isFiniteType
  have hc : ((Scheme.Modules.pushforward ι).obj G).IsCoherent :=
    isCoherent_pushforward_of_isClosedImmersion ι G
  have hb := isIso_baseChangeMap_analyticMap ι G
  exact ⟨_, hc, ⟨@asIso _ _ _ _ (Modules.baseChangeMap (analyticMap_toScheme ι) G) hb ≪≫
    (Modules.pushforward (analyticMap ι)).mapIso e⟩⟩

/-- A germ of `𝒪_X` at `ι z` which vanishes in `𝒪_{Z, z}` comes from a function on an affine
neighbourhood which vanishes on `Z`. -/
lemma exists_affine_germ_eq {Z X : Scheme.{0}} (ι : Z ⟶ X) [IsClosedImmersion ι] (z : Z)
    (b : X.presheaf.stalk (ι z)) (hb : (ι.stalkMap z).hom b = 0) :
    ∃ (V : X.Opens) (_ : IsAffineOpen V) (hz : ι z ∈ V) (a : Γ(X, V)),
      ι.app V a = 0 ∧ X.presheaf.germ V _ hz a = b := by
  obtain ⟨V, hzV, a, rfl⟩ := X.presheaf.exists_germ_eq b
  have h₁ : Z.presheaf.germ (ι ⁻¹ᵁ V) z hzV (ι.app V a) = 0 :=
    (Scheme.Hom.germ_stalkMap_apply ι V z hzV a).symm.trans hb
  obtain ⟨W, hzW, i₁, i₂, h₂⟩ := Z.presheaf.germ_eq (U := ι ⁻¹ᵁ V) (V := ι ⁻¹ᵁ V) z hzV hzV
    (ι.app V a) 0
    (by rw [h₁, map_zero])
  obtain ⟨O, hO, hOW⟩ := ι.isClosedEmbedding.isInducing.isOpen_iff.mp W.2
  have hzO : ι z ∈ O := by
    have : z ∈ ι ⁻¹' O := by rw [hOW]; exact hzW
    exact this
  obtain ⟨_, ⟨V', hV', rfl⟩, hzV', hV'O⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
    (show ι z ∈ ((⟨O, hO⟩ ⊓ V : X.Opens) : Set X) from ⟨hzO, hzV⟩) (Opens.isOpen _)
  have hV'V : V' ≤ V := fun x hx ↦ (hV'O hx).2
  have hV'W : ι ⁻¹ᵁ V' ≤ W := fun x hx ↦ by
    have : x ∈ ι ⁻¹' O := (hV'O hx).1
    rw [hOW] at this
    exact this
  refine ⟨V', hV', hzV', X.presheaf.map (homOfLE hV'V).op a, ?_, TopCat.Presheaf.germ_res_apply _ _
      _ _ _⟩
  have hn : ι.app V' (X.presheaf.map (homOfLE hV'V).op a) =
      Z.presheaf.map (homOfLE (ι.preimage_mono hV'V)).op (ι.app V a) :=
    ConcreteCategory.congr_hom (ι.naturality (homOfLE hV'V).op) a
  rw [hn]
  have h₃ : Z.presheaf.map (homOfLE (hV'W.trans i₁.le)).op (ι.app V a) = 0 := by
    have e : (homOfLE (hV'W.trans i₁.le)).op = i₁.op ≫ (homOfLE hV'W).op :=
      Quiver.Hom.unop_inj (Subsingleton.elim _ _)
    rw [e, Functor.map_comp, ConcreteCategory.comp_apply, h₂, map_zero, map_zero]
  exact h₃

/-- The same, for a germ at a point `p` equal to `ι z`. -/
lemma exists_affine_germ_eq' {Z X : Scheme.{0}} (ι : Z ⟶ X) [IsClosedImmersion ι] (z : Z) (p : X)
    (hp : ι z = p) (b : X.presheaf.stalk p)
    (hb : (X.presheaf.stalkSpecializes (specializes_of_eq hp) ≫ ι.stalkMap z).hom b = 0) :
    ∃ (V : X.Opens) (_ : IsAffineOpen V) (hz : p ∈ V) (a : Γ(X, V)),
      ι.app V a = 0 ∧ X.presheaf.germ V _ hz a = b := by
  subst hp
  rw [TopCat.Presheaf.stalkSpecializes_refl, Category.id_comp] at hb
  exact exists_affine_germ_eq ι z b hb

/-- The kernel of `𝒪_{X^an, i z} → 𝒪_{Z^an, z}`, `i = ι^an`, is generated by the functions on affine
opens which vanish on `Z`. -/
lemma ker_stalkMap_analyticMap_le (z : analyticSpace Z) :
    RingHom.ker ((analyticMap ι).stalkMap z).hom ≤ Ideal.span
      {g | ∃ (V : X.Opens) (_ : IsAffineOpen V) (a : Γ(X, V))
        (hx : (toScheme X).base ((analyticMap ι).base z) ∈ V),
        ι.app V a = 0 ∧ anGerm a ((analyticMap ι).base z) hx = g} := by
  set x := (analyticMap ι).base z with hx
  set q := (toScheme Z).base z with hq
  have w := analyticMap_toScheme ι
  have hp : ι q = (toScheme X).base x := (congrArg (fun f ↦ f.base z) w).symm
  let h : X.presheaf.stalk ((toScheme X).base x) →+* Z.presheaf.stalk q :=
    (X.presheaf.stalkSpecializes (specializes_of_eq hp) ≫ ι.stalkMap q).hom
  have hsq : (toScheme X).stalkMap x ≫ (analyticMap ι).stalkMap z =
      (X.presheaf.stalkSpecializes (specializes_of_eq hp) ≫ ι.stalkMap q) ≫
        (toScheme Z).stalkMap z := by
    have h₁ := LocallyRingedSpace.stalkMap_comp (analyticMap ι) (toScheme X) z
    have h₂ := LocallyRingedSpace.stalkMap_comp (toScheme Z) ι.toLRSHom z
    have h₃ := LocallyRingedSpace.stalkMap_congr_hom _ _ w z
    rw [h₁, h₂] at h₃
    refine h₃.trans ?_
    rw [Category.assoc]
    rfl
  have hh : Function.Surjective h := (ι.stalkMap_surjective q).comp
    (Modules.surjective_stalkSpecializes_of_eq X.presheaf hp)
  have := (isComparison_toScheme (X := X)).isNoetherianRing_stalk x
  have hker := RingHom.ker_eq_map_ker_of_flat (u := ((toScheme X).stalkMap x).hom)
    (v := ((toScheme Z).stalkMap z).hom) (h := h) (g := ((analyticMap ι).stalkMap z).hom)
    (RingHom.ext fun a ↦ congrArg (fun φ ↦ φ.hom a) hsq) hh
    (surjective_stalkMap_analyticMap_of_isClosedImmersion ι z)
    ((isComparison_toScheme (X := Z)).isComparisonHom z).flat
    ((isComparison_toScheme (X := X)).isComparisonHom x).map_maximalIdeal
  rw [hker, Ideal.map, Ideal.span_le]
  rintro _ ⟨b, hb, rfl⟩
  obtain ⟨V, hV, hpV, a, ha, rfl⟩ := exists_affine_germ_eq' ι q _ hp b hb
  exact Ideal.subset_span ⟨V, hV, a, hpV, ha, rfl⟩

/-- If the ideal `J` kills `M`, then `J M = 0`. -/
lemma eq_zero_of_mem_smul_top {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {J : Ideal R} (hJ : J ≤ Module.annihilator R M) {m : M} (hm : m ∈ J • (⊤ : Submodule R M)) :
    m = 0 :=
  Submodule.smul_induction_on (p := fun m ↦ m = 0) hm
    (fun _ hg m _ ↦ Module.mem_annihilator.mp (hJ hg) m)
    fun a b ha hb ↦ by rw [ha, hb, add_zero]

/-- **Sheaves killed by the functions vanishing on `Z`.** If every coherent analytic sheaf on `Z^an`
is algebraic and `𝓕` is killed by the functions (on affine opens) which vanish on `Z`, then `𝓕` is
algebraic. -/
theorem isAlgebraic_of_kills (hZ : AllAlgebraic Z) (𝓕 : (analyticSpace X).Modules)
    [𝓕.IsFinitePresentation]
    (h : ∀ (V : X.Opens) (_ : IsAffineOpen V) (a : Γ(X, V)), ι.app V a = 0 → Kills a 𝓕) :
    IsAlgebraic 𝓕 := by
  have hcl := isClosedEmbedding_analyticMap_base ι
  have hs := surjective_stalkMap_analyticMap_of_isClosedImmersion ι
  have hepi := Modules.epi_closedUnit (analyticMap ι) hcl hs 𝓕
  have hmono : Mono (Modules.closedUnit (analyticMap ι) 𝓕) := by
    refine (Modules.mono_iff_stalkFunctor_map_mono _).mpr fun x ↦
      (ModuleCat.mono_iff_injective _).mpr ((injective_iff_map_eq_zero _).mpr fun t ht ↦ ?_)
    change 𝓕.presheaf.stalk x at t
    by_cases hx : x ∈ Set.range (analyticMap ι).base
    · obtain ⟨z, rfl⟩ := hx
      have hmem := Modules.mem_ker_smul_of_stalkMap_unit_eq_zero (analyticMap ι) hcl.isInducing 𝓕 z
        (hs z) t ht
      have hann : RingHom.ker ((analyticMap ι).stalkMap z).hom ≤ Module.annihilator
          ((analyticSpace X).presheaf.stalk ((analyticMap ι).base z))
          (𝓕.presheaf.stalk ((analyticMap ι).base z)) := by
        refine (ker_stalkMap_analyticMap_le ι z).trans (Ideal.span_le.mpr ?_)
        rintro _ ⟨V, hV, a, hx, ha, rfl⟩
        exact Module.mem_annihilator.mpr fun m ↦ h V hV a ha _ hx m
      exact eq_zero_of_mem_smul_top hann hmem
    · have hx' : (toScheme X).base x ∉ Set.range ι := fun hr ↦ hx (mem_range_analyticMap_base ι x
          hr)
      obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVr⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
        (show (toScheme X).base x ∈ (Set.range ι)ᶜ from hx')
        ι.isClosedEmbedding.isClosed_range.isOpen_compl
      have he : ι ⁻¹ᵁ V = ⊥ := by
        ext z
        simp only [Opens.coe_bot, Set.mem_empty_iff_false, iff_false]
        exact fun hz ↦ hVr hz ⟨z, rfl⟩
      have h1 : ι.app V 1 = 0 := by
        have : Subsingleton Γ(Z, ι ⁻¹ᵁ V) := by
          rw [he]
          infer_instance
        exact Subsingleton.elim _ _
      have hk := h V hV 1 h1 x hxV t
      have : anGerm (1 : Γ(X, V)) x hxV = 1 := by
        rw [anGerm, map_one, map_one]
      rwa [this, one_smul] at hk
  have : IsIso (Modules.closedUnit (analyticMap ι) 𝓕) := isIso_of_mono_of_epi _
  exact (isAlgebraic_closedRestriction ι hZ 𝓕).of_iso
    (asIso (Modules.closedUnit (analyticMap ι) 𝓕)).symm

/-! ### Sheaves killed by the image of a map `E → 𝒪_X` -/

variable (X) in
/-- Every coherent analytic sheaf on `Z^an` is algebraic, for every closed subscheme `Z ≠ X`. -/
def AllAlgebraicOnClosed : Prop :=
  ∀ (Z : Scheme.{0}) [Z.Over (Spec (.of ℂ))] [IsProper (Z ↘ Spec (.of ℂ))] (ι : Z ⟶ X)
    [ι.IsOver (Spec (.of ℂ))] [IsClosedImmersion ι], ι.ker ≠ ⊥ → AllAlgebraic Z

omit [X.Over (Spec (.of ℂ))] [IsProper (X ↘ Spec (.of ℂ))] in
/-- A map of modules which is zero on sections over affine opens is zero. -/
lemma hom_eq_zero_of_affine {E F : X.Modules} (w : E ⟶ F)
    (h : ∀ (V : X.Opens) (_ : IsAffineOpen V) (e : Γ(E, V)), w.app V e = 0) : w = 0 := by
  refine Scheme.Modules.hom_ext _ _ fun V₀ ↦ ?_
  ext e₀
  have hx : ∀ x : V₀, ∃ W : X.Opens, IsAffineOpen W ∧ x.1 ∈ W ∧ W ≤ V₀ := fun x ↦ by
    obtain ⟨W, hW, hxW, hWV⟩ := (TopologicalSpace.Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens)
      x.2
    exact ⟨W, hW, hxW, hWV⟩
  choose W hW hxW hWV using hx
  refine TopCat.Sheaf.eq_of_locally_eq' F.toAbSheaf W V₀ (fun x ↦ homOfLE (hWV x))
    (fun x hx ↦ Opens.mem_iSup.mpr ⟨⟨x, hx⟩, hxW _⟩) (w.app V₀ e₀) 0 fun x ↦ ?_
  have hn : F.presheaf.map (homOfLE (hWV x)).op (w.app V₀ e₀) =
      w.app (W x) (E.presheaf.map (homOfLE (hWV x)).op e₀) :=
    (congr($(w.mapPresheaf.naturality (homOfLE (hWV x)).op) e₀)).symm
  refine (hn.trans (h (W x) (hW x) _)).trans ?_
  exact (map_zero _).symm

omit [X.Over (Spec (.of ℂ))] [IsProper (X ↘ Spec (.of ℂ))] in
/-- The functions in the image of `w : E → 𝒪_X` kill the cokernel of `w`. -/
lemma smul_cokernel_eq_zero {E : X.Modules} [E.IsQuasicoherent] (w : E ⟶ unitModule X)
    {V : X.Opens} (hV : IsAffineOpen V) (e : Γ(E, V)) (m : Γ(cokernel w, V)) :
    (show Γ(X, V) from w.app V e) • m = 0 := by
  have hq : (unitModule X).IsQuasicoherent := Scheme.Modules.IsCoherent.isQuasicoherent
  have : (cokernel w).IsQuasicoherent := isQuasicoherent_cokernel w
  obtain ⟨s, rfl⟩ := app_surjective_of_epi (cokernel.π w) hV m
  have h₁ : (show Γ(X, V) from w.app V e) • s = (show Γ(X, V) from s) • w.app V e :=
    mul_comm (show Γ(X, V) from w.app V e) (show Γ(X, V) from s)
  have h₂ : (cokernel.π w).app V (w.app V e) = 0 :=
    congrArg (fun k : E ⟶ cokernel w ↦ k.app V e) (cokernel.condition w)
  rw [← Scheme.Modules.Hom.app_smul, h₁, Scheme.Modules.Hom.app_smul, h₂, smul_zero]

omit [X.Over (Spec (.of ℂ))] [IsProper (X ↘ Spec (.of ℂ))] in
/-- On an affine open, a function which kills the cokernel of `w : E → 𝒪_X` is in the image of
`w`. -/
lemma exists_app_eq_of_smul_cokernel {E : X.Modules} [E.IsQuasicoherent] (w : E ⟶ unitModule X)
    {V : X.Opens} (hV : IsAffineOpen V) (a : Γ(X, V))
    (ha : ∀ m : Γ(cokernel w, V), a • m = 0) : ∃ e : Γ(E, V), (show Γ(X, V) from w.app V e) = a :=
        by
  have hq : (unitModule X).IsQuasicoherent := Scheme.Modules.IsCoherent.isQuasicoherent
  have : (Abelian.image w).IsQuasicoherent := isQuasicoherent_image w
  have h₀ : (cokernel.π w).app V (show Γ(unitModule X, V) from a) = 0 := by
    have h₁ : (show Γ(unitModule X, V) from a) = a • (show Γ(unitModule X, V) from (1 : Γ(X, V))) :=
      (mul_one a).symm
    rw [h₁, Scheme.Modules.Hom.app_smul]
    exact ha _
  obtain ⟨y, hy⟩ := CohomologyAux.exists_app_eq_of_shortExact
    (shortExact_kernelSequence (cokernel.π w)) V (show Γ(unitModule X, V) from a) h₀
  obtain ⟨e, he⟩ := app_surjective_of_epi (Abelian.factorThruImage w) hV y
  refine ⟨e, ?_⟩
  refine Eq.trans ?_ hy
  rw [← he]
  exact (congrArg (fun k : E ⟶ unitModule X ↦ k.app V e) (Abelian.image.fac w)).symm

/-- **Sheaves killed by the image of a non-zero map `E → 𝒪_X`** are algebraic, if every coherent
analytic sheaf on every closed subscheme `Z ≠ X` is. -/
theorem isAlgebraic_of_killedBy (hX : AllAlgebraicOnClosed X) {E : X.Modules} [E.IsCoherent]
    (w : E ⟶ unitModule X) (hw : w ≠ 0) (𝓕 : (analyticSpace X).Modules) [𝓕.IsFinitePresentation]
    (h : KilledBy w 𝓕) : IsAlgebraic 𝓕 := by
  have : IsNoetherian X := isNoetherian_of_isProper
  have : E.IsQuasicoherent := Scheme.Modules.IsCoherent.isQuasicoherent
  have hC : (cokernel w).IsCoherent := isCoherent_cokernel' w
  have : (cokernel w).IsQuasicoherent := Scheme.Modules.IsCoherent.isQuasicoherent
  have : (cokernel w).IsFiniteType := Scheme.Modules.IsCoherent.isFiniteType
  let I := Scheme.Modules.schemeTheoreticSupport (cokernel w)
  let Z := I.subscheme
  let ι : Z ⟶ X := I.subschemeι
  let : Z.Over (Spec (.of ℂ)) := .ofHom (ι ≫ X ↘ Spec (.of ℂ))
  have : ι.IsOver (Spec (.of ℂ)) := ⟨rfl⟩
  have hp : IsProper (Z ↘ Spec (.of ℂ)) := inferInstanceAs (IsProper (ι ≫ X ↘ Spec (.of ℂ)))
  have hne : ι.ker ≠ ⊥ := by
    rw [Scheme.IdealSheafData.ker_subschemeι]
    intro hI
    refine hw (hom_eq_zero_of_affine w fun V hV e ↦ ?_)
    have hmem : (show Γ(X, V) from w.app V e) ∈ I.ideal ⟨V, hV⟩ :=
      Module.mem_annihilator.mpr (smul_cokernel_eq_zero w hV e)
    rw [hI] at hmem
    exact (Submodule.mem_bot _).mp hmem
  refine isAlgebraic_of_kills ι (hX Z ι hne) 𝓕 fun V hV a ha ↦ ?_
  have ha' : a ∈ I.ideal ⟨V, hV⟩ := by
    rw [← I.ker_subschemeι_app ⟨V, hV⟩]
    exact ha
  obtain ⟨e, rfl⟩ := exists_app_eq_of_smul_cokernel w hV a (Module.mem_annihilator.mp ha')
  exact h V e

end AnalyticGluing

end SGA.SGA1.ExposeXII
