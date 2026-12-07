/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeIII.LiftOpenGluing
import SGA.SGA1.ExposeIII.DifferenceTorsor
import SGA.Foundations.Cohomology.CechOneRestrict
import StacksFrontier.CategoryTheory.Sites.Cohomology.Cech.RightDerivedSheafToPresheafNaturality
import StacksFrontier.CategoryTheory.Sites.Cohomology.HigherDirectImage.AbelianHigherDirectImageSheafification

/-!
# The lifts, localized on the base, form a torsor under `R¹f_* 𝒢` (III.6.5)

Let `t : S ⟶ S'` be a first order thickening, `f : X ⟶ S` smooth and
`𝒢 = ℋom(Ω_{X/S}, f^*𝒞_{S/S'})` (`liftBandModule f t`).

* `openLiftDifference hst A B ∈ H¹(U, 𝒢)`: the difference of two smooth lifts of an open subset `U`
  of `X`. It is additive, it is zero iff the lifts are isomorphic, it takes every value, and it
  commutes with restriction.
* `liftClassPresheaf`: the presheaf `V ↦ {classes of smooth lifts of f⁻¹(V)}` on `S`, with differences in
  `V ↦ H¹(f⁻¹(V), 𝒢)`.
* `liftDirectImage`: the sheaf associated with `V ↦ H¹(f⁻¹(V), 𝒢)`; it is `R¹f_* 𝒢`
  (`liftDirectImageIso`).
* `liftTorsor`: if lifts exist locally on `S`, the sheaf associated with `liftClassPresheaf` is a torsor
  under `R¹f_* 𝒢`. `liftTorsorClass` is its class in `H¹(S, R¹f_* 𝒢)`.
* `exists_locally_smoothLift_iff`: lifts exist locally on `S` iff the obstruction
  `d ∈ H²(X, 𝒢)` is zero in `H⁰(S, R²f_* 𝒢)`.
-/

universe w u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace
open Stacks.Thickenings Stacks.Cohomology.SheafTorsor

namespace SGA.SGA1.ExposeIII

variable {X S S' : Scheme.{u}} {t : S ⟶ S'} [IsClosedImmersion t] (hst : t.ker ^ 2 = ⊥)
  {f : X ⟶ S}

namespace CechBand

variable {Y : TopCat.{u}} {F : CategoryTheory.Sheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{u}}
  {J : Type w} {U : J → Opens Y} {B : CechBand.{u} U F.obj} {W : Opens Y} {κ : Type*}
  {V : κ → Opens Y} {hV : ∀ k, V k ≤ W}

/-- Composing local isomorphisms on both sides with isomorphisms over `W` does not change the
difference cochain. -/
lemma differenceCochain_conj {s s' r r' : J} {hs : W ≤ U s} {hs' : W ≤ U s'} {hr : W ≤ U r}
    {hr' : W ≤ U r'} (φ : LocalIsos B V hV hs hs') (ρ : B.Hom r s W hr hs)
    (ρ' : B.Hom s' r' W hs' hr') :
    differenceCochain (B := B) (V := V) (hV := hV) (hs := hr) (hs' := hr')
      (fun k ↦ B.comp (B.res (hV k) ρ) (B.comp (φ k) (B.res (hV k) ρ'))) =
      differenceCochain φ := by
  funext x
  refine (B.eq_diff ?_).symm
  rw [B.res_comp, B.res_comp, B.res_comp, B.res_comp, B.res_res, B.res_res, B.res_res, B.res_res,
    ← B.act_comp, ← B.comp_act]
  exact congrArg (fun z ↦ B.comp _ (B.comp z _)) (B.act_diff _ _)

/-- The class of a family of locally isomorphic objects, restricted to a smaller open set. -/
lemma map_gerbeClass {B : CechBand.{u} U F.obj} (hB : B.IsLocallyIso) (hW : ⨆ i, U i = W)
    {κ : Type*} (τ : κ → J) (V : κ → Opens Y) (hV : ∀ k, V k ≤ U (τ k)) {W' : Opens Y}
    (hVW : ⨆ k, V k = W') (h : W' ≤ W) :
    (F.cohomologyPresheaf 2).map (homOfLE h).op (gerbeClass hB hW) =
      gerbeClass (hB.reindex τ V hV) hVW := by
  obtain ⟨σ⟩ := exists_splitting (S := TopCat.Sheaf.injSeq F) B hB
  obtain ⟨e, he⟩ := σ.exists_isQuotient hB
  rw [gerbeClass_eq hB hW σ e he,
    gerbeClass_eq (hB.reindex τ V hV) hVW (σ.reindex τ V hV) _ (he.reindex τ V hV)]
  refine (TopCat.Sheaf.map_H'δ (TopCat.Sheaf.injSeq_shortExact F) (homOfLE h) 1 _).trans ?_
  exact congrArg (TopCat.Sheaf.H'δ (TopCat.Sheaf.injSeq_shortExact F) W' 1)
    (TopCat.Sheaf.map_cechOneToH' _ U hW τ hV hVW h e)

end CechBand

section Opens

/-- A smooth lift of an open subset of `X`, as an object of the local category. -/
abbrev openIndex {U : X.Opens} (A : SmoothLift (U.ι ≫ f) t) : LocalLiftIndex f t := ⟨U, A.1⟩

instance {U : X.Opens} (A : SmoothLift (U.ι ≫ f) t) : Smooth (openIndex A).2.f' := A.2

/-- The affine open subsets of `X` contained in `U`. -/
abbrev AffineIn (U : X.Opens) : Type u := {k : X.affineOpens // k.1 ≤ U}

lemma iSup_affineIn (U : X.Opens) : ⨆ k : AffineIn U, k.1.1 = U := by
  refine le_antisymm (iSup_le fun k ↦ k.2) fun x hx ↦ ?_
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVU⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open hx U.2
  exact Opens.mem_iSup.mpr ⟨⟨⟨V, hV⟩, hVU⟩, hxV⟩

/-- Isomorphisms between two smooth lifts of `U` over the affine open subsets of `U` (III.6.8). -/
noncomputable def openLocalIsos {U : X.Opens} (A B : SmoothLift (U.ι ≫ f) t) :
    CechBand.LocalIsos (localLiftBand hst f) (W := U) (s := openIndex A) (s' := openIndex B)
      (fun k : AffineIn U ↦ k.1.1) (fun k ↦ k.2) le_rfl le_rfl :=
  fun k ↦ (nonempty_hom_of_isAffineOpen hst (openIndex A) (openIndex B) k.2 k.2 k.1.2).some

/-- The difference of two smooth lifts of an open subset `U` of `X`, in `H¹(U, 𝒢)`. -/
noncomputable def openLiftDifference {U : X.Opens} (A B : SmoothLift (U.ι ≫ f) t) :
    (liftBandModule f t).toAbSheaf.H' 1 U :=
  CechBand.differenceClass (F := (liftBandModule f t).toAbSheaf) (openLocalIsos hst A B)
    (iSup_affineIn U)

/-- The difference can be computed with any cover and any isomorphisms over its members. -/
lemma differenceClass_eq_openLiftDifference {U : X.Opens} (A B : SmoothLift (U.ι ≫ f) t)
    {κ : Type w} {V : κ → X.Opens} {hV : ∀ k, V k ≤ U} (φ : CechBand.LocalIsos (localLiftBand hst f)
      (s := openIndex A) (s' := openIndex B) V hV le_rfl le_rfl) (hVU : ⨆ k, V k = U) :
    CechBand.differenceClass (F := (liftBandModule f t).toAbSheaf) φ hVU =
      openLiftDifference hst A B :=
  CechBand.differenceClass_eq φ _ hVU _

/-- The difference is additive. -/
lemma openLiftDifference_add {U : X.Opens} (A B C : SmoothLift (U.ι ≫ f) t) :
    openLiftDifference hst A B + openLiftDifference hst B C = openLiftDifference hst A C := by
  rw [← differenceClass_eq_openLiftDifference hst A C
    (CechBand.compIsos (openLocalIsos hst A B) (openLocalIsos hst B C)) (iSup_affineIn U)]
  exact (CechBand.differenceClass_comp _ _ _).symm

/-- The difference is zero if the lifts are isomorphic in the local category. -/
lemma openLiftDifference_eq_zero_of_hom {U : X.Opens} (A B : SmoothLift (U.ι ≫ f) t)
    (φ : (localLiftBand hst f).Hom (openIndex A) (openIndex B) U le_rfl le_rfl) :
    openLiftDifference hst A B = 0 := by
  let ψ : CechBand.LocalIsos (localLiftBand hst f) (W := U) (s := openIndex A) (s' := openIndex B)
      (fun _ : PUnit.{1} ↦ U) (fun _ ↦ le_rfl) le_rfl le_rfl := fun _ ↦ φ
  rw [← differenceClass_eq_openLiftDifference hst A B ψ iSup_const,
    CechBand.differenceClass_eq_zero_iff]
  exact ⟨ψ, fun _ _ _ _ _ ↦ rfl⟩

/-- An isomorphism of lifts of `U` is an isomorphism in the local category. -/
lemma nonempty_hom_of_iso {U : X.Opens} (A B : SmoothLift (U.ι ≫ f) t)
    (e : FlatDeformation.Iso A.1 B.1) :
    Nonempty ((localLiftBand hst f).Hom (openIndex A) (openIndex B) U le_rfl le_rfl) := by
  obtain ⟨φ, -⟩ := exists_iso_of_chart hst (fun j : LocalLiftIndex f t ↦ j.2) (a := openIndex A)
    (b := openIndex B) le_rfl e.e.hom (hc := e.comm_f')
    (by
      change A.1.i ≫ e.e.hom = X.homOfLE le_rfl ≫ B.1.i
      rw [Scheme.homOfLE_rfl, Category.id_comp, e.comm_i]) le_rfl
  exact ⟨φ⟩

/-- The difference is zero if and only if the lifts are isomorphic (over `S'`, with the identity on
`U`). -/
lemma openLiftDifference_eq_zero_iff {U : X.Opens} (A B : SmoothLift (U.ι ≫ f) t) :
    openLiftDifference hst A B = 0 ↔ Nonempty (FlatDeformation.Iso A.1 B.1) := by
  have hrefl (A : SmoothLift (U.ι ≫ f) t) : openLiftDifference hst A A = 0 :=
    add_eq_left.mp (openLiftDifference_add hst A A A)
  have key (A B : SmoothLift (U.ι ≫ f) t) (h : openLiftDifference hst A B = 0) :
      ∃ g : A.1.X' ⟶ B.1.X', g ≫ B.1.f' = A.1.f' ∧ A.1.i ≫ g = B.1.i := by
    obtain ⟨ψ, hψ⟩ := (CechBand.differenceClass_eq_zero_iff (F := (liftBandModule f t).toAbSheaf)
      (openLocalIsos hst A B) (iSup_affineIn U)).mp h
    obtain ⟨g, hg₁, hg₂⟩ := exists_hom_of_compatible hst (fun j : LocalLiftIndex f t ↦ j.2)
      (a := openIndex A) (b := openIndex B) le_rfl (V := fun k : AffineIn U ↦ k.1.1) (fun k ↦ k.2)
      (iSup_affineIn U).ge ψ fun k l W hk hl ↦ hψ k l hk hl
    refine ⟨g, hg₁, hg₂.trans ?_⟩
    rw [Scheme.homOfLE_rfl, Category.id_comp]
  refine ⟨fun h ↦ ?_, fun ⟨e⟩ ↦ ?_⟩
  · have h' : openLiftDifference hst B A = 0 := by
      rw [← hrefl A, ← openLiftDifference_add hst A B A, h, zero_add]
    obtain ⟨g, g₁, g₂⟩ := key A B h
    obtain ⟨k, k₁, k₂⟩ := key B A h'
    exact nonempty_iso_of_hom_of_hom hst g g₁ g₂ k k₁ k₂
  · obtain ⟨φ⟩ := nonempty_hom_of_iso hst A B e
    exact openLiftDifference_eq_zero_of_hom hst A B φ

/-- The restriction of a smooth lift of `U` to a smaller open subset. -/
noncomputable def restrictLift {U W : X.Opens} (h : W ≤ U) (A : SmoothLift (U.ι ≫ f) t) :
    SmoothLift (W.ι ≫ f) t :=
  ⟨(restrictTo hst (openIndex A) h).2, by
    change Smooth ((localOpen hst (fun j : LocalLiftIndex f t ↦ j.2) (i := openIndex A) h).ι ≫ A.1.f')
    have := A.2
    infer_instance⟩

/-- The restriction of a lift is isomorphic to the lift, over the smaller open subset. -/
lemma nonempty_restrictLift_hom {U W : X.Opens} (h : W ≤ U) (A : SmoothLift (U.ι ≫ f) t) :
    Nonempty ((localLiftBand hst f).Hom (openIndex (restrictLift hst h A)) (openIndex A) W
      le_rfl h) :=
  nonempty_restrictTo hst (openIndex A) h

/-- The inverse isomorphism. -/
lemma nonempty_hom_restrictLift {U W : X.Opens} (h : W ≤ U) (A : SmoothLift (U.ι ≫ f) t) :
    Nonempty ((localLiftBand hst f).Hom (openIndex A) (openIndex (restrictLift hst h A)) W
      h le_rfl) := by
  obtain ⟨φ⟩ := nonempty_restrictLift_hom hst h A
  exact ⟨isoSymm φ⟩

/-- The difference commutes with restriction. -/
lemma openLiftDifference_restrictLift {U W : X.Opens} (h : W ≤ U) (A B : SmoothLift (U.ι ≫ f) t) :
    openLiftDifference hst (restrictLift hst h A) (restrictLift hst h B) =
      ((liftBandModule f t).toAbSheaf.cohomologyPresheaf 1).map (homOfLE h).op
        (openLiftDifference hst A B) := by
  obtain ⟨ρ⟩ := nonempty_restrictLift_hom hst h A
  obtain ⟨ρ'⟩ := nonempty_hom_restrictLift hst h B
  let τ : AffineIn W → AffineIn U := fun k ↦ ⟨k.1, k.2.trans h⟩
  let φ : CechBand.LocalIsos (localLiftBand hst f) (W := W) (s := openIndex A) (s' := openIndex B)
      (fun k : AffineIn W ↦ k.1.1) (fun k ↦ k.2) h h := fun k ↦ openLocalIsos hst A B (τ k)
  rw [← differenceClass_eq_openLiftDifference hst (restrictLift hst h A) (restrictLift hst h B)
    (hV := fun k ↦ k.2) (fun k : AffineIn W ↦ (localLiftBand hst f).comp ((localLiftBand hst f).res k.2 ρ)
      ((localLiftBand hst f).comp (φ k) ((localLiftBand hst f).res k.2 ρ'))) (iSup_affineIn W)]
  rw [openLiftDifference, CechBand.differenceClass, CechBand.differenceClass]
  refine Eq.trans ?_ (TopCat.Sheaf.map_cechOneToH' (liftBandModule f t).toAbSheaf
    (fun k : AffineIn U ↦ k.1.1) (iSup_affineIn U) τ (V := fun k : AffineIn W ↦ k.1.1)
    (fun k ↦ le_rfl) (iSup_affineIn W) h _).symm
  refine congrArg _ (Subtype.ext ?_)
  refine (CechBand.differenceCochain_conj (B := localLiftBand hst f) φ ρ ρ').trans ?_
  funext x
  refine ((localLiftBand hst f).eq_diff ?_).symm
  rw [TopCat.Presheaf.coe_cechCocyclesRefine, TopCat.Presheaf.cechRefine_apply]
  have e := congrArg ((localLiftBand hst f).res (TopCat.Presheaf.cechOpen_le_cechOpen_comp τ
      (U := fun k : AffineIn U ↦ k.1.1) (V := fun k : AffineIn W ↦ k.1.1) (fun k ↦ le_rfl) x))
    ((localLiftBand hst f).act_diff
      ((localLiftBand hst f).res (TopCat.Presheaf.cechOpen_le (fun k : AffineIn U ↦ k.1.1) (τ ∘ x) 0)
        (openLocalIsos hst A B (τ (x 0))))
      ((localLiftBand hst f).res (TopCat.Presheaf.cechOpen_le (fun k : AffineIn U ↦ k.1.1) (τ ∘ x) 1)
        (openLocalIsos hst A B (τ (x 1)))))
  rw [(localLiftBand hst f).res_act, (localLiftBand hst f).res_res, (localLiftBand hst f).res_res] at e
  exact e

section Twist

variable {U : X.Opens} (A : SmoothLift (U.ι ≫ f) t) {κ : Type u} {V : κ → X.Opens} (hV : ∀ k, V k ≤ U)

/-- The restrictions of a lift of `U` to the members of a cover of `U`. -/
noncomputable abbrev pieceIndex (k : κ) : LocalLiftIndex f t := openIndex (restrictLift hst (hV k) A)

variable (θ : ∀ k, (localLiftBand hst f).Hom (pieceIndex hst A hV k) (openIndex A) (V k) le_rfl (hV k))
  (g : TopCat.Presheaf.CechCochain V (liftBandModule f t).toAbSheaf.obj 1)

/-- The transition isomorphisms `θ_a ≫ θ_b⁻¹`, corrected by a `1`-cochain `g`. -/
noncomputable def pieceTransitions : ((localLiftBand hst f).reindex (pieceIndex hst A hV) V
    fun _ ↦ le_rfl).Transitions := fun x ↦
  (localLiftBand hst f).act (g x) ((localLiftBand hst f).comp
    ((localLiftBand hst f).res (TopCat.Presheaf.cechOpen_le V x 0) (θ (x 0)))
    ((localLiftBand hst f).res (TopCat.Presheaf.cechOpen_le V x 1) (isoSymm (θ (x 1)))))

lemma tr_pieceTransitions (a b : κ) {W : X.Opens} (ha : W ≤ V a) (hb : W ≤ V b) :
    CechBand.tr (pieceTransitions hst A hV θ g) a b ha hb =
      (localLiftBand hst f).act (CechBand.gr g a b ha hb) ((localLiftBand hst f).comp
        ((localLiftBand hst f).res ha (θ a))
        ((localLiftBand hst f).res hb (isoSymm (θ b)))) := by
  refine ((localLiftBand hst f).res_act _ _ _).trans ?_
  refine congrArg _ (((localLiftBand hst f).res_comp _ _ _).trans ?_)
  exact congrArg₂ (localLiftBand hst f).comp ((localLiftBand hst f).res_res _ _ _)
    ((localLiftBand hst f).res_res _ _ _)

lemma cocycleCondition_pieceTransitions
    (hg : TopCat.Presheaf.cechD V (liftBandModule f t).toAbSheaf.obj 1 g = 0) :
    CechBand.CocycleCondition (pieceTransitions hst A hV θ g) := by
  intro a b c W ha hb hc
  have hgr : CechBand.gr g a b ha hb + CechBand.gr g b c hb hc = CechBand.gr g a c ha hc := by
    have e := CechBand.map_cechD_one g a b c ha hb hc
    rw [hg] at e
    have e' : CechBand.gr g b c hb hc - CechBand.gr g a c ha hc + CechBand.gr g a b ha hb = 0 :=
      e.symm.trans (map_zero _)
    rw [← sub_eq_zero, ← e']
    abel
  rw [tr_pieceTransitions, tr_pieceTransitions, tr_pieceTransitions]
  refine ((localLiftBand hst f).comp_act_act _ _ _ _).trans ?_
  rw [hgr]
  refine congrArg _ (((localLiftBand hst f).comp_assoc _ _ _).trans ?_)
  exact congrArg _ (res_isoSymm_comp hst hb (θ b) _)

/-- The lift twisted by a cocycle `g`, with isomorphisms over the members of the cover whose
difference is `-g`. -/
lemma exists_openTwist (hVU : ⨆ k, V k = U)
    (hg : TopCat.Presheaf.cechD V (liftBandModule f t).toAbSheaf.obj 1 g = 0) :
    ∃ (B : SmoothLift (U.ι ≫ f) t) (φ : CechBand.LocalIsos (localLiftBand hst f) (W := U)
      (s := openIndex A) (s' := openIndex B) V hV le_rfl le_rfl),
      CechBand.differenceCochain φ = -g := by
  let θ : ∀ k, (localLiftBand hst f).Hom (pieceIndex hst A hV k) (openIndex A) (V k) le_rfl (hV k) :=
    fun k ↦ (nonempty_restrictLift_hom hst (hV k) A).some
  obtain ⟨B, ψ, hB, hψ⟩ := exists_gluedLiftOn hst (pieceIndex hst A hV) hVU
    (cocycleCondition_pieceTransitions hst A hV θ g hg)
  refine ⟨⟨B, hB fun k ↦ inferInstance⟩,
    fun k ↦ (localLiftBand hst f).comp (isoSymm (θ k)) (ψ k), ?_⟩
  have hφ (a b : κ) {W : X.Opens} (ha : W ≤ V a) (hb : W ≤ V b) :
      (localLiftBand hst f).res ha ((localLiftBand hst f).comp (isoSymm (θ a)) (ψ a)) =
        (localLiftBand hst f).act (CechBand.gr g a b ha hb)
          ((localLiftBand hst f).res hb ((localLiftBand hst f).comp (isoSymm (θ b)) (ψ b))) := by
    have hψ' := hψ a b ha hb
    rw [tr_pieceTransitions] at hψ'
    refine ((localLiftBand hst f).res_comp _ _ _).trans ?_
    refine Eq.trans ?_ (congrArg ((localLiftBand hst f).act _) ((localLiftBand hst f).res_comp
      _ _ _).symm)
    rw [← hψ']
    refine (congrArg _ (((localLiftBand hst f).comp_act _ _ _).trans
      (congrArg _ ((localLiftBand hst f).comp_assoc _ _ _)))).trans ?_
    refine ((localLiftBand hst f).act_comp _ _ _).trans (congrArg _ ?_)
    exact res_isoSymm_comp hst ha (θ a) _
  funext x
  refine ((localLiftBand hst f).eq_diff ?_).symm
  have e := hφ (x 0) (x 1) (TopCat.Presheaf.cechOpen_le V x 0) (TopCat.Presheaf.cechOpen_le V x 1)
  have e' := e.trans (congrArg (fun z ↦ (localLiftBand hst f).act z
    ((localLiftBand hst f).res (TopCat.Presheaf.cechOpen_le V x 1)
      ((localLiftBand hst f).comp (isoSymm (θ (x 1))) (ψ (x 1))))) (gr_apply g x))
  exact (congrArg ((localLiftBand hst f).act (-g x)) e').trans
    ((localLiftBand hst f).act_neg_act _ _)

omit [IsClosedImmersion t] in
/-- Every class in `H¹(U, M)` of a quasi-coherent module is the class of a Čech cocycle for the cover
by all affine open subsets of `U`. -/
lemma exists_affineIn_cocycle (M : X.Modules) [M.IsQuasicoherent] (U : X.Opens)
    (c : M.toAbSheaf.H' 1 U) :
    ∃ (g : TopCat.Presheaf.CechCochain (fun k : AffineIn U ↦ k.1.1) M.toAbSheaf.obj 1)
      (hg : TopCat.Presheaf.cechD (fun k : AffineIn U ↦ k.1.1) M.toAbSheaf.obj 1 g = 0),
      TopCat.Sheaf.cechOneToH' M.toAbSheaf (fun k : AffineIn U ↦ k.1.1) (iSup_affineIn U)
        ⟨g, TopCat.Presheaf.mem_cechCocycles_iff.mpr hg⟩ = c := by
  obtain ⟨g, hg⟩ := TopCat.Sheaf.cechOneToH'_surjective M.toAbSheaf
    (fun k : AffineIn U ↦ k.1.1) (iSup_affineIn U)
    (fun k ↦ M.H'_subsingleton_of_isAffineOpen k.1.2 0) c
  exact ⟨g.1, TopCat.Presheaf.mem_cechCocycles_iff.mp g.2, hg⟩

/-- Every class in `H¹(U, 𝒢)` is the difference of `A` and another lift. -/
lemma exists_openLiftDifference_eq [Smooth f] (c : (liftBandModule f t).toAbSheaf.H' 1 U) :
    ∃ B : SmoothLift (U.ι ≫ f) t, openLiftDifference hst A B = c := by
  have hc (c' : (liftBandModule f t).toAbSheaf.H' 1 U) :
      ∃ B : SmoothLift (U.ι ≫ f) t, openLiftDifference hst A B = -c' := by
    have h₀ := exists_affineIn_cocycle (liftBandModule f t) U c'
    rcases h₀ with ⟨g, hg, hgc⟩
    rcases exists_openTwist hst A (V := fun k : AffineIn U ↦ k.1.1) (fun k ↦ k.2) g
      (iSup_affineIn U) hg with ⟨B, h⟩
    rcases h with ⟨φ, hφ⟩
    refine ⟨B, (differenceClass_eq_openLiftDifference hst A B φ (iSup_affineIn U)).symm.trans ?_⟩
    exact (CechBand.differenceClass_eq_neg (F := (liftBandModule f t).toAbSheaf) φ _ _ hφ).trans
      (congrArg Neg.neg hgc)
  rcases hc (-c) with ⟨B, hB⟩
  exact ⟨B, hB.trans (neg_neg c)⟩

end Twist

/-- The difference of two classes of lifts of `U`. -/
noncomputable def openClassDifference {U : X.Opens} (a b : SmoothLiftClasses (U.ι ≫ f) t) :
    (liftBandModule f t).toAbSheaf.H' 1 U :=
  Quotient.liftOn₂ a b (openLiftDifference hst) fun A B A' B' hA hB ↦ by
    have h₁ := (openLiftDifference_eq_zero_iff hst A A').mpr hA
    have h₂ := (openLiftDifference_eq_zero_iff hst B B').mpr hB
    rw [← openLiftDifference_add hst A A' B, h₁, zero_add, ← openLiftDifference_add hst A' B B', h₂,
      add_zero]

lemma openClassDifference_add {U : X.Opens} (a b c : SmoothLiftClasses (U.ι ≫ f) t) :
    openClassDifference hst a b + openClassDifference hst b c = openClassDifference hst a c :=
  Quotient.inductionOn₃ a b c (openLiftDifference_add hst)

lemma eq_of_openClassDifference {U : X.Opens} (a b : SmoothLiftClasses (U.ι ≫ f) t)
    (h : openClassDifference hst a b = 0) : a = b := by
  induction a, b using Quotient.inductionOn₂ with
  | h A B => exact Quotient.sound ((openLiftDifference_eq_zero_iff hst A B).mp h)

include hst in
/-- The set of classes of lifts of `U` is in the universe of the schemes. -/
lemma small_smoothLiftClasses (U : X.Opens) : Small.{u} (SmoothLiftClasses (U.ι ≫ f) t) := by
  rcases isEmpty_or_nonempty (SmoothLiftClasses (U.ι ≫ f) t) with h | ⟨⟨a⟩⟩
  · infer_instance
  · refine small_of_injective (f := fun b ↦ openClassDifference hst a b) fun b c h ↦ ?_
    refine eq_of_openClassDifference hst b c ?_
    have e := openClassDifference_add hst a b c
    rw [show openClassDifference hst a b = openClassDifference hst a c from h] at e
    exact add_eq_left.mp e

/-- Two lifts of `U` with an isomorphism in the local category have the same class. -/
lemma mk_eq_of_hom {U : X.Opens} (A B : SmoothLift (U.ι ≫ f) t)
    (φ : (localLiftBand hst f).Hom (openIndex A) (openIndex B) U le_rfl le_rfl) :
    (Quotient.mk _ A : SmoothLiftClasses (U.ι ≫ f) t) = Quotient.mk _ B :=
  Quotient.sound ((openLiftDifference_eq_zero_iff hst A B).mp
    (openLiftDifference_eq_zero_of_hom hst A B φ))

/-- The restriction of a class of lifts of `U` to a smaller open subset. -/
noncomputable def restrictClass {U W : X.Opens} (h : W ≤ U) (a : SmoothLiftClasses (U.ι ≫ f) t) :
    SmoothLiftClasses (W.ι ≫ f) t :=
  Quotient.map (restrictLift hst h) (fun A B hAB ↦ by
    refine (openLiftDifference_eq_zero_iff hst _ _).mp ?_
    rw [openLiftDifference_restrictLift, (openLiftDifference_eq_zero_iff hst A B).mpr hAB]
    exact map_zero _) a

lemma restrictClass_self {U : X.Opens} (a : SmoothLiftClasses (U.ι ≫ f) t) :
    restrictClass hst le_rfl a = a := by
  induction a using Quotient.inductionOn with
  | h A =>
    obtain ⟨φ⟩ := nonempty_restrictLift_hom hst le_rfl A
    exact mk_eq_of_hom hst _ _ φ

lemma restrictClass_restrictClass {U W W' : X.Opens} (h : W ≤ U) (h' : W' ≤ W)
    (a : SmoothLiftClasses (U.ι ≫ f) t) :
    restrictClass hst h' (restrictClass hst h a) = restrictClass hst (h'.trans h) a := by
  induction a using Quotient.inductionOn with
  | h A =>
    obtain ⟨φ₁⟩ := nonempty_restrictLift_hom hst h' (restrictLift hst h A)
    obtain ⟨φ₂⟩ := nonempty_restrictLift_hom hst h A
    obtain ⟨φ₃⟩ := nonempty_hom_restrictLift hst (h'.trans h) A
    exact mk_eq_of_hom hst _ _ ((localLiftBand hst f).comp φ₁
      ((localLiftBand hst f).comp ((localLiftBand hst f).res h' φ₂) φ₃))

lemma openClassDifference_restrictClass {U W : X.Opens} (h : W ≤ U)
    (a b : SmoothLiftClasses (U.ι ≫ f) t) :
    openClassDifference hst (restrictClass hst h a) (restrictClass hst h b) =
      ((liftBandModule f t).toAbSheaf.cohomologyPresheaf 1).map (homOfLE h).op
        (openClassDifference hst a b) := by
  induction a, b using Quotient.inductionOn₂ with
  | h A B => exact openLiftDifference_restrictLift hst h A B

end Opens

section DirectImage

variable (t) in
/-- The presheaf `V ↦ Hᵖ(f⁻¹(V), 𝒢)` on `S`, for `𝒢 = ℋom(Ω_{X/S}, f^*𝒞_{S/S'})`. -/
noncomputable abbrev liftDirectImagePresheaf (f : X ⟶ S) (p : ℕ) :
    TopCat.Presheaf AddCommGrpCat.{u} S :=
  (Opens.map f.base).op ⋙ (liftBandModule f t).toAbSheaf.cohomologyPresheaf p

variable (t) in
/-- The sheaf associated with `V ↦ Hᵖ(f⁻¹(V), 𝒢)`. It is `Rᵖf_* 𝒢` (`liftDirectImageIso`). -/
noncomputable def liftDirectImage (f : X ⟶ S) (p : ℕ) : TopCat.Sheaf AddCommGrpCat.{u} S :=
  (presheafToSheaf (Opens.grothendieckTopology S) AddCommGrpCat.{u}).obj (liftDirectImagePresheaf t f p)

variable (t) in
/-- The map from `V ↦ Hᵖ(f⁻¹(V), 𝒢)` to the associated sheaf. -/
noncomputable def toLiftDirectImage (f : X ⟶ S) (p : ℕ) :
    liftDirectImagePresheaf t f p ⟶ (liftDirectImage t f p).obj :=
  toSheafify (Opens.grothendieckTopology S) (liftDirectImagePresheaf t f p)

/-- The presheaf `V ↦ Hᵖ(f⁻¹(V), F)` is a right derived functor of `F ↦ (V ↦ F(f⁻¹(V)))`. -/
noncomputable def cohomologyPresheafDirectImageIso {X Y : TopCat.{u}} (g : X ⟶ Y)
    (F : CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) (p : ℕ) :
    ((Stacks.Cohomology.SheafifiedHigherDirectImage.pushforwardCohomologyPresheaf
      (K := Opens.grothendieckTopology X) AddCommGrpCat.{u} (Opens.map g)).rightDerived p).obj F ≅
      (Opens.map g).op ⋙ F.cohomologyPresheaf p := by
  let E := (Functor.whiskeringLeft _ _ AddCommGrpCat.{u}).obj (Opens.map g).op
  haveI : E.PreservesHomology := Functor.preservesHomologyOfExact _
  exact (Functor.rightDerivedCompIso
    (sheafToPresheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) E p).app F ≪≫
    E.mapIso ((Stacks.Cohomology.rightDerivedSheafToPresheafIso
      (Opens.grothendieckTopology X) p).app F)

variable (t) in
/-- The sheaf associated with `V ↦ Hᵖ(f⁻¹(V), 𝒢)` is the right derived functor `Rᵖf_*` of the direct
image, applied to `𝒢`. -/
noncomputable def liftDirectImageIso (f : X ⟶ S) (p : ℕ) :
    ((TopCat.Sheaf.pushforward AddCommGrpCat.{u} f.base).rightDerived p).obj
      (liftBandModule f t).toAbSheaf ≅ liftDirectImage t f p :=
  (Stacks.Cohomology.SheafifiedHigherDirectImage.rightDerivedPushforwardIso
    (J := Opens.grothendieckTopology S) (K := Opens.grothendieckTopology X) AddCommGrpCat.{u}
    (Opens.map f.base) p).app (liftBandModule f t).toAbSheaf ≪≫
  (presheafToSheaf (Opens.grothendieckTopology S) AddCommGrpCat.{u}).mapIso
    (cohomologyPresheafDirectImageIso f.base (liftBandModule f t).toAbSheaf p)

variable (f) in
/-- III.6.5: the presheaf `V ↦ {classes of smooth lifts of f⁻¹(V) to S'}` on `S`, with differences in
`V ↦ H¹(f⁻¹(V), 𝒢)`. -/
noncomputable def liftClassPresheaf [Smooth f] : DifferencePresheaf (liftDirectImagePresheaf t f 1) :=
  haveI := small_smoothLiftClasses (f := f) hst
  { obj := fun V ↦ Shrink.{u} (SmoothLiftClasses ((f ⁻¹ᵁ V).ι ≫ f) t)
    res := fun h p ↦ equivShrink _ (restrictClass hst (f.preimage_mono h) ((equivShrink _).symm p))
    res_self := fun p ↦ by rw [restrictClass_self, Equiv.apply_symm_apply]
    res_res := fun h h' p ↦ by
      rw [Equiv.symm_apply_apply, restrictClass_restrictClass]
    diff := fun a b ↦ openClassDifference hst ((equivShrink _).symm a) ((equivShrink _).symm b)
    diff_add := fun a b c ↦ openClassDifference_add hst _ _ _
    eq_of_diff := fun a b h ↦ (equivShrink _).symm.injective (eq_of_openClassDifference hst _ _ h)
    exists_diff := fun {V} a g ↦ by
      obtain ⟨A, hA⟩ := Quotient.exists_rep ((equivShrink _).symm a)
      have h := exists_openLiftDifference_eq hst A g
      rcases h with ⟨B, hB⟩
      refine ⟨equivShrink _ (Quotient.mk _ B), ?_⟩
      rw [Equiv.symm_apply_apply, ← hA]
      exact hB
    diff_res := fun h a b ↦ by
      rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, openClassDifference_restrictClass]
      rfl }

lemma toLiftDirectImage_locally_injective (p : ℕ) (V : S.Opens)
    (g : (liftDirectImagePresheaf t f p).obj (op V)) (h : (toLiftDirectImage t f p).app (op V) g = 0)
    (x : S) (hx : x ∈ V) : ∃ (W : S.Opens) (h : W ≤ V), x ∈ W ∧
      (liftDirectImagePresheaf t f p).map (homOfLE h).op g = 0 := by
  have hinj : Presheaf.IsLocallyInjective (Opens.grothendieckTopology S) (toLiftDirectImage t f p) := by
    exact ((Opens.grothendieckTopology S).W_toSheafify _).isLocallyInjective
  obtain ⟨W, i, hi, hxW⟩ := hinj.equalizerSieve_mem g 0 (by rw [h, map_zero]) x hx
  refine ⟨W, i.le, hxW, ?_⟩
  have e : (liftDirectImagePresheaf t f p).map i.op g = (liftDirectImagePresheaf t f p).map i.op 0 := hi
  rw [map_zero] at e
  exact e

lemma toLiftDirectImage_locally_surjective (p : ℕ) (V : S.Opens)
    (r : (liftDirectImage t f p).obj.obj (op V)) (x : S) (hx : x ∈ V) :
    ∃ (W : S.Opens) (h : W ≤ V) (g : (liftDirectImagePresheaf t f p).obj (op W)), x ∈ W ∧
      (toLiftDirectImage t f p).app (op W) g = (liftDirectImage t f p).obj.map (homOfLE h).op r := by
  have hsurj : Presheaf.IsLocallySurjective (Opens.grothendieckTopology S)
      (toLiftDirectImage t f p) := by
    exact ((Opens.grothendieckTopology S).W_toSheafify _).isLocallySurjective
  obtain ⟨W, i, ⟨g, hg⟩, hxW⟩ := hsurj.imageSieve_mem r x hx
  exact ⟨W, i.le, g, hxW, hg⟩

variable [Smooth f]

lemma nonempty_liftClassPresheaf_iff (V : S.Opens) :
    Nonempty ((liftClassPresheaf hst f).obj V) ↔ Nonempty (SmoothLift ((f ⁻¹ᵁ V).ι ≫ f) t) := by
  have := small_smoothLiftClasses (f := f) hst
  refine ⟨fun ⟨p⟩ ↦ ?_, fun ⟨A⟩ ↦ ⟨equivShrink _ (Quotient.mk _ A)⟩⟩
  obtain ⟨A, -⟩ := Quotient.exists_rep ((equivShrink _).symm p)
  exact ⟨A⟩

/-- Lifts exist locally on `S`: every point of `S` has an open neighbourhood `V` such that `f⁻¹(V)`
has a smooth lift. -/
def HasLocalLifts (f : X ⟶ S) (t : S ⟶ S') : Prop :=
  ∀ s : S, ∃ V : S.Opens, s ∈ V ∧ Nonempty (SmoothLift ((f ⁻¹ᵁ V).ι ≫ f) t)

/-- III.6.5: if lifts exist locally on `S`, the sheaf associated with
`V ↦ {classes of smooth lifts of f⁻¹(V)}` is a principal homogeneous sheaf under `R¹f_* 𝒢`,
`𝒢 = ℋom(Ω_{X/S}, f^*𝒞_{S/S'})`.

Differences from SGA: `S ⟶ S'` is any first order thickening, and everything is written on `S = Sₙ`
and `X = Xₙ`, which have the same open sets as SGA's `S₀` and `X₀`. -/
noncomputable def liftTorsor (h : HasLocalLifts f t) : Torsor S.toTopCat (liftDirectImage t f 1) :=
  (liftClassPresheaf hst f).torsor (liftDirectImage t f 1) (toLiftDirectImage t f 1) fun s ↦
    let ⟨V, hs, hV⟩ := h s
    ⟨V, hs, (nonempty_liftClassPresheaf_iff hst V).mpr hV⟩

/-- The section of the torsor given by a lift of `f⁻¹(V)`. -/
noncomputable def liftTorsorSection (h : HasLocalLifts f t) (V : S.Opens)
    (A : SmoothLift ((f ⁻¹ᵁ V).ι ≫ f) t) : (liftTorsor hst h).F.obj V :=
  haveI := small_smoothLiftClasses (f := f) hst
  (liftClassPresheaf hst f).toSheaf _ _ V (equivShrink _ (Quotient.mk _ A))

/-- III.6.5: two lifts of `f⁻¹(V)` that define the same section of the torsor are isomorphic locally
on `V`. -/
theorem exists_iso_of_liftTorsorSection_eq (h : HasLocalLifts f t) (V : S.Opens)
    (A B : SmoothLift ((f ⁻¹ᵁ V).ι ≫ f) t)
    (hAB : liftTorsorSection hst h V A = liftTorsorSection hst h V B) (s : S) (hs : s ∈ V) :
    ∃ (W : S.Opens) (hW : W ≤ V), s ∈ W ∧ Nonempty (FlatDeformation.Iso
      (restrictLift hst (f.preimage_mono hW) A).1 (restrictLift hst (f.preimage_mono hW) B).1) := by
  have := small_smoothLiftClasses (f := f) hst
  obtain ⟨W, hW, hsW, e⟩ := (liftClassPresheaf hst f).toSheaf_locally_injective _ _
    (toLiftDirectImage_locally_injective 1) _ _ hAB s hs
  refine ⟨W, hW, hsW, ?_⟩
  have e' := (equivShrink _).injective e
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at e'
  exact Quotient.exact e'

/-- III.6.5: every section of the torsor is given by lifts, locally on `S`. -/
theorem exists_liftTorsorSection_eq (h : HasLocalLifts f t) (V : S.Opens)
    (τ : (liftTorsor hst h).F.obj V) (s : S) (hs : s ∈ V) :
    ∃ (W : S.Opens) (hW : W ≤ V) (A : SmoothLift ((f ⁻¹ᵁ W).ι ≫ f) t), s ∈ W ∧
      liftTorsorSection hst h W A = (liftTorsor hst h).F.res hW τ := by
  have := small_smoothLiftClasses (f := f) hst
  obtain ⟨W, hW, p, hsW, e⟩ := (liftClassPresheaf hst f).toSheaf_locally_surjective _ _
    (toLiftDirectImage_locally_surjective 1) (fun s ↦
      let ⟨V, hs, hV⟩ := h s
      ⟨V, hs, (nonempty_liftClassPresheaf_iff hst V).mpr hV⟩) τ s hs
  obtain ⟨A, hA⟩ := Quotient.exists_rep ((equivShrink _).symm p)
  refine ⟨W, hW, A, hsW, ?_⟩
  have hp : equivShrink _ (Quotient.mk _ A : SmoothLiftClasses ((f ⁻¹ᵁ W).ι ≫ f) t) = p :=
    (congrArg (equivShrink _) hA).trans ((equivShrink _).apply_symm_apply p)
  exact (congrArg (fun q ↦ (liftClassPresheaf hst f).toSheaf _ _ W q) hp).trans e

/-- III.6.5: the group acts through the differences of lifts: the class of `B - A` in
`H¹(f⁻¹(V), 𝒢)` carries the section of `A` to the section of `B`. -/
theorem smul_liftTorsorSection (h : HasLocalLifts f t) (V : S.Opens)
    (A B : SmoothLift ((f ⁻¹ᵁ V).ι ≫ f) t) :
    (liftTorsor hst h).action.act (Multiplicative.ofAdd
      ((toLiftDirectImage t f 1).app (op V) (openLiftDifference hst A B)))
      (liftTorsorSection hst h V A) = liftTorsorSection hst h V B := by
  have := small_smoothLiftClasses (f := f) hst
  have e := (liftClassPresheaf hst f).toSheaf_vadd (liftDirectImage t f 1) (toLiftDirectImage t f 1)
    (V := V) (equivShrink _ (Quotient.mk _ A)) (equivShrink _ (Quotient.mk _ B))
  have e' : (liftClassPresheaf hst f).diff (V := V) (equivShrink _ (Quotient.mk _ A))
      (equivShrink _ (Quotient.mk _ B)) = openLiftDifference hst A B := by
    change openClassDifference hst ((equivShrink _).symm _) ((equivShrink _).symm _) = _
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    rfl
  rw [e'] at e
  exact e

/-- III.6.5: the class in `H¹(S, R¹f_* 𝒢)` of the torsor of the lifts. -/
noncomputable def liftTorsorClass (h : HasLocalLifts f t) :
    sheafCohomologyOne.{u, u} S.toTopCat (liftDirectImage t f 1) :=
  torsorClassEquivSheafCohomologyOne.{u, u} S.toTopCat (liftDirectImage t f 1)
    (Quotient.mk _ (liftTorsor hst h))

/-- III.6.5: the class is zero if and only if the torsor has a global section. -/
theorem liftTorsorClass_eq_zero_iff (h : HasLocalLifts f t) :
    liftTorsorClass hst h = 0 ↔ Nonempty ((liftTorsor hst h).F.obj ⊤) :=
  torsorClass_eq_zero_iff.{u} (liftTorsor hst h)

/-- III.6.5: the class is zero if `X` has a smooth lift. -/
theorem liftTorsorClass_eq_zero (h : HasLocalLifts f t) (A : SmoothLift f t) :
    liftTorsorClass hst h = 0 :=
  (liftTorsorClass_eq_zero_iff hst h).mpr ⟨liftTorsorSection hst h ⊤ ⟨atTop A.1, A.2⟩⟩

section Obstruction

variable (f) in
/-- The obstruction class, restricted to an open subset `U` of `X`, is zero if and only if `U` has a
smooth lift. -/
theorem map_smoothLiftObstruction_eq_zero_iff (U : X.Opens) :
    ((liftBandModule f t).toAbSheaf.cohomologyPresheaf 2).map (homOfLE (le_top : U ≤ ⊤)).op
      (smoothLiftObstruction hst f) = 0 ↔ Nonempty (SmoothLift (U.ι ≫ f) t) := by
  obtain ⟨κ₀, ⟨D⟩⟩ := exists_affineLiftFamily hst f
  let κ : Type u := {k : AffineIn U // ∃ l, k.1.1 ≤ (D.lift l).1}
  let V : κ → X.Opens := fun k ↦ k.1.1.1
  have hVU : ⨆ k, V k = U := by
    refine le_antisymm (iSup_le fun k ↦ k.1.2) fun x hx ↦ ?_
    obtain ⟨l, hl⟩ := Opens.mem_iSup.mp (D.iSup_eq.ge (Set.mem_univ x))
    obtain ⟨_, ⟨W, hW, rfl⟩, hxW, hWU⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
      (show x ∈ ((U ⊓ (D.lift l).1 : X.Opens) : Set X) from ⟨hx, hl⟩) (U ⊓ (D.lift l).1).2
    have hWU' : W ≤ U ⊓ (D.lift l).1 := hWU
    exact Opens.mem_iSup.mpr ⟨⟨⟨⟨W, hW⟩, hWU'.trans inf_le_left⟩, l, hWU'.trans inf_le_right⟩, hxW⟩
  let τ : κ → κ₀ := fun k ↦ k.2.choose
  have hτ (k : κ) : V k ≤ (D.lift (τ k)).1 := k.2.choose_spec
  let D' : κ → LocalLiftIndex f t := fun k ↦ restrictTo hst (D.lift (τ k)) (hτ k)
  have hD' (k : κ) : Smooth (D' k).2.f' := by
    change Smooth ((localOpen hst (fun j : LocalLiftIndex f t ↦ j.2) (hτ k)).ι ≫ (D.lift (τ k)).2.f')
    infer_instance
  have hB := isLocallyIso_of_smooth hst D.lift (fun k ↦ (D.lift k).1) fun _ ↦ le_rfl
  have hB' := isLocallyIso_of_smooth hst D' V fun _ ↦ le_rfl
  have hclass : ((liftBandModule f t).toAbSheaf.cohomologyPresheaf 2).map
      (homOfLE (le_top : U ≤ ⊤)).op (smoothLiftObstruction hst f) =
      CechBand.gerbeClass (F := (liftBandModule f t).toAbSheaf) hB' hVU := by
    rw [← gerbeClass_eq_smoothLiftObstruction hst D]
    refine (CechBand.map_gerbeClass hB D.iSup_eq τ V hτ hVU le_top).trans ?_
    exact CechBand.gerbeClass_reindex_eq (F := (liftBandModule f t).toAbSheaf) (localLiftBand hst f)
      (h₁ := hτ) (hB.reindex τ V hτ) hB' hVU hVU
      (fun k l x hxk hxl ↦ by
        obtain ⟨O, ha, hb, hxO, hO⟩ := exists_hom_localLiftBand hst (D.lift (τ k)) (D' l) x
          (hτ k hxk) hxl
        exact ⟨O, ha, hb, hxO, hO⟩)
      fun k l x hxk hxl ↦ by
        obtain ⟨O, ha, hb, hxO, hO⟩ := exists_hom_localLiftBand hst (D' l) (D.lift (τ k)) x hxl
          (hτ k hxk)
        exact ⟨O, hb, ha, hxO, hO⟩
  rw [hclass]
  constructor
  · intro h
    obtain ⟨β, hβ⟩ := (CechBand.gerbeClass_eq_zero_iff
      (F := (liftBandModule f t).toAbSheaf) hB' hVU
      (fun k ↦ (liftBandModule f t).H'_subsingleton_of_isAffineOpen k.1.1.2 0)
      fun a b O ha hb {κ} V hV hcov φ hφ ↦
        nonempty_hom_of_compatible hst (D' a) (D' b) O ha hb V hV hcov φ hφ).mp h
    obtain ⟨B, -, hB, -⟩ := exists_gluedLiftOn hst D' hVU hβ
    exact ⟨⟨B, hB hD'⟩⟩
  · rintro ⟨A⟩
    refine CechBand.gerbeClass_eq_zero (F := (liftBandModule f t).toAbSheaf) (localLiftBand hst f)
      (τ := D') hB' hVU (openIndex A) le_rfl
      (isLocallyIso_of_smooth hst (fun _ : PUnit.{1} ↦ openIndex A) (fun _ ↦ U) fun _ ↦ le_rfl)
      (fun k x hx ↦ exists_hom_localLiftBand hst (D' k) (openIndex A) x hx (k.1.2 hx))
      fun k x hx ↦ ?_
    obtain ⟨O, h₁, h₂, hxO, h⟩ := exists_hom_localLiftBand hst (openIndex A) (D' k) x (k.1.2 hx) hx
    exact ⟨O, h₂, h₁, hxO, h⟩

/-- III.6.5: lifts exist locally on `S` if and only if the obstruction class `d ∈ H²(X, 𝒢)` defines the
zero section of `R²f_* 𝒢`, that is, the zero element of `H⁰(S, R²f_* 𝒢)`. -/
theorem hasLocalLifts_iff : HasLocalLifts f t ↔
    (toLiftDirectImage t f 2).app (op ⊤) (smoothLiftObstruction hst f) = 0 := by
  have hmap (V : S.Opens) :
      (toLiftDirectImage t f 2).app (op V) (((liftBandModule f t).toAbSheaf.cohomologyPresheaf 2).map
        (homOfLE (le_top : f ⁻¹ᵁ V ≤ ⊤)).op (smoothLiftObstruction hst f)) =
      (liftDirectImage t f 2).obj.map (homOfLE (le_top : V ≤ ⊤)).op
        ((toLiftDirectImage t f 2).app (op ⊤) (smoothLiftObstruction hst f)) :=
    ConcreteCategory.congr_hom ((toLiftDirectImage t f 2).naturality (homOfLE (le_top : V ≤ ⊤)).op)
      (smoothLiftObstruction hst f)
  constructor
  · intro h
    refine CechBand.section_ext (liftDirectImage t f 2) (W := ⊤) fun s _ ↦ ?_
    obtain ⟨V, hs, hV⟩ := h s
    refine ⟨V, le_top, hs, (hmap V).symm.trans ?_⟩
    rw [(map_smoothLiftObstruction_eq_zero_iff hst f _).mpr hV, map_zero]
    exact (map_zero _).symm
  · intro h s
    obtain ⟨V, hV, hs, e⟩ := toLiftDirectImage_locally_injective 2 ⊤ _ h s trivial
    exact ⟨V, hs, (map_smoothLiftObstruction_eq_zero_iff hst f _).mp e⟩

end Obstruction

end DirectImage

end SGA.SGA1.ExposeIII
