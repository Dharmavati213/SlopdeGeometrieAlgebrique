/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Cohomology.DescentComplex
import StacksFrontier.Algebra.Homology.Resolution.InjectiveResolution
import StacksFrontier.CategoryTheory.Sites.Hypercovering.AugmentedAcyclicity
import Mathlib.Algebra.Homology.Functor
import Mathlib.CategoryTheory.Sites.LeftExact
import Mathlib.CategoryTheory.Sites.Abelian
import Mathlib.Algebra.Category.Grp.FilteredColimits
import Mathlib.Algebra.Category.Grp.Colimits
import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.CategoryTheory.Sites.LocallyInjective
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.FunctorCategory
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
import StacksFrontier.Algebra.Homology.DerivedCategory.RightDerivedFunctorInjective.AcyclicResolutions
import Mathlib.Algebra.Homology.Embedding.CochainComplex

/-!
# Presheaves of complexes with descent are derived global sections

Let `J` be a topology on a small category `D` and `K` a bounded below complex of presheaves of
abelian groups. An augmented simplicial object `X_• → S` is acyclic (`IsAcyclicAug`) if
`0 → F(S) → F(X_0) → F(X_1) → ⋯` is exact for each injective abelian sheaf `F`; hypercoverings are
acyclic (`isAcyclicAug_of_sheafHomology`).

* `exists_quasiIso_injective`: assume that each covering sieve contains the first step of an acyclic
  augmented simplicial object for which `K` satisfies descent. Then `K(X)` computes the derived
  sections over `X` of the complex of sheaves associated with `K`.
* `hasDescent_of_isAcyclicAug`: so `K` satisfies descent for every acyclic augmented simplicial
  object, in particular for every hypercovering.

The proof looks at the lowest degree in which something could go wrong
(`acyclic_of_hasCoveringDescent`).
-/

universe u

open CategoryTheory Limits Opposite HomologicalComplex₂ HomologicalComplex₂.ProductTotal

namespace CategoryTheory.CohomologicalDescent

variable {D : Type u} [Category.{u} D]

/-- Presheaves of abelian groups. -/
abbrev AbPresheaf (D : Type u) [Category.{u} D] := Dᵒᵖ ⥤ AddCommGrpCat.{u}

/-- A map of complexes of presheaves that is a quasi-isomorphism is one on each object. -/
theorem quasiIso_asFunctor_app {K L : CochainComplex (AbPresheaf D) ℤ} (φ : K ⟶ L) [QuasiIso φ]
    (X : Dᵒᵖ) :
    QuasiIso ((HomologicalComplex.complexOfFunctorsToFunctorToComplex.map φ).app X) :=
  inferInstanceAs (QuasiIso ((((evaluation Dᵒᵖ AddCommGrpCat.{u}).obj X).mapHomologicalComplex
    (ComplexShape.up ℤ)).map φ))

theorem acyclic_asFunctor_obj {K : CochainComplex (AbPresheaf D) ℤ} (h : K.Acyclic) (X : Dᵒᵖ) :
    (K.asFunctor.obj X).Acyclic := fun i =>
  (h i).map ((evaluation Dᵒᵖ AddCommGrpCat.{u}).obj X)

variable (J : GrothendieckTopology D)

/-- Every covering sieve contains a map `f` which is the first step of an augmented simplicial
object for which `L` satisfies descent. -/
def HasCoveringDescent (L : Dᵒᵖ ⥤ CochainComplex AddCommGrpCat.{u} ℤ) : Prop :=
  ∀ ⦃X : D⦄ (R : Sieve X), R ∈ J X → ∃ (A : SimplicialObject.Augmented D) (e : A.right ≅ X),
    R (A.hom.app (op (SimplexCategory.mk 0)) ≫ e.hom) ∧ HasDescent L A

variable {J}

theorem HasCoveringDescent.of_quasiIso {L L' : Dᵒᵖ ⥤ CochainComplex AddCommGrpCat.{u} ℤ}
    (h : HasCoveringDescent J L) (φ : L ⟶ L') (hφ : ∀ X, QuasiIso (φ.app X)) :
    HasCoveringDescent J L' := by
  intro X R hR
  obtain ⟨A, e, hA, hL⟩ := h R hR
  exact ⟨A, e, hA, (hasDescent_iff_of_quasiIso φ hφ).1 hL⟩

/-- The key step: a complex of presheaves in degrees `≥ n` with descent has no cocycle of degree `n`
that is locally zero. -/
theorem eq_zero_of_locally_zero {T : CochainComplex (AbPresheaf D) ℤ} {n : ℤ}
    (hT : ∀ m < n, IsZero (T.X m)) (hd : HasCoveringDescent J T.asFunctor) {X : D}
    (z : (T.X n).obj (op X)) (hz : (T.d n (n + 1)).app (op X) z = 0) {R : Sieve X} (hR : R ∈ J X)
    (hz' : ∀ ⦃Y : D⦄ (f : Y ⟶ X), R f → (T.X n).map f.op z = 0) : z = 0 := by
  obtain ⟨A, e, hA, hL⟩ := hd R hR
  let E := augCochains T.asFunctor A
  obtain ⟨m, rfl⟩ : ∃ m : ℤ, m + 1 = n := ⟨n - 1, by omega⟩
  have hsub (X : Dᵒᵖ) (y : (T.X m).obj X) : y = 0 := by
    have h0 : IsZero ((T.X m).obj X) :=
      ((evaluation Dᵒᵖ AddCommGrpCat.{u}).obj X).map_isZero (hT m (by omega))
    exact ConcreteCategory.congr_hom (h0.eq_of_src (𝟙 _) 0) y
  -- the cocycle `(z, 0, 0, …)` of the augmented total complex
  let z₀ : (E.X 0).X (m + 1) := (T.X (m + 1)).map e.hom.op z
  have hz₀ : (E.X 0).d (m + 1) (m + 1 + 1) z₀ = 0 := by
    change (T.d (m + 1) (m + 1 + 1)).app _ ((T.X (m + 1)).map e.hom.op z) = 0
    rw [← ConcreteCategory.comp_apply, (T.d (m + 1) (m + 1 + 1)).naturality,
      ConcreteCategory.comp_apply, hz, map_zero]
  obtain ⟨y, hy⟩ := acyclic_iff.1 hL m (mk E m z₀ 0) (by
    refine (d_mk (K := E) m z₀ 0).trans (Eq.trans ?_ (mk_zero_zero (K := E) (m + 1)))
    refine congrArg₂ (mk E (m + 1)) hz₀ ?_
    rw [map_zero, sub_zero]
    funext ⟨⟨p, q⟩, h⟩
    rcases p with _ | p
    · obtain rfl : m + 1 = q := by push_cast at h; omega
      refine (toProductTotal_first_zero (K := E) (m + 1) z₀ h).trans ?_
      rw [show E.d 0 1 = augD T.asFunctor A 0 from augCochains_d _ _ 0]
      refine Eq.trans ?_ (hz' _ hA)
      rw [op_comp, (T.X (m + 1)).map_comp, ConcreteCategory.comp_apply]
      rfl
    · rfl)
  have h0 : _ = z₀ := (congrFun hy ⟨(0, m + 1), by simp⟩).trans (mk_zero (K := E) m z₀ 0 _)
  have hz0 : z₀ = 0 := by
    refine h0.symm.trans ?_
    refine (total_d_zero E m y (m + 1) m rfl _ (by simp)).trans ?_
    have : y ⟨(0, m), by simp⟩ = 0 := hsub (op A.right) _
    exact (congrArg _ this).trans (map_zero ((E.X 0).d m (m + 1)).hom)
  have he : (T.X (m + 1)).map e.inv.op ((T.X (m + 1)).map e.hom.op z) = z := by
    rw [← ConcreteCategory.comp_apply, ← (T.X (m + 1)).map_comp, ← op_comp, e.inv_hom_id]
    exact ConcreteCategory.congr_hom ((T.X (m + 1)).map_id _) z
  exact he.symm.trans ((congrArg ((T.X (m + 1)).map e.inv.op) hz0).trans
    (map_zero ((T.X (m + 1)).map e.inv.op).hom))

/-- **Lowest degree argument.** A bounded below complex of presheaves with descent whose complex of
associated sheaves is acyclic is acyclic. -/
theorem acyclic_of_hasCoveringDescent {M : CochainComplex (AbPresheaf D) ℤ} (N : ℤ)
    (hN : M.IsGE N) (hd : HasCoveringDescent J M.asFunctor)
    (hM : (((presheafToSheaf J AddCommGrpCat.{u}).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj M).Acyclic) : M.Acyclic := by
  -- it is enough to go up by one degree
  have step (n : ℤ) (hn : M.IsGE n) : M.ExactAt n := by
    let T := M.truncGE n
    have hT : ∀ m < n, IsZero (T.X m) := fun m hm => T.isZero_of_isStrictlyGE n m hm
    have hTd : HasCoveringDescent J T.asFunctor := hd.of_quasiIso
      (HomologicalComplex.complexOfFunctorsToFunctorToComplex.map (M.πTruncGE n))
      (fun X => quasiIso_asFunctor_app _ X)
    let F := presheafToSheaf J AddCommGrpCat.{u}
    have hTa : ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj T).Acyclic := by
      intro i
      have : QuasiIso ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map (M.πTruncGE n)) :=
        inferInstance
      exact (quasiIsoAt_iff_exactAt ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map
        (M.πTruncGE n)) i (hM i)).1 inferInstance
    have hmono : Mono (F.map (T.d n (n + 1))) := by
      have he := (HomologicalComplex.exactAt_iff' _ (n - 1) n (n + 1) (by simp) (by simp)).1 (hTa n)
      refine he.mono_g ?_
      exact (F.map_isZero (hT (n - 1) (by omega))).eq_of_src _ _
    have hinj (X : D) (z : (T.X n).obj (op X)) (hz : (T.d n (n + 1)).app (op X) z = 0) :
        z = 0 := by
      have hm : Mono (sheafifyMap J (T.d n (n + 1))) :=
        inferInstanceAs (Mono ((sheafToPresheaf J AddCommGrpCat.{u}).map (F.map (T.d n (n + 1)))))
      have hm' : Function.Injective ((sheafifyMap J (T.d n (n + 1))).app (op X)) :=
        (AddCommGrpCat.mono_iff_injective _).1 inferInstance
      have hn (z : (T.X n).obj (op X)) : (sheafifyMap J (T.d n (n + 1))).app (op X)
          ((toSheafify J (T.X n)).app (op X) z) =
          (toSheafify J (T.X (n + 1))).app (op X) ((T.d n (n + 1)).app (op X) z) := by
        have := congrArg (fun t => t.app (op X)) (toSheafify_naturality J (T.d n (n + 1)))
        exact (ConcreteCategory.congr_hom this z).symm
      have h1 : (toSheafify J (T.X n)).app (op X) z = (toSheafify J (T.X n)).app (op X) 0 :=
        hm' (by rw [hn z, hn 0, hz, map_zero ((T.d n (n + 1)).app (op X)).hom])
      refine eq_zero_of_locally_zero hT hTd z hz
        (Presheaf.equalizerSieve_mem J (toSheafify J (T.X n)) z 0 h1) fun Y f hf => ?_
      exact hf.trans (map_zero ((T.X n).map f.op).hom)
    have hT0 : Mono (T.d n (n + 1)) := by
      have (X : Dᵒᵖ) : Mono ((T.d n (n + 1)).app X) := by
        rw [AddCommGrpCat.mono_iff_injective, injective_iff_map_eq_zero]
        exact fun z hz => hinj X.unop z hz
      exact NatTrans.mono_of_mono_app _
    have hTn : T.ExactAt n := by
      rw [HomologicalComplex.exactAt_iff' _ (n - 1) n (n + 1) (by simp) (by simp)]
      exact (ShortComplex.exact_iff_mono _ ((hT (n - 1) (by omega)).eq_of_src _ _)).2 hT0
    exact (quasiIsoAt_iff_exactAt' (M.πTruncGE n) n hTn).1 inferInstance
  have hGE (k : ℕ) : M.IsGE (N + k) := by
    induction k with
    | zero => simpa using hN
    | succ k ih =>
      rw [CochainComplex.isGE_iff]
      intro i hi
      by_cases h : i < N + k
      · exact M.exactAt_of_isGE (N + k) i h
      · obtain rfl : i = N + k := by push_cast at hi; omega
        exact step _ ih
  intro i
  have := hGE (i - N + 1).toNat
  exact M.exactAt_of_isGE (N + (i - N + 1).toNat) i (by omega)

/-! ### Double complexes with exact rows -/

section Rows

variable {K : DoubleComplex.{u}}

/-- The element of the total complex with only one component. -/
noncomputable def single (K : DoubleComplex.{u}) (n : ℤ) (p : ℕ) (q : ℤ) (w : (K.X p).X q) :
    K.productTotal.X n := fun i =>
  if e : i.1 = (p, q) then
    (show ((K.X i.1.1).X i.1.2 : Type u) from
      cast (by rw [e]) w) else (0 : (K.X i.1.1).X i.1.2)

theorem single_self (n : ℤ) (p : ℕ) (q : ℤ) (w : (K.X p).X q) (h : (p : ℤ) + q = n) :
    single K n p q w ⟨(p, q), h⟩ = w := by
  simp [single]

theorem single_of_ne (n : ℤ) (p : ℕ) (q : ℤ) (w : (K.X p).X q) (p' : ℕ) (q' : ℤ)
    (h : (p' : ℤ) + q' = n) (hq : q' ≠ q) : single K n p q w ⟨(p', q'), h⟩ = 0 :=
  dite_eq_right (by simp [hq])

theorem total_d_eq_zero {n : ℤ} {x : K.productTotal.X n} {m : ℤ}
    (hx : ∀ (p : ℕ) (q : ℤ) (h : (p : ℤ) + q = n), q < m → x ⟨(p, q), h⟩ = 0) (p : ℕ) (q : ℤ)
    (h : (p : ℤ) + q = n + 1) (hq : q < m) :
    K.productTotal.d n (n + 1) x ⟨(p, q), h⟩ = 0 := by
  rcases p with _ | p
  · refine (total_d_zero K n x q (q - 1) (by omega) h (by push_cast at h ⊢; omega)).trans ?_
    rw [hx _ _ _ (by omega)]
    exact map_zero ((K.X 0).d (q - 1) q).hom
  · refine (total_d_succ K n x p q (q - 1) (by omega) h (by push_cast at h ⊢; omega)
      (by push_cast at h ⊢; omega)).trans ?_
    rw [hx _ _ _ hq, hx _ _ _ (by omega)]
    refine (congrArg₂ (· + ·) (map_zero ((K.d p (p + 1)).f q).hom) (congrArg _
      (map_zero ((K.X (p + 1)).d (q - 1) q).hom))).trans ?_
    rw [smul_zero, add_zero]

/-- A double complex in degrees `q ≥ N` with exact rows has an acyclic total complex. -/
theorem acyclic_of_rows (N : ℤ) (hN : ∀ p q, q < N → IsZero ((K.X p).X q))
    (h₀ : ∀ (q : ℤ) (x : (K.X 0).X q), (K.d 0 1).f q x = 0 → x = 0)
    (h : ∀ (p : ℕ) (q : ℤ) (x : (K.X (p + 1)).X q), (K.d (p + 1) (p + 1 + 1)).f q x = 0 →
      ∃ y, (K.d p (p + 1)).f q y = x) : K.productTotal.Acyclic := by
  rw [acyclic_iff]
  intro n x hx
  have key (k : ℕ) : ∃ y : K.productTotal.X n, ∀ (p : ℕ) (q : ℤ) (hpq : (p : ℤ) + q = n + 1),
      q < N + k → (x - K.productTotal.d n (n + 1) y) ⟨(p, q), hpq⟩ = 0 := by
    induction k with
    | zero =>
      refine ⟨0, fun p q hpq hq => ?_⟩
      exact ConcreteCategory.congr_hom ((hN p q (by simpa using hq)).eq_of_src (𝟙 _) 0) _
    | succ k ih =>
      obtain ⟨y, hy⟩ := ih
      have hxy : K.productTotal.d (n + 1) (n + 1 + 1) (x - K.productTotal.d n (n + 1) y) = 0 := by
        rw [map_sub, hx, d_d_apply, sub_zero]
      by_cases hp : n + 1 < N + k
      · refine ⟨y, fun p q hpq hq => hy p q hpq (by omega)⟩
      obtain ⟨p, hp⟩ : ∃ p : ℕ, (p : ℤ) + (N + k) = n + 1 :=
        ⟨(n + 1 - (N + k)).toNat, by omega⟩
      -- the first component that is not zero
      have hδ : (K.d p (p + 1)).f (N + k)
          ((x - K.productTotal.d n (n + 1) y) ⟨(p, N + k), hp⟩) = 0 := by
        have e := (total_d_succ K (n + 1) (x - K.productTotal.d n (n + 1) y) p (N + k)
          (N + k - 1) (by omega) (by push_cast; omega) (by push_cast; omega) hp).symm.trans
          (congrFun hxy ⟨(p + 1, N + k), by push_cast; omega⟩)
        rw [hy (p + 1) (N + k - 1) (by push_cast; omega) (by omega)] at e
        refine Eq.trans ?_ e
        refine Eq.trans ?_ (congrArg _ ((congrArg _ (map_zero
          ((K.X (p + 1)).d (N + k - 1) (N + k)).hom)).trans (smul_zero _))).symm
        exact (add_zero _).symm
      rcases p with _ | p
      · refine ⟨y, fun p q hpq hq => ?_⟩
        by_cases hq' : q < N + k
        · exact hy p q hpq hq'
        · obtain rfl : q = N + k := by push_cast at hq; omega
          obtain rfl : p = 0 := by push_cast at hp; omega
          exact h₀ _ _ hδ
      · obtain ⟨w, hw⟩ := h p (N + k) _ hδ
        refine ⟨y + single K n p (N + k) w, fun p' q hpq hq => ?_⟩
        have e : (x - K.productTotal.d n (n + 1) (y + single K n p (N + k) w)) =
            (x - K.productTotal.d n (n + 1) y) -
              K.productTotal.d n (n + 1) (single K n p (N + k) w) := by
          rw [map_add, sub_add_eq_sub_sub]
        rw [e]
        by_cases hq' : q < N + k
        · refine (congrArg₂ (· - ·) (hy p' q hpq hq') (total_d_eq_zero (m := N + k)
            (fun a b hab hb => single_of_ne n p (N + k) w a b hab (by omega)) p' q hpq hq')).trans
            (sub_zero _)
        · obtain rfl : q = N + k := by push_cast at hq; omega
          obtain rfl : p' = p + 1 := by push_cast at hp; omega
          refine sub_eq_zero.2 (hw.symm.trans ?_)
          refine ((total_d_succ K n (single K n p (N + k) w) p (N + k) (N + k - 1) (by omega) hpq
            (by push_cast; push_cast at hp; omega) (by push_cast at hp; omega)).trans ?_).symm
          rw [single_self, single_of_ne _ _ _ _ _ _ _ (by omega)]
          refine Eq.trans (congrArg _ ((congrArg _ (map_zero
            ((K.X (p + 1)).d (N + k - 1) (N + k)).hom)).trans (smul_zero _))) (add_zero _)
  obtain ⟨y, hy⟩ := key (n + 2 - N).toNat
  refine ⟨y, (sub_eq_zero.1 (funext fun ⟨⟨p, q⟩, hpq⟩ => hy p q hpq ?_)).symm⟩
  push_cast at hpq
  omega

/-- The same, with the rows as complexes. -/
theorem acyclic_of_rows' (N : ℤ) (hN : ∀ p q, q < N → IsZero ((K.X p).X q))
    (h : ∀ q : ℤ, (((HomologicalComplex.eval AddCommGrpCat.{u} (ComplexShape.up ℤ)
      q).mapHomologicalComplex (ComplexShape.up ℕ)).obj K).Acyclic) :
    K.productTotal.Acyclic := by
  refine acyclic_of_rows N hN (fun q x hx => ?_) fun p q x hx => ?_
  · have h0 := h q 0
    rw [HomologicalComplex.exactAt_iff' _ 0 0 1 (by simp) (by simp),
      ShortComplex.ab_exact_iff] at h0
    obtain ⟨y, hy⟩ := h0 x hx
    have hd : K.d 0 0 = 0 := K.shape _ _ (by simp)
    refine hy.symm.trans ?_
    change (K.d 0 0).f q y = 0
    rw [hd]
    rfl
  · have h0 := h q (p + 1)
    rw [HomologicalComplex.exactAt_iff' _ p (p + 1) (p + 1 + 1) (by simp) (by simp),
      ShortComplex.ab_exact_iff] at h0
    exact h0 x hx

end Rows

/-! ### Injective sheaves -/

section Injective

variable (J)

/-- The free abelian sheaf on the presheaf represented by `X`. -/
noncomputable abbrev freeSheaf : D ⥤ Sheaf J AddCommGrpCat.{u} :=
  yoneda ⋙ Presheaf.freeAbelianSheaf J

variable {J}

/-- Maps from the free abelian sheaf on `X` to `F` are sections of `F` over `X`. -/
noncomputable def sectionsEquiv (X : D) (F : Sheaf J AddCommGrpCat.{u}) :
    ((freeSheaf J).obj X ⟶ F) ≃ F.obj.obj (op X) :=
  ((Presheaf.freeAbelianSheafAdj J).homEquiv (yoneda.obj X) F).trans yonedaEquiv

theorem sectionsEquiv_apply (X : D) (F : Sheaf J AddCommGrpCat.{u})
    (g : (freeSheaf J).obj X ⟶ F) : sectionsEquiv X F g = g.hom.app (op X)
      (((Presheaf.freeAbelianSheafAdj J).unit.app (yoneda.obj X)).app (op X) (𝟙 X)) := by
  simp only [sectionsEquiv, Equiv.trans_apply, Adjunction.homEquiv_unit]
  rfl

theorem sectionsEquiv_add (X : D) (F : Sheaf J AddCommGrpCat.{u})
    (g g' : (freeSheaf J).obj X ⟶ F) :
    sectionsEquiv X F (g + g') = sectionsEquiv X F g + sectionsEquiv X F g' := by
  rw [sectionsEquiv_apply, sectionsEquiv_apply, sectionsEquiv_apply]
  rfl

/-- `sectionsEquiv` as an isomorphism of groups. -/
noncomputable def sectionsAddEquiv (X : D) (F : Sheaf J AddCommGrpCat.{u}) :
    ((freeSheaf J).obj X ⟶ F) ≃+ F.obj.obj (op X) :=
  { sectionsEquiv X F with map_add' := sectionsEquiv_add X F }

theorem sectionsAddEquiv_naturality {X Y : D} (f : Y ⟶ X) (F : Sheaf J AddCommGrpCat.{u})
    (g : (freeSheaf J).obj X ⟶ F) : sectionsAddEquiv Y F ((freeSheaf J).map f ≫ g) =
      F.obj.map f.op (sectionsAddEquiv X F g) := by
  change sectionsEquiv Y F ((freeSheaf J).map f ≫ g) = F.obj.map f.op (sectionsEquiv X F g)
  simp only [sectionsEquiv, Equiv.trans_apply, Functor.comp_map]
  rw [Adjunction.homEquiv_naturality_left]
  exact (yonedaEquiv_naturality' ((Presheaf.freeAbelianSheafAdj J).homEquiv (yoneda.obj X) F g)
    f.op).symm

/-- An augmented simplicial object is acyclic for `J` if, for each injective abelian sheaf `F`, the
sequence `0 → F(S) → F(X_0) → F(X_1) → ⋯` is exact. -/
def IsAcyclicAug (J : GrothendieckTopology D) (A : SimplicialObject.Augmented D) : Prop :=
  ∀ (F : Sheaf J AddCommGrpCat.{u}), Injective F → (augCochains F.obj A).Acyclic

/-- A bounded below complex of injective sheaves satisfies descent for an acyclic augmented
simplicial object. -/
theorem IsAcyclicAug.hasDescent {A : SimplicialObject.Augmented D} (hA : IsAcyclicAug J A)
    (I : CochainComplex (Sheaf J AddCommGrpCat.{u}) ℤ) (hI : ∀ n, Injective (I.X n)) (N : ℤ)
    (hN : ∀ n < N, IsZero (I.X n)) :
    HasDescent (((sheafToPresheaf J AddCommGrpCat.{u}).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj I).asFunctor A := by
  have hz (X : Dᵒᵖ) (q : ℤ) (hq : q < N) : IsZero ((I.X q).obj.obj X) :=
    ((evaluation Dᵒᵖ AddCommGrpCat.{u}).obj X).map_isZero
      ((sheafToPresheaf J AddCommGrpCat.{u}).map_isZero (hN q hq))
  refine acyclic_of_rows' N (fun p q hq => ?_) fun q i => ?_
  · rcases p with _ | p <;> exact hz _ q hq
  · refine HomologicalComplex.ExactAt.of_iso ?_ (augPostIso _ A
      (HomologicalComplex.eval AddCommGrpCat.{u} (ComplexShape.up ℤ) q)).symm
    exact hA (I.X q) (hI q) i

/-- The differential of the complex of free abelian sheaves of a simplicial object. -/
noncomputable def freeD (J : GrothendieckTopology D) (X : SimplicialObject D) (n : ℕ) :
    (freeSheaf J).obj (X.obj (op (SimplexCategory.mk (n + 1)))) ⟶
      (freeSheaf J).obj (X.obj (op (SimplexCategory.mk n))) :=
  ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • (freeSheaf J).map (X.δ i)

theorem freeD_eq (X : SimplicialObject D) (n : ℕ) :
    ((SimplicialObject.freeAbelianSheafComplexFunctor J).obj (X ⋙ yoneda)).d (n + 1) n =
      freeD J X n :=
  AlgebraicTopology.AlternatingFaceMapComplex.obj_d_eq _ n

theorem sectionsAddEquiv_d (X : SimplicialObject D) (F : Sheaf J AddCommGrpCat.{u}) (n : ℕ)
    (g : (freeSheaf J).obj (X.obj (op (SimplexCategory.mk n))) ⟶ F) :
    sectionsAddEquiv _ F (freeD J X n ≫ g) = faceSum F.obj X n (sectionsAddEquiv _ F g) := by
  rw [freeD, Preadditive.sum_comp, map_sum, faceSum]
  have e (z : F.obj.obj (op (X.obj (op (SimplexCategory.mk n))))) :
      (∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • F.obj.map (X.δ i).op) z =
        ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • F.obj.map (X.δ i).op z := by
    let ev : (F.obj.obj (op (X.obj (op (SimplexCategory.mk n)))) ⟶
        F.obj.obj (op (X.obj (op (SimplexCategory.mk (n + 1)))))) →+
          F.obj.obj (op (X.obj (op (SimplexCategory.mk (n + 1))))) :=
      { toFun := fun t => t z, map_zero' := rfl, map_add' := fun _ _ => rfl }
    refine (map_sum ev _ _).trans (Finset.sum_congr rfl fun i _ => ?_)
    exact map_zsmul ev _ _
  rw [e]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Preadditive.zsmul_comp, map_zsmul, sectionsAddEquiv_naturality]

/-- A criterion for an augmented simplicial object `A : X_• → S` to be acyclic for `J`: `X_0 → S`
covers, `X_1 → X_0 ×_S X_0` is locally surjective, and the homology sheaves of `X_•` are zero in
positive degrees. -/
theorem isAcyclicAug_of_sheafHomology {A : SimplicialObject.Augmented D}
    (h₀ : Sieve.generate (Presieve.singleton (A.hom.app (op (SimplexCategory.mk 0)))) ∈ J A.right)
    (h₁ : ∀ ⦃T : D⦄ (g g' : T ⟶ A.left.obj (op (SimplexCategory.mk 0))),
      g ≫ A.hom.app (op (SimplexCategory.mk 0)) = g' ≫ A.hom.app (op (SimplexCategory.mk 0)) →
      ∃ R ∈ J T, ∀ ⦃T' : D⦄ (f : T' ⟶ T), R f →
        ∃ e : T' ⟶ A.left.obj (op (SimplexCategory.mk 1)),
          e ≫ A.left.δ 0 = f ≫ g ∧ e ≫ A.left.δ 1 = f ≫ g')
    (h : ∀ i : ℕ, 0 < i → IsZero (SimplicialObject.sheafHomology J (A.left ⋙ yoneda) i)) :
    IsAcyclicAug J A := by
  intro F hF i
  have hF' : Presieve.IsSheaf J (F.obj ⋙ forget AddCommGrpCat.{u}) :=
    (isSheaf_iff_isSheaf_of_type _ _).1
      ((Presheaf.isSheaf_iff_isSheaf_forget J F.obj (forget AddCommGrpCat.{u})).1 F.property)
  have hs : ∀ ⦃X : D⦄ (R : Sieve X), R ∈ J X → ∀ x y : F.obj.obj (op X),
      (∀ ⦃Y : D⦄ (f : Y ⟶ X), R f → F.obj.map f.op x = F.obj.map f.op y) → x = y :=
    fun X R hR x y hxy => (hF' R hR).isSeparatedFor.ext hxy
  let ε := A.hom.app (op (SimplexCategory.mk 0))
  rcases i with _ | _ | n
  · rw [HomologicalComplex.exactAt_iff' _ 0 0 1 (by simp) (by simp), ShortComplex.ab_exact_iff]
    intro x hx
    replace hx : (augCochains F.obj A).d 0 (0 + 1) x = 0 := hx
    rw [augCochains_d] at hx
    have hx' : F.obj.map ε.op x = 0 := hx
    have : x = (0 : F.obj.obj (op A.right)) := by
      refine hs _ h₀ x 0 ?_
      rintro Y f ⟨Z, k, _, ⟨⟩, rfl⟩
      rw [op_comp, F.obj.map_comp, map_zero]
      exact (congrArg _ hx').trans (map_zero (F.obj.map k.op).hom)
    exact ⟨0, (map_zero _).trans this.symm⟩
  · rw [HomologicalComplex.exactAt_iff' _ 0 1 2 (by simp) (by simp), ShortComplex.ab_exact_iff]
    intro x hx
    replace hx : (augCochains F.obj A).d (0 + 1) (0 + 1 + 1) x = 0 := hx
    rw [augCochains_d] at hx
    let x₀ : F.obj.obj (op (A.left.obj (op (SimplexCategory.mk 0)))) := x
    have hx' : F.obj.map (A.left.δ 0).op x₀ = F.obj.map (A.left.δ 1).op x₀ := by
      have e : faceSum F.obj A.left 0 = F.obj.map (A.left.δ 0).op - F.obj.map (A.left.δ 1).op := by
        rw [faceSum, Fin.sum_univ_two]
        simp [sub_eq_add_neg]
      have hx2 : faceSum F.obj A.left 0 x₀ = 0 := hx
      rw [e] at hx2
      exact sub_eq_zero.1 hx2
    have hc : ∀ ⦃T : D⦄ (g g' : T ⟶ A.left.obj (op (SimplexCategory.mk 0))), g ≫ ε = g' ≫ ε →
        F.obj.map g.op x₀ = F.obj.map g'.op x₀ := by
      intro T g g' hg
      obtain ⟨R, hR, hR'⟩ := h₁ g g' hg
      refine hs R hR _ _ fun T' f hf => ?_
      obtain ⟨e, he, he'⟩ := hR' f hf
      rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← F.obj.map_comp,
        ← F.obj.map_comp, ← op_comp, ← op_comp, ← he, ← he', op_comp, op_comp, F.obj.map_comp,
        F.obj.map_comp, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, hx']
    have hF1 := (Presieve.isSheafFor_iff_generate (Presieve.singleton ε)).2 (hF' _ h₀)
    obtain ⟨y, hy, -⟩ := hF1 (fun Y f hf => by cases hf; exact x₀) (by
      rintro Y₁ Y₂ Z g₁ g₂ _ _ ⟨⟩ ⟨⟩ hg
      exact hc _ _ hg)
    refine ⟨y, ?_⟩
    change (augCochains F.obj A).d 0 (0 + 1) y = x
    rw [augCochains_d]
    exact hy ε (Presieve.singleton_self _)
  · rw [HomologicalComplex.exactAt_iff' _ (n + 1) (n + 2) (n + 3) (by simp) (by simp),
      ShortComplex.ab_exact_iff]
    intro x hx
    replace hx : (augCochains F.obj A).d (n + 1 + 1) (n + 1 + 1 + 1) x = 0 := hx
    rw [augCochains_d] at hx
    let x₀ : F.obj.obj (op (A.left.obj (op (SimplexCategory.mk (n + 1))))) := x
    have hx' : faceSum F.obj A.left (n + 1) x₀ = 0 := hx
    obtain ⟨g, hg⟩ := (sectionsAddEquiv _ F).surjective x₀
    have hg' : freeD J A.left (n + 1) ≫ g = 0 := by
      apply (sectionsAddEquiv _ F).injective
      rw [sectionsAddEquiv_d, hg, hx', map_zero]
    have hex : (((SimplicialObject.freeAbelianSheafComplexFunctor J).obj (A.left ⋙ yoneda)).sc'
        (n + 1 + 1) (n + 1) n).Exact := by
      rw [← HomologicalComplex.exactAt_iff' _ _ _ _ (by simp) (by simp),
        HomologicalComplex.exactAt_iff_isZero_homology]
      exact h (n + 1) (by omega)
    have hg2 : ((SimplicialObject.freeAbelianSheafComplexFunctor J).obj (A.left ⋙ yoneda)).d
        (n + 1 + 1) (n + 1) ≫ g = 0 := (congrArg (fun t => t ≫ g) (freeD_eq _ _)).trans hg'
    let k : (freeSheaf J).obj (A.left.obj (op (SimplexCategory.mk n))) ⟶ F :=
      hex.descToInjective g hg2
    have hk : freeD J A.left n ≫ k = g :=
      (congrArg (fun t => t ≫ k) (freeD_eq A.left n)).symm.trans (hex.comp_descToInjective g hg2)
    refine ⟨sectionsAddEquiv _ F k, ?_⟩
    change (augCochains F.obj A).d (n + 1) (n + 1 + 1) _ = x
    rw [augCochains_d]
    refine (sectionsAddEquiv_d A.left F n k).symm.trans ?_
    rw [hk, hg]

end Injective

/-! ### Short exact sequences -/

/-- A short exact sequence of complexes of presheaves gives one of double complexes. -/
theorem shortExact_augCochains {T : ShortComplex (CochainComplex (AbPresheaf D) ℤ)}
    (hT : T.ShortExact) (A : SimplicialObject.Augmented D) :
    (ShortComplex.mk (augMap A (HomologicalComplex.complexOfFunctorsToFunctorToComplex.map T.f))
      (augMap A (HomologicalComplex.complexOfFunctorsToFunctorToComplex.map T.g)) (by
        refine HomologicalComplex.hom_ext _ _ fun p => HomologicalComplex.hom_ext _ _ fun q => ?_
        have h := congrArg (fun t => HomologicalComplex.Hom.f t q) T.zero
        rcases p with _ | p <;> exact congrArg (fun t => NatTrans.app t _) h)).ShortExact := by
  have hX (X : Dᵒᵖ) : (T.map (((evaluation Dᵒᵖ AddCommGrpCat.{u}).obj X).mapHomologicalComplex
      (ComplexShape.up ℤ))).ShortExact := hT.map_of_exact _
  refine HomologicalComplex.shortExact_of_degreewise_shortExact _ fun p => ?_
  rcases p with _ | p
  · exact hX _
  · exact hX _

theorem hasDescent_X₃ {T : ShortComplex (CochainComplex (AbPresheaf D) ℤ)}
    (hT : T.ShortExact) {A : SimplicialObject.Augmented D} (h₁ : HasDescent T.X₁.asFunctor A)
    (h₂ : HasDescent T.X₂.asFunctor A) : HasDescent T.X₃.asFunctor A := by
  have hS := shortExact_map (shortExact_augCochains hT A)
  refine hS.acyclic_X₃ ?_
  rw [quasiIso_iff]
  intro i
  rw [quasiIsoAt_iff_exactAt]
  · exact h₂ i
  · exact h₁ i

/-! ### Comparison with derived global sections -/

section Comparison

variable (J)

/-- The map `K → ι I` given by a map from the complex of associated sheaves of `K` to `I`. -/
noncomputable def toSheafComplex {K : CochainComplex (AbPresheaf D) ℤ}
    {I : CochainComplex (Sheaf J AddCommGrpCat.{u}) ℤ}
    (f : ((presheafToSheaf J AddCommGrpCat.{u}).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj K ⟶ I) :
    K ⟶ ((sheafToPresheaf J AddCommGrpCat.{u}).mapHomologicalComplex (ComplexShape.up ℤ)).obj I where
  f n := (sheafificationAdjunction J AddCommGrpCat.{u}).homEquiv _ _ (f.f n)
  comm' i j _ := by
    refine ((sheafificationAdjunction J AddCommGrpCat.{u}).homEquiv_naturality_right _ _).symm.trans
      (Eq.trans ?_ ((sheafificationAdjunction J AddCommGrpCat.{u}).homEquiv_naturality_left _ _))
    exact congrArg _ (f.comm i j)

variable {J}

theorem quasiIso_map_toSheafComplex {K : CochainComplex (AbPresheaf D) ℤ}
    {I : CochainComplex (Sheaf J AddCommGrpCat.{u}) ℤ}
    (f : ((presheafToSheaf J AddCommGrpCat.{u}).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj K ⟶ I) [QuasiIso f] :
    QuasiIso (((presheafToSheaf J AddCommGrpCat.{u}).mapHomologicalComplex
      (ComplexShape.up ℤ)).map (toSheafComplex J f)) := by
  let c : ((presheafToSheaf J AddCommGrpCat.{u}).mapHomologicalComplex (ComplexShape.up ℤ)).obj
      (((sheafToPresheaf J AddCommGrpCat.{u}).mapHomologicalComplex (ComplexShape.up ℤ)).obj I) ⟶
        I :=
    { f := fun n => (sheafificationAdjunction J AddCommGrpCat.{u}).counit.app (I.X n)
      comm' := fun i j _ => ((sheafificationAdjunction J AddCommGrpCat.{u}).counit.naturality
        (I.d i j)).symm }
  have hc : IsIso c := by
    have (n : ℤ) : IsIso (c.f n) :=
      inferInstanceAs (IsIso ((sheafificationAdjunction J AddCommGrpCat.{u}).counit.app (I.X n)))
    exact HomologicalComplex.Hom.isIso_of_components c
  have h : ((presheafToSheaf J AddCommGrpCat.{u}).mapHomologicalComplex
      (ComplexShape.up ℤ)).map (toSheafComplex J f) ≫ c = f := by
    ext1 n
    exact ((sheafificationAdjunction J AddCommGrpCat.{u}).homEquiv_counit _ _ _).symm.trans
      (Equiv.symm_apply_apply _ _)
  have h2 : QuasiIso (((presheafToSheaf J AddCommGrpCat.{u}).mapHomologicalComplex
      (ComplexShape.up ℤ)).map (toSheafComplex J f) ≫ c) := by
    rw [h]
    infer_instance
  exact quasiIso_of_comp_right _ c

/-- **Comparison.** Let `K` be a bounded below complex of presheaves. Assume that each covering sieve
contains the first step of an acyclic augmented simplicial object for which `K` satisfies descent.
Then there are a bounded below complex of injective sheaves `I` and a map `K → I` that is a
quasi-isomorphism on each object. So `K` computes the derived sections of the associated sheaf. -/
theorem exists_quasiIso_injective (K : CochainComplex (AbPresheaf D) ℤ) (N : ℤ)
    [K.IsStrictlyGE N]
    (hK : ∀ ⦃X : D⦄ (R : Sieve X), R ∈ J X → ∃ (A : SimplicialObject.Augmented D) (e : A.right ≅ X),
      R (A.hom.app (op (SimplexCategory.mk 0)) ≫ e.hom) ∧ IsAcyclicAug J A ∧
        HasDescent K.asFunctor A) :
    ∃ (I : CochainComplex (Sheaf J AddCommGrpCat.{u}) ℤ) (φ : K ⟶ ((sheafToPresheaf J
      AddCommGrpCat.{u}).mapHomologicalComplex (ComplexShape.up ℤ)).obj I),
      (∀ n, Injective (I.X n)) ∧ (∀ n < N, IsZero (I.X n)) ∧ QuasiIso φ := by
  let F := presheafToSheaf J AddCommGrpCat.{u}
  have : EnoughInjectives (Sheaf J AddCommGrpCat.{u}) := IsGrothendieckAbelian.enoughInjectives
  obtain ⟨R, -, hR⟩ := CochainComplex.exists_injectiveResolution_isStrictlyGE N
    ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K)
  let I := R.cocomplex
  have hI : ∀ n, Injective (I.X n) := R.injective
  have hIN : ∀ n < N, IsZero (I.X n) := fun n hn => I.isZero_of_isStrictlyGE N n hn
  have := R.quasiIso
  let φ := toSheafComplex J R.ι
  let PI := ((sheafToPresheaf J AddCommGrpCat.{u}).mapHomologicalComplex (ComplexShape.up ℤ)).obj I
  refine ⟨I, φ, hI, hIN, ?_⟩
  -- replace `φ` by a monomorphism
  let Q := CochainComplex.mappingCone (𝟙 K)
  have hQ : Q.Acyclic := Functor.acyclic_mappingCone (𝟙 K) inferInstance
  let E : CochainComplex (AbPresheaf D) ℤ := PI ⊞ Q
  let j : K ⟶ E := biprod.lift φ (CochainComplex.mappingCone.inr (𝟙 K))
  have hj : Mono j := by
    have hinr : Mono (CochainComplex.mappingCone.inr (𝟙 K)) := by
      have (n : ℤ) : Mono ((CochainComplex.mappingCone.inr (𝟙 K)).f n) := by
        have h := CochainComplex.mappingCone.inr_f_snd_v (𝟙 K) n
        have : Mono ((CochainComplex.mappingCone.inr (𝟙 K)).f n ≫
            (CochainComplex.mappingCone.snd (𝟙 K)).v n n (add_zero n)) := by
          rw [h]
          infer_instance
        exact mono_of_mono _ ((CochainComplex.mappingCone.snd (𝟙 K)).v n n (add_zero n))
      exact HomologicalComplex.mono_of_mono_f (CochainComplex.mappingCone.inr (𝟙 K)) this
    have : Mono (j ≫ biprod.snd) := by
      rw [biprod.lift_snd]
      exact hinr
    exact mono_of_mono j biprod.snd
  have hfst : QuasiIso (biprod.fst : E ⟶ PI) := by
    rw [quasiIso_iff]
    intro i
    rw [quasiIsoAt_iff_isIso_homologyMap]
    refine ⟨HomologicalComplex.homologyMap biprod.inl i, ?_, ?_⟩
    · have h0 : HomologicalComplex.homologyMap (biprod.snd : E ⟶ Q) i = 0 :=
        ((HomologicalComplex.exactAt_iff_isZero_homology _ _).1 (hQ i)).eq_of_tgt _ _
      have e : (biprod.fst : E ⟶ PI) ≫ biprod.inl = 𝟙 E - biprod.snd ≫ biprod.inr := by
        rw [eq_sub_iff_add_eq]
        exact biprod.total
      rw [← HomologicalComplex.homologyMap_comp, e, HomologicalComplex.homologyMap_sub,
        HomologicalComplex.homologyMap_comp, h0, zero_comp, sub_zero,
        HomologicalComplex.homologyMap_id]
    · rw [← HomologicalComplex.homologyMap_comp, biprod.inl_fst, HomologicalComplex.homologyMap_id]
  have hjφ : j ≫ biprod.fst = φ := biprod.lift_fst _ _
  -- it is enough to see that `j` is a quasi-isomorphism
  suffices QuasiIso j by
    rw [← hjφ]
    infer_instance
  let T : ShortComplex (CochainComplex (AbPresheaf D) ℤ) :=
    ShortComplex.mk j (cokernel.π j) (cokernel.condition j)
  have hT : T.ShortExact :=
    { exact := ShortComplex.exact_cokernel j, mono_f := hj, epi_g := inferInstance }
  let M := T.X₃
  have hMa : (((F.mapHomologicalComplex (ComplexShape.up ℤ))).obj M).Acyclic := by
    have hFj : QuasiIso ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map j) := by
      have h1 : QuasiIso ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map φ) :=
        quasiIso_map_toSheafComplex R.ι
      have h2 : QuasiIso ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map
        (biprod.fst : E ⟶ PI)) := inferInstance
      rw [← hjφ, Functor.map_comp] at h1
      exact quasiIso_of_comp_right _ ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map
        (biprod.fst : E ⟶ PI))
    exact (hT.map_of_exact (F.mapHomologicalComplex (ComplexShape.up ℤ))).acyclic_X₃ hFj
  have hEd {A : SimplicialObject.Augmented D} (hA : IsAcyclicAug J A) :
      HasDescent E.asFunctor A :=
    (hasDescent_iff_of_quasiIso
      (HomologicalComplex.complexOfFunctorsToFunctorToComplex.map (biprod.fst : E ⟶ PI))
      (fun X => quasiIso_asFunctor_app _ X)).2 (hA.hasDescent I hI N hIN)
  have hM : M.Acyclic := by
    refine acyclic_of_hasCoveringDescent (J := J) (N - 1) ?_ ?_ hMa
    · have hMz (n : ℤ) (hn : n < N - 1) : IsZero (M.X n) := by
        have hPI : IsZero (PI.X n) :=
          (sheafToPresheaf J AddCommGrpCat.{u}).map_isZero (hIN n (by omega))
        have hQz : IsZero (Q.X n) := by
          rw [IsZero.iff_id_eq_zero]
          apply CochainComplex.mappingCone.ext_to (𝟙 K) n (n + 1) rfl
          · exact (K.isZero_of_isStrictlyGE N (n + 1) (by omega)).eq_of_tgt _ _
          · exact (K.isZero_of_isStrictlyGE N n (by omega)).eq_of_tgt _ _
        have hE : IsZero (E.X n) := by
          rw [IsZero.iff_id_eq_zero]
          have h1 : (biprod.fst : E ⟶ PI).f n = 0 := hPI.eq_of_tgt _ _
          have h2 : (biprod.snd : E ⟶ Q).f n = 0 := hQz.eq_of_tgt _ _
          have h3 := congrArg (fun t => HomologicalComplex.Hom.f t n)
            (biprod.total : (biprod.fst : E ⟶ PI) ≫ biprod.inl + biprod.snd ≫ biprod.inr = 𝟙 E)
          refine h3.symm.trans ?_
          change (biprod.fst : E ⟶ PI).f n ≫ (biprod.inl : PI ⟶ E).f n +
            (biprod.snd : E ⟶ Q).f n ≫ (biprod.inr : Q ⟶ E).f n = 0
          rw [h1, h2, zero_comp, zero_comp, add_zero]
        have : Epi (T.g.f n) := inferInstance
        exact hE.of_epi (T.g.f n)
      have : M.IsStrictlyGE (N - 1) := (M.isStrictlyGE_iff (N - 1)).2 hMz
      infer_instance
    · intro X S hS
      obtain ⟨A, e, h, hA, hKA⟩ := hK S hS
      exact ⟨A, e, h, hasDescent_X₃ hT hKA (hEd hA)⟩
  rw [quasiIso_iff]
  intro i
  rw [quasiIsoAt_iff_isIso_homologyMap]
  have hz (k : ℤ) : IsZero (T.X₃.homology k) :=
    (HomologicalComplex.exactAt_iff_isZero_homology _ _).1 (hM k)
  have : Mono (HomologicalComplex.homologyMap T.f i) := (hT.homology_exact₁ (i - 1) i (by simp)).mono_g
    ((hz (i - 1)).eq_of_src _ _)
  have : Epi (HomologicalComplex.homologyMap T.f i) := (hT.homology_exact₂ i).epi_f
    ((hz i).eq_of_tgt _ _)
  exact isIso_of_mono_of_epi (HomologicalComplex.homologyMap T.f i)

/-- **Descent for all acyclic augmented simplicial objects.** If each covering sieve contains the first
step of an acyclic augmented simplicial object for which `K` satisfies descent, then `K` satisfies
descent for every acyclic augmented simplicial object. -/
theorem hasDescent_of_isAcyclicAug (K : CochainComplex (AbPresheaf D) ℤ) (N : ℤ)
    [K.IsStrictlyGE N]
    (hK : ∀ ⦃X : D⦄ (R : Sieve X), R ∈ J X → ∃ (A : SimplicialObject.Augmented D) (e : A.right ≅ X),
      R (A.hom.app (op (SimplexCategory.mk 0)) ≫ e.hom) ∧ IsAcyclicAug J A ∧
        HasDescent K.asFunctor A)
    {A : SimplicialObject.Augmented D} (hA : IsAcyclicAug J A) : HasDescent K.asFunctor A := by
  obtain ⟨I, φ, hI, hN, hφ⟩ := exists_quasiIso_injective K N hK
  exact (hasDescent_iff_of_quasiIso
    (HomologicalComplex.complexOfFunctorsToFunctorToComplex.map φ)
    (fun X => quasiIso_asFunctor_app φ X)).2 (hA.hasDescent I hI N hN)

end Comparison

end CategoryTheory.CohomologicalDescent
