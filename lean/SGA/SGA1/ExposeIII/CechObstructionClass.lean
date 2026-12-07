/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeIII.CechObstruction
import SGA.Foundations.Cohomology.CechTwo

/-!
# The obstruction class in `H²` and the difference class in `H¹` (III.6.3, Remark III.6.4)

`CechObstruction.lean` is the Čech calculation of III.6.3 for a `CechBand`: local objects on a
family of opens, whose isomorphisms are acted on simply transitively by an abelian presheaf. Here
the band is an abelian *sheaf* `F`, the index set of the objects may be large ("the local category"
of Remark III.6.4: all the objects on all the opens), and the classes live in sheaf cohomology.

* `CechBand.ofIso`, `CechBand.reindex`: change of the band along an isomorphism; the band of a
  family of objects chosen among the given ones and restricted to smaller opens.
* `CechBand.obstructionClass α`: the class in `H²(W, F)` of the cocycle `f_{ijk}` of transition
  isomorphisms `α` over a cover of `W`. It does not depend on the transition isomorphisms, nor on
  the cover and the local objects (`obstructionClass_eq`, `obstructionClass_reindex_eq`). When the
  members of the cover have no `H¹`, it vanishes iff the transition isomorphisms can be corrected
  so as to satisfy the cocycle condition (`obstructionClass_eq_zero_iff`). It vanishes when a global
  object exists that is locally isomorphic to the chosen ones (`obstructionClass_eq_zero`).
* `CechBand.differenceClass φ`: for two objects `s`, `t` given over `W` and isomorphisms `φ_k`
  between them over the members of a cover of `W`, the class in `H¹(W, F)` of the cocycle
  `φ_l - φ_k`. It does not depend on the cover and on the `φ_k` (`differenceClass_eq`), it is
  additive for composition (`differenceClass_comp`), and it vanishes iff the `φ_k` can be corrected
  so as to agree on the overlaps (`differenceClass_eq_zero_iff`).
-/

universe t w₃ w₂ w₁ w u

open CategoryTheory TopologicalSpace Opposite TopCat.Presheaf TopCat.Sheaf

namespace SGA.SGA1.ExposeIII

namespace CechBand

section Change

variable {X : TopCat.{u}} {J : Type w} {U : J → Opens X}

/-- Change of the band along an isomorphism of presheaves. -/
def ofIso {G G' : TopCat.Presheaf AddCommGrpCat.{u} X} (e : G ≅ G') (B : CechBand.{t} U G) :
    CechBand.{t} U G' where
  Hom := B.Hom
  res := B.res
  comp := B.comp
  act g φ := B.act (e.inv.app _ g) φ
  res_res := B.res_res
  res_comp := B.res_comp
  res_act h g α := by rw [B.res_act, NatTrans.naturality_apply]
  act_zero α := by rw [map_zero, B.act_zero]
  act_add g g' α := by rw [map_add, B.act_add]
  comp_act _ _ _ := B.comp_act _ _ _
  act_comp _ _ _ := B.act_comp _ _ _
  comp_assoc := B.comp_assoc
  existsUnique_act {i j V hi hj} α β := by
    have h₁ (g : G'.obj (op V)) : e.hom.app (op V) (e.inv.app (op V) g) = g :=
      e.app (op V) |>.addCommGroupIsoToAddEquiv.apply_symm_apply g
    have h₂ (g : G.obj (op V)) : e.inv.app (op V) (e.hom.app (op V) g) = g :=
      e.app (op V) |>.addCommGroupIsoToAddEquiv.symm_apply_apply g
    obtain ⟨g, hg, hu⟩ := B.existsUnique_act α β
    refine ⟨e.hom.app (op V) g, ?_, fun g' hg' ↦ ?_⟩
    · change B.act (e.inv.app (op V) (e.hom.app (op V) g)) α = β
      rw [h₂, hg]
    · rw [← hu _ hg', h₁]

/-- The band of a family of objects chosen among the given ones (by `τ`), restricted to opens
`V k ≤ U (τ k)`. -/
abbrev reindex {G : TopCat.Presheaf AddCommGrpCat.{u} X} (B : CechBand.{t} U G) {κ : Type w₁}
    (τ : κ → J) (V : κ → Opens X) (hV : ∀ k, V k ≤ U (τ k)) : CechBand.{t} V G where
  Hom k l W hk hl := B.Hom (τ k) (τ l) W (hk.trans (hV k)) (hl.trans (hV l))
  res := B.res
  comp := B.comp
  act := B.act
  res_res := B.res_res
  res_comp := B.res_comp
  res_act := B.res_act
  act_zero := B.act_zero
  act_add := B.act_add
  comp_act := B.comp_act
  act_comp := B.act_comp
  comp_assoc := B.comp_assoc
  existsUnique_act := B.existsUnique_act

/-- Restriction of transition isomorphisms to a refinement. -/
def Transitions.refine {G : TopCat.Presheaf AddCommGrpCat.{u} X} {B : CechBand.{t} U G}
    (α : B.Transitions) {κ : Type w₁} (τ : κ → J) (V : κ → Opens X) (hV : ∀ k, V k ≤ U (τ k)) :
    (B.reindex τ V hV).Transitions :=
  fun x ↦ B.res (cechOpen_le_cechOpen_comp τ hV x) (α (τ ∘ x))

lemma cocycle_refine {G : TopCat.Presheaf AddCommGrpCat.{u} X} {B : CechBand.{t} U G}
    (α : B.Transitions) {κ : Type w₁} (τ : κ → J) (V : κ → Opens X) (hV : ∀ k, V k ≤ U (τ k)) :
    cocycle (α.refine τ V hV) = cechRefine G τ hV 2 (cocycle α) := by
  have htr (a b : κ) {W : Opens X} (ha : W ≤ V a) (hb : W ≤ V b) :
      tr (α.refine τ V hV) a b ha hb = tr α (τ a) (τ b) (ha.trans (hV a)) (hb.trans (hV b)) := by
    have e : ![τ a, τ b] = τ ∘ ![a, b] := funext fun k ↦ by fin_cases k <;> rfl
    have key : ∀ (y : Fin 2 → J) (hy : y = ![τ a, τ b]) (h : W ≤ cechOpen U y)
        (h0 : W ≤ U (y 0)) (h1 : W ≤ U (y 1)),
        HEq (B.res (hi := cechOpen_le U y 0) (hj := cechOpen_le U y 1) h (α y))
          (tr α (τ a) (τ b) (ha.trans (hV a)) (hb.trans (hV b))) := by
      rintro y rfl h h0 h1
      exact HEq.rfl
    refine (B.res_res _ _ _).trans ?_
    exact eq_of_heq (key (τ ∘ ![a, b]) e.symm
      (le_iInf fun k ↦ by fin_cases k; exacts [ha.trans (hV a), hb.trans (hV b)])
      (ha.trans (hV a)) (hb.trans (hV b)))
  funext x
  rw [cechRefine_apply]
  refine Eq.trans ?_ (map_cocycleAt α _ _ _ _ _ _ (cechOpen_le_cechOpen_comp τ hV x)).symm
  refine B.eq_diff ?_
  have h := act_cocycleAt (α.refine τ V hV) (x 0) (x 1) (x 2) (cechOpen_le V x 0)
    (cechOpen_le V x 1) (cechOpen_le V x 2)
  rw [htr, htr, htr] at h
  exact h

/-- Compatible families of isomorphisms `θ_k` from the objects of one family to the objects of
another one, over the same opens: the transition isomorphisms `β` of the second can be corrected so
as to have the same cocycle as the transition isomorphisms `α` of the first. -/
lemma exists_cocycle_act_eq {G : TopCat.Presheaf AddCommGrpCat.{u} X} (B : CechBand.{t} U G)
    {κ : Type w₁} {V : κ → Opens X} {σ τ : κ → J} {hσ : ∀ k, V k ≤ U (σ k)}
    {hτ : ∀ k, V k ≤ U (τ k)} (α : (B.reindex σ V hσ).Transitions)
    (β : (B.reindex τ V hτ).Transitions) (θ : ∀ k, B.Hom (σ k) (τ k) (V k) (hσ k) (hτ k)) :
    ∃ h : CechCochain V G 1,
      cocycle α = cocycle (fun x ↦ (B.reindex τ V hτ).act (h x) (β x)) := by
  let θ' (a : κ) {W : Opens X} (ha : W ≤ V a) :
      B.Hom (σ a) (τ a) W (ha.trans (hσ a)) (ha.trans (hτ a)) := B.res ha (θ a)
  let α' (a b : κ) {W : Opens X} (ha : W ≤ V a) (hb : W ≤ V b) :
      B.Hom (σ a) (σ b) W (ha.trans (hσ a)) (hb.trans (hσ b)) := tr α a b ha hb
  let h : CechCochain V G 1 := fun x ↦
    B.diff (B.comp (θ' (x 0) (cechOpen_le V x 0)) (β x))
      (B.comp (α x) (θ' (x 1) (cechOpen_le V x 1)))
  have hh (x : Fin 2 → κ) : B.comp (θ' (x 0) (cechOpen_le V x 0)) (B.act (h x) (β x)) =
      B.comp (α x) (θ' (x 1) (cechOpen_le V x 1)) := by
    rw [B.act_comp, B.act_diff]
  refine ⟨h, ?_⟩
  set β' : (B.reindex τ V hτ).Transitions := fun x ↦ (B.reindex τ V hτ).act (h x) (β x) with hβ'
  let b' (a b : κ) {W : Opens X} (ha : W ≤ V a) (hb : W ≤ V b) :
      B.Hom (τ a) (τ b) W (ha.trans (hτ a)) (hb.trans (hτ b)) := tr β' a b ha hb
  have key (a b : κ) {W : Opens X} (ha : W ≤ V a) (hb : W ≤ V b) :
      B.comp (θ' a ha) (b' a b ha hb) = B.comp (α' a b ha hb) (θ' b hb) := by
    have e := congrArg (B.res (le_cechOpen_pair ha hb)) (hh ![a, b])
    exact (congrArg (fun z ↦ B.comp z (b' a b ha hb)) (B.res_res _ _ _)).symm.trans
      ((B.res_comp _ _ _).symm.trans (e.trans ((B.res_comp _ _ _).trans
        (congrArg (B.comp (α' a b ha hb)) (B.res_res _ _ _)))))
  funext x
  have h0 := cechOpen_le V x 0
  have h1 := cechOpen_le V x 1
  have h2 := cechOpen_le V x 2
  have eα : B.act (cocycle α x) (B.comp (α' _ _ h0 h1) (α' _ _ h1 h2)) = α' _ _ h0 h2 :=
    act_cocycleAt α (x 0) (x 1) (x 2) h0 h1 h2
  have eβ : B.act (cocycle β' x) (B.comp (b' _ _ h0 h1) (b' _ _ h1 h2)) = b' _ _ h0 h2 :=
    act_cocycleAt β' (x 0) (x 1) (x 2) h0 h1 h2
  refine B.act_injective (B.comp (B.comp (α' _ _ h0 h1) (α' _ _ h1 h2)) (θ' _ h2)) ?_
  dsimp only
  have e1 : B.act (cocycle α x) (B.comp (B.comp (α' _ _ h0 h1) (α' _ _ h1 h2)) (θ' _ h2)) =
      B.comp (α' _ _ h0 h2) (θ' _ h2) := by rw [← B.comp_act, eα]
  have e2 : B.comp (B.comp (α' _ _ h0 h1) (α' _ _ h1 h2)) (θ' _ h2) =
      B.comp (θ' _ h0) (B.comp (b' _ _ h0 h1) (b' _ _ h1 h2)) := by
    rw [B.comp_assoc, ← key, ← B.comp_assoc, ← key, B.comp_assoc]
  rw [e1, e2, ← B.act_comp, eβ, key]

end Change

section ObstructionClass

variable {X : TopCat.{u}}
  {F : CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}}
  [HasExt.{w₃} (CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})]
  {J : Type w} {U : J → Opens X} {B : CechBand.{t} U F.obj} {W : Opens X}

/-- The class in `H²(W, F)` of the cocycle `f_{ijk}` (formula (3) of III.6.3) of transition
isomorphisms between the members of a family of local objects over a cover of `W`. -/
noncomputable def obstructionClass (α : B.Transitions) (hW : ⨆ i, U i = W) : F.H' 2 W :=
  cechTwoToH' F U hW ⟨cocycle α, mem_cechCocycles_iff.mpr (cechD_cocycle α)⟩

/-- The class does not depend on the transition isomorphisms. -/
lemma obstructionClass_act (α : B.Transitions) (hW : ⨆ i, U i = W) (h : CechCochain U F.obj 1) :
    obstructionClass (fun x ↦ B.act (h x) (α x)) hW = obstructionClass α hW := by
  refine cechTwoToH'_eq_of_sub_mem F U hW (mem_cechCoboundaries_iff.mpr ⟨-h, ?_⟩)
  change _ = cocycle (fun x ↦ B.act (h x) (α x)) - cocycle α
  rw [cocycle_act, map_neg, sub_sub_cancel_left]

/-- The class does not depend on the transition isomorphisms. -/
theorem obstructionClass_eq (α β : B.Transitions) (hW : ⨆ i, U i = W) :
    obstructionClass α hW = obstructionClass β hW := by
  have hα : α = fun x ↦ B.act (B.diff (β x) (α x)) (β x) :=
    funext fun x ↦ (B.act_diff (β x) (α x)).symm
  rw [hα]
  exact obstructionClass_act β hW fun x ↦ B.diff (β x) (α x)

/-- The class of `α` is the class of its restriction to a finer cover of `W`. -/
lemma obstructionClass_refine (α : B.Transitions) (hW : ⨆ i, U i = W) {κ : Type w₁} (τ : κ → J)
    (V : κ → Opens X) (hV : ∀ k, V k ≤ U (τ k)) (hVW : ⨆ k, V k = W) :
    obstructionClass (α.refine τ V hV) hVW = obstructionClass α hW := by
  rw [obstructionClass, obstructionClass, ← cechTwoToH'_cechCocyclesRefine F U hW τ hV hVW]
  congr 1
  exact Subtype.ext (cocycle_refine α τ V hV)

/-- Two families of objects over the same cover that are isomorphic over the members of the cover
have the same class. -/
lemma obstructionClass_eq_of_hom (B : CechBand.{t} U F.obj) {κ : Type w₁} {V : κ → Opens X}
    {σ τ : κ → J} {hσ : ∀ k, V k ≤ U (σ k)} {hτ : ∀ k, V k ≤ U (τ k)}
    (α : (B.reindex σ V hσ).Transitions) (β : (B.reindex τ V hτ).Transitions)
    (θ : ∀ k, B.Hom (σ k) (τ k) (V k) (hσ k) (hτ k)) (hVW : ⨆ k, V k = W) :
    obstructionClass α hVW = obstructionClass β hVW := by
  obtain ⟨h, hh⟩ := exists_cocycle_act_eq B α β θ
  rw [← obstructionClass_act β hVW h]
  exact congrArg (cechTwoToH' F V hVW) (Subtype.ext hh)

/-- III.6.3, "the cohomology class thus obtained does not depend on the covering considered": two
families of objects over two covers of `W`, with isomorphisms over the intersections of the members
of the first with those of the second, have the same class. -/
theorem obstructionClass_reindex_eq (B : CechBand.{t} U F.obj) {κ₁ : Type w₁} {κ₂ : Type w₂}
    {V₁ : κ₁ → Opens X} {V₂ : κ₂ → Opens X} {τ₁ : κ₁ → J} {τ₂ : κ₂ → J}
    {h₁ : ∀ k, V₁ k ≤ U (τ₁ k)} {h₂ : ∀ k, V₂ k ≤ U (τ₂ k)}
    (α₁ : (B.reindex τ₁ V₁ h₁).Transitions) (α₂ : (B.reindex τ₂ V₂ h₂).Transitions)
    (hV₁ : ⨆ k, V₁ k = W) (hV₂ : ⨆ k, V₂ k = W)
    (hθ : ∀ k l, Nonempty (B.Hom (τ₁ k) (τ₂ l) (V₁ k ⊓ V₂ l) (inf_le_left.trans (h₁ k))
      (inf_le_right.trans (h₂ l)))) :
    obstructionClass α₁ hV₁ = obstructionClass α₂ hV₂ := by
  let V : κ₁ × κ₂ → Opens X := fun p ↦ V₁ p.1 ⊓ V₂ p.2
  have hV : ⨆ p, V p = W := by
    rw [iSup_prod]
    simp only [V, ← inf_iSup_eq, hV₂]
    rw [← iSup_inf_eq, hV₁, inf_idem]
  rw [← obstructionClass_refine α₁ hV₁ Prod.fst V (fun _ ↦ inf_le_left) hV,
    ← obstructionClass_refine α₂ hV₂ Prod.snd V (fun _ ↦ inf_le_right) hV]
  exact obstructionClass_eq_of_hom B (σ := τ₁ ∘ Prod.fst) (τ := τ₂ ∘ Prod.snd)
    (hσ := fun p ↦ inf_le_left.trans (h₁ p.1)) (hτ := fun p ↦ inf_le_right.trans (h₂ p.2))
    (α₁.refine Prod.fst V fun _ ↦ inf_le_left) (α₂.refine Prod.snd V fun _ ↦ inf_le_right)
    (fun p ↦ (hθ p.1 p.2).some) hV

/-- III.6.3, formal part: if `H¹(Uᵢ, F) = 0` for the members of the cover, the class vanishes iff
there are transition isomorphisms satisfying the cocycle condition. -/
theorem obstructionClass_eq_zero_iff (α : B.Transitions) (hW : ⨆ i, U i = W)
    (hU : ∀ i, Subsingleton (F.H' 1 (U i))) :
    obstructionClass α hW = 0 ↔ ∃ β : B.Transitions, CocycleCondition β := by
  rw [obstructionClass, cechTwoToH'_eq_zero_iff F U hW hU, exists_cocycleCondition_iff α]
  exact mem_cechCoboundaries_iff

/-- The class vanishes when there are transition isomorphisms satisfying the cocycle condition
(no condition on the cover). -/
lemma obstructionClass_eq_zero_of_cocycleCondition (α : B.Transitions) (hW : ⨆ i, U i = W)
    {β : B.Transitions} (hβ : CocycleCondition β) : obstructionClass α hW = 0 :=
  cechTwoToH'_eq_zero_of_mem F U hW _
    (mem_cechCoboundaries_iff.mpr (exists_cechD_eq_of_cocycleCondition α hβ))

/-- III.6.3, necessity: if some object `s`, given over an open containing `W`, is isomorphic to each
member of the family over the corresponding member of the cover of `W`, the class vanishes. (`s` is
assumed to have an isomorphism to itself over `W`.) -/
theorem obstructionClass_eq_zero (B : CechBand.{t} U F.obj) {κ : Type w₁} {V : κ → Opens X}
    {τ : κ → J} {hτ : ∀ k, V k ≤ U (τ k)} (α : (B.reindex τ V hτ).Transitions)
    (hVW : ⨆ k, V k = W) (s : J) (hs : W ≤ U s) (e : B.Hom s s W hs hs)
    (θ : ∀ k, B.Hom s (τ k) (V k) ((le_iSup V k).trans (hVW.le.trans hs)) (hτ k)) :
    obstructionClass α hVW = 0 := by
  -- an idempotent isomorphism of `s`
  obtain ⟨e', he'⟩ : ∃ e' : B.Hom s s W hs hs, B.comp e' e' = e' := by
    refine ⟨B.act (-B.diff e (B.comp e e)) e, ?_⟩
    rw [B.comp_act_act]
    nth_rw 3 [← B.act_diff e (B.comp e e)]
    rw [← B.act_add]
    congr 1
    abel
  have hV (k : κ) : V k ≤ W := (le_iSup V k).trans hVW.le
  let β : (B.reindex (fun _ : κ ↦ s) V fun k ↦ (hV k).trans hs).Transitions := fun x ↦
    B.res ((cechOpen_le V x 0).trans (hV _)) e'
  have hβ : CocycleCondition β := by
    intro a b c O ha hb hc
    have htr (a b : κ) (ha : O ≤ V a) (hb : O ≤ V b) :
        tr β a b ha hb = B.res (ha.trans (hV a)) e' := B.res_res _ _ _
    rw [htr, htr, htr]
    exact (B.res_comp _ _ _).symm.trans (congrArg _ he')
  rw [← obstructionClass_eq_zero_of_cocycleCondition β hVW hβ]
  exact (obstructionClass_eq_of_hom B (σ := fun _ : κ ↦ s) (τ := τ) β α θ hVW).symm

end ObstructionClass

section DifferenceClass

variable {X : TopCat.{u}}
  {F : CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}}
  [HasExt.{w₃} (CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})]
  {J : Type w} {U : J → Opens X} (B : CechBand.{t} U F.obj) {W : Opens X}
  {s s' : J} {hs : W ≤ U s} {hs' : W ≤ U s'}

/-- A family of isomorphisms between two objects given over `W`, over the members of a family of
opens contained in `W`. -/
abbrev LocalIsos {κ : Type w₁} (V : κ → Opens X) (hV : ∀ k, V k ≤ W) (hs : W ≤ U s)
    (hs' : W ≤ U s') :=
  ∀ k, B.Hom s s' (V k) ((hV k).trans hs) ((hV k).trans hs')

variable {B} {κ : Type w₁} {V : κ → Opens X} {hV : ∀ k, V k ≤ W}

/-- Correction of local isomorphisms by sections of the band. -/
def actIsos (h : ∀ k, F.obj.obj (op (V k))) (φ : LocalIsos B V hV hs hs') :
    LocalIsos B V hV hs hs' :=
  fun k ↦ B.act (h k) (φ k)

/-- Composition of local isomorphisms. -/
def compIsos {s'' : J} {hs'' : W ≤ U s''} (φ : LocalIsos B V hV hs hs')
    (ψ : LocalIsos B V hV hs' hs'') : LocalIsos B V hV hs hs'' :=
  fun k ↦ B.comp (φ k) (ψ k)

/-- Restriction of local isomorphisms to a finer family of opens. -/
def refineIsos {κ' : Type w₂} (τ : κ' → κ) (V' : κ' → Opens X) (hV' : ∀ k, V' k ≤ V (τ k))
    (φ : LocalIsos B V hV hs hs') :
    LocalIsos B V' (fun k ↦ (hV' k).trans (hV (τ k))) hs hs' :=
  fun k ↦ B.res (hV' k) (φ (τ k))

/-- The `1`-cochain `φ_l - φ_k` of a family of local isomorphisms. -/
noncomputable def differenceCochain (φ : LocalIsos B V hV hs hs') : CechCochain V F.obj 1 :=
  fun x ↦ B.diff (B.res (cechOpen_le V x 0) (φ (x 0))) (B.res (cechOpen_le V x 1) (φ (x 1)))

omit [HasExt.{w₃} (CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})] in
lemma act_differenceCochain (φ : LocalIsos B V hV hs hs') (a b : κ) {V' : Opens X} (ha : V' ≤ V a)
    (hb : V' ≤ V b) : B.act (gr (differenceCochain φ) a b ha hb) (B.res ha (φ a)) =
      B.res hb (φ b) := by
  have h := congrArg (B.res (le_cechOpen_pair ha hb))
    (B.act_diff (B.res (cechOpen_le V ![a, b] 0) (φ a)) (B.res (cechOpen_le V ![a, b] 1) (φ b)))
  rw [B.res_act] at h
  exact (congrArg (B.act _) (B.res_res _ _ _)).symm.trans (h.trans (B.res_res _ _ _))

omit [HasExt.{w₃} (CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})] in
lemma eq_gr_differenceCochain (φ : LocalIsos B V hV hs hs') (a b : κ) {V' : Opens X}
    (ha : V' ≤ V a) (hb : V' ≤ V b) {g : F.obj.obj (op V')}
    (hg : B.act g (B.res ha (φ a)) = B.res hb (φ b)) : g = gr (differenceCochain φ) a b ha hb :=
  B.act_injective _ (hg.trans (act_differenceCochain φ a b ha hb).symm)

omit [HasExt.{w₃} (CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})] in
lemma differenceCochain_apply (φ : LocalIsos B V hV hs hs') (x : Fin 2 → κ) :
    differenceCochain φ x = gr (differenceCochain φ) (x 0) (x 1) (cechOpen_le V x 0)
      (cechOpen_le V x 1) :=
  eq_gr_differenceCochain φ _ _ _ _ (B.act_diff _ _)

omit [HasExt.{w₃} (CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})] in
lemma cechD_differenceCochain (φ : LocalIsos B V hV hs hs') :
    cechD V F.obj 1 (differenceCochain φ) = 0 := by
  funext x
  have h0 := cechOpen_le V x 0
  have h1 := cechOpen_le V x 1
  have h2 := cechOpen_le V x 2
  have e : gr (differenceCochain φ) (x 1) (x 2) h1 h2 + gr (differenceCochain φ) (x 0) (x 1) h0 h1 =
      gr (differenceCochain φ) (x 0) (x 2) h0 h2 := by
    refine eq_gr_differenceCochain φ _ _ _ _ ?_
    rw [B.act_add, act_differenceCochain, act_differenceCochain]
  rw [cechD_one_apply, ← e, Pi.zero_apply]
  abel

/-- The class in `H¹(W, F)` of a family of isomorphisms between two objects over the members of a
cover of `W`. -/
noncomputable def differenceClass (φ : LocalIsos B V hV hs hs') (hVW : ⨆ k, V k = W) : F.H' 1 W :=
  cechOneToH' F V hVW ⟨differenceCochain φ, mem_cechCocycles_iff.mpr (cechD_differenceCochain φ)⟩

omit [HasExt.{w₃} (CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})] in
/-- Correcting the local isomorphisms by a `0`-cochain changes the `1`-cochain by its coboundary. -/
lemma differenceCochain_act (φ : LocalIsos B V hV hs hs') (h : ∀ k, F.obj.obj (op (V k))) :
    differenceCochain (actIsos h φ) = differenceCochain φ +
      cechD V F.obj 0 (fun x ↦ F.obj.map (homOfLE (cechOpen_le V x 0)).op (h (x 0))) := by
  funext x
  refine (B.eq_diff ?_).symm
  have h0 := cechOpen_le V x 0
  have h1 := cechOpen_le V x 1
  have hd : cechD V F.obj 0 (fun x ↦ F.obj.map (homOfLE (cechOpen_le V x 0)).op (h (x 0))) x =
      F.obj.map (homOfLE h1).op (h (x 1)) - F.obj.map (homOfLE h0).op (h (x 0)) := by
    rw [cechD_apply, Fin.sum_univ_two, map_map_apply, map_map_apply]
    simp only [Fin.val_zero, Fin.val_one, pow_zero, one_smul, pow_one, neg_smul]
    exact (sub_eq_add_neg _ _).symm
  have e0 : B.res h0 (actIsos h φ (x 0)) =
      B.act (F.obj.map (homOfLE h0).op (h (x 0))) (B.res h0 (φ (x 0))) := B.res_act _ _ _
  have e1 : B.res h1 (actIsos h φ (x 1)) =
      B.act (F.obj.map (homOfLE h1).op (h (x 1))) (B.res h1 (φ (x 1))) := B.res_act _ _ _
  rw [Pi.add_apply, hd, e0, e1, ← B.act_add,
    show differenceCochain φ x + (F.obj.map (homOfLE h1).op (h (x 1)) -
      F.obj.map (homOfLE h0).op (h (x 0))) + F.obj.map (homOfLE h0).op (h (x 0)) =
      F.obj.map (homOfLE h1).op (h (x 1)) + differenceCochain φ x by abel, B.act_add]
  exact congrArg _ (B.act_diff _ _)

/-- The class does not depend on the local isomorphisms. -/
lemma differenceClass_act (φ : LocalIsos B V hV hs hs') (hVW : ⨆ k, V k = W)
    (h : ∀ k, F.obj.obj (op (V k))) :
    differenceClass (actIsos h φ) hVW = differenceClass φ hVW := by
  rw [← sub_eq_zero, differenceClass, differenceClass, ← map_sub, cechOneToH'_eq_zero_iff]
  refine mem_cechCoboundaries_iff.mpr
    ⟨fun x ↦ F.obj.map (homOfLE (cechOpen_le V x 0)).op (h (x 0)), ?_⟩
  exact (add_sub_cancel_left _ _).symm.trans
    (congrArg (· - differenceCochain φ) (differenceCochain_act φ h).symm)

/-- The class of the restriction to a finer cover. -/
lemma differenceClass_refine (φ : LocalIsos B V hV hs hs') (hVW : ⨆ k, V k = W) {κ' : Type w₂}
    (τ : κ' → κ) (V' : κ' → Opens X) (hV' : ∀ k, V' k ≤ V (τ k)) (hVW' : ⨆ k, V' k = W) :
    differenceClass (refineIsos τ V' hV' φ) hVW' = differenceClass φ hVW := by
  rw [differenceClass, differenceClass, ← cechOneToH'_cechCocyclesRefine F V hVW τ hV' hVW']
  congr 1
  refine Subtype.ext (funext fun x ↦ ?_)
  refine B.act_injective _ ((B.act_diff _ _).trans ?_)
  have h := congrArg (B.res (cechOpen_le_cechOpen_comp τ hV' x))
    (B.act_diff (B.res (cechOpen_le V (τ ∘ x) 0) (φ (τ (x 0))))
      (B.res (cechOpen_le V (τ ∘ x) 1) (φ (τ (x 1)))))
  rw [B.res_act] at h
  exact (B.res_res _ _ _).trans ((B.res_res _ _ _).symm.trans (h.symm.trans
    (congrArg (B.act _) ((B.res_res _ _ _).trans (B.res_res _ _ _).symm))))

/-- III.6.3: the class does not depend on the cover and the local isomorphisms. -/
theorem differenceClass_eq {κ' : Type w₂} {V' : κ' → Opens X} {hV' : ∀ k, V' k ≤ W}
    (φ : LocalIsos B V hV hs hs') (φ' : LocalIsos B V' hV' hs hs') (hVW : ⨆ k, V k = W)
    (hVW' : ⨆ k, V' k = W) : differenceClass φ hVW = differenceClass φ' hVW' := by
  let V'' : κ × κ' → Opens X := fun p ↦ V p.1 ⊓ V' p.2
  have hV'' : ⨆ p, V'' p = W := by
    rw [iSup_prod]
    simp only [V'', ← inf_iSup_eq, hVW']
    rw [← iSup_inf_eq, hVW, inf_idem]
  rw [← differenceClass_refine φ hVW Prod.fst V'' (fun _ ↦ inf_le_left) hV'',
    ← differenceClass_refine φ' hVW' Prod.snd V'' (fun _ ↦ inf_le_right) hV'']
  let ψ : LocalIsos B V'' (fun p ↦ inf_le_left.trans (hV p.1)) hs hs' :=
    fun p ↦ B.res inf_le_left (φ p.1)
  let ψ' : LocalIsos B V'' (fun p ↦ inf_le_left.trans (hV p.1)) hs hs' :=
    fun p ↦ B.res inf_le_right (φ' p.2)
  have hψ : ψ' = actIsos (fun p ↦ B.diff (ψ p) (ψ' p)) ψ :=
    funext fun p ↦ (B.act_diff _ _).symm
  change differenceClass ψ hV'' = differenceClass ψ' hV''
  rw [hψ, differenceClass_act]

/-- III.6.3: the class is additive for composition. -/
theorem differenceClass_comp {s'' : J} {hs'' : W ≤ U s''} (φ : LocalIsos B V hV hs hs')
    (ψ : LocalIsos B V hV hs' hs'') (hVW : ⨆ k, V k = W) :
    differenceClass (compIsos φ ψ) hVW = differenceClass φ hVW + differenceClass ψ hVW := by
  rw [differenceClass, differenceClass, differenceClass, ← map_add]
  congr 1
  refine Subtype.ext (funext fun x ↦ ?_)
  refine (B.eq_diff ?_).symm
  refine (congrArg (B.act _) (B.res_comp _ _ _)).trans ((B.comp_act_act _ _ _ _).symm.trans ?_)
  exact (congrArg₂ B.comp (B.act_diff _ _) (B.act_diff _ _)).trans (B.res_comp _ _ _).symm

/-- III.6.3: the class vanishes iff the local isomorphisms can be corrected so as to agree on the
overlaps. -/
theorem differenceClass_eq_zero_iff (φ : LocalIsos B V hV hs hs') (hVW : ⨆ k, V k = W) :
    differenceClass φ hVW = 0 ↔ ∃ ψ : LocalIsos B V hV hs hs',
      ∀ (a b : κ) {V' : Opens X} (ha : V' ≤ V a) (hb : V' ≤ V b),
        B.res ha (ψ a) = B.res hb (ψ b) := by
  constructor
  · intro h
    rw [differenceClass, cechOneToH'_eq_zero_iff] at h
    obtain ⟨c, hc⟩ := mem_cechCoboundaries_iff.mp h
    let h' : ∀ k, F.obj.obj (op (V k)) := fun k ↦
      F.obj.map (homOfLE (cechOpen_const V k).ge).op (c fun _ ↦ k)
    have hc' : c = fun x ↦ F.obj.map (homOfLE (cechOpen_le V x 0)).op (h' (x 0)) := by
      funext x
      obtain ⟨k, rfl⟩ : ∃ k, x = fun _ ↦ k :=
        ⟨x 0, funext fun i ↦ congrArg x (Fin.fin_one_eq_zero i)⟩
      exact ((map_map_apply F.obj _ _ _).trans (map_homOfLE_self_apply _ _ _)).symm
    have hd : differenceCochain (actIsos (fun k ↦ -h' k) φ) = 0 := by
      rw [differenceCochain_act, ← show cechD V F.obj 0 c = differenceCochain φ from hc, ← map_add]
      refine (congrArg _ ?_).trans (map_zero _)
      rw [hc']
      funext x
      simp only [Pi.add_apply, Pi.zero_apply, map_neg, add_neg_cancel]
    refine ⟨actIsos (fun k ↦ -h' k) φ, fun a b V' ha hb ↦ ?_⟩
    rw [← act_differenceCochain (actIsos (fun k ↦ -h' k) φ) a b ha hb, hd]
    exact ((congrArg (fun g ↦ B.act g _) (map_zero _)).trans (B.act_zero _)).symm
  · rintro ⟨ψ, hψ⟩
    rw [differenceClass_eq φ ψ hVW hVW]
    have h0 : differenceCochain ψ = 0 := by
      funext x
      refine (B.eq_diff ?_).symm
      rw [Pi.zero_apply, B.act_zero]
      exact hψ _ _ _ _
    rw [differenceClass, cechOneToH'_eq_zero_iff]
    exact mem_cechCoboundaries_iff.mpr ⟨0, (map_zero _).trans h0.symm⟩

/-- Local isomorphisms whose `1`-cochain is `-g` have class minus the class of `g`. -/
lemma differenceClass_eq_neg (φ : LocalIsos B V hV hs hs') (hVW : ⨆ k, V k = W)
    {g : CechCochain V F.obj 1} (hg : g ∈ cechCocycles V F.obj 1)
    (hφ : differenceCochain φ = -g) :
    differenceClass φ hVW = -cechOneToH' F V hVW ⟨g, hg⟩ := by
  rw [← map_neg]
  exact congrArg (cechOneToH' F V hVW) (Subtype.ext hφ)

end DifferenceClass

end CechBand

end SGA.SGA1.ExposeIII
