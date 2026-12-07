/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeIII.LiftObstruction

/-!
# The smooth lifts form a torsor under `H¹` (III.6.3, second half)

Let `t : S ⟶ S'` be a first order thickening, `f : X ⟶ S` smooth and
`𝒢 = ℋom(Ω_{X/S}, f^*𝒞_{S/S'})` (`liftBandModule f t`).

* `SmoothLift f t`, `SmoothLiftClasses f t`: the smooth lifts of `X` to `S'`, and the set of their
  isomorphism classes (isomorphisms over `S'` inducing the identity on `X`).
* `liftDifference hst A B ∈ H¹(X, 𝒢)`: the class of the cocycle `φ_l - φ_k`, where the `φ_k` are
  isomorphisms from `A` to `B` over the members of an affine cover. It depends on no choice
  (`differenceClass_eq_liftDifference`), it is additive (`liftDifference_add`), it vanishes iff `A`
  and `B` are isomorphic (`liftDifference_eq_zero_iff`), and it takes every value
  (`exists_liftDifference_eq`).
* `smoothLiftClassesAddTorsor`: so if a lift exists, the set of isomorphism classes of lifts is a
  principal homogeneous space under `H¹(X, 𝒢)`.

Nothing is assumed on `X` besides smoothness over `S` (the lifts are compared over single affine
opens, and only their intersections with an affine cover matter).
-/

universe w u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace
open Stacks.Thickenings

/-- A principal homogeneous space from a difference function: `δ a b` is the element carrying `a` to
`b`. -/
@[implicit_reducible]
noncomputable def AddTorsor.ofDifference {G P : Type*} [AddCommGroup G] [Nonempty P]
    (δ : P → P → G) (hadd : ∀ a b c, δ a b + δ b c = δ a c) (hzero : ∀ a b, δ a b = 0 ↔ a = b)
    (hsurj : ∀ a g, ∃ b, δ a b = g) : AddTorsor G P where
  vadd g a := (hsurj a g).choose
  vsub b a := δ a b
  nonempty := inferInstance
  zero_vadd a := ((hzero _ _).mp (hsurj a 0).choose_spec).symm
  add_vadd g g' a := by
    have hinj (a b c : P) (h : δ a b = δ a c) : b = c := by
      rw [← hzero, ← add_right_inj (δ a b), hadd, add_zero, h]
    refine hinj a _ _ ?_
    have h₁ := (hsurj a (g + g')).choose_spec
    have h₂ := (hsurj a g').choose_spec
    have h₃ := (hsurj (hsurj a g').choose g).choose_spec
    refine h₁.trans ?_
    rw [← hadd a (hsurj a g').choose, h₂]
    exact (add_comm _ _).trans (congrArg (g' + ·) h₃.symm)
  vsub_vadd' a b := by
    have hinj (a b c : P) (h : δ a b = δ a c) : b = c := by
      rw [← hzero, ← add_right_inj (δ a b), hadd, add_zero, h]
    exact hinj b _ _ (hsurj b (δ b a)).choose_spec
  vadd_vsub' g a := (hsurj a g).choose_spec

namespace SGA.SGA1.ExposeIII

variable {X S S' : Scheme.{u}} {t : S ⟶ S'} [IsClosedImmersion t] (hst : t.ker ^ 2 = ⊥)
  {f : X ⟶ S}

section Iso

variable {Z : Scheme.{u}} {g : Z ⟶ S}

omit [IsClosedImmersion t] in
/-- The inverse of an isomorphism of flat lifts. -/
def isoSymm {A B : FlatDeformation t g} (φ : FlatDeformation.Iso A B) :
    FlatDeformation.Iso B A where
  e := φ.e.symm
  comm_i := by
    rw [CategoryTheory.Iso.symm_hom, ← φ.comm_i, Category.assoc, φ.e.hom_inv_id, Category.comp_id]
  comm_f' := by rw [CategoryTheory.Iso.symm_hom, Iso.inv_comp_eq, φ.comm_f']

omit [IsClosedImmersion t] in
lemma isoComp_isoSymm_assoc {A B C : FlatDeformation t g} (φ : FlatDeformation.Iso A B)
    (ψ : FlatDeformation.Iso B C) : isoComp (isoSymm φ) (isoComp φ ψ) = ψ :=
  flatDeformationIso_ext (φ.e.inv_hom_id_assoc _)

end Iso

/-- The smooth lifts of a smooth `S`-scheme `X` to `S'`. -/
abbrev SmoothLift {X S S' : Scheme.{u}} (f : X ⟶ S) (t : S ⟶ S') : Type (u + 1) :=
  {A : FlatDeformation t f // Smooth A.f'}

/-- Isomorphism of smooth lifts (over `S'`, inducing the identity on `X`). -/
def smoothLiftSetoid {X S S' : Scheme.{u}} (f : X ⟶ S) (t : S ⟶ S') : Setoid (SmoothLift f t) :=
  (FlatDeformation.setoid t f).comap Subtype.val

/-- The isomorphism classes of smooth lifts of `X` to `S'` (III.6.3). -/
abbrev SmoothLiftClasses {X S S' : Scheme.{u}} (f : X ⟶ S) (t : S ⟶ S') : Type (u + 1) :=
  Quotient (smoothLiftSetoid f t)

namespace SmoothLift

/-- A smooth lift of `X` as an object of the local category. -/
noncomputable abbrev index (A : SmoothLift f t) : LocalLiftIndex f t :=
  ⟨⊤, atTop A.1⟩

instance (A : SmoothLift f t) : Smooth A.index.2.f' := A.2

lemma iSup_affineOpens (X : Scheme.{u}) : ⨆ k : X.affineOpens, k.1 = (⊤ : X.Opens) :=
  iSup_affineOpens_eq_top X

/-- Isomorphisms between two smooth lifts over the affine opens of `X` (III.6.8). -/
noncomputable def localIsos (A B : SmoothLift f t) :
    CechBand.LocalIsos (localLiftBand hst f) (W := ⊤) (s := A.index) (s' := B.index)
      (fun k : X.affineOpens ↦ k.1) (fun _ ↦ le_top) le_rfl le_rfl :=
  fun k ↦ (nonempty_hom_of_isAffineOpen hst A.index B.index le_top le_top k.2).some

end SmoothLift

open SmoothLift

/-- III.6.3: the difference of two smooth lifts of `X`, in `H¹(X, 𝒢)`. -/
noncomputable def liftDifference (A B : SmoothLift f t) : (liftBandModule f t).H 1 :=
  CechBand.differenceClass (F := (liftBandModule f t).toAbSheaf) (localIsos hst A B)
    (iSup_affineOpens X)

/-- III.6.3: the difference of two smooth lifts can be computed with any cover and any
isomorphisms over its members. -/
theorem differenceClass_eq_liftDifference (A B : SmoothLift f t) {κ : Type w} {V : κ → X.Opens}
    {hV : ∀ k, V k ≤ ⊤} (φ : CechBand.LocalIsos (localLiftBand hst f) (s := A.index)
      (s' := B.index) V hV le_rfl le_rfl) (hVW : ⨆ k, V k = ⊤) :
    CechBand.differenceClass (F := (liftBandModule f t).toAbSheaf) φ hVW = liftDifference hst A B :=
  CechBand.differenceClass_eq φ _ hVW _

/-- III.6.3: the difference is additive. -/
theorem liftDifference_add (A B C : SmoothLift f t) :
    liftDifference hst A B + liftDifference hst B C = liftDifference hst A C := by
  rw [← differenceClass_eq_liftDifference hst A C
    (CechBand.compIsos (localIsos hst A B) (localIsos hst B C)) (iSup_affineOpens X)]
  exact (CechBand.differenceClass_comp _ _ _).symm

/-- The difference of two isomorphic lifts vanishes. -/
lemma liftDifference_eq_zero_of_iso (A B : SmoothLift f t) (e : FlatDeformation.Iso A.1 B.1) :
    liftDifference hst A B = 0 := by
  have he : ((⊤ : X.Opens).ι ≫ A.1.i) ≫ e.e.hom = X.homOfLE le_rfl ≫ (⊤ : X.Opens).ι ≫ B.1.i := by
    rw [Category.assoc, e.comm_i, Scheme.homOfLE_rfl, Category.id_comp]
  obtain ⟨φ, -⟩ := exists_iso_of_chart hst (fun j : LocalLiftIndex f t ↦ j.2) (a := A.index)
    (b := B.index) le_rfl e.e.hom (hc := e.comm_f') he le_rfl
  let ψ : CechBand.LocalIsos (localLiftBand hst f) (W := ⊤) (s := A.index) (s' := B.index)
      (fun _ : PUnit.{1} ↦ ⊤) (fun _ ↦ le_top) le_rfl le_rfl := fun _ ↦ φ
  rw [← differenceClass_eq_liftDifference hst A B ψ iSup_const,
    CechBand.differenceClass_eq_zero_iff]
  exact ⟨ψ, fun _ _ _ _ _ ↦ rfl⟩

/-- Local isomorphisms that agree on the overlaps give a morphism of lifts. -/
lemma exists_hom_of_liftDifference_eq_zero (A B : SmoothLift f t)
    (h : liftDifference hst A B = 0) :
    ∃ g : A.1.X' ⟶ B.1.X', g ≫ B.1.f' = A.1.f' ∧ A.1.i ≫ g = B.1.i := by
  have key (g : A.1.X' ⟶ B.1.X')
      (hg : ((⊤ : X.Opens).ι ≫ A.1.i) ≫ g = X.homOfLE le_rfl ≫ (⊤ : X.Opens).ι ≫ B.1.i) :
      A.1.i ≫ g = B.1.i := by
    rw [Scheme.homOfLE_rfl, Category.id_comp, Category.assoc] at hg
    exact (cancel_epi X.topIso.hom).mp hg
  obtain ⟨ψ, hψ⟩ := (CechBand.differenceClass_eq_zero_iff (F := (liftBandModule f t).toAbSheaf)
    (localIsos hst A B) (iSup_affineOpens X)).mp h
  obtain ⟨g, hg₁, hg₂⟩ := exists_hom_of_compatible hst (fun j : LocalLiftIndex f t ↦ j.2)
    (a := A.index) (b := B.index) le_rfl (V := fun k : X.affineOpens ↦ k.1) (fun _ ↦ le_top)
    (iSup_affineOpens X).ge ψ fun k l W hk hl ↦ hψ k l hk hl
  exact ⟨g, hg₁, key g hg₂⟩

/-- III.6.3: the difference of two lifts vanishes if and only if they are isomorphic (over `S'`,
inducing the identity on `X`). -/
theorem liftDifference_eq_zero_iff (A B : SmoothLift f t) :
    liftDifference hst A B = 0 ↔ Nonempty (FlatDeformation.Iso A.1 B.1) := by
  refine ⟨fun h ↦ ?_, fun ⟨e⟩ ↦ liftDifference_eq_zero_of_iso hst A B e⟩
  have h' : liftDifference hst B A = 0 := by
    have hAA : liftDifference hst A A = 0 := liftDifference_eq_zero_of_iso hst A A
      ⟨CategoryTheory.Iso.refl _, Category.comp_id _, Category.id_comp _⟩
    rw [← hAA, ← liftDifference_add hst A B A, h, zero_add]
  obtain ⟨g, g₁, g₂⟩ := exists_hom_of_liftDifference_eq_zero hst A B h
  obtain ⟨k, k₁, k₂⟩ := exists_hom_of_liftDifference_eq_zero hst B A h'
  exact nonempty_iso_of_hom_of_hom hst g g₁ g₂ k k₁ k₂

section Glue

/-- A chart of a glued lift restricted to a smaller open. -/
lemma isoRestrict_chart {J : Type*} {U : J → X.Opens} (D : ∀ j, FlatDeformation t ((U j).ι ≫ f))
    {a b : J} {O W : X.Opens} {ha : O ≤ U a} {hb : O ≤ U b} (h : W ≤ O)
    (φ : FlatDeformation.Iso (localLift hst D ha) (localLift hst D hb)) (c : (D a).X' ⟶ (D b).X')
    (hφ : φ.e.hom ≫ (localOpen hst D hb).ι = (localOpen hst D ha).ι ≫ c) :
    (isoRestrict hst D h φ).e.hom ≫ (localOpen hst D (h.trans hb)).ι =
      (localOpen hst D (h.trans ha)).ι ≫ c := by
  calc (isoRestrict hst D h φ).e.hom ≫ (localOpen hst D (h.trans hb)).ι
      = ((isoRestrict hst D h φ).e.hom ≫ localIncl hst D hb h) ≫ (localOpen hst D hb).ι := by
        rw [Category.assoc, Scheme.homOfLE_ι]
    _ = localIncl hst D ha h ≫ φ.e.hom ≫ (localOpen hst D hb).ι := by
        rw [isoRestrict_e_hom_comp, Category.assoc]
    _ = (localOpen hst D (h.trans ha)).ι ≫ c := by
        rw [hφ, Scheme.homOfLE_ι_assoc]

/-- Two isomorphisms into an open of a lift are equal if they are equal in the lift. -/
lemma iso_ext_of_comp_ι {J : Type*} {U : J → X.Opens} (D : ∀ j, FlatDeformation t ((U j).ι ≫ f))
    {a b : J} {O : X.Opens} {ha : O ≤ U a} {hb : O ≤ U b}
    {φ ψ : FlatDeformation.Iso (localLift hst D ha) (localLift hst D hb)}
    (h : φ.e.hom ≫ (localOpen hst D hb).ι = ψ.e.hom ≫ (localOpen hst D hb).ι) : φ = ψ :=
  flatDeformationIso_ext ((cancel_mono _).mp h)

/-- Local lifts glued along transition isomorphisms satisfying the cocycle condition, in the local
category: the glued lift is isomorphic to the given ones, compatibly with the transition
isomorphisms. -/
theorem exists_gluedLift {κ : Type u} (D : κ → LocalLiftIndex f t) (hD : ⨆ k, (D k).1 = ⊤)
    {β : ((localLiftBand hst f).reindex D (fun k ↦ (D k).1) fun _ ↦ le_rfl).Transitions}
    (hβ : CechBand.CocycleCondition β) :
    ∃ (B : FlatDeformation t f) (ψ : ∀ k, FlatDeformation.Iso
        (localLift hst (fun j : LocalLiftIndex f t ↦ j.2) (i := D k) le_rfl)
        (localLift hst (fun j : LocalLiftIndex f t ↦ j.2) (i := ⟨⊤, atTop B⟩) le_top)),
      ((∀ k, Smooth (D k).2.f') → Smooth B.f') ∧
      ∀ (a b : κ) {W : X.Opens} (ha : W ≤ (D a).1) (hb : W ≤ (D b).1),
        (localLiftBand hst f).comp (CechBand.tr β a b ha hb)
          ((localLiftBand hst f).res hb (ψ b)) = (localLiftBand hst f).res ha (ψ a) := by
  obtain ⟨B, c, hc, hcf, hci, hcc⟩ := exists_flatDeformation_of_cocycleCondition hst
    (fun k ↦ (D k).2) (β := β) hβ hD
  have hci' (k : κ) : (D k).2.i ≫ c k = X.homOfLE le_top ≫ (⊤ : X.Opens).ι ≫ B.i :=
    (hci k).trans (X.homOfLE_ι_assoc (le_top : (D k).1 ≤ ⊤) B.i).symm
  have hψ (k : κ) := exists_iso_of_chart hst (fun j : LocalLiftIndex f t ↦ j.2)
    (a := D k) (b := ⟨⊤, atTop B⟩) le_top (c k) (hcf k) (hci' k) (V := (D k).1) le_rfl
  refine ⟨B, fun k ↦ (hψ k).choose, fun hs ↦ ?_, fun a b W ha hb ↦ ?_⟩
  · exact smooth_of_charts hD (fun k ↦ (D k).2) B (B.surjective hst).surj c hcf hci
  · refine iso_ext_of_comp_ι hst (fun j : LocalLiftIndex f t ↦ j.2) ?_
    have eb := isoRestrict_chart hst (fun j : LocalLiftIndex f t ↦ j.2) hb (hψ b).choose (c b)
      (hψ b).choose_spec
    have ea := isoRestrict_chart hst (fun j : LocalLiftIndex f t ↦ j.2) ha (hψ a).choose (c a)
      (hψ a).choose_spec
    refine Eq.trans ?_ ea.symm
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) eb).trans ?_)
    exact (Category.assoc _ _ _).symm.trans (hcc a b ha hb)

end Glue

section Twist

/-! Twisting a lift by a cocycle: every class in `H¹` is the difference of two lifts. -/

variable (A : SmoothLift f t) {κ : Type u} (V : κ → X.Opens)

/-- The restrictions of a lift to the members of an open cover, as objects of the local
category. -/
noncomputable abbrev restrictIndex (k : κ) : LocalLiftIndex f t :=
  ⟨V k, localLift hst (fun j : LocalLiftIndex f t ↦ j.2) (i := A.index) (le_top : V k ≤ ⊤)⟩

instance (k : κ) : Smooth (restrictIndex hst A V k).2.f' := by
  change Smooth ((localOpen hst (fun j : LocalLiftIndex f t ↦ j.2) (i := A.index)
    (le_top : V k ≤ ⊤)).ι ≫ A.1.f')
  have := A.2
  infer_instance

/-- The band of the restrictions of a lift to the members of an open cover. -/
noncomputable abbrev restrictBand : CechBand.{u} V (liftBandModule f t).toAbSheaf.obj :=
  (localLiftBand hst f).reindex (restrictIndex hst A V) V fun _ ↦ le_rfl

/-- The restriction of a lift to `V k` is isomorphic to the lift over `V k`. -/
lemma exists_restrictIso (k : κ) :
    Nonempty (FlatDeformation.Iso
      (localLift hst (fun j : LocalLiftIndex f t ↦ j.2) (i := restrictIndex hst A V k) le_rfl)
      (localLift hst (fun j : LocalLiftIndex f t ↦ j.2) (i := A.index) (le_top : V k ≤ ⊤))) := by
  obtain ⟨φ, -⟩ := exists_iso_of_chart hst (fun j : LocalLiftIndex f t ↦ j.2)
    (a := restrictIndex hst A V k) (b := A.index) le_top
    (localOpen hst (fun j : LocalLiftIndex f t ↦ j.2) (i := A.index) (le_top : V k ≤ ⊤)).ι rfl
    (localLift_i_ι hst (fun j : LocalLiftIndex f t ↦ j.2) (i := A.index) (le_top : V k ≤ ⊤)) le_rfl
  exact ⟨φ⟩

/-- The transition isomorphisms `θ_a ≫ θ_b⁻¹`, corrected by a `1`-cochain `g`. -/
noncomputable def twistTransitions (θ : ∀ k, (localLiftBand hst f).Hom (restrictIndex hst A V k)
      A.index (V k) le_rfl le_top)
    (g : TopCat.Presheaf.CechCochain V (liftBandModule f t).toAbSheaf.obj 1) :
    (restrictBand hst A V).Transitions := fun x ↦
  (localLiftBand hst f).act (g x) ((localLiftBand hst f).comp
    ((localLiftBand hst f).res (TopCat.Presheaf.cechOpen_le V x 0) (θ (x 0)))
    ((localLiftBand hst f).res (TopCat.Presheaf.cechOpen_le V x 1) (isoSymm (θ (x 1)))))

variable (θ : ∀ k, (localLiftBand hst f).Hom (restrictIndex hst A V k) A.index (V k) le_rfl le_top)
  (g : TopCat.Presheaf.CechCochain V (liftBandModule f t).toAbSheaf.obj 1)

lemma tr_twistTransitions (a b : κ) {W : X.Opens} (ha : W ≤ V a) (hb : W ≤ V b) :
    CechBand.tr (twistTransitions hst A V θ g) a b ha hb =
      (localLiftBand hst f).act (CechBand.gr g a b ha hb) ((localLiftBand hst f).comp
        ((localLiftBand hst f).res ha (θ a))
        ((localLiftBand hst f).res hb (isoSymm (θ b)))) := by
  refine ((localLiftBand hst f).res_act _ _ _).trans ?_
  refine congrArg _ (((localLiftBand hst f).res_comp _ _ _).trans ?_)
  exact congrArg₂ (localLiftBand hst f).comp ((localLiftBand hst f).res_res _ _ _)
    ((localLiftBand hst f).res_res _ _ _)

/-- Restriction commutes with inverses. -/
lemma isoRestrict_isoSymm {J : Type*} {U : J → X.Opens} (D : ∀ j, FlatDeformation t ((U j).ι ≫ f))
    {a b : J} {O W : X.Opens} {ha : O ≤ U a} {hb : O ≤ U b} (h : W ≤ O)
    (φ : FlatDeformation.Iso (localLift hst D ha) (localLift hst D hb)) :
    isoRestrict hst D h (isoSymm φ) = isoSymm (isoRestrict hst D h φ) := by
  refine ((eq_isoRestrict_iff hst D h (isoSymm φ) _).mpr ?_).symm
  change (isoRestrict hst D h φ).e.inv ≫ localIncl hst D ha h = localIncl hst D hb h ≫ φ.e.inv
  rw [Iso.inv_comp_eq, ← Category.assoc, isoRestrict_e_hom_comp, Category.assoc, φ.e.hom_inv_id,
    Category.comp_id]

/-- An inverse followed by the isomorphism disappears, after restriction. -/
lemma res_isoSymm_comp {a b : LocalLiftIndex f t} {O W : X.Opens} {ha : O ≤ a.1} {hb : O ≤ b.1}
    (h : W ≤ O) (φ : (localLiftBand hst f).Hom a b O ha hb) {c : LocalLiftIndex f t}
    {hc : W ≤ c.1} (ψ : (localLiftBand hst f).Hom b c W (h.trans hb) hc) :
    (localLiftBand hst f).comp ((localLiftBand hst f).res h (isoSymm φ))
      ((localLiftBand hst f).comp ((localLiftBand hst f).res h φ) ψ) = ψ :=
  (congrArg (fun z ↦ isoComp z (isoComp (isoRestrict hst (fun j : LocalLiftIndex f t ↦ j.2) h φ) ψ))
    (isoRestrict_isoSymm hst (fun j : LocalLiftIndex f t ↦ j.2) h φ)).trans
    (isoComp_isoSymm_assoc _ _)

/-- If `g` is a cocycle, the twisted transition isomorphisms satisfy the cocycle condition. -/
lemma cocycleCondition_twistTransitions
    (hg : TopCat.Presheaf.cechD V (liftBandModule f t).toAbSheaf.obj 1 g = 0) :
    CechBand.CocycleCondition (twistTransitions hst A V θ g) := by
  intro a b c W ha hb hc
  have hgr : CechBand.gr g a b ha hb + CechBand.gr g b c hb hc = CechBand.gr g a c ha hc := by
    have e := CechBand.map_cechD_one g a b c ha hb hc
    rw [hg] at e
    have e' : CechBand.gr g b c hb hc - CechBand.gr g a c ha hc + CechBand.gr g a b ha hb = 0 :=
      e.symm.trans (map_zero _)
    rw [← sub_eq_zero, ← e']
    abel
  rw [tr_twistTransitions, tr_twistTransitions, tr_twistTransitions]
  refine ((localLiftBand hst f).comp_act_act _ _ _ _).trans ?_
  rw [hgr]
  refine congrArg _ (((localLiftBand hst f).comp_assoc _ _ _).trans ?_)
  exact congrArg _ (res_isoSymm_comp hst hb (θ b) _)

omit [IsClosedImmersion t] in
/-- Every class in `H¹` of a quasi-coherent module is the class of a Čech cocycle for the cover by
all affine opens. -/
lemma exists_affine_cocycle (M : X.Modules) [M.IsQuasicoherent] (c : M.H 1) :
    ∃ (g : TopCat.Presheaf.CechCochain (fun k : X.affineOpens ↦ k.1) M.toAbSheaf.obj 1)
      (hg : TopCat.Presheaf.cechD (fun k : X.affineOpens ↦ k.1) M.toAbSheaf.obj 1 g = 0),
      TopCat.Sheaf.cechOneToH' M.toAbSheaf (fun k : X.affineOpens ↦ k.1)
        (iSup_affineOpens_eq_top X) ⟨g, TopCat.Presheaf.mem_cechCocycles_iff.mpr hg⟩ = c := by
  obtain ⟨g, hg⟩ := TopCat.Sheaf.cechOneToH'_surjective M.toAbSheaf
    (fun k : X.affineOpens ↦ k.1) (iSup_affineOpens_eq_top X)
    (fun k ↦ M.H'_subsingleton_of_isAffineOpen k.2 0) c
  exact ⟨g.1, TopCat.Presheaf.mem_cechCocycles_iff.mp g.2, hg⟩

omit [IsClosedImmersion t] in
lemma gr_apply {G : TopCat.Presheaf AddCommGrpCat.{u} X} {V : κ → X.Opens}
    (g : TopCat.Presheaf.CechCochain V G 1) (x : Fin 2 → κ) :
    CechBand.gr g (x 0) (x 1) (TopCat.Presheaf.cechOpen_le V x 0)
      (TopCat.Presheaf.cechOpen_le V x 1) = g x := by
  have e : ![x 0, x 1] = x := funext fun k ↦ by fin_cases k <;> rfl
  rw [CechBand.gr, TopCat.Presheaf.map_apply_congr V G e _ le_rfl g,
    TopCat.Presheaf.map_homOfLE_self_apply]

/-- Isomorphisms `ψ_k` out of the restrictions of `A`, compatible with the twisted transition
isomorphisms: the isomorphisms `θ_k⁻¹ ≫ ψ_k` out of `A` differ by `g`. -/
lemma res_comp_isoSymm_eq {b₀ : LocalLiftIndex f t} {hb₀ : ∀ k, V k ≤ b₀.1}
    (ψ : ∀ k, (localLiftBand hst f).Hom (restrictIndex hst A V k) b₀ (V k) le_rfl (hb₀ k))
    (a b : κ) {W : X.Opens} (ha : W ≤ V a) (hb : W ≤ V b)
    (hψ : (localLiftBand hst f).comp (CechBand.tr (twistTransitions hst A V θ g) a b ha hb)
      ((localLiftBand hst f).res hb (ψ b)) = (localLiftBand hst f).res ha (ψ a)) :
    (localLiftBand hst f).res ha ((localLiftBand hst f).comp (isoSymm (θ a)) (ψ a)) =
      (localLiftBand hst f).act (CechBand.gr g a b ha hb)
        ((localLiftBand hst f).res hb ((localLiftBand hst f).comp (isoSymm (θ b)) (ψ b))) := by
  rw [tr_twistTransitions] at hψ
  refine ((localLiftBand hst f).res_comp _ _ _).trans ?_
  refine Eq.trans ?_ (congrArg ((localLiftBand hst f).act _) ((localLiftBand hst f).res_comp
    _ _ _).symm)
  rw [← hψ]
  refine (congrArg _ (((localLiftBand hst f).comp_act _ _ _).trans
    (congrArg _ ((localLiftBand hst f).comp_assoc _ _ _)))).trans ?_
  refine ((localLiftBand hst f).act_comp _ _ _).trans (congrArg _ ?_)
  exact res_isoSymm_comp hst ha (θ a) _

/-- A family of local isomorphisms that differ by `g` has difference `-g`. -/
lemma differenceCochain_eq_neg {B : SmoothLift f t}
    (φ : CechBand.LocalIsos (localLiftBand hst f) (W := ⊤) (s := A.index)
      (s' := B.index) V (fun _ ↦ le_top) le_rfl le_rfl)
    (hφ : ∀ (a b : κ) {W : X.Opens} (ha : W ≤ V a) (hb : W ≤ V b),
      (localLiftBand hst f).res ha (φ a) = (localLiftBand hst f).act (CechBand.gr g a b ha hb)
        ((localLiftBand hst f).res hb (φ b))) : CechBand.differenceCochain φ = -g := by
  funext x
  refine ((localLiftBand hst f).eq_diff ?_).symm
  have e := hφ (x 0) (x 1) (TopCat.Presheaf.cechOpen_le V x 0) (TopCat.Presheaf.cechOpen_le V x 1)
  have e' := e.trans (congrArg (fun z ↦ (localLiftBand hst f).act z
    ((localLiftBand hst f).res (TopCat.Presheaf.cechOpen_le V x 1) (φ (x 1)))) (gr_apply g x))
  exact (congrArg ((localLiftBand hst f).act (-g x)) e').trans
    ((localLiftBand hst f).act_neg_act _ _)

/-- The lift twisted by a cocycle `g`, with isomorphisms over the members of the cover whose
difference is `-g`. -/
lemma exists_twist (hV : ⨆ k, V k = ⊤)
    (hg : TopCat.Presheaf.cechD V (liftBandModule f t).toAbSheaf.obj 1 g = 0) :
    ∃ (B : SmoothLift f t) (φ : CechBand.LocalIsos (localLiftBand hst f) (W := ⊤) (s := A.index)
      (s' := B.index) V (fun _ ↦ le_top) le_rfl le_rfl), CechBand.differenceCochain φ = -g := by
  let θ : ∀ k, (localLiftBand hst f).Hom (restrictIndex hst A V k) A.index (V k) le_rfl le_top :=
    fun k ↦ (exists_restrictIso hst A V k).some
  obtain ⟨B, ψ, hB, hψ⟩ := exists_gluedLift hst (restrictIndex hst A V) hV
    (cocycleCondition_twistTransitions hst A V θ g hg)
  exact ⟨⟨B, hB inferInstance⟩, fun k ↦ (localLiftBand hst f).comp (isoSymm (θ k)) (ψ k),
    differenceCochain_eq_neg hst A V g _ fun a b W ha hb ↦
      res_comp_isoSymm_eq hst A V θ g (b₀ := ⟨⊤, atTop B⟩) ψ a b ha hb (hψ a b ha hb)⟩

/-- III.6.3: every class in `H¹(X, 𝒢)` is the difference of `A` and another lift. -/
theorem exists_liftDifference_eq [Smooth f] (c : (liftBandModule f t).H 1) :
    ∃ B : SmoothLift f t, liftDifference hst A B = c := by
  have hc (c' : (liftBandModule f t).H 1) : ∃ B : SmoothLift f t, liftDifference hst A B = -c' := by
    have h₀ := exists_affine_cocycle (liftBandModule f t) c'
    rcases h₀ with ⟨g, hg, hgc⟩
    rcases exists_twist hst A (fun k : X.affineOpens ↦ k.1) g (iSup_affineOpens X) hg with ⟨B, h⟩
    rcases h with ⟨φ, hφ⟩
    refine ⟨B, (differenceClass_eq_liftDifference hst A B φ (iSup_affineOpens X)).symm.trans ?_⟩
    exact (CechBand.differenceClass_eq_neg (F := (liftBandModule f t).toAbSheaf) φ _ _ hφ).trans
      (congrArg Neg.neg hgc)
  rcases hc (-c) with ⟨B, hB⟩
  exact ⟨B, hB.trans (neg_neg c)⟩

end Twist

section Torsor

/-- The difference of two isomorphism classes of lifts. -/
noncomputable def liftClassDifference (a b : SmoothLiftClasses f t) : (liftBandModule f t).H 1 :=
  Quotient.liftOn₂ a b (liftDifference hst) fun A B A' B' hA hB ↦ by
    have h₁ := (liftDifference_eq_zero_iff hst A A').mpr hA
    have h₂ := (liftDifference_eq_zero_iff hst B B').mpr hB
    rw [← liftDifference_add hst A A' B, h₁, zero_add, ← liftDifference_add hst A' B B', h₂,
      add_zero]

lemma liftClassDifference_mk (A B : SmoothLift f t) :
    liftClassDifference hst (Quotient.mk _ A) (Quotient.mk _ B) = liftDifference hst A B :=
  rfl

variable [Smooth f]

/-- III.6.3: if `X` has a smooth lift, the set of isomorphism classes of smooth lifts of `X` to `S'`
(isomorphisms over `S'` inducing the identity on `X`) is a principal homogeneous space under
`H¹(X, 𝒢)`, `𝒢 = ℋom(Ω_{X/S}, f^*𝒞_{S/S'})`: the class `c` carries the class of `A` to that of `B`
iff `c = liftDifference hst A B` (`smoothLiftClasses_vsub`), the class of the cocycle `φ_l - φ_k`
for isomorphisms `φ_k` from `A` to `B` over the members of any cover of `X`.

Differences from SGA: `S ⟶ S'` is any first order thickening, and `𝒢` is written
`ℋom(Ω_{X/S}, f^*𝒞_{S/S'})` on `X = Xₙ` (SGA: `𝔤_{X₀/S₀} ⊗ gr^{n+1}` on `X₀`). No separatedness is
assumed (SGA: `Xₙ` separated). -/
@[implicit_reducible]
noncomputable def smoothLiftClassesAddTorsor (h : Nonempty (SmoothLift f t)) :
    AddTorsor ((liftBandModule f t).H 1) (SmoothLiftClasses f t) :=
  haveI : Nonempty (SmoothLiftClasses f t) := h.map (Quotient.mk _)
  AddTorsor.ofDifference (liftClassDifference hst)
    (fun a b c ↦ Quotient.inductionOn₃ a b c (liftDifference_add hst))
    (fun a b ↦ Quotient.inductionOn₂ a b fun A B ↦
      (liftDifference_eq_zero_iff hst A B).trans
        (Quotient.eq (r := smoothLiftSetoid f t) (x := A) (y := B)).symm)
    (fun a g ↦ Quotient.inductionOn a fun A ↦
      let ⟨B, hB⟩ := exists_liftDifference_eq hst A g
      ⟨Quotient.mk _ B, hB⟩)

/-- III.6.3: in the principal homogeneous space of lifts, `B - A` is the class of the difference
cocycle of `A` and `B`. -/
theorem smoothLiftClasses_vsub (h : Nonempty (SmoothLift f t)) (A B : SmoothLift f t) :
    letI := smoothLiftClassesAddTorsor hst h
    (Quotient.mk _ B : SmoothLiftClasses f t) -ᵥ (Quotient.mk _ A : SmoothLiftClasses f t) =
      liftDifference hst A B :=
  rfl

/-- III.6.3: `X` has a smooth lift iff its obstruction class vanishes (for `X` of affine diagonal,
e.g. separated); the lifts then form a torsor (`smoothLiftClassesAddTorsor`). -/
theorem nonempty_smoothLift_iff [IsAffineHom (pullback.diagonal (terminal.from X))] :
    Nonempty (SmoothLift f t) ↔ liftObstruction hst f = 0 := by
  rw [liftObstruction_eq_zero_iff]
  exact ⟨fun ⟨A⟩ ↦ ⟨A.1.X', A.1.f', A.2, A.1.i, A.1.isPullback⟩, fun ⟨Y, g, hg, k, hk⟩ ↦
    ⟨⟨{ X' := Y, f' := g, i := k, isPullback := hk }, hg⟩⟩⟩

omit [Smooth f] in
include hst in
/-- III.6.7, uniqueness: two smooth lifts of `X` are isomorphic when `H¹(X, 𝒢) = 0`. -/
theorem nonempty_iso_of_subsingleton_H (hH : Subsingleton ((liftBandModule f t).H 1))
    (A B : SmoothLift f t) : Nonempty (FlatDeformation.Iso A.1 B.1) :=
  (liftDifference_eq_zero_iff hst A B).mp (Subsingleton.elim _ _)

end Torsor

end SGA.SGA1.ExposeIII
