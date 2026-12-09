/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeIX.DiagonalizableActions
import SGA.SGA3.ExposeIX.ImagesCokernels

/-!
# SGA 3, Exposé IX, 3.8 and 3.9

Let `S = Spec R`, `J` a nilpotent ideal of `R`, and `S₀ = Spec (R / J)`.

* 3.8: `act_eq_snd`: if a group of multiplicative type `G` acts on an `S`-scheme `X`, and the action is trivial over `S₀`, it is trivial.
* 3.9: `isCentralHom_of_closed`: a homomorphism `u : G ⟶ H` which is central over `S₀` is central.

SGA asks that `X` and `H` be locally of finite presentation. This is not needed for nilpotent `J`.

SGA's `J` is only locally nilpotent. `act_eq_snd_of_locallyNilpotent` and `isCentralHom_of_closed_of_locallyNilpotent` take an ideal whose
elements are nilpotent, with `X` (resp. `H`) locally of finite type: on an affine open `Spec B` of `X`, with `B` of finite type over `R`,
only finitely many elements of `J` enter, and they generate a nilpotent ideal (`IsCoaction.eq_single_one_of_forall_isNilpotent`).
Over any base, with `S₀` a thickening of `S`: `TrivialActionsThickening`.
-/

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open MonObj SGA.SGA3.ExposeVIII GroupScheme SGA.SGA3.ExposeX

namespace SGA.SGA3.ExposeIX

section Hypothesis

variable {R : Type u} [CommRing R]

/-- The hypothesis on the ideal `J` in IX 3.8: `J` is nilpotent, or (SGA's hypothesis) the elements of `J` are nilpotent and `X` is
locally of finite type. -/
def NilpotentOn (J : Ideal R) (X : Over (Spec (.of R))) : Prop :=
  IsNilpotent J ∨ ((∀ r ∈ J, IsNilpotent r) ∧ LocallyOfFiniteType X.hom)

lemma NilpotentOn.isNilpotent_of_mem {J : Ideal R} {X : Over (Spec (.of R))} (h : NilpotentOn J X) {r : R} (hr : r ∈ J) :
    IsNilpotent r := by
  rcases h with ⟨n, hn⟩ | ⟨h, -⟩
  · refine ⟨n, ?_⟩
    have : r ^ n ∈ J ^ n := Ideal.pow_mem_pow hr n
    rwa [hn, Ideal.zero_eq_bot, Ideal.mem_bot] at this
  · exact h r hr

end Hypothesis

section Diagonalizable

variable {R M : Type u} [CommRing R] [CommGroup M] {J : Ideal R} {X : Over (Spec (.of R))}
  {act : (Grp.mk (diagonalizableGroup (Spec (.of R)) M)).X ⊗ X ⟶ X}

/-- IX.3.8, for a diagonalizable group over an affine base: the action does not move the points of the space. -/
lemma act_apply_eq_snd (hJ : ∀ r ∈ J, IsNilpotent r)
    (h : ∀ ⦃T : Over (Spec (.of R))⦄ (_ : T ⟶ closedOver J) (g : T ⟶ diagonalizableGroup (Spec (.of R)) M) (x : T ⟶ X),
      lift g x ≫ act = x) (w : ((Grp.mk (diagonalizableGroup (Spec (.of R)) M)).X ⊗ X).left) : act.left w = (snd _ X).left w := by
  let Y := (Grp.mk (diagonalizableGroup (Spec (.of R)) M)).X ⊗ X
  let T := ptOver Y w
  have hred : ∀ r ∈ J, Scheme.Hom.toRingHom T.hom r = 0 := fun r hr ↦ by
    obtain ⟨n, hn⟩ := hJ r hr
    have h1 : Scheme.Hom.toRingHom T.hom r ^ n = 0 := by
      rw [← map_pow, hn, map_zero]
    have : IsReduced T.left := inferInstanceAs (IsReduced (Spec (Y.left.residueField w)))
    have : IsReduced Γ(T.left, ⊤) := inferInstance
    exact eq_zero_of_pow_eq_zero h1
  have h1 := h (toClosed T hred) (ptι Y w ≫ fst _ _) (ptι Y w ≫ snd _ _)
  rw [← comp_lift, lift_fst_snd, Category.comp_id] at h1
  have e0 : (ptι Y w).left (IsLocalRing.closedPoint (Y.left.residueField w)) = w := ptι_apply Y w _
  have e1 (f : Y ⟶ X) : (ptι Y w ≫ f).left (IsLocalRing.closedPoint (Y.left.residueField w)) = f.left w := by
    refine (Scheme.Hom.comp_apply (ptι Y w).left f.left _).trans ?_
    rw [e0]
  have h2 : (ptι Y w ≫ act).left (IsLocalRing.closedPoint (Y.left.residueField w)) =
    (ptι Y w ≫ snd _ X).left (IsLocalRing.closedPoint (Y.left.residueField w)) := by rw [h1]
  exact (e1 act).symm.trans (h2.trans (e1 (snd _ X)))

/-- IX.3.8, for a diagonalizable group over an affine base. -/
theorem act_eq_snd_of_diagonalizable (hact : IsAct act) (hJ : NilpotentOn J X)
    (h : ∀ ⦃T : Over (Spec (.of R))⦄ (_ : T ⟶ closedOver J) (g : T ⟶ diagonalizableGroup (Spec (.of R)) M) (x : T ⟶ X),
      lift g x ≫ act = x) ⦃T : Over (Spec (.of R))⦄ (g : T ⟶ diagonalizableGroup (Spec (.of R)) M) (x : T ⟶ X) :
    lift g x ≫ act = x := by
  let G : Grp (Over (Spec (.of R))) := Grp.mk (diagonalizableGroup (Spec (.of R)) M)
  -- points of an affine open subset
  have key (U : X.left.Opens) (hU : IsAffineOpen U) {T : Over (Spec (.of R))} (g : T ⟶ G.X) (x : T ⟶ X)
      (hx : Set.range x.left ⊆ U) : lift g x ≫ act = x := by
    let U' : Over (Spec (.of R)) := Over.mk (U.ι ≫ X.hom)
    let inc : U' ⟶ X := Over.homMk U.ι
    have hinc : IsOpenImmersion inc.left := inferInstanceAs (IsOpenImmersion U.ι)
    have hm : Mono inc := by
      have : Mono ((Over.forget _).map inc) := inferInstanceAs (Mono U.ι)
      exact (Over.forget _).mono_of_mono_map this
    have hfac {T : Over (Spec (.of R))} (y : T ⟶ X) (hy : Set.range y.left ⊆ U) : ∃ z : T ⟶ U', z ≫ inc = y := by
      have hr : Set.range y.left ⊆ Set.range U.ι := by rwa [Scheme.Opens.range_ι]
      refine ⟨Over.homMk (IsOpenImmersion.lift U.ι y.left hr) ?_, Over.OverMorphism.ext (IsOpenImmersion.lift_fac _ _ _)⟩
      change IsOpenImmersion.lift U.ι y.left hr ≫ U.ι ≫ X.hom = T.hom
      rw [IsOpenImmersion.lift_fac_assoc, Over.w]
    -- the action on `U`
    obtain ⟨actU, hactU⟩ : ∃ a : G.X ⊗ U' ⟶ U', a ≫ inc = (G.X ◁ inc) ≫ act := by
      refine hfac _ ?_
      rintro _ ⟨z, rfl⟩
      rw [Over.comp_left, Scheme.Hom.comp_apply, act_apply_eq_snd (fun _ hr ↦ hJ.isNilpotent_of_mem hr) h, ← Scheme.Hom.comp_apply, ← Over.comp_left, whiskerLeft_snd,
        Over.comp_left, Scheme.Hom.comp_apply]
      exact ((snd G.X U').left z).2
    have hpt {T : Over (Spec (.of R))} (g : T ⟶ G.X) (z : T ⟶ U') : (lift g z ≫ actU) ≫ inc = lift g (z ≫ inc) ≫ act := by
      rw [Category.assoc, hactU, ← Category.assoc, lift_whiskerLeft]
    have haU : IsAct actU :=
      ⟨fun T z ↦ by rw [← cancel_mono inc, hpt, hact.one], fun T g g' z ↦ by
        rw [← cancel_mono inc, hpt, hpt, hpt, hact.mul]⟩
    -- `U` is a spectrum
    have : IsAffine U := hU
    let B : Type u := Γ((U : Scheme.{u}), ⊤)
    let _ : Algebra R B := (Scheme.Hom.toRingHom U'.hom).toAlgebra
    let e : U' ≅ specT R B := Over.isoMk (Scheme.isoSpec (U : Scheme.{u})) (Scheme.Hom.toSpecΓ_comp_toRingHom (U.ι ≫ X.hom))
    let actB : G.X ⊗ specT R B ⟶ specT R B := (G.X ◁ e.inv) ≫ actU ≫ e.hom
    have hptB {T : Over (Spec (.of R))} (g : T ⟶ G.X) (z : T ⟶ specT R B) : lift g z ≫ actB = (lift g (z ≫ e.inv) ≫ actU) ≫ e.hom := by
      change lift g z ≫ (G.X ◁ e.inv) ≫ actU ≫ e.hom = _
      rw [← Category.assoc, lift_whiskerLeft, Category.assoc]
    have haB : IsAct actB :=
      ⟨fun T z ↦ by rw [hptB, haU.one, Category.assoc, e.inv_hom_id, Category.comp_id], fun T g g' z ↦ by
        have e1 : ((lift g' (z ≫ e.inv) ≫ actU) ≫ e.hom) ≫ e.inv = lift g' (z ≫ e.inv) ≫ actU := by
          rw [Category.assoc, e.hom_inv_id, Category.comp_id]
        rw [hptB g', hptB g, e1, haU.mul, hptB]⟩
    have htriv : ∀ ⦃T : Over (Spec (.of R))⦄ (_ : T ⟶ closedOver J) (g : T ⟶ diagonalizableGroup (Spec (.of R)) M)
        (z : T ⟶ specT R B), lift g z ≫ actB = z := fun T t g z ↦ by
      rw [hptB]
      have h1 : lift g (z ≫ e.inv) ≫ actU = z ≫ e.inv := by rw [← cancel_mono inc, hpt, h t]
      rw [h1, Category.assoc, e.inv_hom_id, Category.comp_id]
    have hB : actB = snd _ _ := by
      rcases hJ with hJ | ⟨hJ, hX⟩
      · exact act_eq_snd_of_affine haB hJ htriv
      · -- `B = Γ(U)` is of finite type over `R`
        have hft : (Scheme.Hom.toRingHom U'.hom).FiniteType := by
          have h1 : LocallyOfFiniteType (U.ι ≫ X.hom) := inferInstance
          have h2 := HasRingHomProperty.appTop @LocallyOfFiniteType (U.ι ≫ X.hom) h1
          exact RingHom.FiniteType.comp h2 (RingHom.FiniteType.of_surjective _
            (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of R)).inv).2)
        have : Algebra.FiniteType R B := hft
        exact act_eq_snd_of_affine_of_finiteType haB hJ htriv
    have hU' (z : T ⟶ U') : lift g z ≫ actU = z := by
      have h1 := hptB g (z ≫ e.hom)
      have e1 : (z ≫ e.hom) ≫ e.inv = z := by rw [Category.assoc, e.hom_inv_id, Category.comp_id]
      rw [hB, lift_snd, e1] at h1
      exact (cancel_mono e.hom).mp h1.symm
    obtain ⟨z, rfl⟩ := hfac x hx
    rw [← hpt, hU']
  -- the affine open subsets cover
  ext1
  refine Scheme.hom_ext_of_forall _ _ fun t ↦ ?_
  obtain ⟨_, ⟨(U : X.left.Opens), hU, rfl⟩, htU, -⟩ := X.left.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ (x.left t)) isOpen_univ
  refine ⟨x.left ⁻¹ᵁ U, htU, ?_⟩
  let T' : Over (Spec (.of R)) := Over.mk ((x.left ⁻¹ᵁ U).ι ≫ T.hom)
  let k : T' ⟶ T := Over.homMk (x.left ⁻¹ᵁ U).ι
  have h1 := key U hU (k ≫ g) (k ≫ x) (by
    rintro _ ⟨z, rfl⟩
    rw [Over.comp_left, Scheme.Hom.comp_apply]
    exact z.2)
  rw [← comp_lift, Category.assoc] at h1
  exact congr(($h1).left)

end Diagonalizable

section BaseChangeAction

variable {S : Scheme.{u}} {G : Grp (Over S)} {X : Over S} (act : G.X ⊗ X ⟶ X) {P : Over S}

/-- The base change of an action. -/
noncomputable def actBase (P : Over S) : ((GroupScheme.baseChange P.hom).obj G).X ⊗ (Over.pullback P.hom).obj X ⟶ (Over.pullback P.hom).obj X :=
  let Y : Over P.left := ((GroupScheme.baseChange P.hom).obj G).X ⊗ (Over.pullback P.hom).obj X
  let Z : Over S := (Over.map P.hom).obj Y
  let g : Z ⟶ G.X := GroupScheme.pointsMulEquiv P.hom G.X Y (fst _ _)
  let x : Z ⟶ X := ((Over.mapPullbackAdj P.hom).homEquiv Y X).symm (snd _ _)
  lpt (P := P) (Over.homMk Y.hom rfl : Z ⟶ P) (lift g x ≫ act)

/-- The base change of an action, on points. -/
lemma lift_actBase {Z : Over S} (a : Z ⟶ P) (g : Z ⟶ G.X) (x : Z ⟶ X) :
    lift (leftPoints G a g) (lpt a x) ≫ actBase act P = lpt a (lift g x ≫ act) := by
  let Y : Over P.left := ((GroupScheme.baseChange P.hom).obj G).X ⊗ (Over.pullback P.hom).obj X
  let Z₀ : Over S := (Over.map P.hom).obj Y
  let g₀ : Z₀ ⟶ G.X := GroupScheme.pointsMulEquiv P.hom G.X Y (fst _ _)
  let x₀ : Z₀ ⟶ X := ((Over.mapPullbackAdj P.hom).homEquiv Y X).symm (snd _ _)
  let c₀ : Z₀ ⟶ P := Over.homMk Y.hom rfl
  let m : overLeft a ⟶ Y := lift (leftPoints G a g) (lpt a x)
  let k : Z ⟶ Z₀ := (overLeftIso a).inv ≫ (Over.map P.hom).map m
  have hk : k.left = m.left := Category.id_comp _
  have e1 : k ≫ c₀ = a := Over.OverMorphism.ext ((congrArg (· ≫ Y.hom) hk).trans (Over.w m))
  have e2 : k ≫ g₀ = g := by
    have h1 : (Over.map P.hom).map m ≫ g₀ = (overLeftIso a).hom ≫ g := by
      have h2 := GroupScheme.pointsMulEquiv_comp P.hom G.X m (fst _ _)
      refine h2.symm.trans ?_
      have h3 : m ≫ fst _ _ = leftPoints G a g := lift_fst _ _
      exact (congrArg (GroupScheme.pointsMulEquiv P.hom G.X (overLeft a)) h3).trans (MulEquiv.apply_symm_apply _ _)
    rw [Category.assoc, h1, Iso.inv_hom_id_assoc]
  have e3 : k ≫ x₀ = x := by
    have h1 : (Over.map P.hom).map m ≫ x₀ = ((Over.mapPullbackAdj P.hom).homEquiv (overLeft a) X).symm (lpt a x) := by
      have h2 := (Over.mapPullbackAdj P.hom).homEquiv_naturality_left_symm m (snd _ _ : Y ⟶ _)
      refine h2.symm.trans ?_
      have h3 : m ≫ snd _ _ = lpt a x := lift_snd _ _
      rw [h3]
    refine Over.OverMorphism.ext ?_
    have h4 : (((Over.mapPullbackAdj P.hom).homEquiv (overLeft a) X).symm (lpt a x)).left =
        (lpt a x).left ≫ pullback.fst X.hom P.hom := by simp [Over.mapPullbackAdj]
    have h5 : (k ≫ x₀).left = ((Over.map P.hom).map m ≫ x₀).left := by
      have h6 : k ≫ x₀ = (overLeftIso a).inv ≫ (Over.map P.hom).map m ≫ x₀ := Category.assoc _ _ _
      rw [h6]
      exact Category.id_comp _
    rw [h5, h1, h4, lpt_left_fst]
  have h6 : lpt (k ≫ c₀) (k ≫ lift g₀ x₀ ≫ act) = pullO k rfl (lpt c₀ (lift g₀ x₀ ≫ act)) := lpt_comp c₀ k _
  have h7 : k ≫ lift g₀ x₀ ≫ act = lift g x ≫ act := by rw [← Category.assoc, comp_lift, e2, e3]
  refine oPts_ext ?_
  have h8 := congr(($h6).left)
  have h9 : (lpt (k ≫ c₀) (k ≫ lift g₀ x₀ ≫ act)).left = (lpt a (lift g x ≫ act)).left := by
    have h10 {c c' : Z ⟶ P} (hc : c = c') (w : Z ⟶ X) : (lpt c w).left = (lpt c' w).left := by rw [hc]
    rw [h7]
    exact h10 e1 _
  rw [← h9, h8, pullO_left, hk]
  rfl

/-- The base change of an action is an action. -/
lemma isAct_actBase {act : G.X ⊗ X ⟶ X} (hact : IsAct act) (P : Over S) : IsAct (actBase act P) := by
  constructor
  · intro Y b
    let c : (Over.map P.hom).obj Y ⟶ P := Over.homMk Y.hom rfl
    obtain ⟨x, hx⟩ := (bijective_lpt (X := X) c).2 b
    have h1 := lift_actBase act c (1 : (Over.map P.hom).obj Y ⟶ G.X) x
    rw [hact.one, map_one, hx] at h1
    exact h1
  · intro Y a a' b
    let c : (Over.map P.hom).obj Y ⟶ P := Over.homMk Y.hom rfl
    obtain ⟨x, hx⟩ := (bijective_lpt (X := X) c).2 b
    obtain ⟨g, hg⟩ := (leftPoints G c).surjective a
    obtain ⟨g', hg'⟩ := (leftPoints G c).surjective a'
    have h1 := lift_actBase act c g' x
    have h2 := lift_actBase act c g (lift g' x ≫ act)
    have h3 := lift_actBase act c (g * g') x
    rw [hact.mul, ← h1] at h2
    rw [map_mul] at h3
    rw [hg, hg', hx] at h2
    rw [hg, hg', hx] at h3
    exact h2.trans h3.symm

end BaseChangeAction

section Affine

variable {R : Type u} [CommRing R] {J : Ideal R} {G : Grp (Over (Spec (.of R)))} {X : Over (Spec (.of R))}

/-- IX.3.8 over an affine base, for a group which becomes diagonalizable over `P = Spec R'`: the action is trivial over `P`. -/
lemma act_eq_of_split {act : G.X ⊗ X ⟶ X} (hact : IsAct act) (hJ : NilpotentOn J X)
    (h : ∀ ⦃T : Over (Spec (.of R))⦄ (_ : T ⟶ closedOver J) (g : T ⟶ G.X) (x : T ⟶ X), lift g x ≫ act = x) {R' : Type u} [CommRing R']
    (φ : R →+* R') {M : Type u} [CommGroup M]
    (hM : IsSplitBy ((GroupScheme.baseChange (Spec.map (CommRingCat.ofHom φ))).obj G) M) {Z : Over (Spec (.of R))}
    (c : Z ⟶ Over.mk (Spec.map (CommRingCat.ofHom φ))) (g : Z ⟶ G.X) (x : Z ⟶ X) : lift g x ≫ act = x := by
  obtain ⟨e⟩ := hM
  let P : Over (Spec (.of R)) := Over.mk (Spec.map (CommRingCat.ofHom φ))
  let J' : Ideal R' := J.map φ
  let X' : Over (Spec (.of R')) := (Over.pullback P.hom).obj X
  have hJ' : NilpotentOn J' X' := by
    rcases hJ with ⟨n, hn⟩ | ⟨hJ, hX⟩
    · exact Or.inl ⟨n, by rw [← Ideal.map_pow, hn, Ideal.zero_eq_bot, Ideal.map_bot, Ideal.zero_eq_bot]⟩
    · refine Or.inr ⟨fun r hr ↦ ?_, inferInstanceAs (LocallyOfFiniteType (pullback.snd X.hom P.hom))⟩
      have hle : J' ≤ nilradical R' := Ideal.map_le_iff_le_comap.2 fun s hs ↦ mem_nilradical.2 ((hJ s hs).map φ)
      exact mem_nilradical.1 (hle hr)
  let D : Grp (Over (Spec (.of R'))) := Grp.mk (diagonalizableGroup (Spec (.of R')) M)
  let i : D.X ⟶ ((GroupScheme.baseChange P.hom).obj G).X := e.inv.hom.hom
  let j : ((GroupScheme.baseChange P.hom).obj G).X ⟶ D.X := e.hom.hom.hom
  have hji : j ≫ i = 𝟙 _ := congr(($(e.hom_inv_id)).hom.hom)
  have hi : IsMonHom i := e.inv.hom.isMonHom_hom
  let act' : ((GroupScheme.baseChange P.hom).obj G).X ⊗ X' ⟶ X' := actBase act P
  have hact' : IsAct act' := isAct_actBase hact P
  let actD : D.X ⊗ X' ⟶ X' := (i ▷ X') ≫ act'
  have hpt {Y : Over (Spec (.of R'))} (a : Y ⟶ D.X) (b : Y ⟶ X') : lift a b ≫ actD = lift (a ≫ i) b ≫ act' := by
    change lift a b ≫ (i ▷ X') ≫ act' = _
    rw [← Category.assoc, lift_whiskerRight]
  have haD : IsAct actD := by
    constructor
    · intro Y b
      rw [hpt, MonObj.one_comp, hact'.one]
    · intro Y a a' b
      rw [hpt, hpt, hpt, hact'.mul, MonObj.mul_comp]
  have hD := act_eq_snd_of_diagonalizable haD hJ' fun Y t a b ↦ by
    rw [hpt]
    let Z' : Over (Spec (.of R)) := (Over.map P.hom).obj Y
    let c' : Z' ⟶ P := Over.homMk Y.hom rfl
    obtain ⟨y, hy⟩ := (bijective_lpt (X := X) c').2 b
    obtain ⟨g', hg'⟩ := (leftPoints G c').surjective (a ≫ i)
    have hred : ∀ r ∈ J, Scheme.Hom.toRingHom Z'.hom r = 0 := fun r hr ↦ by
      have h1 : Scheme.Hom.toRingHom Z'.hom r = Scheme.Hom.toRingHom Y.hom (φ r) :=
        congr($(Scheme.Hom.toRingHom_comp_specMap Y.hom (CommRingCat.ofHom φ)) r)
      have h2 : t.left ≫ Spec.map (CommRingCat.ofHom (algebraMap R' (R' ⧸ J'))) = Y.hom := Over.w t
      have h3 : Scheme.Hom.toRingHom Y.hom (φ r) = Scheme.Hom.toRingHom t.left (algebraMap R' (R' ⧸ J') (φ r)) := by
        refine congr(Scheme.Hom.toRingHom $h2 (φ r)).symm.trans ?_
        exact congr($(Scheme.Hom.toRingHom_comp_specMap (A := .of (R' ⧸ J')) t.left (CommRingCat.ofHom (algebraMap R' (R' ⧸ J')))) (φ r))
      have h4 : algebraMap R' (R' ⧸ J') (φ r) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem φ hr)
      rw [h1, h3, h4, map_zero]
    have h5 := lift_actBase act c' g' y
    rw [h (toClosed Z' hred), hg', hy] at h5
    exact h5
  let γ' : overLeft c ⟶ ((GroupScheme.baseChange P.hom).obj G).X := leftPoints G c g
  let d : overLeft c ⟶ D.X := γ' ≫ j
  have hd : d ≫ i = γ' := (Category.assoc γ' j i).trans ((congrArg (γ' ≫ ·) hji).trans (Category.comp_id γ'))
  have h6 := hD d (lpt c x)
  rw [hpt, hd] at h6
  have h7 := lift_actBase act c g x
  exact (bijective_lpt (X := X) c).1 (h7.symm.trans h6)

/-- IX.3.8 over an affine base, under either hypothesis of `NilpotentOn`. -/
theorem act_eq_snd_of_nilpotentOn (hG : IsMultiplicativeType G) {act : G.X ⊗ X ⟶ X} (hact : IsAct act) (hJ : NilpotentOn J X)
    (h : ∀ ⦃T : Over (Spec (.of R))⦄ (_ : T ⟶ closedOver J) (g : T ⟶ G.X) (x : T ⟶ X), lift g x ≫ act = x) : act = snd G.X X := by
  obtain ⟨K, _, R', f, M, _, hflat, hcov, hM⟩ := hG.exists_affine_family
  let P : Over (Spec (.of R)) := Over.mk (Sigma.desc f)
  have hP : HasLocalSections P := fun s ↦ by
    have : CompactSpace ↥(∐ fun k ↦ Spec (R' k)) := (sigmaMk fun k ↦ Spec (R' k)).compactSpace
    have q1 : QuasiCompact (Sigma.desc f) := quasiCompact_of_compactSpace _
    have q2 : Surjective (Sigma.desc f) := ⟨fun s ↦ by
      obtain ⟨k, y, rfl⟩ := hcov s
      exact ⟨Sigma.ι (fun k ↦ Spec (R' k)) k y, by rw [← Scheme.Hom.comp_apply, Sigma.ι_desc]⟩⟩
    have q3 : Flat (Sigma.desc f) := inferInstance
    have q4 : IsIso (⊤ : (Spec (.of R)).Opens).ι := inferInstanceAs (IsIso (Spec (.of R)).topIso.hom)
    exact ⟨⊤, _, Sigma.desc f ≫ inv (⊤ : (Spec (.of R)).Opens).ι, 𝟙 _, trivial, inferInstance, inferInstance, inferInstance, by
      rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id, Category.id_comp]
      rfl⟩
  refine hom_ext_of_cover hP fun Z k a ↦ ?_
  ext1
  refine Scheme.hom_ext_of_forall _ _ fun z ↦ ?_
  obtain ⟨i, y, hy⟩ : ∃ (i : K) (y : Spec (R' i)), Sigma.ι (fun k ↦ Spec (R' k)) i y = a.left z :=
    (sigmaOpenCover fun k ↦ Spec (R' k)).exists_eq _
  let W : Z.left.Opens := a.left ⁻¹ᵁ (Sigma.ι (fun k ↦ Spec (R' k)) i).opensRange
  refine ⟨W, ⟨y, hy⟩, ?_⟩
  let Z' : Over (Spec (.of R)) := Over.mk (W.ι ≫ Z.hom)
  let m : Z' ⟶ Z := Over.homMk W.ι
  have hr : Set.range (W.ι ≫ a.left) ⊆ Set.range (Sigma.ι (fun k ↦ Spec (R' k)) i) := by
    rintro _ ⟨w, rfl⟩
    rw [Scheme.Hom.comp_apply]
    exact w.2
  let l : (W : Scheme.{u}) ⟶ Spec (R' i) := IsOpenImmersion.lift (Sigma.ι (fun k ↦ Spec (R' k)) i) (W.ι ≫ a.left) hr
  have hl : l ≫ Sigma.ι (fun k ↦ Spec (R' k)) i = W.ι ≫ a.left := IsOpenImmersion.lift_fac _ _ _
  let φ : R →+* R' i := (Spec.preimage (f i)).hom
  have hφ : Spec.map (CommRingCat.ofHom φ) = f i := Spec.map_preimage (f i)
  have hlf : l ≫ f i = W.ι ≫ Z.hom := by
    have h1 : a.left ≫ Sigma.desc f = Z.hom := Over.w a
    rw [← h1, ← reassoc_of% hl, Sigma.ι_desc]
  let c : Z' ⟶ Over.mk (Spec.map (CommRingCat.ofHom φ)) := Over.homMk l (by
    change l ≫ Spec.map (CommRingCat.ofHom φ) = _
    rw [hφ]
    exact hlf)
  have hM' : IsSplitBy ((GroupScheme.baseChange (Spec.map (CommRingCat.ofHom φ))).obj G) (M i) := by
    rw [hφ]
    exact hM i
  have h2 := act_eq_of_split hact hJ h φ hM' c (m ≫ k ≫ fst _ _) (m ≫ k ≫ snd _ _)
  rw [← comp_lift, ← comp_lift, lift_fst_snd, Category.comp_id, Category.assoc] at h2
  exact congr(($h2).left)

/-- IX.3.8: let `G` be a group of multiplicative type over `S = Spec R`, which acts on an `S`-scheme `X`, and let `J` be a nilpotent ideal
of `R`. If the action is trivial over `S₀ = Spec (R / J)`, it is trivial. (SGA: `J` is locally nilpotent on any base, and `X` is locally of
finite presentation. The first reduces to the case here, the second is not needed.) -/
theorem act_eq_snd (hG : IsMultiplicativeType G) {act : G.X ⊗ X ⟶ X} (hact : IsAct act) (hJ : IsNilpotent J)
    (h : ∀ ⦃T : Over (Spec (.of R))⦄ (_ : T ⟶ closedOver J) (g : T ⟶ G.X) (x : T ⟶ X), lift g x ≫ act = x) : act = snd G.X X :=
  act_eq_snd_of_nilpotentOn hG hact (Or.inl hJ) h

/-- **IX.3.8**, with SGA's hypothesis on `J`: let `G` be a group of multiplicative type over `S = Spec R`, which acts on an `S`-scheme `X`
locally of finite type, and let `J` be an ideal of `R` whose elements are nilpotent. If the action is trivial over `S₀ = Spec (R / J)`, it
is trivial. -/
theorem act_eq_snd_of_locallyNilpotent (hG : IsMultiplicativeType G) [LocallyOfFiniteType X.hom] {act : G.X ⊗ X ⟶ X} (hact : IsAct act)
    (hJ : ∀ r ∈ J, IsNilpotent r)
    (h : ∀ ⦃T : Over (Spec (.of R))⦄ (_ : T ⟶ closedOver J) (g : T ⟶ G.X) (x : T ⟶ X), lift g x ≫ act = x) : act = snd G.X X :=
  act_eq_snd_of_nilpotentOn hG hact (Or.inr ⟨hJ, inferInstance⟩) h

/-- IX.3.9 over an affine base, under either hypothesis of `NilpotentOn`. -/
theorem isCentralHom_of_closed_of_nilpotentOn (hG : IsMultiplicativeType G) {H : Grp (Over (Spec (.of R)))} (u : G ⟶ H)
    (hJ : NilpotentOn J H.X)
    (h : ∀ ⦃T : Over (Spec (.of R))⦄ (_ : T ⟶ closedOver J) (g : T ⟶ G.X) (x : T ⟶ H.X), Commute x (g ≫ u.hom.hom)) :
    IsCentralHom u := by
  let act : G.X ⊗ H.X ⟶ H.X := (fst G.X H.X ≫ u.hom.hom) * snd G.X H.X * (fst G.X H.X ≫ u.hom.hom)⁻¹
  have hpt {T : Over (Spec (.of R))} (g : T ⟶ G.X) (x : T ⟶ H.X) : lift g x ≫ act = (g ≫ u.hom.hom) * x * (g ≫ u.hom.hom)⁻¹ := by
    change lift g x ≫ ((fst G.X H.X ≫ u.hom.hom) * snd G.X H.X * (fst G.X H.X ≫ u.hom.hom)⁻¹) = _
    rw [MonObj.comp_mul, MonObj.comp_mul, GrpObj.comp_inv, lift_fst_assoc, lift_snd]
  have hact : IsAct act := by
    constructor
    · intro T x
      rw [hpt, MonObj.one_comp, _root_.one_mul, inv_one, _root_.mul_one]
    · intro T g g' x
      rw [hpt, hpt, hpt, MonObj.mul_comp, mul_inv_rev]
      simp only [_root_.mul_assoc]
  have h1 := act_eq_snd_of_nilpotentOn hG hact hJ fun T t g x ↦ by
    rw [hpt, ← (h t g x).eq, mul_inv_cancel_right]
  intro T g x
  have h2 := hpt g x
  rw [h1, lift_snd] at h2
  have h3 : x * (g ≫ u.hom.hom) = (g ≫ u.hom.hom) * x := by
    conv_lhs => rw [h2]
    rw [inv_mul_cancel_right]
  exact h3

/-- IX.3.9: let `u : G ⟶ H` be a homomorphism of group schemes over `S = Spec R`, with `G` of multiplicative type, and let `J` be a
nilpotent ideal of `R`. If `u` is central over `S₀ = Spec (R / J)`, it is central. (SGA: `H` is locally of finite presentation. This is
not needed.) -/
theorem isCentralHom_of_closed (hG : IsMultiplicativeType G) {H : Grp (Over (Spec (.of R)))} (u : G ⟶ H) (hJ : IsNilpotent J)
    (h : ∀ ⦃T : Over (Spec (.of R))⦄ (_ : T ⟶ closedOver J) (g : T ⟶ G.X) (x : T ⟶ H.X), Commute x (g ≫ u.hom.hom)) :
    IsCentralHom u :=
  isCentralHom_of_closed_of_nilpotentOn hG u (Or.inl hJ) h

/-- **IX.3.9**, with SGA's hypothesis on `J`: let `u : G ⟶ H` be a homomorphism of group schemes over `S = Spec R`, with `G` of
multiplicative type and `H` locally of finite type, and let `J` be an ideal of `R` whose elements are nilpotent. If `u` is central over
`S₀ = Spec (R / J)`, it is central. -/
theorem isCentralHom_of_closed_of_locallyNilpotent (hG : IsMultiplicativeType G) {H : Grp (Over (Spec (.of R)))}
    [LocallyOfFiniteType H.X.hom] (u : G ⟶ H) (hJ : ∀ r ∈ J, IsNilpotent r)
    (h : ∀ ⦃T : Over (Spec (.of R))⦄ (_ : T ⟶ closedOver J) (g : T ⟶ G.X) (x : T ⟶ H.X), Commute x (g ≫ u.hom.hom)) :
    IsCentralHom u :=
  isCentralHom_of_closed_of_nilpotentOn hG u (Or.inr ⟨hJ, inferInstance⟩) h

end Affine

end SGA.SGA3.ExposeIX
