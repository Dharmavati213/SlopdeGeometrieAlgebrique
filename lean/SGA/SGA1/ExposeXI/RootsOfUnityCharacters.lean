/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Etale.TorsorEtale
import SGA.SGA1.ExposeV.FundamentalGroupStacks
import SGA.SGA1.ExposeXI.FundamentalGroupCohomology
import SGA.SGA1.ExposeXI.RootsOfUnityTorsorScheme
import StacksFrontier.AlgebraicGeometry.FundamentalGroup.TorsorCoverComparison

/-!
# SGA 1, XI.5 `(*)` for `μ_n` on the small étale site: torsors and characters of `π₁`

Let `X` be a connected scheme over a field which contains a primitive `n`-th root of unity, with a
geometric point. The torsors under the sheaf `μ_n` on the small étale site of `X`, up to isomorphism,
correspond to the continuous homomorphisms from `π₁(X)` to `ℤ/n` (`principalH1EquivTorsorClasses`). So
`H¹(X, μ_n)`, in the sense of the Stacks library, has as many elements as `Hom(π₁(X), ℤ/n)`
(`natCard_h1_rootsOfUnity`).
-/

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry PreGaloisCategory Stacks.Cohomology.Torsors
  Stacks.Kummer

noncomputable section

namespace SGA.SGA1.ExposeXI

variable {k : Type u} [Field k] [DecidableEq k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) {n : ℕ}
  [NeZero n] {ζ : k} (hζ : IsPrimitiveRoot ζ n) [ConnectedSpace X] {Ω : Type u} [Field Ω]
  [IsAlgClosed Ω] {s : Spec (.of Ω) ⟶ X} {G : Type u} [Group G] (eG : G ≃* Multiplicative (ZMod n))

namespace PrincipalObject

variable (P : PrincipalObject (ExposeV.FEt.fiber Ω s) G)

/-- The automorphism of a principal covering given by an element of `ℤ/n`. -/
def translation (a : ZMod n) : P.X ⟶ P.X := (P.α (eG.symm (Multiplicative.ofAdd a))).unop.hom

omit [NeZero n] [ConnectedSpace X] [IsAlgClosed Ω] in
lemma translation_zero : P.translation eG 0 = 𝟙 P.X := by
  rw [translation, ofAdd_zero, map_one, map_one]
  rfl

omit [NeZero n] [ConnectedSpace X] [IsAlgClosed Ω] in
lemma translation_add (a b : ZMod n) :
    P.translation eG (a + b) = P.translation eG a ≫ P.translation eG b := by
  rw [translation, ofAdd_add, map_mul, map_mul]
  rfl

omit [NeZero n] [ConnectedSpace X] [IsAlgClosed Ω] in
lemma translation_left_comp (a : ZMod n) : (P.translation eG a).left ≫ P.X.hom = P.X.hom :=
  MorphismProperty.Over.w _

/-- The translations make the covering a torsor under `ℤ/n`. -/
lemma isIso_torsorComparison :
    CategoryTheory.IsIso (torsorComparison (fun a ↦ (P.translation eG a).left) (P.translation_left_comp eG)) := by
  let x : GeometricPoint X := ⟨Ω, s⟩
  let T : FiniteEtaleOver X := P.X
  let Y : FiniteEtaleOver X := MorphismProperty.Over.mk ⊤ (𝟙 X) ⟨inferInstance, inferInstance⟩
  let q : T ⟶ Y := MorphismProperty.Over.homMk T.hom (Category.comp_id _)
  let τ (a : ZMod n) : T ⟶ T := P.translation eG a
  have hτq (a : ZMod n) : τ a ≫ q = q :=
    MorphismProperty.Over.Hom.ext (P.translation_left_comp eG a)
  have hfix (t : (finiteEtaleFiberFunctor x).obj T) (a : ZMod n)
      (y : (ExposeV.FEt.fiber Ω s).obj P.X) (hy : ExposeV.FEt.fiberLift Ω s P.X y = t) :
      (finiteEtaleFiberFunctor x).map (τ a) t = ExposeV.FEt.fiberLift Ω s P.X
        ((ExposeV.FEt.fiber Ω s).map (P.translation eG a) y) := by
    rw [ExposeV.FEt.fiberLift_map, ← hy]
  refine isIso_torsorComparison_of_fiber x q τ hτq (fun t a b h ↦ ?_) fun t t' _ ↦ ?_
  · obtain ⟨y, hy⟩ := ExposeV.FEt.fiberLift_surjective Ω s P.X t
    rw [hfix t a y hy, hfix t b y hy] at h
    have h1 := (P.isPrincipalHomogeneous.bijective y).1 (ExposeV.FEt.fiberLift_injective Ω s P.X h)
    exact Multiplicative.ofAdd.injective (eG.symm.injective h1)
  · obtain ⟨y, hy⟩ := ExposeV.FEt.fiberLift_surjective Ω s P.X t
    obtain ⟨y', hy'⟩ := ExposeV.FEt.fiberLift_surjective Ω s P.X t'
    obtain ⟨g, hg⟩ := (P.isPrincipalHomogeneous.bijective y).2 y'
    refine ⟨Multiplicative.toAdd (eG g), ?_⟩
    rw [hfix t _ y hy, ← hy', ← hg, translation, ofAdd_toAdd, eG.symm_apply_apply]

instance : Etale P.X.hom := P.X.prop.2

instance : Surjective P.X.hom := by
  have : Nonempty P.X.left :=
    ⟨(ExposeV.FEt.fiberLift Ω s P.X P.nonempty.some).1 (default : Spec (.of Ω))⟩
  let T : FiniteEtaleOver X := P.X
  have : Nonempty T.left := this
  exact ⟨surjective_of_finiteEtale T⟩

/-- The torsor under `μ_n` defined by a principal covering with group `ℤ/n`. -/
def torsor : AbelianTorsor (rootsOfUnitySheaf.{u, 0} X n) :=
  schemeTorsor f hζ P.X.hom (fun a ↦ (P.translation eG a).left) (P.translation_left_comp eG)
    (by rw [translation_zero]; rfl) (fun a b ↦ by rw [translation_add]; rfl)
    (isFreeTranslation_of_isIso _ _ (P.isIso_torsorComparison eG))
    (isLocallyTransitive_of_isIso _ _ (P.isIso_torsorComparison eG))

end PrincipalObject

omit [ConnectedSpace X] [NeZero n] [DecidableEq k] in
/-- The scheme which represents a torsor is surjective over the base. -/
lemma surjective_of_torsor (F : AbelianTorsor (rootsOfUnitySheaf.{u, 0} X n)) {V : X.Etale}
    (e : F.1.presheaf ≅ uliftYoneda.{u + 1}.obj V) : Surjective V.hom := by
  refine ⟨fun x ↦ ?_⟩
  obtain ⟨R, hR, hF⟩ := F.2 (Scheme.Etale.top X)
  obtain ⟨U, g, v, hg, hv⟩ := (Scheme.mem_smallEtaleTopology_iff _ _).1 hR x
  obtain ⟨t⟩ := hF hg
  let σ : U ⟶ V := torsorPoint F e t
  have hw : U.hom = g.left := (MorphismProperty.Over.w g).symm.trans (Category.comp_id g.left)
  have hσ : σ.left ≫ V.hom = U.hom := MorphismProperty.Over.w σ
  refine ⟨σ.left v, ?_⟩
  rw [← Scheme.Hom.comp_apply, hσ, hw]
  exact hv

include f hζ in
/-- Every torsor under `μ_n` comes from a principal covering. -/
theorem exists_principalObject (F : AbelianTorsor (rootsOfUnitySheaf.{u, 0} X n)) :
    ∃ P : PrincipalObject (ExposeV.FEt.fiber Ω s) G, F.IsIsomorphic (P.torsor f hζ eG) := by
  let z₀ : Spec (CommRingCat.of Ω) := Classical.arbitrary _
  obtain ⟨V, hV, ⟨e⟩⟩ := exists_isFinite_iso_uliftYoneda_of_torsor f hζ F
  have hV' : Etale V.hom := V.prop
  have hsurj := surjective_of_torsor F e
  let T : ExposeV.FEt X := MorphismProperty.Over.mk ⊤ V.hom ⟨hV, hV'⟩
  let τ (a : ZMod n) : T ⟶ T := MorphismProperty.Over.homMk (torsorTranslation f hζ F e a).left
    (torsorTranslation_left_comp f hζ F e a)
  have hτ0 : τ 0 = 𝟙 T := MorphismProperty.Over.Hom.ext (by
    change (torsorTranslation f hζ F e 0).left = _
    rw [torsorTranslation_zero]
    rfl)
  have hτadd (a b : ZMod n) : τ (a + b) = τ a ≫ τ b := MorphismProperty.Over.Hom.ext (by
    change (torsorTranslation f hζ F e (a + b)).left = _
    rw [torsorTranslation_add]
    rfl)
  let A (a : ZMod n) : Aut T := ⟨τ a, τ (-a), by rw [← hτadd, add_neg_cancel, hτ0],
    by rw [← hτadd, neg_add_cancel, hτ0]⟩
  let α : G →* (Aut T)ᵐᵒᵖ :=
    { toFun g := MulOpposite.op (A (Multiplicative.toAdd (eG g)))
      map_one' := by
        rw [map_one, toAdd_one]
        exact congrArg MulOpposite.op (Iso.ext hτ0)
      map_mul' g h := by
        rw [map_mul, toAdd_mul, ← MulOpposite.op_mul]
        exact congrArg MulOpposite.op (Iso.ext (hτadd _ _)) }
  have hfree := isFreeTranslation_torsorTranslation f hζ F e
  have htrans := isLocallyTransitive_torsorTranslation f hζ F e
  have hmap (g : G) (x : (ExposeV.FEt.fiber Ω s).obj T) :
      ExposeV.FEt.fiberPoint Ω ((ExposeV.FEt.fiber Ω s).map (α g).unop.hom x) = ExposeV.FEt.fiberPoint Ω x ≫
        (torsorTranslation f hζ F e (Multiplicative.toAdd (eG g))).left :=
    ExposeV.FEt.fiberPoint_map Ω (α g).unop.hom x
  have hprin : ExposeV.IsPrincipalHomogeneous (ExposeV.FEt.fiber Ω s) α := by
    intro x y
    obtain ⟨O, hO, hOa⟩ := htrans (ExposeV.FEt.fiberPoint Ω x) (ExposeV.FEt.fiberPoint Ω y) ((ExposeV.FEt.fiberPoint_comp Ω x).trans (ExposeV.FEt.fiberPoint_comp Ω y).symm)
    have hz₀ : z₀ ∈ ⨆ a, O a := by
      rw [hO.iSup_eq_top]
      exact TopologicalSpace.Opens.mem_top z₀
    obtain ⟨a, ha⟩ := TopologicalSpace.Opens.mem_iSup.1 hz₀
    have htop : O a = ⊤ := by
      refine top_le_iff.1 fun z _ ↦ ?_
      rw [Subsingleton.elim z z₀]
      exact ha
    have hy : ExposeV.FEt.fiberPoint Ω y = ExposeV.FEt.fiberPoint Ω x ≫ (torsorTranslation f hζ F e a).left := by
      have : IsIso (O a).ι := by
        rw [htop]
        exact inferInstanceAs (IsIso (Scheme.topIso _).hom)
      exact (cancel_epi (O a).ι).1 (hOa a)
    refine ⟨eG.symm (Multiplicative.ofAdd a), ExposeV.FEt.fiber_ext_point Ω ?_, fun g hg ↦ ?_⟩
    · rw [hmap, hy, eG.apply_symm_apply, toAdd_ofAdd]
    · have h1 : ExposeV.FEt.fiberPoint Ω x ≫ (torsorTranslation f hζ F e (Multiplicative.toAdd (eG g))).left =
          ExposeV.FEt.fiberPoint Ω x ≫ (torsorTranslation f hζ F e a).left := by
        rw [← hmap, ← hy]
        exact congrArg (fun z ↦ ExposeV.FEt.fiberPoint Ω z) hg
      have h2 : Multiplicative.toAdd (eG g) = a := by
        by_contra hab
        exact (hfree (ExposeV.FEt.fiberPoint Ω x) hab h1).false z₀
      rw [← h2, ofAdd_toAdd, eG.symm_apply_apply]
  have hnonempty : Nonempty ((ExposeV.FEt.fiber Ω s).obj T) := by
    have hne : Nonempty T.left := by
      obtain ⟨v, -⟩ := hsurj.surj (s z₀)
      exact ⟨v⟩
    exact (not_initial_iff_fiber_nonempty (ExposeV.FEt.fiber Ω s) T).1
      ((ExposeV.FEt.nonempty_left_iff_not_isInitial T).1 hne)
  let P : PrincipalObject (ExposeV.FEt.fiber Ω s) G := ⟨T, α, hprin, hnonempty⟩
  refine ⟨P, ?_⟩
  have h := isIsomorphic_schemeTorsor f hζ F e
  have hτ : (fun a ↦ (torsorTranslation f hζ F e a).left) =
      fun a ↦ (P.translation eG a).left := by
    funext a
    change _ = (torsorTranslation f hζ F e
      (Multiplicative.toAdd (eG (eG.symm (Multiplicative.ofAdd a))))).left
    rw [eG.apply_symm_apply, toAdd_ofAdd]
  have key : ∀ (τ' : ZMod n → (V.left ⟶ V.left)) (h1 : ∀ a, τ' a ≫ V.hom = V.hom)
      (h2 : τ' 0 = 𝟙 _) (h3 : ∀ a b, τ' (a + b) = τ' a ≫ τ' b) (h4 : IsFreeTranslation τ')
      (h5 : IsLocallyTransitive τ' V.hom),
      (fun a ↦ (torsorTranslation f hζ F e a).left) = τ' →
      F.IsIsomorphic (schemeTorsor f hζ V.hom τ' h1 h2 h3 h4 h5) := by
    rintro τ' h1 h2 h3 h4 h5 rfl
    exact h
  exact key _ _ _ _ _ _ hτ

omit [ConnectedSpace X] in
/-- The action of the roots of unity is compatible with equivariant morphisms. -/
lemma rootSMul_comp_of_equivariant {T T' W : Scheme.{u}} (τ : ZMod n → (T ⟶ T))
    (τ' : ZMod n → (T' ⟶ T')) (g : W ⟶ X) (φ : T ⟶ T') (h : ∀ a, τ a ≫ φ = φ ≫ τ' a)
    (x : Γ(W, ⊤)) (hx hx' : x ^ n = 1) (σ : W ⟶ T) :
    rootSMul f hζ τ g x hx σ ≫ φ = rootSMul f hζ τ' g x hx' (σ ≫ φ) := by
  refine piece_hom_ext f hζ g x _ _ fun a ↦ ?_
  rw [ι_rootSMul, ← Category.assoc, ι_rootSMul, Category.assoc, Category.assoc, h,
    Category.assoc]

/-- An isomorphism of principal coverings gives an isomorphism of torsors. -/
lemma torsor_isIsomorphic_of_isIso {P Q : PrincipalObject (ExposeV.FEt.fiber Ω s) G}
    (h : P.IsIso Q) :
    (P.torsor f hζ eG).IsIsomorphic (Q.torsor f hζ eG) := by
  obtain ⟨φ, hφ⟩ := h
  let j : Scheme.Etale.mk P.X.hom ≅ Scheme.Etale.mk Q.X.hom :=
    { hom := MorphismProperty.Over.homMk φ.hom.left (MorphismProperty.Over.w φ.hom)
      inv := MorphismProperty.Over.homMk φ.inv.left (MorphismProperty.Over.w φ.inv)
      hom_inv_id := MorphismProperty.Over.Hom.ext
        (congrArg (fun ψ : P.X ⟶ P.X ↦ ψ.left) φ.hom_inv_id)
      inv_hom_id := MorphismProperty.Over.Hom.ext
        (congrArg (fun ψ : Q.X ⟶ Q.X ↦ ψ.left) φ.inv_hom_id) }
  have hτ (a : ZMod n) : (P.translation eG a).left ≫ φ.hom.left =
      φ.hom.left ≫ (Q.translation eG a).left :=
    congrArg (fun ψ : P.X ⟶ Q.X ↦ ψ.left) (hφ (eG.symm (Multiplicative.ofAdd a)))
  refine ⟨{ hom := uliftYoneda.{u + 1}.map j.hom, map_act := fun U m t ↦ ?_ },
    (inferInstance : CategoryTheory.IsIso (uliftYoneda.{u + 1}.mapIso j).hom)⟩
  refine ULift.ext _ _ (MorphismProperty.Over.Hom.ext ?_)
  have hx := sectionRootVal_pow U m
  change rootSMul f hζ (fun a ↦ (P.translation eG a).left) U.unop.hom (sectionRootVal U m) hx
      t.down.left ≫ φ.hom.left =
    rootSMul f hζ (fun a ↦ (Q.translation eG a).left) U.unop.hom (sectionRootVal U m) hx
      (t.down.left ≫ φ.hom.left)
  exact rootSMul_comp_of_equivariant f hζ _ _ _ φ.hom.left hτ _ _ _ _

/-- Principal coverings with isomorphic torsors are isomorphic. -/
lemma isIso_of_torsor_isIsomorphic {P Q : PrincipalObject (ExposeV.FEt.fiber Ω s) G}
    (h : (P.torsor f hζ eG).IsIsomorphic (Q.torsor f hζ eG)) : P.IsIso Q := by
  obtain ⟨e, -⟩ := h
  obtain ⟨φ, hφ, hτ⟩ := exists_hom_of_pseudoTorsorHom f hζ P.X.hom Q.X.hom
    (fun a ↦ (P.translation eG a).left) (fun a ↦ (Q.translation eG a).left)
    (P.translation_left_comp eG) (Q.translation_left_comp eG)
    (by rw [PrincipalObject.translation_zero]; rfl) (by rw [PrincipalObject.translation_zero]; rfl)
    (fun a b ↦ by rw [PrincipalObject.translation_add]; rfl)
    (fun a b ↦ by rw [PrincipalObject.translation_add]; rfl)
    (isFreeTranslation_of_isIso _ _ (P.isIso_torsorComparison eG))
    (isFreeTranslation_of_isIso _ _ (Q.isIso_torsorComparison eG))
    (isLocallyTransitive_of_isIso _ _ (P.isIso_torsorComparison eG))
    (isLocallyTransitive_of_isIso _ _ (Q.isIso_torsorComparison eG)) e
  let ψ : P.X ⟶ Q.X := MorphismProperty.Over.homMk φ hφ
  have hψ (g : G) : (P.α g).unop.hom ≫ ψ = ψ ≫ (Q.α g).unop.hom := by
    apply MorphismProperty.Over.Hom.ext
    have h1 := hτ (Multiplicative.toAdd (eG g))
    simp only [PrincipalObject.translation, ofAdd_toAdd, eG.symm_apply_apply] at h1
    exact h1
  have hbij : Function.Bijective ((ExposeV.FEt.fiber Ω s).map ψ) := by
    obtain ⟨x⟩ := P.nonempty
    have hP := P.isPrincipalHomogeneous.bijective x
    have hQ := Q.isPrincipalHomogeneous.bijective ((ExposeV.FEt.fiber Ω s).map ψ x)
    have hcomp (g : G) : (ExposeV.FEt.fiber Ω s).map ψ
        ((ExposeV.FEt.fiber Ω s).map (P.α g).unop.hom x) =
        (ExposeV.FEt.fiber Ω s).map (Q.α g).unop.hom ((ExposeV.FEt.fiber Ω s).map ψ x) := by
      rw [← FintypeCat.comp_apply, ← Functor.map_comp, hψ, Functor.map_comp,
        FintypeCat.comp_apply]
    refine ⟨fun y y' hy ↦ ?_, fun z ↦ ?_⟩
    · obtain ⟨g, rfl⟩ := hP.2 y
      obtain ⟨g', rfl⟩ := hP.2 y'
      rw [hcomp, hcomp] at hy
      rw [hQ.1 hy]
    · obtain ⟨g, rfl⟩ := hQ.2 z
      exact ⟨_, hcomp g⟩
  have : CategoryTheory.IsIso ((ExposeV.FEt.fiber Ω s).map ψ) :=
    (ConcreteCategory.isIso_iff_bijective _).2 hbij
  have : CategoryTheory.IsIso ψ := isIso_of_reflects_iso ψ (ExposeV.FEt.fiber Ω s)
  exact ⟨asIso ψ, hψ⟩

/-- The isomorphism classes of principal coverings with group `ℤ/n` correspond to the isomorphism
classes of torsors under `μ_n` on the small étale site. -/
def principalH1EquivTorsorClasses :
    PrincipalH1 (ExposeV.FEt.fiber Ω s) G ≃ torsorIsoClasses (rootsOfUnitySheaf.{u, 0} X n) :=
  Equiv.ofBijective
    (Quotient.lift (fun P ↦ Quotient.mk (torsorSetoid _) (P.torsor f hζ eG))
      fun _ _ h ↦ Quotient.sound (torsor_isIsomorphic_of_isIso f hζ eG h))
    ⟨fun c c' h ↦ by
      induction c using Quotient.inductionOn with | h P => ?_
      induction c' using Quotient.inductionOn with | h Q => ?_
      exact Quotient.sound (isIso_of_torsor_isIsomorphic f hζ eG (Quotient.exact h)),
    fun c ↦ by
      induction c using Quotient.inductionOn with | h F => ?_
      obtain ⟨P, hP⟩ := exists_principalObject (s := s) f hζ eG F
      exact ⟨Quotient.mk _ P, Quotient.sound ((torsorSetoid _).symm hP)⟩⟩

/-- For a commutative group, conjugation does nothing. -/
def contHomConjEquivOfComm {A π : Type*} [CommGroup A] [TopologicalSpace A] [Group π]
    [TopologicalSpace π] : ContHomConj A π ≃ {ρ : π →* A // Continuous ρ} where
  toFun := Quotient.lift id fun ρ ρ' ⟨g, h⟩ ↦ Subtype.ext (MonoidHom.ext fun σ ↦ by
    have := h σ
    rw [mul_comm, ← mul_assoc, mul_inv_cancel, one_mul] at this
    exact this.symm)
  invFun := Quotient.mk _
  left_inv c := by
    induction c using Quotient.inductionOn with | h ρ => rfl
  right_inv _ := rfl

include f hζ in
/-- XI.5 `(*)` for the sheaf `μ_n` on the small étale site: let `X` be a connected scheme over a
field which contains a primitive `n`-th root of unity. Then `H¹(X, μ_n)`, in the sense of the Stacks
library, has as many elements as the set of continuous homomorphisms from `π₁(X)` to a discrete
commutative group `A` which is cyclic of order `n`. The geometric point has an algebraically closed
field. -/
theorem natCard_h1_rootsOfUnity {A : Type u} [CommGroup A] [TopologicalSpace A]
    [DiscreteTopology A] (eA : A ≃* Multiplicative (ZMod n)) (s : Spec (.of Ω) ⟶ X) :
    Nat.card (Sheaf.H.{u + 1} (rootsOfUnitySheaf.{u, 0} X n) 1) =
      Nat.card {ρ : ExposeV.etaleFundamentalGroup Ω s →* A // Continuous ρ} := by
  have : Finite A := Finite.of_equiv _ eA.toEquiv.symm
  exact Nat.card_congr ((torsorIsoClassesEquivH1 (rootsOfUnitySheaf.{u, 0} X n)).symm.trans
    ((principalH1EquivTorsorClasses f hζ eA).symm.trans
      ((principalH1Equiv (F := ExposeV.FEt.fiber Ω s) (G := A)).trans contHomConjEquivOfComm)))

end SGA.SGA1.ExposeXI
