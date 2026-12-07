/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXI.FundamentalGroupCohomology
import SGA.SGA1.ExposeXIII.DirectImageR1StalkClass

/-!
# SGA 1, Exposé XIII, 4.5.2: the sheaf `R¹f_* C` and the action of `π₁(S)`

Let `f : X ⟶ S` be a morphism with a section, as in XIII 4.3, and `C` a finite `L`-group. The sheaf `R¹f_* C` is locally constant, so it is represented by a covering
`R` of `S`, which is given by a set with an action of `π₁(S)`.

* `exists_fibre_directImageR1_equiv`: this set is the set of the homomorphisms `π₁^L(X_s) → C`, modulo the inner automorphisms of `C`. The action of `π₁(S)` comes from
  its action on `π₁^L(X_s)`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite PreGaloisCategory IsLocalRing
open AlgebraicGeometry.Scheme (SectionMap locConstGroup locConstConstantGroup isSheaf_locConstGroup etaleYoneda)
open AlgebraicGeometry.Scheme.ConstantGroup (IsTorsorAction)

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA1.ExposeXIII

section Total

variable {X S : Scheme.{u}} {f : X ⟶ S} {C : Type u} [Group C] {Ω : Type u} [Field Ω] [IsSepClosed Ω] {S₁ : S.Etale} [IsFinite S₁.hom]
  {E : (overEtale f S₁).Etale} [IsFinite E.hom] {ρ : C → (E ⟶ E)} (hρ : IsTorsorAction E ρ) {y : Spec (.of Ω) ⟶ X}

omit [IsSepClosed Ω] in
include hρ in
lemma coveringTotalAct_map_one (z : (ExposeV.FEt.fiber Ω y).obj (coveringTotal E)) :
    (ExposeV.FEt.fiber Ω y).map (coveringTotalAct (ρ 1)) z = z := by
  refine ExposeV.FEt.fiber_ext_point Ω ?_
  rw [ExposeV.FEt.fiberPoint_map, hρ.one]
  exact Category.comp_id _

omit [IsSepClosed Ω] in
include hρ in
lemma coveringTotalAct_map_mul (c d : C) (z : (ExposeV.FEt.fiber Ω y).obj (coveringTotal E)) :
    (ExposeV.FEt.fiber Ω y).map (coveringTotalAct (ρ (c * d))) z =
      (ExposeV.FEt.fiber Ω y).map (coveringTotalAct (ρ c)) ((ExposeV.FEt.fiber Ω y).map (coveringTotalAct (ρ d)) z) := by
  refine ExposeV.FEt.fiber_ext_point Ω ?_
  rw [ExposeV.FEt.fiberPoint_map, ExposeV.FEt.fiberPoint_map, ExposeV.FEt.fiberPoint_map, hρ.mul, Category.assoc]
  rfl

omit [IsSepClosed Ω] in
include hρ in
lemma coveringTotalAct_injective {c d : C} {z : (ExposeV.FEt.fiber Ω y).obj (coveringTotal E)}
    (h : (ExposeV.FEt.fiber Ω y).map (coveringTotalAct (ρ c)) z = (ExposeV.FEt.fiber Ω y).map (coveringTotalAct (ρ d)) z) : c = d := by
  have h₁ : (ExposeV.FEt.fiber Ω y).map (coveringTotalAct (ρ (d⁻¹ * c))) z = z := by
    rw [coveringTotalAct_map_mul hρ, h, ← coveringTotalAct_map_mul hρ, inv_mul_cancel, coveringTotalAct_map_one hρ]
  have h₂ := congrArg (ExposeV.FEt.fiberPoint Ω) h₁
  rw [ExposeV.FEt.fiberPoint_map] at h₂
  exact (inv_mul_eq_one.1 (eq_one_of_comp_rho_eq hρ _ h₂)).symm

include hρ in
/-- The group acts transitively on the points over a point of `X ×_S S₁`. -/
lemma exists_coveringTotalAct_eq (z z' : (ExposeV.FEt.fiber Ω y).obj (coveringTotal E))
    (h : ExposeV.FEt.fiberPoint Ω z ≫ E.hom = ExposeV.FEt.fiberPoint Ω z' ≫ E.hom) :
    ∃ c, (ExposeV.FEt.fiber Ω y).map (coveringTotalAct (ρ c)) z = z' := by
  obtain ⟨c, hc⟩ := exists_comp_rho_eq hρ _ _ h
  exact ⟨c, ExposeV.FEt.fiber_ext_point Ω ((ExposeV.FEt.fiberPoint_map Ω _ z).trans hc)⟩

variable {Xs : Scheme.{u}} {m : Xs ⟶ X} {s : Spec (.of Ω) ⟶ S} {fs : Xs ⟶ Spec (.of Ω)} (w : m ≫ f = fs ≫ s) {a : Spec (.of Ω) ⟶ Xs}

include w in
/-- The elements of `π₁(X_s)` fix the points of `X ×_S S₁`. -/
lemma fiberPoint_smul_total (γ : FundamentalGroup a) (z : (ExposeV.FEt.fiber Ω (a ≫ m)).obj (coveringTotal E)) :
    ExposeV.FEt.fiberPoint Ω (FundamentalGroup.map m a γ • z) ≫ E.hom = ExposeV.FEt.fiberPoint Ω z ≫ E.hom := by
  have hκ : FundamentalGroup.map m a γ ∈ (FundamentalGroup.map f (a ≫ m)).ker := by
    have h₁ := ExposeV.etaleFundamentalGroup.map_comp_map_eq_one Ω m f fs s w a (ExposeV.etaleFundamentalGroup.eq_one_of_isSepClosed Ω Ω _)
    exact DFunLike.congr_fun h₁ γ
  have h₁ : FundamentalGroup.map m a γ • (ExposeV.FEt.fiber Ω (a ≫ m)).map (coveringTotalHom E) z =
      (ExposeV.FEt.fiber Ω (a ≫ m)).map (coveringTotalHom E) z :=
    smul_eq_of_mem_ker (ExposeV.FEt.pullback f) (fiberPullbackIso f (a ≫ m)) hκ _
  have h₂ : (ExposeV.FEt.fiber Ω (a ≫ m)).map (coveringTotalHom E) (FundamentalGroup.map m a γ • z) =
      (ExposeV.FEt.fiber Ω (a ≫ m)).map (coveringTotalHom E) z := (mulAction_naturality _ _ (coveringTotalHom E) z).symm.trans h₁
  have h₄ := congrArg (ExposeV.FEt.fiberPoint Ω) h₂
  rw [ExposeV.FEt.fiberPoint_map, ExposeV.FEt.fiberPoint_map] at h₄
  exact h₄

include hρ w in
/-- Every point of a torsor on `X ×_S S₁` gives a homomorphism `π₁(X_s) → C`. -/
lemma exists_isMonodromyAt_total (z : (ExposeV.FEt.fiber Ω (a ≫ m)).obj (coveringTotal E)) :
    ∃ Θ : FundamentalGroup a →* C, IsMonodromyAt (fun c ↦ coveringTotalAct (ρ c)) (FundamentalGroup.map m a) z Θ := by
  choose c hc using fun γ : FundamentalGroup a ↦ exists_coveringTotalAct_eq hρ z (FundamentalGroup.map m a γ • z) (fiberPoint_smul_total w γ z).symm
  have hcomm (σ : FundamentalGroup (a ≫ m)) (d : C) (y : (ExposeV.FEt.fiber Ω (a ≫ m)).obj (coveringTotal E)) :
      σ • (ExposeV.FEt.fiber Ω (a ≫ m)).map (coveringTotalAct (ρ d)) y = (ExposeV.FEt.fiber Ω (a ≫ m)).map (coveringTotalAct (ρ d)) (σ • y) :=
    mulAction_naturality _ σ _ y
  refine ⟨{ toFun γ := (c γ)⁻¹, map_one' := ?_, map_mul' := fun γ δ ↦ ?_ }, fun γ ↦ ?_⟩
  · rw [inv_eq_one]
    refine coveringTotalAct_injective hρ (z := z) ?_
    rw [hc, map_one, one_smul, coveringTotalAct_map_one hρ]
  · have h₁ : c (γ * δ) = c δ * c γ := coveringTotalAct_injective hρ (z := z)
      (by rw [hc, map_mul, mul_smul, ← hc δ, hcomm, ← hc γ, ← coveringTotalAct_map_mul hρ])
    rw [h₁, mul_inv_rev]
  · change _ = (ExposeV.FEt.fiber Ω (a ≫ m)).map (coveringTotalAct (ρ (c γ)⁻¹⁻¹)) z
    rw [inv_inv, hc]

omit [IsSepClosed Ω] in
include hρ in
/-- The homomorphism at another point over the same point of `X ×_S S₁`. -/
lemma isMonodromyAt_total_conj {z : (ExposeV.FEt.fiber Ω (a ≫ m)).obj (coveringTotal E)} {Θ Θ' : FundamentalGroup a →* C}
    (hz : IsMonodromyAt (fun c ↦ coveringTotalAct (ρ c)) (FundamentalGroup.map m a) z Θ) (d : C) (hΘ : ∀ γ, Θ' γ = d * Θ γ * d⁻¹) :
    IsMonodromyAt (fun c ↦ coveringTotalAct (ρ c)) (FundamentalGroup.map m a) ((ExposeV.FEt.fiber Ω (a ≫ m)).map (coveringTotalAct (ρ d)) z) Θ' := fun γ ↦ by
  rw [mulAction_naturality, hz γ, hΘ, ← coveringTotalAct_map_mul hρ, ← coveringTotalAct_map_mul hρ]
  congr 3
  group

include hρ w in
/-- Let `σ` be an element of `π₁(X)`, and `z` a point with homomorphism `Θ`. The homomorphism `Θ'` of `σ z` satisfies: `Θ'(y') = Θ(y)` if `y'` and `σ y σ⁻¹` have the
same image in `π'₁(X)`. -/
lemma exists_isMonodromyAt_smul {L : Set ℕ} (hL : IsLGroup L C) {z : (ExposeV.FEt.fiber Ω (a ≫ m)).obj (coveringTotal E)} {Θ : FundamentalGroup a →* C}
    (hz : IsMonodromyAt (fun c ↦ coveringTotalAct (ρ c)) (FundamentalGroup.map m a) z Θ) (σ : FundamentalGroup (a ≫ m)) :
    ∃ Θ' : FundamentalGroup a →* C, IsMonodromyAt (fun c ↦ coveringTotalAct (ρ c)) (FundamentalGroup.map m a) (σ • z) Θ' ∧
      ∀ y y' : FundamentalGroup a, (FundamentalGroup.map m a y')⁻¹ * (σ * FundamentalGroup.map m a y * σ⁻¹) ∈ primeKernel L (FundamentalGroup.map f (a ≫ m)) →
        Θ' y' = Θ y := by
  obtain ⟨Θ', hΘ'⟩ := exists_isMonodromyAt_total hρ w (σ • z)
  refine ⟨Θ', hΘ', fun y y' hyy' ↦ ?_⟩
  have h₁ : ((FundamentalGroup.map m a y')⁻¹ * (σ * FundamentalGroup.map m a y * σ⁻¹)) • (σ • z) = σ • z :=
    primeKernel_le_stabilizer hL hρ (a ≫ m) (σ • z) hyy'
  have h₂ : FundamentalGroup.map m a y' • (σ • z) = σ • (FundamentalGroup.map m a y • z) := by
    rw [mul_smul, inv_smul_eq_iff] at h₁
    rw [← h₁, mul_smul, mul_smul, inv_smul_smul]
  rw [hΘ' y', hz y, mulAction_naturality] at h₂
  exact inv_injective (coveringTotalAct_injective hρ h₂)

end Total

section Main

variable {X S : Scheme.{u}} {f : X ⟶ S} {C : Type u} [Group C] {A : Sheaf S.smallEtaleTopology (Type u)}
  {c : ∀ U : S.Etale, R1Torsor f (locConstGroup X C) U → A.obj.obj (op U)} (hA : IsDirectImageR1 f (locConstGroup X C) A c)
  {R : S.Etale} [IsFinite R.hom] (r : (etaleYoneda S).obj R ≅ A)

/-- The map to `R` given by a section of `A`, if `A` is represented by `R`. -/
noncomputable def classHom {U : S.Etale} (x : A.obj.obj (op U)) : U ⟶ R := r.inv.hom.app (op U) x

omit [IsFinite R.hom] in
lemma comp_classHom {U V : S.Etale} (a : V ⟶ U) (x : A.obj.obj (op U)) : a ≫ classHom r x = classHom r (A.obj.map a.op x) :=
  (NatTrans.naturality_apply r.inv.hom a.op x).symm

omit [IsFinite R.hom] in
lemma hom_classHom {U : S.Etale} (x : A.obj.obj (op U)) : r.hom.hom.app (op U) (classHom r x) = x :=
  congrArg (fun k : A ⟶ A ↦ k.hom.app (op U) x) r.inv_hom_id

omit [IsFinite R.hom] in
lemma classHom_injective {U : S.Etale} {x y : A.obj.obj (op U)} (h : classHom r x = classHom r y) : x = y := by
  rw [← hom_classHom r x, h, hom_classHom]

variable {Ω : Type u} [Field Ω] [IsSepClosed Ω] {s : Spec (.of Ω) ⟶ S} {Xs : Scheme.{u}} {m : Xs ⟶ X} {fs : Xs ⟶ Spec (.of Ω)}
  (hXs : IsPullback m fs f s) {a : Spec (.of Ω) ⟶ Xs}

variable (c) in
/-- The point `x` of the fibre of `R` has the homomorphism `Θ`: there are an étale covering `S₁` of `S`, a torsor on `X ×_S S₁` and a point `z` of this torsor, such that
the class of the torsor gives `x`, and the action of `π₁(X_s)` on `z` is given by `Θ`. -/
def HasFibreClass (x : (ExposeV.FEt.fiber Ω ((a ≫ m) ≫ f)).obj (coveringBase R)) (Θ : FundamentalGroup a →* C) : Prop :=
  ∃ (S₁ : S.Etale) (_ : IsFinite S₁.hom) (P : Torsor (overEtale f S₁).smallEtaleTopology (locConstGroup (overEtale f S₁) C)) (N : TorsorModel P)
    (z : (ExposeV.FEt.fiber Ω (a ≫ m)).obj (coveringTotal N.E)),
    IsMonodromyAt (fun c ↦ coveringTotalAct (N.ρ c)) (FundamentalGroup.map m a) z Θ ∧
      ExposeV.FEt.fiberPoint Ω z ≫ N.E.hom ≫ overBase f S₁ ≫ (classHom r (c S₁ P)).left = ExposeV.FEt.fiberPoint Ω x

omit [IsFinite R.hom] [IsSepClosed Ω] in
/-- Two maps to `R` which agree at a geometric point agree near this point. -/
lemma exists_comp_eq_of_point {U U' : S.Etale} (j : U ⟶ R) (j' : U' ⟶ R) (k : Spec (.of Ω) ⟶ U.left) (k' : Spec (.of Ω) ⟶ U'.left)
    (h : k ≫ j.left = k' ≫ j'.left) [IsSepClosed Ω] :
    ∃ (W : S.Etale) (b : W ⟶ U) (b' : W ⟶ U') (t : Spec (.of Ω) ⟶ W.left), t ≫ b.left = k ∧ t ≫ b'.left = k' ∧ b ≫ j = b' ≫ j' := by
  have hj : j.left ≫ R.hom = U.hom := MorphismProperty.Over.w j
  have hj' : j'.left ≫ R.hom = U'.hom := MorphismProperty.Over.w j'
  let W₀ := Scheme.Etale.fibreProd U U'
  let d : W₀ ⟶ U := Scheme.Etale.fibreFst U U'
  let d' : W₀ ⟶ U' := Scheme.Etale.fibreSnd U U'
  let t₀ : Spec (.of Ω) ⟶ W₀.left := pullback.lift k k' (by rw [← hj, ← hj', reassoc_of% h])
  have ht₀ : t₀ ≫ d.left = k := pullback.lift_fst _ _ _
  have ht₀' : t₀ ≫ d'.left = k' := pullback.lift_snd _ _ _
  obtain ⟨V, e, ⟨v, hv⟩, he⟩ := exists_comp_eq_of_agree (d ≫ j) (d' ≫ j') t₀ (by
    change t₀ ≫ d.left ≫ j.left = t₀ ≫ d'.left ≫ j'.left
    rw [reassoc_of% ht₀, reassoc_of% ht₀', h]) (closedPoint Ω)
  obtain ⟨t, ht, -⟩ := exists_lift_geometric e t₀ v hv
  refine ⟨V, e ≫ d, e ≫ d', t, ?_, ?_, ?_⟩
  · change t ≫ e.left ≫ d.left = k
    rw [reassoc_of% ht, ht₀]
  · change t ≫ e.left ≫ d'.left = k'
    rw [reassoc_of% ht, ht₀']
  · rw [Category.assoc, Category.assoc, he]

section Point

variable (ha : a ≫ fs = 𝟙 _) {S₁ : S.Etale} [IsFinite S₁.hom] {E : (overEtale f S₁).Etale} [IsFinite E.hom]
  (z : (ExposeV.FEt.fiber Ω (a ≫ m)).obj (coveringTotal E))

/-- The point of `S₁` under a point of a covering of `X ×_S S₁`. -/
noncomputable def basePoint : Spec (.of Ω) ⟶ S₁.left := ExposeV.FEt.fiberPoint Ω z ≫ E.hom ≫ overBase f S₁

omit [IsSepClosed Ω] in
include ha hXs in
lemma basePoint_hom : basePoint z ≫ S₁.hom = s := by
  have h₁ : ExposeV.FEt.fiberPoint Ω z ≫ E.hom ≫ overProj f S₁ = a ≫ m := ExposeV.FEt.fiberPoint_comp Ω z
  have h₂ : overBase f S₁ ≫ S₁.hom = overProj f S₁ ≫ f := pullback.condition
  have h₃ := congrArg (· ≫ f) h₁
  simp only [Category.assoc] at h₃
  rw [basePoint, Category.assoc, Category.assoc, h₂, h₃, hXs.w, reassoc_of% ha]

omit [IsSepClosed Ω] in
include ha in
lemma comp_fibreToOver_basePoint : a ≫ fibreToOver hXs.w (basePoint z) (basePoint_hom hXs ha z) = ExposeV.FEt.fiberPoint Ω z ≫ E.hom := by
  have h₁ : ExposeV.FEt.fiberPoint Ω z ≫ E.hom ≫ overProj f S₁ = a ≫ m := ExposeV.FEt.fiberPoint_comp Ω z
  apply (isPullback_over f S₁).hom_ext
  · rw [Category.assoc, fibreToOver_proj, Category.assoc, h₁]
  · rw [Category.assoc, fibreToOver_base, reassoc_of% ha, Category.assoc]
    rfl

end Point

section Conj

variable (ha : a ≫ fs = 𝟙 _) [Finite C]

include hXs ha in
/-- The homomorphism of a point of a torsor on `X ×_S S₁`, on the inverse image on `X_s`. -/
lemma exists_inverse_isMonodromyAt {S₁ : S.Etale} [IsFinite S₁.hom] {P : Torsor (overEtale f S₁).smallEtaleTopology (locConstGroup (overEtale f S₁) C)}
    (N : TorsorModel P) (z : (ExposeV.FEt.fiber Ω (a ≫ m)).obj (coveringTotal N.E)) {Θ : FundamentalGroup a →* C}
    (hz : IsMonodromyAt (fun c ↦ coveringTotalAct (N.ρ c)) (FundamentalGroup.map m a) z Θ) :
    ∃ (Q : Torsor Xs.smallEtaleTopology (locConstGroup Xs C)) (M : TorsorModel Q) (e₀ : (ExposeV.FEt.fiber Ω a).obj (coveringBase M.E)),
      IsInverseTorsor (F := locConstGroup X C) (lcMap C m) (fibreToOver hXs.w (basePoint z) (basePoint_hom hXs ha z))
        (fibreToOver_proj hXs.w (basePoint z) (basePoint_hom hXs ha z)) P Q ∧
      IsMonodromyAt (fun c ↦ coveringHom (M.ρ c)) (MonoidHom.id _) e₀ Θ := by
  obtain ⟨Q, hQ⟩ := exists_isInverseTorsor (f := f) (F := locConstGroup X C) (isSheaf_locConstGroup X C) (isSheaf_locConstGroup Xs C)
    (isInverseImage_lcMap C m) (isGroupMap_lcMap C m) (fibreToOver hXs.w (basePoint z) (basePoint_hom hXs ha z))
    (fibreToOver_proj hXs.w (basePoint z) (basePoint_hom hXs ha z)) P
  obtain ⟨M⟩ := nonempty_torsorModel Q
  obtain ⟨e₀, he₀⟩ := exists_isMonodromyAt_of_inverse N M _ (fibreToOver_proj hXs.w (basePoint z) (basePoint_hom hXs ha z)) hQ a z
    (comp_fibreToOver_basePoint hXs ha z).symm hz
  exact ⟨Q, M, e₀, hQ, he₀⟩

include hXs ha hA in
/-- Two torsors which give the same point of the fibre of `R` have conjugate homomorphisms. -/
theorem HasFibreClass.exists_conj {x : (ExposeV.FEt.fiber Ω ((a ≫ m) ≫ f)).obj (coveringBase R)} {Θ : FundamentalGroup a →* C}
    (h : HasFibreClass c r x Θ) {U : S.Etale} (P : R1Torsor f (locConstGroup X C) U) (k : Spec (.of Ω) ⟶ U.left) (hk : k ≫ U.hom = s)
    (hx : k ≫ (classHom r (c U P)).left = ExposeV.FEt.fiberPoint Ω x) {Q : Torsor Xs.smallEtaleTopology (locConstGroup Xs C)}
    (hQ : IsInverseTorsor (lcMap C m) (fibreToOver hXs.w k hk) (fibreToOver_proj hXs.w k hk) P Q) (M : TorsorModel Q)
    {e₀ : (ExposeV.FEt.fiber Ω a).obj (coveringBase M.E)} {Θ' : FundamentalGroup a →* C}
    (he₀ : IsMonodromyAt (fun c ↦ coveringHom (M.ρ c)) (MonoidHom.id _) e₀ Θ') : ∃ d, ∀ γ, Θ' γ = d * Θ γ * d⁻¹ := by
  obtain ⟨S₁, hS₁, P₁, N, z, hz, hzx⟩ := h
  obtain ⟨Q₁, M₁, e₁, hQ₁, he₁⟩ := exists_inverse_isMonodromyAt hXs ha N z hz
  obtain ⟨W, b, b', t, ht, ht', hW⟩ := exists_comp_eq_of_point (classHom r (c S₁ P₁)) (classHom r (c U P)) (basePoint z) k (by
    rw [hx, ← hzx, basePoint, Category.assoc, Category.assoc])
  rw [comp_classHom, comp_classHom] at hW
  obtain ⟨i⟩ := nonempty_iso_of_map_class_eq (isSheaf_locConstGroup X C) hA hXs.w (isSheaf_locConstGroup Xs C) (isInverseImage_lcMap C m)
    (isGroupMap_lcMap C m) hQ₁ hQ b b' t ht ht' (classHom_injective r hW)
  exact M₁.exists_conj_of_iso M i he₁ he₀

include hXs ha in
/-- A homomorphism of a point of the fibre of `R` is continuous. -/
theorem HasFibreClass.continuous [ConnectedSpace Xs] [TopologicalSpace C] [DiscreteTopology C]
    {x : (ExposeV.FEt.fiber Ω ((a ≫ m) ≫ f)).obj (coveringBase R)} {Θ : FundamentalGroup a →* C} (h : HasFibreClass c r x Θ) : Continuous Θ := by
  obtain ⟨S₁, hS₁, P₁, N, z, hz, -⟩ := h
  obtain ⟨Q₁, M₁, e₁, -, he₁⟩ := exists_inverse_isMonodromyAt hXs ha N z hz
  exact IsMonodromyAt.continuous (isFibreTorsor_coveringHom M₁.isTorsorAction a) continuous_id he₁

include hXs ha hA in
/-- Two points of the fibre of `R` which have conjugate homomorphisms are equal. -/
theorem HasFibreClass.eq_of_conj [ConnectedSpace Xs] (hcp : IsCohomologicallyProperLEOneGroup (𝟙 S) f (isSheaf_locConstGroup X C))
    {x x' : (ExposeV.FEt.fiber Ω ((a ≫ m) ≫ f)).obj (coveringBase R)} {Θ Θ' : FundamentalGroup a →* C} (h : HasFibreClass c r x Θ)
    (h' : HasFibreClass c r x' Θ') (hd : ∃ d, ∀ γ, Θ' γ = d * Θ γ * d⁻¹) : x = x' := by
  obtain ⟨S₁, hS₁, P₁, N, z, hz, hzx⟩ := h
  obtain ⟨S₂, hS₂, P₂, N', z', hz', hzx'⟩ := h'
  obtain ⟨Q₁, M₁, e₁, hQ₁, he₁⟩ := exists_inverse_isMonodromyAt hXs ha N z hz
  obtain ⟨Q₂, M₂, e₂, hQ₂, he₂⟩ := exists_inverse_isMonodromyAt hXs ha N' z' hz'
  obtain ⟨i⟩ := M₁.nonempty_iso M₂ he₁ he₂ hd
  obtain ⟨W, b, b', t, ht, ht', hW⟩ := exists_map_class_eq_of_iso (isSheaf_locConstGroup X C) hA hXs.w (isSheaf_locConstGroup Xs C)
    (isInverseImage_lcMap C m) (isGroupMap_lcMap C m) hQ₁ hQ₂ hXs hcp.1 i
  have h₁ := congrArg (fun y ↦ t ≫ (classHom r y).left) hW
  rw [← comp_classHom, ← comp_classHom] at h₁
  have h₂ : (t ≫ b.left) ≫ (classHom r (c S₁ P₁)).left = (t ≫ b'.left) ≫ (classHom r (c S₂ P₂)).left := by
    rw [Category.assoc, Category.assoc]
    exact h₁
  rw [ht, ht'] at h₂
  refine ExposeV.FEt.fiber_ext_point Ω ?_
  rw [← hzx, ← hzx']
  simp only [basePoint, Category.assoc] at h₂
  exact h₂

end Conj

section Exists

variable (ha : a ≫ fs = 𝟙 _) [Finite C] {o : S ⟶ X} (hf : IsZeroAcyclic f) (ho : o ≫ f = 𝟙 S)
  (hcp : IsCohomologicallyProperLEOneGroup (𝟙 S) f (isSheaf_locConstGroup X C))
  (hR : Scheme.IsLocallyConstantFiniteSheaf (directImageR1 f (isSheaf_locConstGroup X C)))
  (hAut : ∀ (U : S.Etale) (B : RigidTorsor ho C U), Scheme.IsLocallyConstantFiniteSheaf B.autSheaf)

include hXs ha hf hcp hR hAut in
/-- A torsor on `X_s` comes from a torsor on `X ×_S S₁`, with a point. -/
lemma exists_total_of_fibre (Q : Torsor Xs.smallEtaleTopology (locConstGroup Xs C)) :
    ∃ (S₁ : S.Etale) (_ : IsFinite S₁.hom) (P : Torsor (overEtale f S₁).smallEtaleTopology (locConstGroup (overEtale f S₁) C)) (N : TorsorModel P)
      (z : (ExposeV.FEt.fiber Ω (a ≫ m)).obj (coveringTotal N.E)),
      IsInverseTorsor (F := locConstGroup X C) (lcMap C m) (fibreToOver hXs.w (basePoint z) (basePoint_hom hXs ha z))
        (fibreToOver_proj hXs.w (basePoint z) (basePoint_hom hXs ha z)) P Q := by
  obtain ⟨S₁, hS₁, k, hk, P, hP⟩ := exists_covering_torsor_of_fibre hXs hf ho hcp hR hAut Q
  obtain ⟨N⟩ := nonempty_torsorModel P
  have hN : Etale N.E.hom := N.E.prop
  have hsurj := N.isTorsorAction.surjective
  obtain ⟨p, hp⟩ := N.E.hom.surjective ((a ≫ fibreToOver hXs.w k hk) (closedPoint Ω))
  obtain ⟨t, ht, -⟩ := Scheme.exists_fac_of_etale_of_isSepClosed N.E.hom (a ≫ fibreToOver hXs.w k hk) p
    (hp.trans (congrArg (a ≫ fibreToOver hXs.w k hk) (Subsingleton.elim (α := ↥(Spec (.of Ω))) _ _)))
  have ht' : t ≫ N.E.hom ≫ overProj f S₁ = a ≫ m := by rw [reassoc_of% ht, fibreToOver_proj]
  obtain ⟨z, hz⟩ := exists_fiberPoint_eq (E := coveringTotal N.E) t ht'
  have hb : basePoint z = k := by rw [basePoint, hz, reassoc_of% ht, fibreToOver_base, reassoc_of% ha]
  refine ⟨S₁, hS₁, P, N, z, ?_⟩
  subst hb
  exact hP

omit [IsFinite R.hom] in
include hXs ha hf hcp hR hAut hA in
/-- Every geometric point of `R` over `s` comes from a point of a torsor. -/
lemma exists_total_of_point (p : Spec (.of Ω) ⟶ R.left) (hps : p ≫ R.hom = s) :
    ∃ (S₁ : S.Etale) (_ : IsFinite S₁.hom) (P : Torsor (overEtale f S₁).smallEtaleTopology (locConstGroup (overEtale f S₁) C)) (N : TorsorModel P)
      (z : (ExposeV.FEt.fiber Ω (a ≫ m)).obj (coveringTotal N.E)), basePoint z ≫ (classHom r (c S₁ P)).left = p := by
  obtain ⟨V, b, P₀, ⟨v, hv⟩, hP₀⟩ := hA.exists_local R (r.hom.hom.app (op R) (𝟙 R)) (p (closedPoint Ω))
  obtain ⟨k, hk, -⟩ := exists_lift_geometric b p v hv
  have hb : b.left ≫ R.hom = V.hom := MorphismProperty.Over.w b
  have hks : k ≫ V.hom = s := by rw [← hb, reassoc_of% hk, hps]
  have hclass : classHom r (c V P₀) = b := by
    rw [← hP₀, ← comp_classHom]
    have h₁ : classHom r (r.hom.hom.app (op R) (𝟙 R)) = 𝟙 R := congrArg (fun q : (etaleYoneda S).obj R ⟶ (etaleYoneda S).obj R ↦ q.hom.app (op R) (𝟙 R)) r.hom_inv_id
    rw [h₁, Category.comp_id]
  obtain ⟨Q, hQ⟩ := exists_isInverseTorsor (f := f) (F := locConstGroup X C) (isSheaf_locConstGroup X C) (isSheaf_locConstGroup Xs C)
    (isInverseImage_lcMap C m) (isGroupMap_lcMap C m) (fibreToOver hXs.w k hks) (fibreToOver_proj hXs.w k hks) P₀
  obtain ⟨S₁, hS₁, P, N, z, hP⟩ := exists_total_of_fibre hXs ha hf ho hcp hR hAut Q
  refine ⟨S₁, hS₁, P, N, z, ?_⟩
  obtain ⟨W, d, d', t, ht, ht', hW⟩ := exists_map_class_eq_of_iso (isSheaf_locConstGroup X C) hA hXs.w (isSheaf_locConstGroup Xs C)
    (isInverseImage_lcMap C m) (isGroupMap_lcMap C m) hP hQ hXs hcp.1 (Iso.refl Q)
  have h₁ := congrArg (fun y ↦ t ≫ (classHom r y).left) hW
  rw [← comp_classHom, ← comp_classHom, hclass] at h₁
  have h₂ : (t ≫ d.left) ≫ (classHom r (c S₁ P)).left = (t ≫ d'.left) ≫ b.left := by
    rw [Category.assoc, Category.assoc]
    exact h₁
  rwa [ht, ht', hk] at h₂

include hXs ha hf hcp hR hAut hA in
/-- Every point of the fibre of `R` has a homomorphism. -/
theorem exists_hasFibreClass (x : (ExposeV.FEt.fiber Ω ((a ≫ m) ≫ f)).obj (coveringBase R)) : ∃ Θ : FundamentalGroup a →* C, HasFibreClass c r x Θ := by
  have hps : ExposeV.FEt.fiberPoint Ω x ≫ R.hom = s := by
    have h₁ : ExposeV.FEt.fiberPoint Ω x ≫ R.hom = (a ≫ m) ≫ f := ExposeV.FEt.fiberPoint_comp Ω x
    rw [h₁, Category.assoc, hXs.w, reassoc_of% ha]
  obtain ⟨S₁, hS₁, P, N, z, hz⟩ := exists_total_of_point hA r hXs ha hf ho hcp hR hAut _ hps
  obtain ⟨Θ, hΘ⟩ := exists_isMonodromyAt_total N.isTorsorAction hXs.w z
  refine ⟨Θ, S₁, hS₁, P, N, z, hΘ, ?_⟩
  rw [← hz, basePoint, Category.assoc, Category.assoc]

include hXs ha hf hcp hR hAut in
/-- Every continuous homomorphism comes from a point of the fibre of `R`. -/
theorem exists_hasFibreClass_of_hom [ConnectedSpace Xs] [TopologicalSpace C] [DiscreteTopology C] (Θ : FundamentalGroup a →* C) (hΘ : Continuous Θ) :
    ∃ x : (ExposeV.FEt.fiber Ω ((a ≫ m) ≫ f)).obj (coveringBase R), HasFibreClass c r x Θ := by
  obtain ⟨Q, M, e₀, he₀⟩ := exists_torsorModel_of_hom a Θ hΘ
  obtain ⟨S₁, hS₁, P, N, z, hP⟩ := exists_total_of_fibre hXs ha hf ho hcp hR hAut Q
  obtain ⟨Θ₁, hΘ₁⟩ := exists_isMonodromyAt_total N.isTorsorAction hXs.w z
  obtain ⟨e₁, he₁⟩ := exists_isMonodromyAt_of_inverse N M _ (fibreToOver_proj hXs.w (basePoint z) (basePoint_hom hXs ha z)) hP a z
    (comp_fibreToOver_basePoint hXs ha z).symm hΘ₁
  obtain ⟨d, hd⟩ := he₁.exists_conj (isFibreTorsor_coveringHom M.isTorsorAction a) he₀
  have hz := isMonodromyAt_total_conj N.isTorsorAction hΘ₁ d hd
  let z' := (ExposeV.FEt.fiber Ω (a ≫ m)).map (coveringTotalAct (N.ρ d)) z
  have hps : (ExposeV.FEt.fiberPoint Ω z' ≫ N.E.hom ≫ overBase f S₁ ≫ (classHom r (c S₁ P)).left) ≫ R.hom = (a ≫ m) ≫ f := by
    have h₁ : (classHom r (c S₁ P)).left ≫ R.hom = S₁.hom := MorphismProperty.Over.w _
    have h₂ := basePoint_hom hXs ha z'
    simp only [basePoint, Category.assoc] at h₂
    rw [Category.assoc, Category.assoc, Category.assoc, h₁, h₂, Category.assoc, hXs.w, reassoc_of% ha]
  obtain ⟨x, hx⟩ := exists_fiberPoint_eq (E := coveringBase R) _ hps
  exact ⟨x, S₁, hS₁, P, N, z', hz, hx.symm⟩

end Exists

section Action

omit [IsSepClosed Ω] in
/-- The map of fibres from a torsor on `X ×_S S₁` to `R`, on geometric points. -/
lemma fiberPoint_total_class {S₁ : S.Etale} [IsFinite S₁.hom] {E : (overEtale f S₁).Etale} [IsFinite E.hom] (j : S₁ ⟶ R) {y : Spec (.of Ω) ⟶ X}
    (z : (ExposeV.FEt.fiber Ω y).obj (coveringTotal E)) :
    ExposeV.FEt.fiberPoint Ω (fiberEquiv (ExposeV.FEt.pullback f) (fiberPullbackIso f y) (coveringBase R)
      ((ExposeV.FEt.fiber Ω y).map (coveringTotalHom E ≫ (ExposeV.FEt.pullback f).map (coveringHom j)) z)) =
    ExposeV.FEt.fiberPoint Ω z ≫ E.hom ≫ overBase f S₁ ≫ j.left := by
  refine (ExposeV.FEt.fiberPoint_pullbackFiberIso Ω f y (coveringBase R) _).trans ?_
  rw [ExposeV.FEt.fiberPoint_map]
  have h₁ : ((ExposeV.FEt.pullback f).map (coveringHom j)).left ≫ pullback.fst (coveringBase R).hom f =
      overBase f S₁ ≫ j.left := pullback.lift_fst _ _ _
  have h₂ : (coveringTotalHom E ≫ (ExposeV.FEt.pullback f).map (coveringHom j)).left ≫ pullback.fst (coveringBase R).hom f = E.hom ≫ overBase f S₁ ≫ j.left :=
    (Category.assoc _ _ _).trans (congrArg (E.hom ≫ ·) h₁)
  exact (Category.assoc _ _ _).trans (congrArg (ExposeV.FEt.fiberPoint Ω z ≫ ·) h₂)

omit [IsSepClosed Ω] in
/-- An element `σ` of `π₁(X)` acts on the points of a torsor, and its image in `π₁(S)` acts on the points of `R`. -/
lemma fiberPoint_smul_class {S₁ : S.Etale} [IsFinite S₁.hom] {E : (overEtale f S₁).Etale} [IsFinite E.hom] (j : S₁ ⟶ R) {y : Spec (.of Ω) ⟶ X}
    (z : (ExposeV.FEt.fiber Ω y).obj (coveringTotal E)) (x : (ExposeV.FEt.fiber Ω (y ≫ f)).obj (coveringBase R))
    (hzx : ExposeV.FEt.fiberPoint Ω z ≫ E.hom ≫ overBase f S₁ ≫ j.left = ExposeV.FEt.fiberPoint Ω x) (σ : FundamentalGroup y) :
    ExposeV.FEt.fiberPoint Ω (σ • z) ≫ E.hom ≫ overBase f S₁ ≫ j.left = ExposeV.FEt.fiberPoint Ω (FundamentalGroup.map f y σ • x) := by
  have h₁ := ExposeV.FEt.fiber_ext_point Ω ((fiberPoint_total_class j z).trans hzx)
  rw [← fiberPoint_total_class j (σ • z), ← mulAction_naturality, fiberEquiv_smul, h₁]
  rfl

omit [IsSepClosed Ω] in
/-- A conjugate of a homomorphism of a point is also a homomorphism of this point. -/
theorem HasFibreClass.of_conj {x : (ExposeV.FEt.fiber Ω ((a ≫ m) ≫ f)).obj (coveringBase R)} {Θ Θ' : FundamentalGroup a →* C}
    (h : HasFibreClass c r x Θ) (hd : ∃ d, ∀ γ, Θ' γ = d * Θ γ * d⁻¹) : HasFibreClass c r x Θ' := by
  obtain ⟨S₁, hS₁, P, N, z, hz, hzx⟩ := h
  obtain ⟨d, hd⟩ := hd
  refine ⟨S₁, hS₁, P, N, _, isMonodromyAt_total_conj N.isTorsorAction hz d hd, ?_⟩
  have h₁ : (N.ρ d).left ≫ N.E.hom = N.E.hom := MorphismProperty.Over.w (N.ρ d)
  rw [ExposeV.FEt.fiberPoint_map, ← hzx, Category.assoc]
  exact congrArg (ExposeV.FEt.fiberPoint Ω z ≫ ·) ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ overBase f S₁ ≫ (classHom r (c S₁ P)).left) h₁))

include hXs in
/-- The homomorphism of the image of a point under an element of `π₁(S)`. -/
theorem HasFibreClass.smul {L : Set ℕ} (hL : IsLGroup L C) {x : (ExposeV.FEt.fiber Ω ((a ≫ m) ≫ f)).obj (coveringBase R)} {Θ : FundamentalGroup a →* C}
    (h : HasFibreClass c r x Θ) (σ : FundamentalGroup (a ≫ m)) :
    ∃ Θ' : FundamentalGroup a →* C, HasFibreClass c r (FundamentalGroup.map f (a ≫ m) σ • x) Θ' ∧
      ∀ y y' : FundamentalGroup a, (FundamentalGroup.map m a y')⁻¹ * (σ * FundamentalGroup.map m a y * σ⁻¹) ∈ primeKernel L (FundamentalGroup.map f (a ≫ m)) →
        Θ' y' = Θ y := by
  obtain ⟨S₁, hS₁, P, N, z, hz, hzx⟩ := h
  obtain ⟨Θ', hΘ', hyy'⟩ := exists_isMonodromyAt_smul N.isTorsorAction hXs.w hL hz σ
  exact ⟨Θ', ⟨S₁, hS₁, P, N, σ • z, hΘ', fiberPoint_smul_class (classHom r (c S₁ P)) z x hzx σ⟩, hyy'⟩

end Action

section Equiv

open SGA.SGA1.ExposeXI (ContHomConj)

variable (ha : a ≫ fs = 𝟙 _) {o : S ⟶ X} (hf : IsZeroAcyclic f) (ho : o ≫ f = 𝟙 S)
  (hcp : IsCohomologicallyProperLEOneGroup (𝟙 S) f (isSheaf_locConstGroup X C))
  (hR : Scheme.IsLocallyConstantFiniteSheaf (directImageR1 f (isSheaf_locConstGroup X C)))
  (hAut : ∀ (U : S.Etale) (B : RigidTorsor ho C U), Scheme.IsLocallyConstantFiniteSheaf B.autSheaf)

include hXs ha hf hcp hR hAut hA in
/-- **XIII 4.5.2**. Let `f : X ⟶ S` be `0`-acyclic, with a section, and `C` a finite `L`-group such that the constant sheaf `C` is cohomologically proper in dimension
`≤ 1`, and `R¹f_* C` and the sheaves of automorphisms of the rigidified torsors are locally constant with finite values (as in XIII 4.3). Let `R` be an étale
covering of `S` which represents the sheaf `A = R¹f_* C`. Let `s` be a geometric point of `S`, and `a` a geometric point of the fibre `X_s`, with values in the same field.
Then the fibre of `R` at `s`, with its action of `π₁(S)`, is the set of continuous homomorphisms `π₁(X_s, a) → C`, modulo the inner automorphisms of `C`.

* The bijection `e` is given by torsors: if the class of a torsor `P` on `X ×_S U` gives the point `x` at a point of `U` over `s`, then `e(x)` is the class of the
  homomorphism of the inverse image of `P` on `X_s`.
* For `σ` in `π₁(X, a)`, with image `γ` in `π₁(S, s)`, if `e(x)` is the class of `Θ`, then `e(γ x)` is the class of a homomorphism `Θ'` such that `Θ'(y') = Θ(y)` if `y'`
  and `σ y σ⁻¹` have the same image in `π'₁(X)`. If `π₁(X) → π₁(S)` has a section `w`, take `σ = w(γ)`: this is the action of `π₁(S)` on `π₁^L(X_s)` of XIII 4.5.

Differences from SGA: `C` is a constant group, not a finite étale group scheme over `S`. SGA describes `R¹f_* C` as the sheaf associated with the presheaf
`S' ↦ Hom_{S'}(π₁^L(X/S), C)` modulo inner automorphisms; here this locally constant sheaf is described by the set with an action of `π₁(S)`. The homomorphisms from `π₁(X_s)`
to the `L`-group `C` are those from `π₁^L(X_s)`. -/
theorem exists_fibre_directImageR1_equiv [Finite C] [TopologicalSpace C] [DiscreteTopology C] [ConnectedSpace Xs] {L : Set ℕ} (hL : IsLGroup L C) :
    ∃ e : (ExposeV.FEt.fiber Ω ((a ≫ m) ≫ f)).obj (coveringBase R) ≃ ContHomConj C (FundamentalGroup a),
      (∀ (x : (ExposeV.FEt.fiber Ω ((a ≫ m) ≫ f)).obj (coveringBase R)) (U : S.Etale) (P : R1Torsor f (locConstGroup X C) U) (k : Spec (.of Ω) ⟶ U.left)
        (hk : k ≫ U.hom = s) (_ : k ≫ (classHom r (c U P)).left = ExposeV.FEt.fiberPoint Ω x) (Q : Torsor Xs.smallEtaleTopology (locConstGroup Xs C))
        (_ : IsInverseTorsor (lcMap C m) (fibreToOver hXs.w k hk) (fibreToOver_proj hXs.w k hk) P Q) (M : TorsorModel Q)
        (e₀ : (ExposeV.FEt.fiber Ω a).obj (coveringBase M.E)) (Θ : FundamentalGroup a →* C) (hΘ : Continuous Θ)
        (_ : IsMonodromyAt (fun c ↦ coveringHom (M.ρ c)) (MonoidHom.id _) e₀ Θ), e x = Quotient.mk _ ⟨Θ, hΘ⟩) ∧
      ∀ (σ : FundamentalGroup (a ≫ m)) (x : (ExposeV.FEt.fiber Ω ((a ≫ m) ≫ f)).obj (coveringBase R)) (Θ : FundamentalGroup a →* C) (hΘ : Continuous Θ),
        e x = Quotient.mk _ ⟨Θ, hΘ⟩ → ∃ (Θ' : FundamentalGroup a →* C) (hΘ' : Continuous Θ'),
          e (FundamentalGroup.map f (a ≫ m) σ • x) = Quotient.mk _ ⟨Θ', hΘ'⟩ ∧
          ∀ y y' : FundamentalGroup a, (FundamentalGroup.map m a y')⁻¹ * (σ * FundamentalGroup.map m a y * σ⁻¹) ∈
            primeKernel L (FundamentalGroup.map f (a ≫ m)) → Θ' y' = Θ y := by
  choose Θ hΘ using exists_hasFibreClass hA r hXs ha hf ho hcp hR hAut
  have hc (x) : Continuous (Θ x) := (hΘ x).continuous r hXs ha
  have hmk {Θ₁ Θ₂ : FundamentalGroup a →* C} (h₁ : Continuous Θ₁) (h₂ : Continuous Θ₂) :
      (Quotient.mk _ ⟨Θ₁, h₁⟩ : ContHomConj C (FundamentalGroup a)) = Quotient.mk _ ⟨Θ₂, h₂⟩ ↔ ∃ d, ∀ γ, Θ₂ γ = d * Θ₁ γ * d⁻¹ := by
    refine Quotient.eq.trans ⟨?_, ?_⟩
    · rintro ⟨g, hg⟩
      exact ⟨g⁻¹, fun γ ↦ by rw [inv_inv]; exact hg γ⟩
    · rintro ⟨d, hd⟩
      exact ⟨d⁻¹, fun γ ↦ by rw [inv_inv]; exact hd γ⟩
  let φ : (ExposeV.FEt.fiber Ω ((a ≫ m) ≫ f)).obj (coveringBase R) → ContHomConj C (FundamentalGroup a) := fun x ↦ Quotient.mk _ ⟨Θ x, hc x⟩
  -- two points with conjugate homomorphisms
  have hinj : Function.Injective φ := fun x x' h ↦ (hΘ x).eq_of_conj hA r hXs ha hcp (hΘ x') ((hmk (hc x) (hc x')).1 h)
  -- the class of a homomorphism of a point
  have hφ (x) (Θ₁ : FundamentalGroup a →* C) (h₁ : HasFibreClass c r x Θ₁) (hc₁ : Continuous Θ₁) : φ x = Quotient.mk _ ⟨Θ₁, hc₁⟩ := by
    obtain ⟨S₁, hS₁, P, N, z, hz, hzx⟩ := h₁
    obtain ⟨Q, M, e₀, hQ, he₀⟩ := exists_inverse_isMonodromyAt hXs ha N z hz
    exact (hmk (hc x) hc₁).2 ((hΘ x).exists_conj hA r hXs ha P (basePoint z) (basePoint_hom hXs ha z)
      (by rw [← hzx, basePoint, Category.assoc, Category.assoc]) hQ M he₀)
  have hsurj : Function.Surjective φ := fun q ↦ by
    induction q using Quotient.inductionOn with
    | h q =>
      obtain ⟨Θ₁, h₁⟩ := q
      obtain ⟨x, hx⟩ := exists_hasFibreClass_of_hom (c := c) r hXs ha hf ho hcp hR hAut Θ₁ h₁
      exact ⟨x, hφ x Θ₁ hx h₁⟩
  refine ⟨Equiv.ofBijective φ ⟨hinj, hsurj⟩, fun x U P k hk hx Q hQ M e₀ Θ₁ h₁ he₀ ↦ ?_, fun σ x Θ₁ h₁ hx ↦ ?_⟩
  · exact (hmk (hc x) h₁).2 ((hΘ x).exists_conj hA r hXs ha P k hk hx hQ M he₀)
  · have h₂ := (hΘ x).of_conj r ((hmk (hc x) h₁).1 hx)
    obtain ⟨Θ', h₃, h₄⟩ := h₂.smul r hXs hL σ
    have h₅ := h₃.continuous r hXs ha
    exact ⟨Θ', h₅, hφ _ Θ' h₃ h₅, h₄⟩

end Equiv

end Main

end SGA.SGA1.ExposeXIII
