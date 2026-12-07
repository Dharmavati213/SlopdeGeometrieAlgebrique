/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.HomotopySequenceShortExact
import SGA.SGA1.ExposeXIII.TameTorsorMap
import SGA.SGA1.ExposeXIII.TamePrimeToPCorollaries

/-!
# The Galois closure of a tame covering is tame

* `IsTamelyRamifiedSheaf.of_jointlyMono`: if finitely many maps `B ⟶ A_c` together are injective, and the `A_c` are tame, then `B` is tame.
* `exists_isGalois_tame`: for two tame coverings of a connected `U` there is a tame Galois covering `Q` such that `π₁(U)` acts on both through the group of `Q`.

This is used in XIII 2.10 and 2.12 for tame fundamental groups. SGA 1 XIII 2.1.3 uses it when it defines the tame fundamental group.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite PreGaloisCategory IsLocalRing
open AlgebraicGeometry.Scheme (etalePullback etaleYoneda section_eq_of_local)

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA1.ExposeXIII

open SGA.SGA1.ExposeV

section Mono

variable {T T' : Scheme.{u}} {n : ℕ} {A : Fin n → Sheaf T.smallEtaleTopology (Type u)} {B : Sheaf T.smallEtaleTopology (Type u)}

/-- The maps `θ_c : B ⟶ A_c` together are injective. -/
def IsJointlyMono (θ : ∀ c, B ⟶ A c) : Prop :=
  ∀ ⦃D : Sheaf T.smallEtaleTopology (Type u)⦄ (f g : D ⟶ B), (∀ c, f ≫ θ c = g ≫ θ c) → f = g

/-- The inverse image of a family of maps which together are injective. -/
lemma IsJointlyMono.etalePullback {θ : ∀ c, B ⟶ A c} (h : IsJointlyMono θ) (κ : T' ⟶ T) : IsJointlyMono fun c ↦ (Scheme.etalePullback κ).map (θ c) := by
  intro D f g hfg
  let l : B ⟶ ∏ᶜ A := Pi.lift θ
  have hl : Mono l := ⟨fun f g hfg ↦ h f g fun c ↦ by
    have h₁ := congrArg (· ≫ Pi.π A c) hfg
    simpa [l] using h₁⟩
  have hm : Mono ((Scheme.etalePullback κ).map l) := inferInstance
  rw [← cancel_mono ((Scheme.etalePullback κ).map l)]
  refine (isLimitOfPreserves (Scheme.etalePullback κ) (limit.isLimit (Discrete.functor A))).hom_ext fun ⟨c⟩ ↦ ?_
  have h₁ : l ≫ limit.π (Discrete.functor A) ⟨c⟩ = θ c := Pi.lift_π θ c
  change (f ≫ (Scheme.etalePullback κ).map l) ≫ (Scheme.etalePullback κ).map (limit.π _ _) = (g ≫ (Scheme.etalePullback κ).map l) ≫ (Scheme.etalePullback κ).map (limit.π _ _)
  rw [Category.assoc, Category.assoc, ← Functor.map_comp, h₁]
  exact hfg c

/-- Two sections with the same images are equal. -/
lemma IsJointlyMono.section_ext {θ : ∀ c, B ⟶ A c} (h : IsJointlyMono θ) {W : T.Etale} {x y : B.obj.obj (op W)}
    (hxy : ∀ c, (θ c).hom.app (op W) x = (θ c).hom.app (op W) y) : x = y := by
  let f : (etaleYoneda T).obj W ⟶ B := ObjectProperty.homMk (yonedaEquiv.symm x)
  let g : (etaleYoneda T).obj W ⟶ B := ObjectProperty.homMk (yonedaEquiv.symm y)
  have hfg : f = g := h f g fun c ↦ by
    refine ObjectProperty.hom_ext _ ?_
    refine yonedaEquiv.injective ?_
    change (θ c).hom.app (op W) (B.obj.map (𝟙 _) x) = (θ c).hom.app (op W) (B.obj.map (𝟙 _) y)
    rw [Functor.map_id_apply, Functor.map_id_apply, hxy]
  have h₁ : f.hom = g.hom := congrArg _ hfg
  exact yonedaEquiv.symm.injective h₁

end Mono

section Algebra

variable {K : Type u} [Field K] (R : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Algebra R K] [IsFractionRing R K]

/-- Over the field of fractions of a discrete valuation ring: if finitely many maps `B ⟶ A_c` together are injective, and the `A_c` are represented by tame algebras, then `B`
is represented by a tame algebra, if it is represented by an étale algebra. -/
theorem isTameAlgebra_of_jointlyMono {n : ℕ} {A : Fin n → Sheaf (Spec (.of K)).smallEtaleTopology (Type u)} {B : Sheaf (Spec (.of K)).smallEtaleTopology (Type u)}
    {θ : ∀ c, B ⟶ A c} (hθ : IsJointlyMono θ) (hA : ∀ c, ∃ (L : Type u) (_ : CommRing L) (_ : Algebra K L) (_ : Algebra.Etale K L) (_ : Algebra R L)
      (_ : IsScalarTower R K L), IsTameAlgebra R (K := K) L ∧ Nonempty ((A c).obj ≅ yoneda.obj (etaleSpec K L))) {M : Type u} [CommRing M] [Algebra K M]
    [Algebra.Etale K M] [Algebra R M] [IsScalarTower R K M] (j : B.obj ≅ yoneda.obj (etaleSpec K M)) : IsTameAlgebra R (K := K) M := by
  obtain ⟨E, _, _, _, _, -, -, hM⟩ := exists_isGalois_splitting (K := K) M M
  let _ : Algebra R E := ((algebraMap K E).comp (algebraMap R K)).toAlgebra
  have : IsScalarTower R K E := .of_algebraMap_eq fun _ ↦ rfl
  have : Algebra.FormallyEtale K E := Algebra.FormallyEtale.of_isSeparable K E
  have : Algebra.FinitePresentation K E := (Algebra.FinitePresentation.of_finiteType (R := K) (A := E)).mp inferInstance
  have : Algebra.Etale K E := { }
  let o : (Spec (.of K)).Etaleᵒᵖ := op (etaleSpec K E)
  let eM : (M →ₐ[K] E) ≃ B.obj.obj o := (Equiv.ofBijective _ (bijective_etaleSpecHom M E)).trans (j.symm.app o).toEquiv
  have heM (x : M →ₐ[K] E) (w : Gal(E/K)) : eM ((w : E →ₐ[K] E).comp x) = B.obj.map (etaleSpecHom (w : E →ₐ[K] E)).op (eM x) := by
    change j.inv.app o (etaleSpecHom _) = B.obj.map _ (j.inv.app o (etaleSpecHom x))
    rw [etaleSpecHom_comp]
    exact congr($(j.inv.naturality (etaleSpecHom (w : E →ₐ[K] E)).op) (etaleSpecHom x))
  refine isTameAlgebra_of_forall_wildInertia hM fun P _ _ w hw t ↦ eM.injective (hθ.section_ext fun c ↦ ?_)
  obtain ⟨L, _, _, _, _, _, hL, ⟨i⟩⟩ := hA c
  let eL : (L →ₐ[K] E) ≃ (A c).obj.obj o := (Equiv.ofBijective _ (bijective_etaleSpecHom L E)).trans (i.symm.app o).toEquiv
  have heL (t : L →ₐ[K] E) (w : Gal(E/K)) : eL ((w : E →ₐ[K] E).comp t) = (A c).obj.map (etaleSpecHom (w : E →ₐ[K] E)).op (eL t) := by
    change i.inv.app o (etaleSpecHom _) = (A c).obj.map _ (i.inv.app o (etaleSpecHom t))
    rw [etaleSpecHom_comp]
    exact congr($(i.inv.naturality (etaleSpecHom (w : E →ₐ[K] E)).op) (etaleSpecHom t))
  obtain ⟨t', ht'⟩ := eL.surjective ((θ c).hom.app o (eM t))
  rw [heM]
  refine (NatTrans.naturality_apply (θ c).hom (etaleSpecHom (w : E →ₐ[K] E)).op (eM t)).trans ?_
  rw [← ht', ← heL, hL.comp_eq_of_mem_wildInertia P hw t']

end Algebra

section Sheaf

variable {X S : Scheme.{u}} {p : X ⟶ S} {Y : Set X} {U : X.Opens}

/-- If finitely many maps `B ⟶ A_c` together are injective, and the `A_c` are tame, then `B` is tame. -/
theorem IsTamelyRamifiedSheaf.of_jointlyMono
    (hdvr : ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (s : Spec (.of Ω) ⟶ S) (y : ↥(pullback p s)),
      IsMaximalPointOf ((pullback.fst p s) ⁻¹' Y) y →
        ∃ _ : IsDomain ((pullback p s).presheaf.stalk y), IsDiscreteValuationRing ((pullback p s).presheaf.stalk y))
    {n : ℕ} {A : Fin n → Sheaf (U : Scheme.{u}).smallEtaleTopology (Type u)} {B : Sheaf (U : Scheme.{u}).smallEtaleTopology (Type u)} {θ : ∀ c, B ⟶ A c}
    (hθ : IsJointlyMono θ) (hA : ∀ c, IsTamelyRamifiedSheaf p Y U (A c))
    (hB : Scheme.IsLocallyConstantFiniteSheaf B) : IsTamelyRamifiedSheaf p Y U B := by
  intro Ω _ _ s y hy K _ _ _ κ hκ
  obtain ⟨_, _⟩ := hdvr Ω s y hy
  let R := (pullback p s).presheaf.stalk y
  obtain ⟨V, hV, ⟨e⟩⟩ := exists_etaleYoneda_iso (Scheme.IsLocallyConstantFiniteSheaf.etalePullback hB κ)
  obtain ⟨M, _, _, _, ⟨j⟩⟩ := exists_etaleSpec_iso V
  let _ : Algebra R M := ((algebraMap K M).comp (algebraMap R K)).toAlgebra
  have : IsScalarTower R K M := .of_algebraMap_eq fun _ ↦ rfl
  let j' : ((etalePullback κ).obj B).obj ≅ yoneda.obj (etaleSpec K M) := (sheafToPresheaf _ _).mapIso (e.symm ≪≫ (etaleYoneda _).mapIso j)
  exact ⟨M, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, isTameAlgebra_of_jointlyMono R (hθ.etalePullback κ) (fun c ↦ hA c Ω s y hy K κ hκ) j', ⟨j'⟩⟩

end Sheaf

section Closure

variable {Z : Scheme.{u}} [ConnectedSpace Z] {Ω : Type u} [Field Ω] [IsSepClosed Ω] (ξ : Spec (.of Ω) ⟶ Z)

/-- Let `θ_c : Q ⟶ E_c` be maps of coverings which together are injective on the fibre at one geometric point. Then they are injective, as maps of sheaves. -/
theorem isJointlyMono_of_fiber {Q : FEt Z} {n : ℕ} {E : Fin n → FEt Z} (θ : ∀ c, Q ⟶ E c)
    (h : ∀ a b : (FEt.fiber Ω ξ).obj Q, (∀ c, (FEt.fiber Ω ξ).map (θ c) a = (FEt.fiber Ω ξ).map (θ c) b) → a = b) :
    IsJointlyMono fun c ↦ (etaleYoneda Z).map (show fEtObj Q ⟶ fEtObj (E c) from MorphismProperty.Over.homMk (θ c).left (MorphismProperty.Over.w (θ c))) := by
  intro D f g hfg
  refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun W ↦ ConcreteCategory.hom_ext _ _ fun d ↦ ?_))
  let x : W.unop ⟶ fEtObj Q := f.hom.app W d
  let y : W.unop ⟶ fEtObj Q := g.hom.app W d
  have hxy (c) : x.left ≫ (θ c).left = y.left ≫ (θ c).left := by
    have h₁ := congr($(congr_app (congrArg (fun r ↦ r.hom) (hfg c)) W) d)
    exact congrArg (fun r : W.unop ⟶ fEtObj (E c) ↦ r.left) h₁
  change x = y
  refine section_eq_of_local ((etaleYoneda Z).obj (fEtObj Q)) (V := W.unop) fun t ↦ ?_
  let w := geometricPointAt W.unop.left t
  have hwt : w (closedPoint _) = t := (Scheme.Hom.comp_apply _ _ _).trans (Scheme.fromSpecResidueField_apply t _)
  let ζ : Spec (.of (AlgebraicClosure (W.unop.left.residueField t))) ⟶ Z := w ≫ W.unop.hom
  have hx : (w ≫ x.left) ≫ Q.hom = ζ := (Category.assoc _ _ _).trans (congrArg (w ≫ ·) (MorphismProperty.Over.w x))
  have hy : (w ≫ y.left) ≫ Q.hom = ζ := (Category.assoc _ _ _).trans (congrArg (w ≫ ·) (MorphismProperty.Over.w y))
  obtain ⟨a, ha⟩ := exists_fiberPoint_eq (E := Q) (w ≫ x.left) hx
  obtain ⟨b, hb⟩ := exists_fiberPoint_eq (E := Q) (w ≫ y.left) hy
  obtain ⟨γ⟩ := etalePaths.nonempty _ Ω ζ ξ
  have hab : a = b := by
    refine (FintypeCat.equivEquivIso.symm (γ.app Q)).injective (h _ _ fun c ↦ ?_)
    have h₁ (z : (FEt.fiber _ ζ).obj Q) : (FEt.fiber Ω ξ).map (θ c) (γ.hom.app Q z) = γ.hom.app (E c) ((FEt.fiber _ ζ).map (θ c) z) :=
      congr($(γ.hom.naturality (θ c)) z).symm
    change (FEt.fiber Ω ξ).map (θ c) (γ.hom.app Q a) = (FEt.fiber Ω ξ).map (θ c) (γ.hom.app Q b)
    rw [h₁, h₁]
    congr 1
    refine FEt.fiber_ext_point _ ?_
    rw [FEt.fiberPoint_map, FEt.fiberPoint_map, ha, hb, Category.assoc, Category.assoc, hxy]
  have hwxy : w ≫ x.left = w ≫ y.left := by rw [← ha, ← hb, hab]
  obtain ⟨V, r, ⟨v, hv⟩, hr⟩ := exists_comp_eq_of_agree x y w hwxy (closedPoint _)
  exact ⟨V, r, v, hv.trans hwt, hr⟩

variable {X S : Scheme.{u}} {p : X ⟶ S} {Y : Set X} {U : X.Opens} [ConnectedSpace U] (ξ : Spec (.of Ω) ⟶ (U : Scheme.{u}))

/-- **The Galois closure of a tame covering is tame**, for two coverings at once: let `E₁` and `E₂` be tame coverings of a connected `U`. There is a tame Galois covering `Q` of
`U`, such that an element of `π₁(U)` which fixes one point of the fibre of `Q` fixes all points of the fibres of `E₁` and `E₂`. -/
theorem exists_isGalois_tame (hdvr : ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (s : Spec (.of Ω) ⟶ S) (y : ↥(pullback p s)),
      IsMaximalPointOf ((pullback.fst p s) ⁻¹' Y) y →
        ∃ _ : IsDomain ((pullback p s).presheaf.stalk y), IsDiscreteValuationRing ((pullback p s).presheaf.stalk y))
    (E₁ E₂ : FEt (U : Scheme.{u})) (hE₁ : IsTamelyRamifiedCovering p Y U (fEtObj E₁)) (hE₂ : IsTamelyRamifiedCovering p Y U (fEtObj E₂)) :
    ∃ (Q : FEt (U : Scheme.{u})) (_ : IsGalois Q), IsTamelyRamifiedCovering p Y U (fEtObj Q) ∧
      ∀ (q : (FEt.fiber Ω ξ).obj Q) (γ : etaleFundamentalGroup Ω ξ), γ • q = q →
        (∀ e : (FEt.fiber Ω ξ).obj E₁, γ • e = e) ∧ ∀ e : (FEt.fiber Ω ξ).obj E₂, γ • e = e := by
  let F := FEt.fiber Ω ξ
  let a : FundamentalGroup ξ →* Equiv.Perm (F.obj E₁) × Equiv.Perm (F.obj E₂) := (MulAction.toPermHom _ _).prod (MulAction.toPermHom _ _)
  let D : Subgroup (FundamentalGroup ξ) := a.ker
  have hD (γ : FundamentalGroup ξ) : γ ∈ D ↔ (∀ e : F.obj E₁, γ • e = e) ∧ ∀ e : F.obj E₂, γ • e = e := by
    rw [MonoidHom.mem_ker, Prod.ext_iff]
    exact ⟨fun h ↦ ⟨fun e ↦ DFunLike.congr_fun h.1 e, fun e ↦ DFunLike.congr_fun h.2 e⟩, fun h ↦ ⟨Equiv.ext h.1, Equiv.ext h.2⟩⟩
  have hDo : IsOpen (D : Set (FundamentalGroup ξ)) := by
    have h₁ : (D : Set (FundamentalGroup ξ)) = (⋂ e : F.obj E₁, (MulAction.stabilizer (FundamentalGroup ξ) e : Set _)) ∩
        ⋂ e : F.obj E₂, (MulAction.stabilizer (FundamentalGroup ξ) e : Set _) := by
      ext γ
      rw [Set.mem_inter_iff, Set.mem_iInter, Set.mem_iInter]
      exact hD γ
    rw [h₁]
    exact (isOpen_iInter_of_finite fun e ↦ stabilizer_isOpen (Aut F) e).inter (isOpen_iInter_of_finite fun e ↦ stabilizer_isOpen (Aut F) e)
  have hDi : IsLIndex Set.univ D := by
    have hfin : Finite (FundamentalGroup ξ ⧸ D) := Subgroup.quotient_finite_of_isOpen D hDo
    exact ⟨Subgroup.index_ne_zero_of_finite, fun _ _ _ ↦ trivial⟩
  obtain ⟨Q, hQ, -, hstab⟩ := exists_isGalois_stabilizer_eq (L := Set.univ) ξ D (MonoidHom.normal_ker a) hDo hDi
  refine ⟨Q, hQ, ?_, fun q γ hγ ↦ (hD γ).1 ((hstab q).le hγ)⟩
  -- the maps from `Q` to `E₁` and `E₂`
  obtain ⟨q₀⟩ := nonempty_fiber_of_isConnected F Q
  have hmaps₁ (e : F.obj E₁) : ∃ f : Q ⟶ E₁, F.map f q₀ = e := exists_hom_of_stabilizer_le F q₀ e fun γ hγ ↦ ((hD γ).1 ((hstab q₀).le hγ)).1 e
  have hmaps₂ (e : F.obj E₂) : ∃ f : Q ⟶ E₂, F.map f q₀ = e := exists_hom_of_stabilizer_le F q₀ e fun γ hγ ↦ ((hD γ).1 ((hstab q₀).le hγ)).2 e
  choose f₁ hf₁ using hmaps₁
  choose f₂ hf₂ using hmaps₂
  obtain ⟨n, ⟨ε⟩⟩ := Finite.exists_equiv_fin (F.obj E₁ ⊕ F.obj E₂)
  let E (c : Fin n) : FEt (U : Scheme.{u}) := Sum.elim (fun _ ↦ E₁) (fun _ ↦ E₂) (ε.symm c)
  let θ (c : Fin n) : Q ⟶ E c := match h : ε.symm c with
    | Sum.inl e => f₁ e ≫ eqToHom (by simp [E, h])
    | Sum.inr e => f₂ e ≫ eqToHom (by simp [E, h])
  have hθ₁ (e : F.obj E₁) (b b' : F.obj Q) (h : F.map (θ (ε (Sum.inl e))) b = F.map (θ (ε (Sum.inl e))) b') : F.map (f₁ e) b = F.map (f₁ e) b' := by
    have key : ∀ (c : Fin n) (z : F.obj E₁), ε.symm c = Sum.inl z → F.map (θ c) b = F.map (θ c) b' → F.map (f₁ z) b = F.map (f₁ z) b' := by
      intro c z hz hb
      simp only [θ] at hb
      split at hb
      · rename_i e' he'
        obtain rfl : e' = z := Sum.inl_injective (he'.symm.trans hz)
        rw [Functor.map_comp, FintypeCat.comp_apply, FintypeCat.comp_apply] at hb
        exact (ConcreteCategory.bijective_of_isIso (F.map (eqToHom _))).1 hb
      · rename_i e' he'
        rw [he'] at hz
        exact absurd hz (by simp)
    exact key _ e (ε.symm_apply_apply _) h
  have hθ₂ (e : F.obj E₂) (b b' : F.obj Q) (h : F.map (θ (ε (Sum.inr e))) b = F.map (θ (ε (Sum.inr e))) b') : F.map (f₂ e) b = F.map (f₂ e) b' := by
    have key : ∀ (c : Fin n) (z : F.obj E₂), ε.symm c = Sum.inr z → F.map (θ c) b = F.map (θ c) b' → F.map (f₂ z) b = F.map (f₂ z) b' := by
      intro c z hz hb
      simp only [θ] at hb
      split at hb
      · rename_i e' he'
        rw [he'] at hz
        exact absurd hz (by simp)
      · rename_i e' he'
        obtain rfl : e' = z := Sum.inr_injective (he'.symm.trans hz)
        rw [Functor.map_comp, FintypeCat.comp_apply, FintypeCat.comp_apply] at hb
        exact (ConcreteCategory.bijective_of_isIso (F.map (eqToHom _))).1 hb
    exact key _ e (ε.symm_apply_apply _) h
  have hmono := isJointlyMono_of_fiber ξ θ fun b b' hbb' ↦ by
    -- `b' = γ b`, and `γ` acts trivially on `E₁` and `E₂`
    obtain ⟨δ, rfl⟩ := MulAction.exists_smul_eq (Aut F) q₀ b
    obtain ⟨δ', rfl⟩ := MulAction.exists_smul_eq (Aut F) q₀ b'
    have h₁ (e : F.obj E₁) : δ • e = δ' • e := by
      have h₂ := hθ₁ e _ _ (hbb' (ε (Sum.inl e)))
      have h₃ (σ : Aut F) : F.map (f₁ e) (σ • q₀) = σ • e := by
        rw [← mulAction_naturality F σ (f₁ e) q₀, hf₁]
      exact (h₃ δ).symm.trans (h₂.trans (h₃ δ'))
    have h₂ (e : F.obj E₂) : δ • e = δ' • e := by
      have h₂ := hθ₂ e _ _ (hbb' (ε (Sum.inr e)))
      have h₃ (σ : Aut F) : F.map (f₂ e) (σ • q₀) = σ • e := by
        rw [← mulAction_naturality F σ (f₂ e) q₀, hf₂]
      exact (h₃ δ).symm.trans (h₂.trans (h₃ δ'))
    have h₄ : δ⁻¹ * δ' ∈ D := (hD _).2 ⟨fun e ↦ by rw [mul_smul, ← h₁ e, inv_smul_smul], fun e ↦ by rw [mul_smul, ← h₂ e, inv_smul_smul]⟩
    rw [← hstab q₀, MulAction.mem_stabilizer_iff, mul_smul, inv_smul_eq_iff] at h₄
    exact h₄.symm
  have hfinQ : Scheme.IsLocallyConstantFiniteSheaf ((etaleYoneda _).obj (fEtObj Q)) := by
    have hQf : IsFinite (fEtObj Q).hom := Q.prop.1
    exact Scheme.isLocallyConstantFiniteSheaf_etaleYoneda (fEtObj Q)
  refine IsTamelyRamifiedSheaf.of_jointlyMono hdvr hmono (fun c ↦ ?_) hfinQ
  have key : ∀ z : F.obj E₁ ⊕ F.obj E₂, IsTamelyRamifiedSheaf p Y U ((etaleYoneda _).obj (fEtObj (Sum.elim (fun _ ↦ E₁) (fun _ ↦ E₂) z))) := by
    rintro (z | z)
    · exact hE₁
    · exact hE₂
  exact key (ε.symm c)

end Closure

end SGA.SGA1.ExposeXIII
