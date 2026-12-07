/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.CohomologicalPropernessLEOneQuotient
import SGA.SGA1.ExposeXIII.ConstantGroupProper

/-!
# SGA 1, Exposé XIII, 1.4 in dimension `≤ 1`: locally constant finite groups

Let `F` be a sheaf of groups on `X` and `Γ` a finite group. `F` is locally constant with value `Γ` when every point of `X`
has an étale neighbourhood on which `F` is constant with value `Γ` (`IsLocallyConstantGroup`). These are the sheaves
given by the finite étale group schemes over `X` with geometric fibres isomorphic to `Γ`.

* `exists_finite_etale_constantGroup`: there is a finite étale surjective `Z ⟶ X` on which `F` is constant.
* `isCohomologicallyProperLEOneGroup_of_isProper_of_locallyConstant`: XIII 1.4 in dimension `≤ 1` for such an `F` and a
  proper morphism, over any base.

The proof of the second statement: `F` is a subgroup of the direct image of its restriction to `Z`. So 1.9 (for `Z ⟶ X`)
and 1.13 2) reduce to the case of a constant group.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite
open AlgebraicGeometry.Scheme (ConstantGroup etalePullback etaleRestrict)

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA1.ExposeXIII

variable {X : Scheme.{u}} (F : X.Etaleᵒᵖ ⥤ GrpCat.{u}) (Γ : Type u) [Group Γ]

/-- `F` is locally constant with value the group `Γ`. -/
def IsLocallyConstantGroup : Prop :=
  ∀ x : X, ∃ (V : Scheme.{u}) (e : V ⟶ X) (_ : Etale e), x ∈ Set.range e ∧
    Nonempty (ConstantGroup (restrictGroup F e) Γ)

variable {F Γ}

/-- The map `Γ → F(U)` makes `F` constant over `U`. -/
structure IsConstantOver (U : X.Etale) (φ : Γ →* F.obj (op U)) : Prop where
  exists_local ⦃V : X.Etale⦄ (a : V ⟶ U) (g : F.obj (op V)) (v : V.left) :
    ∃ (N : X.Etale) (b : N ⟶ V) (c : Γ), v ∈ Set.range b.left ∧ F.map b.op g = F.map (b ≫ a).op (φ c)
  eq_one ⦃V : X.Etale⦄ (a : V ⟶ U) (_ : V.left) (c : Γ) (h : F.map a.op (φ c) = 1) : c = 1

lemma IsConstantOver.map {U V : X.Etale} {φ : Γ →* F.obj (op U)} (h : IsConstantOver U φ) (a : V ⟶ U) :
    IsConstantOver V ((F.map a.op).hom.comp φ) where
  exists_local W b g v := by
    obtain ⟨N, d, c, hv, hc⟩ := h.exists_local (b ≫ a) g v
    refine ⟨N, d, c, hv, hc.trans ?_⟩
    change _ = F.map (d ≫ b).op (F.map a.op (φ c))
    rw [← Functor.map_comp_apply, ← op_comp, Category.assoc]
  eq_one W b w c hc := by
    refine h.eq_one (b ≫ a) w c ?_
    rw [op_comp, Functor.map_comp_apply]
    exact hc

/-- Being constant is a local property. -/
lemma IsConstantOver.of_local {U : X.Etale} {φ : Γ →* F.obj (op U)}
    (h : ∀ u : U.left, ∃ (V : X.Etale) (a : V ⟶ U), u ∈ Set.range a.left ∧
      IsConstantOver V ((F.map a.op).hom.comp φ)) : IsConstantOver U φ where
  exists_local W b g w := by
    obtain ⟨V, a, ⟨v, hv⟩, hV⟩ := h (b.left w)
    obtain ⟨Z, p, q, z, hpq, hp, hq⟩ := Scheme.Etale.exists_fibreProd_of_left_eq b a w v hv.symm
    obtain ⟨N, d, c, ⟨n, hn⟩, hc⟩ := hV.exists_local q (F.map p.op g) z
    refine ⟨N, d ≫ p, c, ⟨n, (Scheme.Hom.comp_apply d.left p.left n).trans ((congrArg _ hn).trans hp)⟩, ?_⟩
    rw [op_comp, Functor.map_comp_apply, hc]
    change F.map (d ≫ q).op (F.map a.op (φ c)) = _
    rw [← Functor.map_comp_apply, ← op_comp, Category.assoc, Category.assoc, hpq]
  eq_one W b w c hc := by
    obtain ⟨V, a, ⟨v, hv⟩, hV⟩ := h (b.left w)
    obtain ⟨Z, p, q, z, hpq, hp, hq⟩ := Scheme.Etale.exists_fibreProd_of_left_eq b a w v hv.symm
    refine hV.eq_one q z c ?_
    change F.map q.op (F.map a.op (φ c)) = 1
    rw [← Functor.map_comp_apply, ← op_comp, ← hpq, op_comp, Functor.map_comp_apply, hc, map_one]

variable (F Γ) in
/-- The presheaf of the maps `Γ → F` that make `F` constant. -/
def constantStructures : X.Etaleᵒᵖ ⥤ Type u where
  obj U := {φ : Γ →* F.obj U // IsConstantOver U.unop φ}
  map a := ↾fun φ ↦ ⟨(F.map a).hom.comp φ.1, φ.2.map a.unop⟩
  map_id U := ConcreteCategory.hom_ext _ _ fun φ ↦ Subtype.ext (MonoidHom.ext fun c ↦
    show F.map (𝟙 U) (φ.1 c) = φ.1 c from ConcreteCategory.congr_hom (F.map_id U) (φ.1 c))
  map_comp a b := ConcreteCategory.hom_ext _ _ fun φ ↦ Subtype.ext (MonoidHom.ext fun c ↦
    show F.map (a ≫ b) (φ.1 c) = F.map b (F.map a (φ.1 c)) from
      ConcreteCategory.congr_hom (F.map_comp a b) (φ.1 c))

variable (hF : Presieve.IsSheaf X.smallEtaleTopology (F ⋙ forget GrpCat))

include hF in
lemma isSheaf_constantStructures : Presieve.IsSheaf X.smallEtaleTopology (constantStructures F Γ) := by
  intro U R hR a ha
  have key (c : Γ) : ∃! t : F.obj (op U), ∀ ⦃V : X.Etale⦄ (f : V ⟶ U) (hf : R f),
      F.map f.op t = (a f hf).1 c := by
    refine hF R hR (fun V f hf ↦ (a f hf).1 c) fun Y₁ Y₂ Z g₁ g₂ f₁ f₂ h₁ h₂ w ↦ ?_
    exact congrArg (fun φ : (constantStructures F Γ).obj (op Z) ↦ φ.1 c) (ha g₁ g₂ h₁ h₂ w)
  choose t ht hu using key
  have hsep {x y : F.obj (op U)} (h : ∀ ⦃V : X.Etale⦄ (f : V ⟶ U), R f → F.map f.op x = F.map f.op y) : x = y :=
    (hF R hR).isSeparatedFor.ext fun V f hf ↦ h f hf
  let φ : Γ →* F.obj (op U) := MonoidHom.mk' t fun c d ↦ hsep fun V f hf ↦ by
    rw [map_mul, ht _ f hf, ht _ f hf, ht _ f hf, map_mul]
  have hφ {V : X.Etale} (f : V ⟶ U) (hf : R f) : (F.map f.op).hom.comp φ = (a f hf).1 :=
    MonoidHom.ext fun c ↦ ht c f hf
  have hφc : IsConstantOver U φ := IsConstantOver.of_local fun u ↦ by
    obtain ⟨V, f, v, hf, hv⟩ := (Scheme.mem_smallEtaleTopology_iff _ _).1 hR u
    refine ⟨V, f, ⟨v, hv⟩, ?_⟩
    rw [hφ f hf]
    exact (a f hf).2
  refine ⟨⟨φ, hφc⟩, fun V f hf ↦ Subtype.ext (hφ f hf), fun ψ hψ ↦ Subtype.ext (MonoidHom.ext fun c ↦ ?_)⟩
  exact hu c (ψ.1 c) fun V f hf ↦ congrArg (fun φ : (constantStructures F Γ).obj (op V) ↦ φ.1 c) (hψ f hf)

/-- Finitely many étale neighbourhoods of a point are dominated by one. -/
lemma exists_common_neighbourhood {U : X.Etale} (u : U.left) {ι : Type*} (s : Finset ι)
    (p : ι → ∀ ⦃V : X.Etale⦄, (V ⟶ U) → Prop) (hp : ∀ i ⦃V W : X.Etale⦄ (a : V ⟶ U) (b : W ⟶ V), p i a → p i (b ≫ a))
    (h : ∀ i, ∃ (V : X.Etale) (a : V ⟶ U), u ∈ Set.range a.left ∧ p i a) :
    ∃ (V : X.Etale) (a : V ⟶ U), u ∈ Set.range a.left ∧ ∀ i ∈ s, p i a := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨U, 𝟙 U, ⟨u, rfl⟩, by simp⟩
  | insert i s _ ih =>
    obtain ⟨V, a, ⟨v, hv⟩, ha⟩ := ih
    obtain ⟨W, b, ⟨w, hw⟩, hb⟩ := h i
    obtain ⟨Z, q, r, z, hqr, hq, -⟩ := Scheme.Etale.exists_fibreProd_of_left_eq a b v w (hv.trans hw.symm)
    refine ⟨Z, q ≫ a, ⟨z, (Scheme.Hom.comp_apply q.left a.left z).trans ((congrArg _ hq).trans hv)⟩, fun j hj ↦ ?_⟩
    rcases Finset.mem_insert.1 hj with rfl | hj
    · rw [hqr]
      exact hp _ b r hb
    · exact hp j a q (ha j hj)

variable [Finite Γ]

/-- The sheaf of the maps `Γ → F` that make `F` constant is locally constant, with finite values. -/
lemma isLocallyConstantFiniteSheaf_constantStructures (hΓ : IsLocallyConstantGroup F Γ) :
    Scheme.IsLocallyConstantFiniteSheaf (⟨constantStructures F Γ,
      (isSheaf_iff_isSheaf_of_type _ _).2 (isSheaf_constantStructures hF)⟩ :
        Sheaf X.smallEtaleTopology (Type u)) := by
  intro x
  obtain ⟨V, e, _, ⟨v, hv⟩, ⟨γ⟩⟩ := hΓ x
  let I : Sheaf X.smallEtaleTopology (Type u) := ⟨constantStructures F Γ,
    (isSheaf_iff_isSheaf_of_type _ _).2 (isSheaf_constantStructures hF)⟩
  let IV := (etaleRestrict e).obj I
  -- the constant structures given by the automorphisms of `Γ`
  have hγ (W : V.Etale) (σ : Γ ≃* Γ) :
      IsConstantOver (F := F) ((Scheme.Etale.map e).obj W) ((γ.γ W).comp σ.toMonoidHom) := by
    refine ⟨fun N a g n ↦ ?_, fun N a n c hc ↦ ?_⟩
    · have hW : Etale W.hom := W.prop
      let N' : V.Etale := Scheme.Etale.mk (a.left ≫ W.hom)
      let j : (Scheme.Etale.map e).obj N' ⟶ N := MorphismProperty.Over.homMk (𝟙 N.left) (by
        refine (Category.id_comp _).trans ((MorphismProperty.Over.w a).symm.trans ?_)
        exact (Category.assoc _ _ _).symm)
      let a' : N' ⟶ W := MorphismProperty.Over.homMk a.left rfl
      obtain ⟨K, b, c, ⟨k, hk⟩, hc⟩ := γ.exists_local N' (F.map j.op g) n
      refine ⟨(Scheme.Etale.map e).obj K, (Scheme.Etale.map e).map b ≫ j, σ.symm c, ⟨k, ?_⟩, ?_⟩
      · refine (Scheme.Hom.comp_apply _ _ _).trans ?_
        exact hk
      · rw [op_comp, Functor.map_comp_apply]
        refine Eq.trans hc ?_
        have h₁ : ((Scheme.Etale.map e).map b ≫ j) ≫ a = (Scheme.Etale.map e).map (b ≫ a') :=
          MorphismProperty.Over.Hom.ext (by
            exact congrArg (· ≫ a.left) (Category.comp_id b.left))
        rw [h₁]
        change _ = (restrictGroup F e).map (b ≫ a').op (γ.γ W (σ (σ.symm c)))
        rw [MulEquiv.apply_symm_apply, γ.map_γ]
    · have hW : Etale W.hom := W.prop
      let N' : V.Etale := Scheme.Etale.mk (a.left ≫ W.hom)
      let j : (Scheme.Etale.map e).obj N' ⟶ N := MorphismProperty.Over.homMk (𝟙 N.left) (by
        refine (Category.id_comp _).trans ((MorphismProperty.Over.w a).symm.trans ?_)
        exact (Category.assoc _ _ _).symm)
      let a' : N' ⟶ W := MorphismProperty.Over.homMk a.left rfl
      have h₁ : (Scheme.Etale.map e).map a' = j ≫ a := MorphismProperty.Over.Hom.ext (Category.id_comp _).symm
      have h₂ : (restrictGroup F e).map a'.op (γ.γ W (σ c)) = 1 := by
        change F.map ((Scheme.Etale.map e).map a').op _ = 1
        rw [h₁, op_comp, Functor.map_comp_apply]
        exact (congrArg (F.map j.op) hc).trans (map_one _)
      rw [γ.map_γ] at h₂
      exact (map_eq_one_iff σ σ.injective).1 (γ.eq_one N' n _ h₂)
  let φ : (Functor.const V.Etaleᵒᵖ).obj (Γ ≃* Γ) ⟶ IV.obj :=
    { app W := ↾fun σ ↦ (⟨(γ.γ W.unop).comp σ.toMonoidHom, hγ W.unop σ⟩ :
        {φ : Γ →* F.obj (op ((Scheme.Etale.map e).obj W.unop)) // IsConstantOver _ φ})
      naturality W W' a := ConcreteCategory.hom_ext _ _ fun σ ↦ Subtype.ext (MonoidHom.ext fun c ↦
        (γ.map_γ a.unop ((show Γ ≃* Γ from σ) c)).symm) }
  have h₁ : Presheaf.IsLocallyInjective V.smallEtaleTopology φ := by
    refine ⟨fun {U} σ τ h ↦ (Scheme.mem_smallEtaleTopology_iff _ _).2 fun u ↦ ?_⟩
    have : σ = τ := MulEquiv.ext fun c ↦ γ.γ_injective U.unop u
      (DFunLike.congr_fun (congrArg Subtype.val h) c)
    subst this
    exact ⟨U.unop, 𝟙 _, u, rfl, rfl⟩
  have h₂ : Presheaf.IsLocallySurjective V.smallEtaleTopology φ := by
    refine ⟨fun {U} ψ ↦ (Scheme.mem_smallEtaleTopology_iff _ _).2 fun u ↦ ?_⟩
    let ψ₁ : Γ →* F.obj (op ((Scheme.Etale.map e).obj U)) := (show {φ : Γ →* _ // IsConstantOver _ φ} from ψ).1
    have hψ₁ : IsConstantOver ((Scheme.Etale.map e).obj U) ψ₁ := (show {φ : Γ →* _ // IsConstantOver _ φ} from ψ).2
    have := Fintype.ofFinite Γ
    obtain ⟨N, a, ⟨n, hn⟩, ha⟩ := exists_common_neighbourhood (X := V) u (Finset.univ : Finset Γ)
      (fun c N a ↦ ∃ d, (restrictGroup F e).map a.op (ψ₁ c) = γ.γ N d)
      (fun c N K a b ⟨d, hd⟩ ↦ ⟨d, by rw [op_comp, Functor.map_comp_apply, hd, γ.map_γ]⟩)
      (fun c ↦ by
        obtain ⟨N, a, d, hu, hd⟩ := γ.exists_local U (ψ₁ c) u
        exact ⟨N, a, hu, d, hd⟩)
    choose σ hσ using fun c ↦ ha c (Finset.mem_univ c)
    have hinj := γ.γ_injective N n
    let σ₁ : Γ →* Γ := MonoidHom.mk' σ fun c d ↦ hinj (by rw [map_mul, ← hσ, ← hσ, ← hσ, map_mul, map_mul])
    have hσ₁ : Function.Injective σ₁ := (injective_iff_map_eq_one _).2 fun c hc ↦ by
      refine hψ₁.eq_one ((Scheme.Etale.map e).map a) n c ?_
      have hc' : σ c = 1 := hc
      exact (hσ c).trans (by rw [hc', map_one])
    refine ⟨N, a, n, ⟨MulEquiv.ofBijective σ₁ ⟨hσ₁, Finite.injective_iff_surjective.1 hσ₁⟩, ?_⟩, hn⟩
    exact Subtype.ext (MonoidHom.ext fun c ↦ (hσ c).symm)
  have hW : V.smallEtaleTopology.W φ := GrothendieckTopology.W_of_isLocallyBijective _ φ
  have h₃ : IsIso ((presheafToSheaf V.smallEtaleTopology (Type u)).map φ) := (GrothendieckTopology.W_iff _ φ).1 hW
  let i : (constantSheaf V.smallEtaleTopology (Type u)).obj (Γ ≃* Γ) ≅ IV :=
    asIso ((presheafToSheaf V.smallEtaleTopology (Type u)).map φ) ≪≫
      asIso ((sheafificationAdjunction V.smallEtaleTopology (Type u)).counit.app IV)
  have hfin : Finite (Γ ≃* Γ) := Finite.of_injective (fun σ : Γ ≃* Γ ↦ (σ : Γ → Γ)) DFunLike.coe_injective
  exact ⟨V, e, inferInstance, v, hv, Γ ≃* Γ, hfin, ⟨(Scheme.etalePullbackIsoRestrict e).app I ≪≫ i.symm⟩⟩

include hF in
/-- A locally constant group with finite value becomes constant on a finite étale surjective `Z ⟶ X`. -/
theorem exists_finite_etale_constantGroup (hΓ : IsLocallyConstantGroup F Γ) :
    ∃ (Z : Scheme.{u}) (p : Z ⟶ X) (_ : IsFinite p) (_ : Etale p) (_ : Surjective p),
      Nonempty (ConstantGroup (restrictGroup F p) Γ) := by
  obtain ⟨Z, hZ, ⟨i⟩⟩ := exists_etaleYoneda_iso (isLocallyConstantFiniteSheaf_constantStructures hF hΓ)
  have hZe : Etale Z.hom := Z.prop
  -- the universal structure
  let ψ : {φ : Γ →* F.obj (op Z) // IsConstantOver Z φ} := i.hom.hom.app (op Z) (𝟙 Z)
  refine ⟨Z.left, Z.hom, hZ, hZe, ⟨fun x ↦ ?_⟩, ⟨?_⟩⟩
  · -- `X` is covered by étale schemes on which there is a structure
    obtain ⟨V, e, _, ⟨v, hv⟩, ⟨γ⟩⟩ := hΓ x
    have hφ : IsConstantOver (F := F) ((Scheme.Etale.map e).obj (Scheme.Etale.top V))
        (γ.γ (Scheme.Etale.top V)) := by
      refine ⟨fun N a g n ↦ ?_, fun N a n c hc ↦ ?_⟩
      · let N' : V.Etale := Scheme.Etale.mk a.left
        let j : (Scheme.Etale.map e).obj N' ⟶ N := MorphismProperty.Over.homMk (𝟙 N.left) (by
          refine (Category.id_comp _).trans ((MorphismProperty.Over.w a).symm.trans ?_)
          exact congrArg (a.left ≫ ·) (Category.id_comp e))
        obtain ⟨K, b, c, ⟨k, hk⟩, hc⟩ := γ.exists_local N' (F.map j.op g) n
        refine ⟨(Scheme.Etale.map e).obj K, (Scheme.Etale.map e).map b ≫ j, c,
          ⟨k, (Scheme.Hom.comp_apply _ _ _).trans hk⟩, ?_⟩
        rw [op_comp, Functor.map_comp_apply]
        refine Eq.trans hc ?_
        have h₁ : ((Scheme.Etale.map e).map b ≫ j) ≫ a =
            (Scheme.Etale.map e).map ((Scheme.Etale.isTerminalTop V).from K) :=
          MorphismProperty.Over.Hom.ext (by
            have h₂ : b.left ≫ a.left = K.hom := MorphismProperty.Over.w b
            have h₃ : ((Scheme.Etale.isTerminalTop V).from K).left = K.hom :=
              (Category.comp_id _).symm.trans (MorphismProperty.Over.w ((Scheme.Etale.isTerminalTop V).from K))
            exact (congrArg (· ≫ a.left) (Category.comp_id b.left)).trans (h₂.trans h₃.symm))
        rw [h₁]
        exact (γ.map_γ ((Scheme.Etale.isTerminalTop V).from K) c).symm
      · let N' : V.Etale := Scheme.Etale.mk a.left
        let j : (Scheme.Etale.map e).obj N' ⟶ N := MorphismProperty.Over.homMk (𝟙 N.left) (by
          refine (Category.id_comp _).trans ((MorphismProperty.Over.w a).symm.trans ?_)
          exact congrArg (a.left ≫ ·) (Category.id_comp e))
        have h₁ : (Scheme.Etale.map e).map ((Scheme.Etale.isTerminalTop V).from N') = j ≫ a :=
          MorphismProperty.Over.Hom.ext (by
            have h₃ : ((Scheme.Etale.isTerminalTop V).from N').left = a.left :=
              (Category.comp_id _).symm.trans (MorphismProperty.Over.w ((Scheme.Etale.isTerminalTop V).from N'))
            exact h₃.trans (Category.id_comp a.left).symm)
        refine γ.eq_one N' n c ?_
        rw [← γ.map_γ ((Scheme.Etale.isTerminalTop V).from N') c]
        change F.map ((Scheme.Etale.map e).map ((Scheme.Etale.isTerminalTop V).from N')).op _ = 1
        rw [h₁, op_comp, Functor.map_comp_apply]
        exact (congrArg (F.map j.op) hc).trans (map_one _)
    let t : (Scheme.Etale.map e).obj (Scheme.Etale.top V) ⟶ Z :=
      (Torsor.bijective_hom_app_of_isIso i.hom (op ((Scheme.Etale.map e).obj (Scheme.Etale.top V)))).2
        ⟨γ.γ (Scheme.Etale.top V), hφ⟩ |>.choose
    refine ⟨t.left v, ?_⟩
    have h₁ : t.left ≫ Z.hom = 𝟙 V ≫ e := MorphismProperty.Over.w t
    rw [Category.id_comp] at h₁
    exact (Scheme.Hom.comp_apply _ _ v).symm.trans ((congr($h₁ v)).trans hv)
  · -- `F` is constant on `Z`
    let r (W : Z.left.Etale) : (Scheme.Etale.map Z.hom).obj W ⟶ Z := MorphismProperty.Over.homMk W.hom rfl
    refine
      { γ := fun W ↦ (F.map (r W).op).hom.comp ψ.1
        map_γ := fun {W W'} a c ↦ ?_
        exists_local := fun W g w ↦ ?_
        eq_one := fun W w c h ↦ ψ.2.eq_one (r W) w c h }
    · change F.map ((Scheme.Etale.map Z.hom).map a).op (F.map (r W).op (ψ.1 c)) = F.map (r W').op (ψ.1 c)
      rw [← Functor.map_comp_apply, ← op_comp]
      exact congrArg (fun m : _ ⟶ Z ↦ F.map m.op (ψ.1 c)) (MorphismProperty.Over.Hom.ext (MorphismProperty.Over.w a))
    · obtain ⟨N, b, c, ⟨n, hn⟩, hc⟩ := ψ.2.exists_local (r W) g w
      have hW : Etale W.hom := W.prop
      let N' : Z.left.Etale := Scheme.Etale.mk (b.left ≫ W.hom)
      let j : (Scheme.Etale.map Z.hom).obj N' ⟶ N := MorphismProperty.Over.homMk (𝟙 N.left) (by
        refine (Category.id_comp _).trans ((MorphismProperty.Over.w b).symm.trans ?_)
        exact (Category.assoc _ _ _).symm)
      let b' : N' ⟶ W := MorphismProperty.Over.homMk b.left rfl
      have h₁ : (Scheme.Etale.map Z.hom).map b' = j ≫ b := MorphismProperty.Over.Hom.ext (Category.id_comp _).symm
      refine ⟨N', b', c, ⟨n, hn⟩, ?_⟩
      change F.map ((Scheme.Etale.map Z.hom).map b').op g = F.map (r N').op (ψ.1 c)
      rw [h₁, op_comp, Functor.map_comp_apply, hc, ← Functor.map_comp_apply, ← op_comp]
      refine congrArg (fun m : _ ⟶ Z ↦ F.map m.op (ψ.1 c)) (MorphismProperty.Over.Hom.ext ?_)
      exact Category.id_comp _

section Embedding

variable {Z : Scheme.{u}} (p : Z ⟶ X) [Etale p]

/-- `F ⟶ p_* (F|Z)`, for `p : Z ⟶ X` étale. -/
noncomputable def toPushforwardRestrict : F ⟶ pushforwardGroup p (restrictGroup F p) where
  app U := F.map ((Scheme.Etale.mapPullbackAdj p).counit.app U.unop).op
  naturality U V a := by
    change F.map a ≫ F.map _ = F.map _ ≫ F.map _
    rw [← F.map_comp, ← F.map_comp]
    exact congrArg F.map (Quiver.Hom.unop_inj ((Scheme.Etale.mapPullbackAdj p).counit.naturality a.unop).symm)

include hF in
/-- `F ⟶ p_* (F|Z)` is injective if `p` is surjective. -/
lemma injective_toPushforwardRestrict [Surjective p] (U : X.Etaleᵒᵖ) :
    Function.Injective ((toPushforwardRestrict (F := F) p).app U) := by
  intro x y hxy
  let c := (Scheme.Etale.mapPullbackAdj p).counit.app U.unop
  have hcov : Sieve.generate (Presieve.singleton c) ∈ X.smallEtaleTopology U.unop :=
    (Scheme.mem_smallEtaleTopology_iff _ _).2 fun u ↦ by
      obtain ⟨z, hz⟩ := p.surjective (U.unop.hom u)
      obtain ⟨t, ht, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := U.unop.hom) (g := p) u z hz.symm
      refine ⟨_, c, t, ⟨_, 𝟙 _, c, Presieve.singleton_self c, Category.id_comp c⟩, ?_⟩
      rw [Scheme.Etale.mapPullbackAdj_counit_app_left]
      exact ht
  refine (hF _ hcov).isSeparatedFor.ext fun V f hf ↦ ?_
  obtain ⟨W, a, _, ⟨⟩, rfl⟩ := hf
  change F.map (a ≫ c).op x = F.map (a ≫ c).op y
  rw [op_comp, Functor.map_comp_apply, Functor.map_comp_apply]
  exact congrArg (F.map a.op) hxy

end Embedding

/-- XIII 1.4 in dimension `≤ 1`, surjectivity of `a₁`, for a locally constant sheaf of finite groups. -/
theorem isSurjectiveBaseChangeR1_of_isProper_of_locallyConstant {S Y : Scheme.{u}} (s : Y ⟶ S) (f : X ⟶ Y) [IsProper f]
    (hΓ : IsLocallyConstantGroup F Γ) : IsSurjectiveBaseChangeR1 s f hF := by
  obtain ⟨Z, p, _, _, _, ⟨γ⟩⟩ := exists_finite_etale_constantGroup hF hΓ
  have h₁ : IsSurjectiveBaseChangeR1 s (p ≫ f) (isSheaf_restrictGroup hF p) :=
    isSurjectiveBaseChangeR1_of_constantGroup _ (finiteEtaleSpecializes_of_isProper (p ≫ f)) γ
  have h₂ := isSurjectiveBaseChangeR1_pushforward_of_isIntegralHom h₁
  refine isSurjectiveBaseChangeR1_of_injective hF (φ := toPushforwardRestrict p)
    (injective_toPushforwardRestrict hF p) h₂ ?_
  intro Y₁ X₁ e _ e' _ f₁ hsq Q A π _
  have : IsProper f₁ := MorphismProperty.of_isPullback hsq inferInstance
  exact isCohomologicallyProperLEZero_of_isProper' f₁ _ (e ≫ s)

/-- XIII 1.4 in dimension `≤ 1` for a locally constant sheaf of finite groups and a proper morphism, relative to any `S`.
(SGA: for every sheaf of ind-finite groups. Here all the stalks must be isomorphic to the same finite group.) -/
theorem isCohomologicallyProperLEOneGroup_of_isProper_of_locallyConstant {S Y : Scheme.{u}} (s : Y ⟶ S) (f : X ⟶ Y)
    [IsProper f] (hΓ : IsLocallyConstantGroup F Γ) : IsCohomologicallyProperLEOneGroup s f hF :=
  ⟨isCohomologicallyProperLEZeroGroup_of_isProper s f hF,
    isSurjectiveBaseChangeR1_of_isProper_of_locallyConstant hF s f hΓ⟩

end SGA.SGA1.ExposeXIII
