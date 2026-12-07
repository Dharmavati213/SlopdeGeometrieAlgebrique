/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA4.ExposeI.KanExtensionFormulas
import SGA.SGA4.ExposeII.Pretopologies
import SGA.SGA4.ExposeIII.InducedTopologies
import SGA.SGA4.ExposeIV.RightAdjoints

/-!
# SGA 4, Exposé III, 1.2 (iii), (iv), 1.3 5) and 1.4: continuous functors

Let `u : C → D` be a functor between small sites.

* 1.2, (i) ⇔ (iii): `u` is continuous if and only if `u_!` keeps bicovering families
  (`isContinuous_iff_bicovering_families`).
* 1.2, (i) ⇔ (iv): `u` is continuous if and only if it extends to a functor on sheaves that keeps
  colimits (`isContinuous_iff_exists_extension`).
* 1.3 5): the functor `u^s` on sheaves keeps each type of limit that `u_!` and the associated sheaf
  functor keep (`sheafPullback_preservesLimitsOfShape`).
* 1.4: `u^s(ε(X))` is `ε(u(X))`, naturally in `X` (`epsilonCompSheafPullbackIso`).
-/

universe w

open CategoryTheory Limits Opposite

namespace SGA.SGA4.ExposeIII

variable {C : Type w} [SmallCategory C] {D : Type w} [SmallCategory D]
  (J : GrothendieckTopology C) (K : GrothendieckTopology D) (u : C ⥤ D)

/-- The functor `ε` from a site to its sheaves of sets. -/
noncomputable abbrev epsilon : C ⥤ Sheaf J (Type w) :=
  letI : HasSheafify J (Type w) := inferInstanceAs (HasSheafify J (Type (max w w)))
  yoneda ⋙ presheafToSheaf J (Type w)

/-- III.1.2, (i) ⇔ (iii): `u` is continuous if and only if `u_!` sends bicovering families of
presheaves to bicovering families. A family `H_i → F` is bicovering if the map from the sum of the
`H_i` to `F` is, see `ExposeII.bicovering_family_iff`. -/
theorem isContinuous_iff_bicovering_families : u.IsContinuous J K ↔
    ∀ ⦃ι : Type w⦄ ⦃H : ι → Cᵒᵖ ⥤ Type w⦄ ⦃F : Cᵒᵖ ⥤ Type w⦄ (f : ∀ i, H i ⟶ F),
      J.W (ExposeII.presheafSigmaDesc f) →
        K.W (ExposeII.presheafSigmaDesc fun i => u.op.lan.map (f i)) := by
  let adj := u.op.lanAdjunction (Type w)
  constructor
  · intro _ ι H F f hf
    rw [ExposeII.bicovering_family_iff] at hf ⊢
    intro G hG
    have h := hf (u.op ⋙ G) ((isSheaf_iff_isSheaf_of_type _ _).2
      (isSheaf_comp_of_isContinuous J K u ⟨G, hG⟩))
    have e : (fun (a : u.op.lan.obj F ⟶ G) (i : ι) => u.op.lan.map (f i) ≫ a) =
        (Equiv.piCongrRight fun i => (adj.homEquiv (H i) G).symm) ∘
          (fun (b : F ⟶ u.op ⋙ G) (i : ι) => f i ≫ b) ∘ adj.homEquiv F G := by
      funext a i
      have h₁ := adj.homEquiv_naturality_left (f i) a
      exact ((Equiv.symm_apply_eq _).2 h₁.symm).symm
    rw [e]
    exact (Equiv.bijective _).comp (h.comp (Equiv.bijective _))
  · intro h
    rw [isContinuous_iff_forall_W J K u u.op.lan adj]
    intro F F' f hf
    -- an arrow is a family with one member
    have key {A : Type w} [SmallCategory A] (L : GrothendieckTopology A) {P Q : Aᵒᵖ ⥤ Type w}
        (g : P ⟶ Q) : L.W (ExposeII.presheafSigmaDesc fun _ : PUnit.{w + 1} => g) ↔ L.W g := by
      rw [ExposeII.bicovering_family_iff]
      refine forall_congr' fun G => forall_congr' fun _ => ?_
      exact Function.Bijective.of_comp_iff' (Equiv.funUnique PUnit.{w + 1} (P ⟶ G)).symm.bijective
        (fun a : Q ⟶ G => g ≫ a)
    exact (key K _).1 (h (fun _ : PUnit.{w + 1} => f) ((key J f).2 hf))

section Sheaves

variable [u.IsContinuous J K]

/-- The functor `u^s`, composed with the associated sheaf functor, is `u_!` followed by the
associated sheaf functor. -/
noncomputable def presheafToSheafCompSheafPullbackIso :
    letI : HasSheafify J (Type w) := inferInstanceAs (HasSheafify J (Type (max w w)))
    letI : HasSheafify K (Type w) := inferInstanceAs (HasSheafify K (Type (max w w)))
    presheafToSheaf J (Type w) ⋙ u.sheafPullback (Type w) J K ≅
      u.op.lan ⋙ presheafToSheaf K (Type w) :=
  letI : HasSheafify J (Type w) := inferInstanceAs (HasSheafify J (Type (max w w)))
  letI : HasSheafify K (Type w) := inferInstanceAs (HasSheafify K (Type (max w w)))
  ((sheafificationAdjunction J (Type w)).comp
    (u.sheafAdjunctionContinuous (Type w) J K)).leftAdjointUniq
      ((u.op.lanAdjunction (Type w)).comp (sheafificationAdjunction K (Type w)))

/-- III.1.4: `u^s(ε(X))` is `ε(u(X))`, naturally in `X`. (SGA chooses `u^s` so that the two are
equal.) -/
noncomputable def epsilonCompSheafPullbackIso :
    epsilon J ⋙ u.sheafPullback (Type w) J K ≅ u ⋙ epsilon K :=
  letI : HasSheafify J (Type w) := inferInstanceAs (HasSheafify J (Type (max w w)))
  letI : HasSheafify K (Type w) := inferInstanceAs (HasSheafify K (Type (max w w)))
  Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft yoneda (presheafToSheafCompSheafPullbackIso J K u) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (ExposeI.yonedaCompLanIso u) (presheafToSheaf K (Type w)) ≪≫
    Functor.associator _ _ _

/-- The functor `u^s` is: forget that `F` is a sheaf, apply `u_!`, and take the associated sheaf. -/
noncomputable def sheafPullbackIso :
    letI : HasSheafify K (Type w) := inferInstanceAs (HasSheafify K (Type (max w w)))
    u.sheafPullback (Type w) J K ≅
      sheafToPresheaf J (Type w) ⋙ u.op.lan ⋙ presheafToSheaf K (Type w) :=
  letI : HasSheafify J (Type w) := inferInstanceAs (HasSheafify J (Type (max w w)))
  letI : HasSheafify K (Type w) := inferInstanceAs (HasSheafify K (Type (max w w)))
  (Functor.leftUnitor _).symm ≪≫
    Functor.isoWhiskerRight (asIso (sheafificationAdjunction J (Type w)).counit).symm _ ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (presheafToSheafCompSheafPullbackIso J K u)

/-- III.1.3 5): let `I` be a finite category. If `u_!` keeps limits of type `I`, then so does
`u^s`. -/
theorem sheafPullback_preservesLimitsOfShape (I : Type w) [SmallCategory I] [FinCategory I]
    [PreservesLimitsOfShape I (u.op.lan : (Cᵒᵖ ⥤ Type w) ⥤ (Dᵒᵖ ⥤ Type w))] :
    PreservesLimitsOfShape I (u.sheafPullback (Type w) J K) := by
  let : HasSheafify K (Type w) := inferInstanceAs (HasSheafify K (Type (max w w)))
  have : PreservesLimitsOfShape I (sheafToPresheaf J (Type w) ⋙ u.op.lan ⋙
      presheafToSheaf K (Type w)) := inferInstance
  exact preservesLimitsOfShape_of_natIso (sheafPullbackIso J K u).symm

end Sheaves

/-- III.1.2, (iv) ⇒ (i): if a functor from sheaves on `C` to sheaves on `D` extends `u` and has a
right adjoint, then `u` is continuous. -/
theorem isContinuous_of_extension (U : Sheaf J (Type w) ⥤ Sheaf K (Type w)) [U.IsLeftAdjoint]
    (e : epsilon J ⋙ U ≅ u ⋙ epsilon K) : u.IsContinuous J K where
  op_comp_isSheaf_of_types G := by
    let : HasSheafify J (Type w) := inferInstanceAs (HasSheafify J (Type (max w w)))
    let : HasSheafify K (Type w) := inferInstanceAs (HasSheafify K (Type (max w w)))
    let adj := Adjunction.ofIsLeftAdjoint U
    let adjJ := sheafificationAdjunction J (Type w)
    let adjK := sheafificationAdjunction K (Type w)
    -- the sections of `R G` over `X` are the sections of `G` over `u(X)`
    let φ₁ (X : C) : (U.rightAdjoint.obj G).obj.obj (op X) ≃ (U.obj ((epsilon J).obj X) ⟶ G) :=
      yonedaEquiv.symm.trans ((adjJ.homEquiv _ _).symm.trans (adj.homEquiv _ _).symm)
    let φ₂ (X : C) : (U.obj ((epsilon J).obj X) ⟶ G) ≃ ((epsilon K).obj (u.obj X) ⟶ G) :=
      (e.app X).homFromEquiv
    let φ₃ (X : C) : ((epsilon K).obj (u.obj X) ⟶ G) ≃ G.obj.obj (op (u.obj X)) :=
      (adjK.homEquiv _ _).trans yonedaEquiv
    let φ (X : C) : (U.rightAdjoint.obj G).obj.obj (op X) ≃ G.obj.obj (op (u.obj X)) :=
      (φ₁ X).trans ((φ₂ X).trans (φ₃ X))
    have hφ₁ {X Y : C} (f : Y ⟶ X) (x : (U.rightAdjoint.obj G).obj.obj (op X)) :
        φ₁ Y ((U.rightAdjoint.obj G).obj.map f.op x) = U.map ((epsilon J).map f) ≫ φ₁ X x := by
      have h₁ := yonedaEquiv_symm_naturality_left f (U.rightAdjoint.obj G).obj x
      have h₂ := adjJ.homEquiv_naturality_left_symm (Y := U.rightAdjoint.obj G) (yoneda.map f)
        (yonedaEquiv.symm x)
      have h₃ := adj.homEquiv_naturality_left_symm ((epsilon J).map f)
        ((adjJ.homEquiv _ _).symm (yonedaEquiv.symm x))
      refine Eq.trans (congrArg (fun t => (adj.homEquiv _ _).symm ((adjJ.homEquiv _ _).symm t))
        h₁.symm) ?_
      exact (congrArg (adj.homEquiv _ _).symm h₂).trans h₃
    have hφ₂ {X Y : C} (f : Y ⟶ X) (a : U.obj ((epsilon J).obj X) ⟶ G) :
        φ₂ Y (U.map ((epsilon J).map f) ≫ a) = (epsilon K).map (u.map f) ≫ φ₂ X a := by
      have h₁ : (epsilon K).map (u.map f) ≫ e.inv.app X =
          e.inv.app Y ≫ U.map ((epsilon J).map f) := e.inv.naturality f
      exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ a) h₁.symm).trans
        (Category.assoc _ _ _))
    have hφ₃ {X Y : C} (f : Y ⟶ X) (a : (epsilon K).obj (u.obj X) ⟶ G) :
        φ₃ Y ((epsilon K).map (u.map f) ≫ a) = G.obj.map (u.map f).op (φ₃ X a) := by
      have h₁ := adjK.homEquiv_naturality_left (yoneda.map (u.map f)) a
      exact (congrArg yonedaEquiv h₁).trans (yonedaEquiv_naturality _ (u.map f)).symm
    have hφ {X Y : C} (f : Y ⟶ X) (x : (U.rightAdjoint.obj G).obj.obj (op X)) :
        φ Y ((U.rightAdjoint.obj G).obj.map f.op x) = G.obj.map (u.map f).op (φ X x) :=
      (congrArg (fun t => φ₃ Y (φ₂ Y t)) (hφ₁ f x)).trans
        ((congrArg (φ₃ Y) (hφ₂ f _)).trans (hφ₃ f _))
    let i : u.op ⋙ G.obj ≅ (U.rightAdjoint.obj G).obj :=
      NatIso.ofComponents (fun X => (φ X.unop).symm.toIso) fun {X Y} f => by
        ext x
        refine (φ Y.unop).injective ?_
        refine Eq.trans ?_ (hφ f.unop ((φ X.unop).symm x)).symm
        refine (Equiv.apply_symm_apply _ _).trans ?_
        exact congrArg (G.obj.map (u.map f.unop).op) (Equiv.apply_symm_apply (φ X.unop) x).symm
    exact (isSheaf_iff_isSheaf_of_type _ _).1
      (Presheaf.isSheaf_of_iso_iff i |>.2 (U.rightAdjoint.obj G).property)

/-- III.1.2, (i) ⇔ (iv): `u` is continuous if and only if there is a functor from sheaves on `C` to
sheaves on `D` that keeps small colimits and extends `u`. (SGA: `D` is a `𝒰`-site.) -/
theorem isContinuous_iff_exists_extension : u.IsContinuous J K ↔
    ∃ U : Sheaf J (Type w) ⥤ Sheaf K (Type w), PreservesColimitsOfSize.{w, w} U ∧
      Nonempty (epsilon J ⋙ U ≅ u ⋙ epsilon K) := by
  constructor
  · intro _
    exact ⟨u.sheafPullback (Type w) J K,
      (u.sheafAdjunctionContinuous (Type w) J K).leftAdjoint_preservesColimits,
      ⟨epsilonCompSheafPullbackIso J K u⟩⟩
  · rintro ⟨U, hU, ⟨e⟩⟩
    have : U.IsLeftAdjoint := (ExposeIV.isLeftAdjoint_iff_preservesColimits_topos
      (isGrothendieckTopos_sheaf J) (isGrothendieckTopos_sheaf K) U).1 hU
    exact isContinuous_of_extension J K u U e

end SGA.SGA4.ExposeIII
