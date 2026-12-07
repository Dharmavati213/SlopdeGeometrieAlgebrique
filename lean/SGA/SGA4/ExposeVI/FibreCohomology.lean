/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import StacksFrontier.CategoryTheory.Sites.Cohomology.Cech.VanishingAlongAContinuousFunctor
import SGA.SGA4.ExposeI.IndFunctors
import SGA.SGA4.ExposeVI.ComparisonOfExt
import SGA.SGA4.ExposeVI.LimitAcyclic

/-!
# SGA 4 VI 7.4: cohomology on the total site and cohomology on the fibres

Let `p : C ⥤ I` be a fibred site. The fibres have fibre products, and the functors `f^*` keep them.

* The inclusion of a fibre in `C` keeps fibre products (`preservesPullbacks_fiberInclusion`).
* Let `J` be an injective abelian sheaf on the total site. Its restriction to a fibre, and the direct images of this
  restriction under the functors `f^*`, are acyclic for all objects (`isCAcyclic_stage`).
* The cohomology of a sheaf over an object `X` is the same on the total site and on the fibre of `X`
  (`bijective_restrictExt`).
-/

universe w w₁ w₂ v₁ u₁

open CategoryTheory CategoryTheory.Abelian Limits Functor Opposite SGA.SGA1.ExposeVI

namespace SGA.SGA4.ExposeVI

open ExposeV

/-- The direct image of an injective abelian sheaf, under a continuous functor that keeps fibre products, is acyclic for all
objects (Stacks 0D6X). -/
theorem isCAcyclic_of_injective_along {C D : Type w} [SmallCategory C] [SmallCategory D] (J : GrothendieckTopology C)
    (K : GrothendieckTopology D) (u : C ⥤ D) [u.IsContinuous J K] [HasPullbacks C]
    [PreservesLimitsOfShape WalkingCospan u] [HasExt.{w₂} (Sheaf J AddCommGrpCat.{w})] (N : Sheaf K AddCommGrpCat.{w}) [Injective N] :
    IsCAcyclic.{w, w₂} J ((u.sheafPushforwardContinuous AddCommGrpCat.{w} J K).obj N) := by
  intro X q hq
  have h := Stacks.CechSite.injective_sheaf_subsingleton_ext_of_continuous_general.{w₂, w} J K u N X q hq
  let e : uliftYoneda.{w}.obj X ≅ yoneda.obj X := (ExposeI.uliftYonedaIsoYoneda C).app X
  let e' : (presheafToSheaf J AddCommGrpCat.{w}).obj (uliftYoneda.{w}.obj X ⋙ AddCommGrpCat.free) ≅
      (Presheaf.freeAbelianSheaf J).obj (yoneda.obj X) :=
    (presheafToSheaf J AddCommGrpCat.{w}).mapIso (isoWhiskerRight e AddCommGrpCat.free)
  refine subsingleton_of_forall_eq 0 fun x => ?_
  have hx : (Ext.mk₀ e'.hom).comp x (zero_add q) = 0 := h.elim _ _
  have h₁ : x = (Ext.mk₀ e'.inv).comp ((Ext.mk₀ e'.hom).comp x (zero_add q)) (zero_add q) := by
    rw [← Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀, e'.inv_hom_id, Ext.mk₀_id_comp]
  rw [h₁, hx, Ext.comp_zero]

variable {I : Type u₁} [Category.{v₁} I] {C : Type w} [SmallCategory C] {p : C ⥤ I}

/-- A fibre product in a fibre is a fibre product in `C`, if the functors `f^*` keep it. -/
theorem isPullback_val (K : Cleavage p) {i : I} {P X Y Z : Fiber p i} {a : P ⟶ X} {b : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (h : IsPullback a b f g) (hK : ∀ ⦃j : I⦄ (β : j ⟶ i), IsPullback ((K.pullback β).map a) ((K.pullback β).map b)
      ((K.pullback β).map f) ((K.pullback β).map g)) : IsPullback a.val b.val f.val g.val := by
  have hw : a.val ≫ f.val = b.val ≫ g.val := congrArg (fun r => r.val) h.w
  have key : ∀ {W : C} (x : W ⟶ X.val) (y : W ⟶ Y.val), x ≫ f.val = y ≫ g.val →
      ∃ l : W ⟶ P.val, l ≫ a.val = x ∧ l ≫ b.val = y ∧ ∀ l' : W ⟶ P.val, l' ≫ a.val = x → l' ≫ b.val = y → l' = l := by
    intro W x y hxy
    let W₀ : Fiber p (p.obj W) := ⟨W, rfl⟩
    obtain ⟨β, hβ⟩ := FibredSite.exists_isHomLift W₀ X x
    obtain ⟨β', hβ'⟩ := FibredSite.exists_isHomLift W₀ Y y
    have h1 : p.IsHomLift β (x ≫ f.val) := FibredSite.isHomLift_comp_val (Z := W₀) β x f
    have h2 : p.IsHomLift β' (y ≫ g.val) := FibredSite.isHomLift_comp_val (Z := W₀) β' y g
    obtain rfl : β = β' := FibredSite.eq_of_isHomLift (Z := W₀) (X := Z) (x ≫ f.val) h1 (hxy ▸ h2)
    have h3 : FibredSite.vertical K (Z := W₀) β x ≫ (K.pullback β).map f =
        FibredSite.vertical K (Z := W₀) β y ≫ (K.pullback β).map g := by
      rw [← FibredSite.vertical_comp K (Z := W₀) β x f, ← FibredSite.vertical_comp K (Z := W₀) β y g]
      refine Subtype.ext ?_
      refine IsCartesian.ext p β (K.transport β Z) _ _ ?_
      rw [FibredSite.vertical_transport, FibredSite.vertical_transport, hxy]
    let l := (hK β).lift _ _ h3
    have hval : ∀ {V : Fiber p i} (m : P ⟶ V) (n : W₀ ⟶ (K.pullback β).obj V), l ≫ (K.pullback β).map m = n →
        (l.val ≫ K.transport β P) ≫ m.val = n.val ≫ K.transport β V := by
      intro V m n hn
      rw [Category.assoc, ← K.transport_natural, ← Category.assoc, ← hn]
      rfl
    refine ⟨l.val ≫ K.transport β P, ?_, ?_, ?_⟩
    · rw [hval a _ ((hK β).lift_fst _ _ h3), FibredSite.vertical_transport]
    · rw [hval b _ ((hK β).lift_snd _ _ h3), FibredSite.vertical_transport]
    · intro l' hl'a hl'b
      obtain ⟨γ, hγ⟩ := FibredSite.exists_isHomLift W₀ P l'
      have h4 : p.IsHomLift γ (l' ≫ a.val) := FibredSite.isHomLift_comp_val (Z := W₀) γ l' a
      obtain rfl : γ = β := FibredSite.eq_of_isHomLift (Z := W₀) (X := X) (l' ≫ a.val) h4 (hl'a ▸ hβ)
      have h5 : FibredSite.vertical K (Z := W₀) γ l' = l := by
        have h6 : p.IsHomLift γ (l' ≫ b.val) := FibredSite.isHomLift_comp_val (Z := W₀) γ l' b
        refine (hK γ).hom_ext ?_ ?_
        · rw [← FibredSite.vertical_comp K (Z := W₀) γ l' a, (hK γ).lift_fst]
          refine Subtype.ext (IsCartesian.ext p γ (K.transport γ X) _ _ ?_)
          rw [FibredSite.vertical_transport, FibredSite.vertical_transport, hl'a]
        · rw [← FibredSite.vertical_comp K (Z := W₀) γ l' b, (hK γ).lift_snd]
          refine Subtype.ext (IsCartesian.ext p γ (K.transport γ Y) _ _ ?_)
          rw [FibredSite.vertical_transport, FibredSite.vertical_transport, hl'b]
      rw [← h5, FibredSite.vertical_transport]
  refine IsPullback.of_isLimit' ⟨hw⟩ (PullbackCone.IsLimit.mk hw (fun s => (key s.fst s.snd s.condition).choose)
    (fun s => (key s.fst s.snd s.condition).choose_spec.1) (fun s => (key s.fst s.snd s.condition).choose_spec.2.1) ?_)
  exact fun s m h1 h2 => (key s.fst s.snd s.condition).choose_spec.2.2 m h1 h2

/-- The inclusion of a fibre keeps fibre products. -/
theorem preservesPullbacks_fiberInclusion (K : Cleavage p) [∀ i, HasPullbacks (Fiber p i)]
    (hlex : ∀ ⦃i j : I⦄ (f : i ⟶ j), PreservesLimitsOfShape WalkingCospan (K.pullback f)) (i : I) :
    PreservesLimitsOfShape WalkingCospan (Fiber.fiberInclusion : Fiber p i ⥤ C) where
  preservesLimit {F} := by
    have hsq := IsPullback.of_hasPullback (F.map WalkingCospan.Hom.inl) (F.map WalkingCospan.Hom.inr)
    have h1 := isPullback_val K hsq fun j β => by
      have := hlex β
      exact hsq.map (K.pullback β)
    have h2 : PreservesLimit (cospan (F.map WalkingCospan.Hom.inl) (F.map WalkingCospan.Hom.inr))
        (Fiber.fiberInclusion : Fiber p i ⥤ C) :=
      preservesLimit_of_preserves_limit_cone hsq.isLimit
        ((isLimitMapConePullbackConeEquiv (Fiber.fiberInclusion : Fiber p i ⥤ C) hsq.w).symm h1.isLimit)
    exact preservesLimit_of_iso_diagram _ (diagramIsoCospan F).symm

namespace FibredSite

variable (A : FibredSite p)

/-- The functor `X ↦ f^* X`, as a functor from the fibre of `i` to `C`, for `f : j ⟶ i`. -/
abbrev stage {i j : I} (f : j ⟶ i) : Fiber p i ⥤ C := A.cleavage.pullback f ⋙ Fiber.fiberInclusion

theorem isContinuous_stage {i j : I} (f : j ⟶ i) : (A.stage f).IsContinuous (A.topology i) A.totalTopology := by
  have := A.isContinuous f
  have := A.isContinuous_fiberInclusion j
  exact Functor.isContinuous_comp _ _ (A.topology i) (A.topology j) A.totalTopology

theorem preservesPullbacks_stage [∀ i, HasPullbacks (Fiber p i)]
    (hlex : ∀ ⦃i j : I⦄ (f : i ⟶ j), PreservesLimitsOfShape WalkingCospan (A.cleavage.pullback f)) {i j : I} (f : j ⟶ i) :
    PreservesLimitsOfShape WalkingCospan (A.stage f) := by
  have := hlex f
  have := preservesPullbacks_fiberInclusion A.cleavage hlex j
  infer_instance

/-- VI.8.7.2: let `N` be an injective abelian sheaf on the total site, and `f : j ⟶ i`. Then the direct image under `f` of the
restriction of `N` to the fibre of `j` is acyclic for all objects. -/
theorem isCAcyclic_stage [∀ i, HasPullbacks (Fiber p i)]
    (hlex : ∀ ⦃i j : I⦄ (f : i ⟶ j), PreservesLimitsOfShape WalkingCospan (A.cleavage.pullback f)) {i j : I} (f : j ⟶ i)
    [HasExt.{w₂} (Sheaf (A.topology i) AddCommGrpCat.{w})] (N : Sheaf A.totalTopology AddCommGrpCat.{w}) [Injective N] :
    have := A.isContinuous_stage f
    IsCAcyclic.{w, w₂} (A.topology i) (((A.stage f).sheafPushforwardContinuous AddCommGrpCat.{w} (A.topology i)
      A.totalTopology).obj N) := by
  have := A.isContinuous_stage f
  have := A.preservesPullbacks_stage hlex f
  exact isCAcyclic_of_injective_along (A.topology i) A.totalTopology (A.stage f) N

/-- The restriction of an abelian sheaf on the total site to the fibre of `i`. -/
noncomputable abbrev restrict (i : I) : Sheaf A.totalTopology AddCommGrpCat.{w} ⥤ Sheaf (A.topology i) AddCommGrpCat.{w} :=
  have := A.isContinuous_fiberInclusion i
  (Fiber.fiberInclusion : Fiber p i ⥤ C).sheafPushforwardContinuous AddCommGrpCat.{w} (A.topology i) A.totalTopology

/-- The restriction to a fibre keeps finite limits. -/
theorem preservesFiniteLimits_restrict (i : I) : PreservesFiniteLimits (A.restrict i) := by
  have := A.isContinuous_fiberInclusion i
  have : PreservesLimitsOfSize.{0, 0} (A.restrict i) :=
    ((Fiber.fiberInclusion : Fiber p i ⥤ C).sheafAdjunctionContinuous AddCommGrpCat.{w} (A.topology i)
      A.totalTopology).rightAdjoint_preservesLimits
  exact PreservesLimitsOfSize.preservesFiniteLimits _

/-- The restriction to a fibre keeps finite colimits. -/
theorem preservesFiniteColimits_restrict (i : I) : PreservesFiniteColimits (A.restrict i) := by
  have := A.isContinuous_fiberInclusion i
  have := A.isCocontinuous_fiberInclusion i
  have : PreservesColimitsOfSize.{0, 0} (A.restrict i) :=
    ((Fiber.fiberInclusion : Fiber p i ⥤ C).sheafAdjunctionCocontinuous AddCommGrpCat.{w} (A.topology i)
      A.totalTopology).leftAdjoint_preservesColimits
  exact PreservesColimitsOfSize.preservesFiniteColimits _

/-- VI.8.7.2: the restriction of an injective sheaf to a fibre is acyclic for all objects. (SGA says: flasque.) -/
theorem isCAcyclic_restrict [∀ i, HasPullbacks (Fiber p i)]
    (hlex : ∀ ⦃i j : I⦄ (f : i ⟶ j), PreservesLimitsOfShape WalkingCospan (A.cleavage.pullback f)) (i : I)
    [HasExt.{w₂} (Sheaf (A.topology i) AddCommGrpCat.{w})] (N : Sheaf A.totalTopology AddCommGrpCat.{w}) [Injective N] :
    IsCAcyclic.{w, w₂} (A.topology i) ((A.restrict i).obj N) := by
  have := A.isContinuous_fiberInclusion i
  have := preservesPullbacks_fiberInclusion A.cleavage hlex i
  exact isCAcyclic_of_injective_along (A.topology i) A.totalTopology (Fiber.fiberInclusion : Fiber p i ⥤ C) N

end FibredSite

/-! ### Sections as maps from the sheaf `ℤ_X` -/

section Sections

variable {D : Type w} [SmallCategory D] (J : GrothendieckTopology D)

/-- The sheaf `ℤ_X`, as a functor of the object `X`. -/
noncomputable abbrev freeSheaf : D ⥤ Sheaf J AddCommGrpCat.{w} := yoneda ⋙ Presheaf.freeAbelianSheaf J

variable {J}

/-- The maps from `ℤ_X` to `F` are the sections of `F` over `X`. -/
noncomputable def sectionEquiv {X : D} {F : Sheaf J AddCommGrpCat.{w}} :
    ((freeSheaf J).obj X ⟶ F) ≃ F.obj.obj (op X) :=
  ((Presheaf.freeAbelianSheafAdj J).homEquiv (yoneda.obj X) F).trans yonedaEquiv

theorem sectionEquiv_comp {X : D} {F G : Sheaf J AddCommGrpCat.{w}} (y : (freeSheaf J).obj X ⟶ F) (f : F ⟶ G) :
    sectionEquiv (y ≫ f) = f.hom.app (op X) (sectionEquiv y) := by
  rw [sectionEquiv, Equiv.trans_apply, Adjunction.homEquiv_naturality_right, yonedaEquiv_comp]
  rfl

theorem sectionEquiv_precomp {X Y : D} {F : Sheaf J AddCommGrpCat.{w}} (t : Y ⟶ X) (y : (freeSheaf J).obj X ⟶ F) :
    sectionEquiv ((freeSheaf J).map t ≫ y) = F.obj.map t.op (sectionEquiv y) := by
  rw [sectionEquiv, Equiv.trans_apply]
  refine (congrArg yonedaEquiv ((Presheaf.freeAbelianSheafAdj J).homEquiv_naturality_left (yoneda.map t) y)).trans ?_
  exact (yonedaEquiv_naturality _ _).symm

theorem sectionEquiv_zero {X : D} {F : Sheaf J AddCommGrpCat.{w}} :
    sectionEquiv (0 : (freeSheaf J).obj X ⟶ F) = 0 := by
  have h : (0 : (freeSheaf J).obj X ⟶ F) = 0 ≫ (0 : F ⟶ F) := zero_comp.symm
  rw [h, sectionEquiv_comp]
  rfl

theorem sectionEquiv_eq_zero_iff {X : D} {F : Sheaf J AddCommGrpCat.{w}} (y : (freeSheaf J).obj X ⟶ F) :
    sectionEquiv y = 0 ↔ y = 0 :=
  ⟨fun h => sectionEquiv.injective (h.trans sectionEquiv_zero.symm), fun h => h ▸ sectionEquiv_zero⟩

/-- The universal section of `ℤ_X` over `X`. -/
noncomputable def universalSection (X : D) : ((freeSheaf J).obj X).obj.obj (op X) := sectionEquiv (𝟙 _)

theorem app_universalSection {X : D} {F : Sheaf J AddCommGrpCat.{w}} (y : (freeSheaf J).obj X ⟶ F) :
    y.hom.app (op X) (universalSection X) = sectionEquiv y := by
  rw [universalSection, ← sectionEquiv_comp, Category.id_comp]

theorem map_universalSection {X Y : D} (t : Y ⟶ X) :
    ((freeSheaf J).obj X).obj.map t.op (universalSection X) =
      ((freeSheaf J).map t).hom.app (op Y) (universalSection Y) := by
  rw [universalSection, ← sectionEquiv_precomp, app_universalSection, Category.comp_id]

end Sections

section Unit

variable {D D' : Type w} [SmallCategory D] [SmallCategory D'] (J : GrothendieckTopology D) (K : GrothendieckTopology D')
  (m : D ⥤ D') [m.IsContinuous J K]

/-- The universal section of `ℤ_{m(X)}`, as a section over `X` of the direct image. -/
noncomputable def directImageSection (X : D) : ((m.sheafPushforwardContinuous AddCommGrpCat.{w} J K).obj
    ((freeSheaf K).obj (m.obj X))).obj.obj (op X) :=
  universalSection (J := K) (m.obj X)

/-- The map from `ℤ_X` to the direct image of `ℤ_{m(X)}`, for a continuous functor `m`. -/
noncomputable def directImageUnit : freeSheaf J ⟶
    (m ⋙ freeSheaf K) ⋙ m.sheafPushforwardContinuous AddCommGrpCat.{w} J K where
  app X := sectionEquiv.symm (directImageSection J K m X)
  naturality X Y t := by
    refine sectionEquiv.injective ((sectionEquiv_precomp _ _).trans (Eq.trans ?_ (sectionEquiv_comp _ _).symm))
    refine (congrArg _ (Equiv.apply_symm_apply _ _)).trans (Eq.trans ?_ (congrArg _ (Equiv.apply_symm_apply _ _)).symm)
    exact map_universalSection (J := K) (m.map t)

theorem sectionEquiv_directImageUnit {X : D} {G : Sheaf K AddCommGrpCat.{w}} (y : (freeSheaf K).obj (m.obj X) ⟶ G) :
    sectionEquiv ((directImageUnit J K m).app X ≫ (m.sheafPushforwardContinuous AddCommGrpCat.{w} J K).map y) =
      sectionEquiv y := by
  refine (sectionEquiv_comp _ _).trans ((congrArg _ (Equiv.apply_symm_apply _ _)).trans ?_)
  exact app_universalSection y

end Unit

namespace FibredSite

variable (A : FibredSite p)

/-- The map from `ℤ_X`, on the fibre of `X`, to the restriction of the sheaf `ℤ_X` of the total site. -/
noncomputable def restrictUnit (i : I) : freeSheaf (A.topology i) ⟶
    ((Fiber.fiberInclusion : Fiber p i ⥤ C) ⋙ freeSheaf A.totalTopology) ⋙ A.restrict i :=
  have := A.isContinuous_fiberInclusion i
  directImageUnit (A.topology i) A.totalTopology Fiber.fiberInclusion

theorem sectionEquiv_restrictUnit {i : I} (X : Fiber p i) {G : Sheaf A.totalTopology AddCommGrpCat.{w}}
    (y : (freeSheaf A.totalTopology).obj X.val ⟶ G) :
    sectionEquiv ((A.restrictUnit i).app X ≫ (A.restrict i).map y) = sectionEquiv y :=
  have := A.isContinuous_fiberInclusion i
  sectionEquiv_directImageUnit (A.topology i) A.totalTopology Fiber.fiberInclusion y

variable [∀ i, HasExt.{w₂} (Sheaf (A.topology i) AddCommGrpCat.{w})] [HasExt.{w₁} (Sheaf A.totalTopology AddCommGrpCat.{w})]

/-- The map from the cohomology of a sheaf on the total site, over `X`, to the cohomology of its restriction to the fibre of `X`. -/
noncomputable def restrictExt {i : I} (X : Fiber p i) {G : Sheaf A.totalTopology AddCommGrpCat.{w}} {q : ℕ}
    (x : Ext.{w₁} ((freeSheaf A.totalTopology).obj X.val) G q) :
    Ext.{w₂} ((freeSheaf (A.topology i)).obj X) ((A.restrict i).obj G) q :=
  have := A.preservesFiniteLimits_restrict i
  have := A.preservesFiniteColimits_restrict i
  compareExt (A.restrictUnit i) (P := (Fiber.fiberInclusion : Fiber p i ⥤ C) ⋙ freeSheaf A.totalTopology) x

/-- The cohomology of an abelian sheaf over an object `X` is the same on the total site and on the fibre of `X`. (In SGA this
follows from 7.4.12: after localization at `X`, the restriction to the fibre is a direct image functor that is exact.) -/
theorem bijective_restrictExt [∀ i, HasPullbacks (Fiber p i)]
    (hlex : ∀ ⦃i j : I⦄ (f : i ⟶ j), PreservesLimitsOfShape WalkingCospan (A.cleavage.pullback f)) {i : I} (X : Fiber p i)
    (G : Sheaf A.totalTopology AddCommGrpCat.{w}) (q : ℕ) :
    Function.Bijective (A.restrictExt X :
      Ext.{w₁} ((freeSheaf A.totalTopology).obj X.val) G q → Ext.{w₂} _ _ q) := by
  have := A.preservesFiniteLimits_restrict i
  have := A.preservesFiniteColimits_restrict i
  refine compareExt_bijective (A.restrictUnit i) (MorphismProperty.isomorphisms (Fiber p i))
    (P := (Fiber.fiberInclusion : Fiber p i ⥤ C) ⋙ freeSheaf A.totalTopology) ?_ ?_ ?_ (fun _ _ t ht => ht) G X q
  · intro G X x
    let s₀ : ((A.restrict i).obj G).obj.obj (op X) := sectionEquiv x
    let s : G.obj.obj (op X.val) := s₀
    let y : (freeSheaf A.totalTopology).obj X.val ⟶ G := sectionEquiv.symm s
    refine ⟨X, 𝟙 X, y, (inferInstance : IsIso (𝟙 X)), ?_⟩
    rw [CategoryTheory.Functor.map_id, Category.id_comp]
    refine sectionEquiv.injective ((A.sectionEquiv_restrictUnit X y).trans ?_)
    exact Equiv.apply_symm_apply (sectionEquiv (F := G) (X := X.val)) s
  · intro G X y hy
    refine ⟨X, 𝟙 X, (inferInstance : IsIso (𝟙 X)), ?_⟩
    rw [CategoryTheory.Functor.map_id, Category.id_comp]
    refine (sectionEquiv_eq_zero_iff _).1 ((A.sectionEquiv_restrictUnit X y).symm.trans ?_)
    exact (congrArg sectionEquiv hy).trans sectionEquiv_zero
  · intro N _ X q hq
    exact A.isCAcyclic_restrict hlex i N X q hq

end FibredSite

end SGA.SGA4.ExposeVI
