/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.CategoryTheory.Adjunction.Opposites
import Mathlib.CategoryTheory.Presentable.LocallyPresentable
import SGA.Foundations.Ind.Adjoint
import SGA.Foundations.Pro.Representable

/-!
# Pro-representable functors and accessible functors

* `Functor.IsProRepresentable.isAccessible`: on an accessible category, a pro-representable functor
  is accessible. (It is also left exact: `Functor.IsProRepresentable.preservesFiniteLimits`.)
* `Functor.isProRepresentable_of_isCardinalAccessible`: conversely, a left exact accessible functor
  on an accessible category with finite limits is pro-representable.
* `Functor.HasProAdjoint`: the functors `X ↦ Hom(Y, f(X))` are pro-representable.
* `Functor.hasProAdjoint_iff`: between locally presentable categories, `f` has a pro-adjoint if and
  only if it is left exact and accessible.
-/

universe w v u v' u'

namespace CategoryTheory

open Limits Opposite

namespace Functor

/-! ### A regular cardinal above a small family -/

theorem exists_regular_cardinal_ge {ι : Type w} (κ : ι → Cardinal.{w}) :
    ∃ κ' : Cardinal.{w}, κ'.IsRegular ∧ ∀ i, κ i ≤ κ' := by
  obtain ⟨κ', h₁, h₂⟩ := HasCardinalLT.exists_regular_cardinal_forall.{w}
    (fun i : ι ↦ (κ i).ord.ToType)
  exact ⟨κ', h₁, fun i ↦ le_of_lt (by simpa [hasCardinalLT_iff_cardinal_mk_lt] using h₂ i)⟩

variable {C : Type u} [Category.{v} C] {G : C ⥤ Type v}

/-- A pro-representable functor on a category all of whose objects are presentable is accessible. -/
theorem IsProRepresentable.isAccessible [∀ X : C, IsPresentable.{v} X] (h : G.IsProRepresentable) :
    IsAccessible.{v} G := by
  obtain ⟨R⟩ := h
  let e : (R.F.op ⋙ coyoneda).flip ⋙ colim ≅ G :=
    (colimitIsoFlipCompColim _).symm ≪≫
      (colimit.isColimit _).coconePointUniqueUpToIso R.isColimit
  choose κ hκ hκ' using fun i : R.I ↦
    Functor.IsAccessible.exists_cardinal.{v} (coyoneda.obj (op (R.F.obj i)))
  obtain ⟨κ', h₁, h₂⟩ := exists_regular_cardinal_ge κ
  have : Fact κ'.IsRegular := ⟨h₁⟩
  have hi (i : R.I) : (coyoneda.obj (op (R.F.obj i))).IsCardinalAccessible κ' :=
    have := hκ i
    have := hκ' i
    Functor.isCardinalAccessible_of_le _ (h₂ i)
  have : ((R.F.op ⋙ coyoneda).flip ⋙ colim).IsCardinalAccessible κ' :=
    { preservesColimitOfShape := fun J _ _ ↦ by
        have : PreservesColimitsOfShape J (R.F.op ⋙ coyoneda).flip :=
          preservesColimitsOfShape_of_evaluation _ J fun i ↦
            have := hi i.unop
            (coyoneda.obj (op (R.F.obj i.unop))).preservesColimitsOfShape_of_isCardinalAccessible
              κ' J
        infer_instance }
  have : G.IsCardinalAccessible κ' := Functor.isCardinalAccessible_of_natIso e κ'
  exact isAccessible_of_isCardinalAccessible G κ'

/-- A left exact `κ`-accessible functor on a `κ`-accessible category with finite limits is
pro-representable. -/
theorem isProRepresentable_of_isCardinalAccessible [HasFiniteLimits C] (κ : Cardinal.{v})
    [Fact κ.IsRegular] [HasCardinalFilteredGenerator C κ] (G : C ⥤ Type v) [PreservesFiniteLimits G]
    [G.IsCardinalAccessible κ] : G.IsProRepresentable := by
  obtain ⟨P, _, hP⟩ := HasCardinalFilteredGenerator.exists_generator C κ
  have : EssentiallySmall.{v} P.FullSubcategory := inferInstance
  -- every element of `G` comes from an object of `P`
  have key (X : C) (x : G.obj X) : ∃ (Y : P.FullSubcategory) (y : G.obj Y.1) (f : Y.1 ⟶ X),
      G.map f y = x := by
    obtain ⟨J, _, _, ⟨hX⟩⟩ := hP.exists_colimitsOfShape X
    have := G.preservesColimitsOfShape_of_isCardinalAccessible κ J
    obtain ⟨j, y, hy⟩ := Types.jointly_surjective_of_isColimit
      (isColimitOfPreserves G hX.isColimit) x
    exact ⟨⟨_, hX.prop_diag_obj j⟩, y, hX.ι.app j, hy⟩
  have := Functor.isCofiltered_elements G
  let p : (P.ι ⋙ G).Elements ⥤ G.Elements :=
    { obj := fun x ↦ ⟨x.1.1, x.2⟩
      map := fun f ↦ ⟨P.ι.map f.1, f.2⟩ }
  have hfull : p.Full := ⟨fun {x y} f ↦ ⟨⟨ObjectProperty.homMk f.1, f.2⟩, rfl⟩⟩
  have hfaith : p.Faithful := ⟨fun {x y f g} h ↦ by
    apply Subtype.ext
    exact P.ι.map_injective (congrArg Subtype.val h)⟩
  have hp (d : G.Elements) : ∃ c, Nonempty (p.obj c ⟶ d) := by
    obtain ⟨Y, y, f, hf⟩ := key d.1 d.2
    exact ⟨⟨Y, y⟩, ⟨⟨f, hf⟩⟩⟩
  have : IsCofiltered (P.ι ⋙ G).Elements :=
    IsCofiltered.of_exists_of_isCofiltered_of_fullyFaithful p hp
  refine ⟨ProRepresentation.ofIsColimit _ (isColimitElementsCocone p ?_ ?_)⟩
  · intro X x
    obtain ⟨Y, y, f, hf⟩ := key X x
    exact ⟨⟨Y, y⟩, f, hf⟩
  · intro j j' X f f' h
    obtain ⟨k, a, b, -⟩ := IsCofilteredOrEmpty.cone_objs (p.obj j) (p.obj j')
    let y : G.Elements := ⟨X, G.map f (p.obj j).2⟩
    let u : k ⟶ y := ⟨a.1 ≫ f, by rw [Functor.map_comp_apply, a.2]⟩
    let u' : k ⟶ y := ⟨b.1 ≫ f', by rw [Functor.map_comp_apply, b.2]; exact h.symm⟩
    obtain ⟨l, ⟨t⟩⟩ := hp (IsCofiltered.eq u u')
    obtain ⟨a', ha'⟩ := p.map_surjective (t ≫ IsCofiltered.eqHom u u' ≫ a)
    obtain ⟨b', hb'⟩ := p.map_surjective (t ≫ IsCofiltered.eqHom u u' ≫ b)
    refine ⟨l, a', b', ?_⟩
    rw [ha', hb']
    have := congrArg Subtype.val (congrArg (t ≫ ·) (IsCofiltered.eq_condition u u'))
    simpa [u, u'] using this

/-- On a locally presentable category, a functor to sets is pro-representable if and only if it is
left exact and accessible. -/
theorem isProRepresentable_iff_of_isLocallyPresentable
    (hC : ∃ κ₀ : Cardinal.{v}, ∀ (κ : Cardinal.{v}) [Fact κ.IsRegular], κ₀ ≤ κ →
      IsCardinalLocallyPresentable C κ) [HasFiniteLimits C] (G : C ⥤ Type v) :
    G.IsProRepresentable ↔ PreservesFiniteLimits G ∧ IsAccessible.{v} G := by
  constructor
  · intro h
    obtain ⟨κ₀, hκ₀⟩ := hC
    obtain ⟨κ, hκ, hle⟩ := exists_regular_cardinal_ge (fun _ : PUnit.{v + 1} ↦ κ₀)
    have : Fact κ.IsRegular := ⟨hκ⟩
    have := hκ₀ κ (hle ⟨⟩)
    have : IsLocallyPresentable.{v} C := ⟨κ, inferInstance, inferInstance⟩
    exact ⟨h.preservesFiniteLimits, h.isAccessible⟩
  · rintro ⟨_, hG⟩
    obtain ⟨κ₀, hκ₀⟩ := hC
    obtain ⟨κ₁, _, _⟩ := Functor.IsAccessible.exists_cardinal.{v} G
    obtain ⟨κ, hκ, hle⟩ := exists_regular_cardinal_ge
      (fun i : ULift.{v} Bool ↦ if i.down then κ₀ else κ₁)
    have : Fact κ.IsRegular := ⟨hκ⟩
    have := hκ₀ κ (by simpa using hle ⟨true⟩)
    have : G.IsCardinalAccessible κ :=
      Functor.isCardinalAccessible_of_le G (by simpa using hle ⟨false⟩)
    exact isProRepresentable_of_isCardinalAccessible κ G

/-! ### Pro-adjoints -/

/-- A functor `C ⥤ Type` is pro-representable if and only if it is an ind-object of `Cᵒᵖ`. -/
theorem isProRepresentable_iff_isIndObject :
    G.IsProRepresentable ↔ IsIndObject (C := Cᵒᵖ) (unopUnop C ⋙ G) := by
  rw [isProRepresentable_iff_mem_essImage]
  constructor
  · rintro ⟨P, ⟨e⟩⟩
    let e' : (Ind.inclusion Cᵒᵖ).obj P.unop.unop ≅ unopUnop C ⋙ G :=
      NatIso.ofComponents (fun X ↦ (Ind.yonedaHomEquiv X.unop P.unop.unop).symm.toIso ≪≫
        Equiv.toIso (opEquiv (op P.unop.unop) (op (Ind.yoneda.obj X.unop))).symm ≪≫
        e.app X.unop.unop) (fun {X Y} a ↦ by
          ext b
          have h₁ := ConcreteCategory.congr_hom (e.hom.naturality a.unop.unop)
            ((Ind.yonedaHomEquiv X.unop P.unop.unop).symm b).op
          have h₂ := Ind.yonedaHomEquiv_symm_comp a.unop b
          change e.hom.app Y.unop.unop ((Ind.yonedaHomEquiv Y.unop P.unop.unop).symm
              (((Ind.inclusion Cᵒᵖ).obj P.unop.unop).map a b)).op =
            G.map a.unop.unop (e.hom.app X.unop.unop
              ((Ind.yonedaHomEquiv X.unop P.unop.unop).symm b).op)
          rw [show ((Ind.inclusion Cᵒᵖ).obj P.unop.unop).map a b =
            ((Ind.inclusion Cᵒᵖ).obj P.unop.unop).map a.unop.op b from rfl, ← h₂]
          exact h₁)
    exact IsIndObject.map e'.hom (Ind.isIndObject_inclusion_obj _)
  · intro h
    let Z : Ind Cᵒᵖ := (Ind.equivalence Cᵒᵖ).inverse.obj ⟨_, h⟩
    let e : (Ind.inclusion Cᵒᵖ).obj Z ≅ unopUnop C ⋙ G :=
      (ObjectProperty.ι _).mapIso ((Ind.equivalence Cᵒᵖ).counitIso.app ⟨_, h⟩)
    refine ⟨op (op Z), ⟨NatIso.ofComponents (fun X ↦
      Equiv.toIso (opEquiv (op Z) (op (Ind.yoneda.obj (op X)))) ≪≫
        (Ind.yonedaHomEquiv (op X) Z).toIso ≪≫ e.app (op (op X))) (fun {X Y} a ↦ by
          ext b
          have h₁ := ConcreteCategory.congr_hom (e.hom.naturality a.op.op)
            (Ind.yonedaHomEquiv (op X) Z b.unop)
          have h₂ := Ind.yonedaHomEquiv_comp a.op b.unop
          change e.hom.app (op (op Y)) (Ind.yonedaHomEquiv (op Y) Z
              (Ind.yoneda.map a.op ≫ b.unop)) =
            G.map a (e.hom.app (op (op X)) (Ind.yonedaHomEquiv (op X) Z b.unop))
          rw [h₂]
          exact h₁)⟩⟩

variable {D : Type u'} [Category.{v} D] (f : C ⥤ D)

/-- A functor `f : C ⥤ D` admits a pro-adjoint if the functors `X ↦ Hom(Y, f(X))`, `Y ∈ D`, are
pro-representable. -/
def HasProAdjoint : Prop :=
  ∀ Y : D, (f ⋙ coyoneda.obj (op Y)).IsProRepresentable

/-- `f` admits a pro-adjoint if and only if `f.op` admits an ind-adjoint. -/
theorem hasProAdjoint_iff_op : f.HasProAdjoint ↔ f.op.HasIndAdjoint := by
  have e (Y : D) : unopUnop C ⋙ f ⋙ coyoneda.obj (op Y) ≅ f.op.op ⋙ yoneda.obj (op Y) :=
    NatIso.ofComponents (fun X ↦ (opEquiv (op (f.obj X.unop.unop)) (op Y)).symm.toIso)
      (fun {X X'} a ↦ by ext b; rfl)
  constructor
  · exact fun h Y ↦ IsIndObject.map (e Y.unop).hom (isProRepresentable_iff_isIndObject.1 (h Y.unop))
  · exact fun h Y ↦ isProRepresentable_iff_isIndObject.2 (IsIndObject.map (e Y).inv (h (op Y)))

variable {f}

/-- A functor with a left adjoint admits a pro-adjoint. -/
theorem hasProAdjoint_of_isRightAdjoint [f.IsRightAdjoint] : f.HasProAdjoint :=
  have : f.op.IsLeftAdjoint := inferInstance
  f.hasProAdjoint_iff_op.2 (Ind.hasIndAdjoint_of_isLeftAdjoint f.op)

/-- A functor that admits a pro-adjoint is left exact. -/
theorem HasProAdjoint.preservesFiniteLimits (h : f.HasProAdjoint) : PreservesFiniteLimits f := by
  refine ⟨fun J _ _ ↦ ⟨fun {K} ↦ ⟨fun {c} hc ↦ ?_⟩⟩⟩
  refine ⟨coyonedaJointlyReflectsLimits _ _ (fun Y ↦ ?_)⟩
  have := (h Y.unop).preservesFiniteLimits
  exact isLimitOfPreserves (f ⋙ coyoneda.obj (op Y.unop)) hc

/-- Between locally presentable categories, a functor admits a pro-adjoint if and only if it is left
exact and accessible. -/
theorem hasProAdjoint_iff
    (hC : ∃ κ₀ : Cardinal.{v}, ∀ (κ : Cardinal.{v}) [Fact κ.IsRegular], κ₀ ≤ κ →
      IsCardinalLocallyPresentable C κ)
    (hD : ∃ κ₀ : Cardinal.{v}, ∀ (κ : Cardinal.{v}) [Fact κ.IsRegular], κ₀ ≤ κ →
      IsCardinalLocallyPresentable D κ) [HasFiniteLimits C] [HasFiniteLimits D] :
    f.HasProAdjoint ↔ PreservesFiniteLimits f ∧ IsAccessible.{v} f := by
  obtain ⟨κ₁, hκ₁⟩ := hD
  obtain ⟨κ₂, hκ₂, hle₂⟩ := exists_regular_cardinal_ge (fun _ : PUnit.{v + 1} ↦ κ₁)
  have : Fact κ₂.IsRegular := ⟨hκ₂⟩
  have hD₂ := hκ₁ κ₂ (hle₂ ⟨⟩)
  have : IsLocallyPresentable.{v} D := ⟨κ₂, inferInstance, inferInstance⟩
  constructor
  · intro h
    refine ⟨h.preservesFiniteLimits, ?_⟩
    obtain ⟨P, _, hP⟩ := HasCardinalFilteredGenerator.exists_small_generator D κ₂
    have hacc (Y : D) : IsAccessible.{v} (f ⋙ coyoneda.obj (op Y)) :=
      ((isProRepresentable_iff_of_isLocallyPresentable hC _).1 (h Y)).2
    choose κ hκ hκ' using fun Y : D ↦ (hacc Y).exists_cardinal
    let I := Shrink.{v} (Subtype P)
    let Y (i : I) : D := ((equivShrink _).symm i).1
    obtain ⟨κ', h₁, h₂⟩ := exists_regular_cardinal_ge
      (fun i : Option I ↦ i.elim κ₂ fun i ↦ κ (Y i))
    have : Fact κ'.IsRegular := ⟨h₁⟩
    have : f.IsCardinalAccessible κ' :=
      { preservesColimitOfShape := fun J _ _ ↦ ⟨fun {K} ↦ ⟨fun {c} hc ↦ ⟨by
          have : HasColimitsOfShape J D := inferInstance
          let φ : colimit (K ⋙ f) ⟶ f.obj c.pt := colimit.desc (K ⋙ f) (f.mapCocone c)
          have hφ (j : J) : colimit.ι (K ⋙ f) j ≫ φ = f.map (c.ι.app j) := colimit.ι_desc _ _
          have : IsFiltered J := isFiltered_of_isCardinalFiltered J κ'
          have hiso : IsIso φ := by
            have hG (G : D) (hG : P G) : IsCardinalPresentable G κ' ∧
                (f ⋙ coyoneda.obj (op G)).IsCardinalAccessible κ' := by
              obtain ⟨i, hi⟩ : ∃ i, Y i = G :=
                ⟨equivShrink _ ⟨G, hG⟩, congrArg Subtype.val (Equiv.symm_apply_apply _ _)⟩
              have hp : IsCardinalPresentable G κ₂ := hP.le_isCardinalPresentable _ hG
              have := hκ G
              have := hκ' G
              have hle : κ₂ ≤ κ' := h₂ none
              refine ⟨isCardinalPresentable_of_le G hle, ?_⟩
              refine Functor.isCardinalAccessible_of_le _ (κ := κ G) ?_
              rw [← hi]
              exact h₂ (some i)
            have hsurj (G : D) (hG' : P G) :
                Function.Surjective (fun a : G ⟶ colimit (K ⋙ f) ↦ a ≫ φ) := by
              intro b
              have := (hG G hG').2
              have := Functor.preservesColimitsOfShape_of_isCardinalAccessible
                (f ⋙ coyoneda.obj (op G)) κ' J
              obtain ⟨j, a, ha⟩ := Types.jointly_surjective_of_isColimit
                (isColimitOfPreserves (f ⋙ coyoneda.obj (op G)) hc) b
              change G ⟶ f.obj (K.obj j) at a
              have ha' : a ≫ f.map (c.ι.app j) = b := ha
              refine ⟨a ≫ colimit.ι (K ⋙ f) j, ?_⟩
              change (a ≫ colimit.ι (K ⋙ f) j) ≫ φ = b
              rw [Category.assoc, hφ, ha']
            have hinj (G : D) (hG' : P G) :
                Function.Injective (fun a : G ⟶ colimit (K ⋙ f) ↦ a ≫ φ) := by
              intro a b hab
              have hab' : a ≫ φ = b ≫ φ := hab
              have := (hG G hG').1
              have := (hG G hG').2
              have := Functor.preservesColimitsOfShape_of_isCardinalAccessible
                (f ⋙ coyoneda.obj (op G)) κ' J
              obtain ⟨i, a, rfl⟩ := IsCardinalPresentable.exists_hom_of_isColimit κ'
                (colimit.isColimit (K ⋙ f)) a
              obtain ⟨j, b, rfl⟩ := IsCardinalPresentable.exists_hom_of_isColimit κ'
                (colimit.isColimit (K ⋙ f)) b
              change G ⟶ f.obj (K.obj i) at a
              change G ⟶ f.obj (K.obj j) at b
              have hab'' : a ≫ f.map (c.ι.app i) = b ≫ f.map (c.ι.app j) := by
                rw [← hφ, ← hφ, ← Category.assoc, ← Category.assoc]
                exact hab'
              obtain ⟨k, s, t, hst⟩ := (Types.FilteredColimit.isColimit_eq_iff _
                (isColimitOfPreserves (f ⋙ coyoneda.obj (op G)) hc) (i := i) (j := j)
                (xi := a) (xj := b)).1 hab''
              have hst' : a ≫ (K ⋙ f).map s = b ≫ (K ⋙ f).map t := hst
              change a ≫ colimit.ι (K ⋙ f) i = b ≫ colimit.ι (K ⋙ f) j
              rw [← colimit.w (K ⋙ f) s, ← colimit.w (K ⋙ f) t]
              exact (Category.assoc _ _ _).symm.trans
                ((congrArg (· ≫ colimit.ι (K ⋙ f) k) hst').trans (Category.assoc _ _ _))
            have : Mono φ := ⟨fun {Z} a b hab ↦ hP.isStrongGenerator.isSeparating _ _
              fun G hG' t ↦ hinj G hG' (by
                change (t ≫ a) ≫ φ = (t ≫ b) ≫ φ
                rw [Category.assoc, Category.assoc, hab])⟩
            exact hP.isStrongGenerator.isIso_of_mono φ hsurj
          exact IsColimit.ofIsoColimit (colimit.isColimit (K ⋙ f))
            (Cocone.ext (asIso φ) hφ)⟩⟩⟩ }
    exact isAccessible_of_isCardinalAccessible f κ'
  · rintro ⟨_, _⟩ Y
    have : IsAccessible.{v} (coyoneda.obj (op Y)) := (inferInstance : IsPresentable.{v} Y)
    exact (isProRepresentable_iff_of_isLocallyPresentable hC _).2
      ⟨comp_preservesFiniteLimits _ _, inferInstance⟩

end Functor

end CategoryTheory
