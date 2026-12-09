/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.LocallyConstantGroupProper
import SGA.Foundations.Etale.LocallyConstantFunctions
import SGA.Foundations.Etale.Restriction

/-!
# A sheaf of groups whose sheaf of sets is locally constant is a locally constant group

Let `G` be a sheaf of groups on the small étale site of a scheme `X`. Suppose that its underlying sheaf of sets is locally constant with
finite values. Then every point of `X` has an étale neighbourhood on which `G` is a constant sheaf of groups, with a finite value
(`exists_constantGroup_of_isLocallyConstantFiniteSheaf`).

The proof. Near the point, the sheaf of sets is constant with a finite value `E`, so each `a ∈ E` gives a section `γ a`. The products
`γ a * γ b`, the inverses and the unit are again of the form `γ c` near the point. There are finitely many of them, so one étale
neighbourhood works for all. There the sections `γ a` form a finite subgroup, and `G` is constant with this value.

* `IsConstantOver.constantGroup`: a group which makes `G` constant over `Z` makes the restriction of `G` to `Z` constant.
-/

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry
open AlgebraicGeometry.Scheme (ConstantGroup ConstantValue etaleRestrict)

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace SGA.SGA1.ExposeXIII

section Convert

variable {X : Scheme.{u}} {F : X.Etaleᵒᵖ ⥤ GrpCat.{u}} {Γ : Type u} [Group Γ]

/-- A group `Γ` which makes `F` constant over `Z` makes the restriction of `F` to `Z` constant. -/
def IsConstantOver.constantGroup {Z : X.Etale} {φ : Γ →* F.obj (op Z)} (h : IsConstantOver Z φ) :
    ConstantGroup (restrictGroup F Z.hom) Γ := by
  have hZe : Etale Z.hom := Z.prop
  let r (W : Z.left.Etale) : (Scheme.Etale.map Z.hom).obj W ⟶ Z := MorphismProperty.Over.homMk W.hom rfl
  exact
    { γ := fun W ↦ (F.map (r W).op).hom.comp φ
      map_γ := fun {W W'} a c ↦ by
        change F.map ((Scheme.Etale.map Z.hom).map a).op (F.map (r W).op (φ c)) = F.map (r W').op (φ c)
        rw [← Functor.map_comp_apply, ← op_comp]
        exact congrArg (fun m : _ ⟶ Z ↦ F.map m.op (φ c)) (MorphismProperty.Over.Hom.ext (MorphismProperty.Over.w a))
      exists_local := fun W g w ↦ by
        obtain ⟨N, b, c, ⟨n, hn⟩, hc⟩ := h.exists_local (r W) g w
        have hW : Etale W.hom := W.prop
        let N' : Z.left.Etale := Scheme.Etale.mk (b.left ≫ W.hom)
        let j : (Scheme.Etale.map Z.hom).obj N' ⟶ N := MorphismProperty.Over.homMk (𝟙 N.left) (by
          refine (Category.id_comp _).trans ((MorphismProperty.Over.w b).symm.trans ?_)
          exact (Category.assoc _ _ _).symm)
        let b' : N' ⟶ W := MorphismProperty.Over.homMk b.left rfl
        have h₁ : (Scheme.Etale.map Z.hom).map b' = j ≫ b := MorphismProperty.Over.Hom.ext (Category.id_comp _).symm
        refine ⟨N', b', c, ⟨n, hn⟩, ?_⟩
        change F.map ((Scheme.Etale.map Z.hom).map b').op g = F.map (r N').op (φ c)
        rw [h₁, op_comp, Functor.map_comp_apply, hc, ← Functor.map_comp_apply, ← op_comp]
        refine congrArg (fun m : _ ⟶ Z ↦ F.map m.op (φ c)) (MorphismProperty.Over.Hom.ext ?_)
        exact Category.id_comp _
      eq_one := fun W w c hc ↦ h.eq_one (r W) w c hc }

end Convert

section Locally

variable {X : Scheme.{u}} {G : X.Etaleᵒᵖ ⥤ GrpCat.{u}} (hG : Presieve.IsSheaf X.smallEtaleTopology (G ⋙ forget GrpCat))

include hG in
/-- If the sheaf of sets of a sheaf of groups `G` is locally constant with finite values, then near every point there is a finite
subgroup `C` of the sections of `G` which makes `G` constant. -/
theorem exists_isConstantOver_of_isLocallyConstantFiniteSheaf (hfin : Scheme.IsLocallyConstantFiniteSheaf (groupSheaf hG))
    (x : X) : ∃ (Z : X.Etale) (C : Subgroup (G.obj (op Z))), x ∈ Set.range Z.hom ∧ Finite C ∧ IsConstantOver Z C.subtype := by
  classical
  obtain ⟨T, e, he, t, ht, E, hE, ⟨i⟩⟩ := hfin x
  have : Fintype E := Fintype.ofFinite E
  let A' := (etaleRestrict e).obj (groupSheaf hG)
  obtain ⟨κ⟩ := Scheme.nonempty_constantValue (i.symm ≪≫ (Scheme.etalePullbackIsoRestrict e).app (groupSheaf hG))
  let top := Scheme.Etale.top T
  let γ (a : E) : G.obj (op ((Scheme.Etale.map e).obj top)) := κ.γ top a
  -- the sections to test: the unit, the products and the inverses
  let s : Option (E × E) ⊕ E → G.obj (op ((Scheme.Etale.map e).obj top)) := fun
    | .inl none => 1
    | .inl (some (a, b)) => γ a * γ b
    | .inr a => (γ a)⁻¹
  let p (k : Option (E × E) ⊕ E) ⦃V : T.Etale⦄ (f : V ⟶ top) : Prop := ∃ c, A'.obj.map f.op (s k) = κ.γ V c
  have hp : ∀ k ⦃V W : T.Etale⦄ (f : V ⟶ top) (g : W ⟶ V), p k f → p k (g ≫ f) := by
    rintro k V W f g ⟨c, hc⟩
    refine ⟨c, ?_⟩
    rw [op_comp, Functor.map_comp_apply, hc, κ.map_γ]
  have hex : ∀ k, ∃ (V : T.Etale) (f : V ⟶ top), t ∈ Set.range f.left ∧ p k f := by
    intro k
    obtain ⟨V, f, c, hv, hc⟩ := κ.exists_local top (s k) t
    exact ⟨V, f, hv, c, hc⟩
  obtain ⟨V₀, f₀, ⟨v₀, hv₀⟩, hV₀⟩ := exists_common_neighbourhood t Finset.univ p hp hex
  have hV₀e : Etale V₀.hom := V₀.prop
  let Z : X.Etale := (Scheme.Etale.map e).obj V₀
  let δ (a : E) : G.obj (op Z) := κ.γ V₀ a
  have hδ (a : E) : G.map ((Scheme.Etale.map e).map f₀).op (γ a) = δ a := κ.map_γ f₀ a
  -- on `V₀`, the sections `δ a` are stable under the group law
  have hmul (a b : E) : ∃ c, δ a * δ b = δ c := by
    obtain ⟨c, hc⟩ := hV₀ (.inl (some (a, b))) (Finset.mem_univ _)
    refine ⟨c, ?_⟩
    rw [← hδ a, ← hδ b, ← map_mul]
    exact hc
  have hinv (a : E) : ∃ c, (δ a)⁻¹ = δ c := by
    obtain ⟨c, hc⟩ := hV₀ (.inr a) (Finset.mem_univ _)
    refine ⟨c, ?_⟩
    rw [← hδ a, ← map_inv]
    exact hc
  have hone : ∃ c, (1 : G.obj (op Z)) = δ c := by
    obtain ⟨c, hc⟩ := hV₀ (.inl none) (Finset.mem_univ _)
    refine ⟨c, ?_⟩
    rw [← map_one (G.map ((Scheme.Etale.map e).map f₀).op).hom]
    exact hc
  let C : Subgroup (G.obj (op Z)) :=
    { carrier := Set.range δ
      mul_mem' := by
        rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
        obtain ⟨c, hc⟩ := hmul a b
        exact ⟨c, hc.symm⟩
      one_mem' := by
        obtain ⟨c, hc⟩ := hone
        exact ⟨c, hc.symm⟩
      inv_mem' := by
        rintro _ ⟨a, rfl⟩
        obtain ⟨c, hc⟩ := hinv a
        exact ⟨c, hc.symm⟩ }
  refine ⟨Z, C, ⟨v₀, ?_⟩, Finite.Set.finite_range δ, ⟨fun N a g n ↦ ?_, fun N a n c hc ↦ ?_⟩⟩
  · have hf : f₀.left = V₀.hom := (Category.comp_id _).symm.trans (MorphismProperty.Over.w f₀)
    have h₁ : V₀.hom v₀ = t := by
      rw [← hf]
      exact hv₀
    change e (V₀.hom v₀) = x
    rw [h₁, ht]
  · -- every section is locally one of the `δ c`
    let N' : T.Etale := Scheme.Etale.mk (a.left ≫ V₀.hom)
    let j : (Scheme.Etale.map e).obj N' ⟶ N := MorphismProperty.Over.homMk (𝟙 N.left) (by
      refine (Category.id_comp _).trans ((MorphismProperty.Over.w a).symm.trans ?_)
      exact (Category.assoc _ _ _).symm)
    let ι' : N' ⟶ V₀ := MorphismProperty.Over.homMk a.left rfl
    obtain ⟨K, b, c, ⟨k, hk⟩, hc⟩ := κ.exists_local N' (G.map j.op g) n
    refine ⟨(Scheme.Etale.map e).obj K, (Scheme.Etale.map e).map b ≫ j, ⟨δ c, c, rfl⟩, ⟨k, ?_⟩, ?_⟩
    · exact hk
    · have h₁ : ((Scheme.Etale.map e).map b ≫ j) ≫ a = (Scheme.Etale.map e).map (b ≫ ι') :=
        MorphismProperty.Over.Hom.ext (by
          change (b.left ≫ 𝟙 _) ≫ a.left = b.left ≫ a.left
          rw [Category.comp_id])
      rw [h₁, op_comp, Functor.map_comp_apply]
      exact hc.trans (κ.map_γ (b ≫ ι') c).symm
  · -- a constant section which is `1` somewhere is `1`
    obtain ⟨y, d, rfl⟩ := c
    let N' : T.Etale := Scheme.Etale.mk (a.left ≫ V₀.hom)
    let j : (Scheme.Etale.map e).obj N' ⟶ N := MorphismProperty.Over.homMk (𝟙 N.left) (by
      refine (Category.id_comp _).trans ((MorphismProperty.Over.w a).symm.trans ?_)
      exact (Category.assoc _ _ _).symm)
    let ι' : N' ⟶ V₀ := MorphismProperty.Over.homMk a.left rfl
    obtain ⟨e₁, he₁⟩ := hone
    have h₁ : (Scheme.Etale.map e).map ι' = j ≫ a :=
      MorphismProperty.Over.Hom.ext (by
        change a.left = 𝟙 _ ≫ a.left
        rw [Category.id_comp])
    have h₂ : κ.γ N' d = κ.γ N' e₁ := by
      rw [← κ.map_γ ι' d, ← κ.map_γ ι' e₁]
      change G.map ((Scheme.Etale.map e).map ι').op (δ d) = G.map ((Scheme.Etale.map e).map ι').op (δ e₁)
      rw [← he₁, map_one, h₁, op_comp, Functor.map_comp_apply]
      change G.map j.op (G.map a.op (δ d)) = 1
      exact (congrArg (G.map j.op) hc).trans (map_one _)
    have hd : d = e₁ := κ.γ_injective N' n h₂
    apply Subtype.ext
    change δ d = 1
    rw [hd, he₁]

include hG in
/-- **A sheaf of groups whose sheaf of sets is locally constant with finite values is locally constant as a sheaf of groups**: every point
of `X` has an étale neighbourhood on which `G` is constant, with a finite value. -/
theorem exists_constantGroup_of_isLocallyConstantFiniteSheaf (hfin : Scheme.IsLocallyConstantFiniteSheaf (groupSheaf hG)) (x : X) :
    ∃ (V : Scheme.{u}) (e : V ⟶ X) (_ : Etale e) (C : Type u) (_ : Group C), x ∈ Set.range e ∧ Finite C ∧
      Nonempty (ConstantGroup (restrictGroup G e) C) := by
  obtain ⟨Z, C, hx, hC, hc⟩ := exists_isConstantOver_of_isLocallyConstantFiniteSheaf hG hfin x
  have hZe : Etale Z.hom := Z.prop
  exact ⟨Z.left, Z.hom, hZe, C, inferInstance, hx, hC, ⟨hc.constantGroup⟩⟩

end Locally

end SGA.SGA1.ExposeXIII
